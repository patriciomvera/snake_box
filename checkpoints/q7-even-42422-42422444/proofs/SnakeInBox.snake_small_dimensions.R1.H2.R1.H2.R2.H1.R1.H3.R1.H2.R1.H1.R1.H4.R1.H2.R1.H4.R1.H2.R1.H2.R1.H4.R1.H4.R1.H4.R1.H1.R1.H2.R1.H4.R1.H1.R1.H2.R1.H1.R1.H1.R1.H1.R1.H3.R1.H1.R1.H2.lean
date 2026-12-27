import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s41599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 57349) (lf 57349)) (node (lf 14966579351) (lf 8412634115505134338072) (lf 14966579351) (lf 14966579351)) (node (lf 127008023044291) (lf 9150548933142830039098) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288167) (lf 7969660047360073564168) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837765199746654370) (lf 9150422815860589019164) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 112713566560397) (lf 8634103167064992415834) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 8781695091172493295628) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 11543085067) (lf 12013756563) (lf 12013756563)) (node (lf 16174686383) (lf 136353133035596) (lf 16174686383) (lf 16174686383)) (node (lf 12544182333624451366932) (lf 1130496975025029142) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1859763) (lf 999895885305741348) (lf 1859763) (lf 1859763))) (node (node (lf 119307280507029) (lf 1117004866834595916) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564735) (lf 8855419034664868462636) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 1130507971483648042) (lf 120410684874907) (lf 120410684874907)) (lf 3326223))) (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 9150566928849641881624) (lf 11476967587) (lf 11476967587)) (node (lf 15638143173) (lf 9150539935839179931724) (lf 15638143173) (lf 15638143173)) (node (lf 66528037642343) (lf 7674728314962298044424) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 139275) (lf 3506559) (lf 139275) (lf 139275)) (node (lf 11068316686594672508964) (lf 8855419025868775440412) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14027448523) (lf 1130485978969063432) (lf 14027448523) (lf 14027448523)) (node (lf 8855513644349823500462) (lf 891795194289324054) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516339626131) (lf 15436144742) (lf 99516339626131) (lf 99516339626131)) (node (lf 837768498751226002) (lf 131956025983066) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804653084887) (lf 1103500666297057306) (lf 135804653084887) (lf 135804653084887)) (node (lf 1153058410315284712) (lf 8560199068592405823526) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85231410240267290920763402) (lf 1117012563415990362) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 8486340042399976734772) (lf 5033730115) (lf 5033730115)) (node (lf 193519952724000) (lf 138003609010238) (lf 193519952724000) (lf 193519952724000)) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3408231) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436579) (lf 126454307012636) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829040083011) (lf 8043744303011894837332) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030076801099) (lf 999880490532110348) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695903) (lf 918817891967762443) (lf 1695903) (lf 1695903)) (node (lf 1062944631225090188) (lf 117659287601196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716465226540220432) (lf 1130485979237498892) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 141303419363505) (lf 7453367393773962166294) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7822230218758660702340) (lf 1053936879865249836) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516135) (lf 8043591158634331406380) (lf 516135) (lf 516135)) (node (lf 1777753) (lf 138002668584992) (lf 1777753) (lf 1777753)) (node (lf 3129406) (lf 8781623053369664536624) (lf 3129406) (lf 3129406))) (node (node (lf 981886983952629915) (lf 9150287705672744402968) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 55531042021381) (lf 8634031088580233429044) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442819) (lf 1130534361642156102) (lf 15772442819) (lf 15772442819)) (lf 3178801))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 7822230220953321111580) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982156300482) (lf 9150621005030519259220) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 9224444022773874507946) (lf 999889286625263628) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14026940557) (lf 810733703893778460) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 136351522422836) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 1130485979774369812) (lf 6107586579) (lf 6107586579)) (node (lf 811059) (lf 1044926379994693664) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 1053941275965161483) (lf 1253401) (lf 1253401)) (node (lf 11584825526706189451290) (lf 9150503889449974857772) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136903762043033) (lf 1103500666968145956) (lf 136903762043033) (lf 136903762043033)) (node (lf 3383707) (lf 999917878088761418) (lf 3383707) (lf 3383707))) (node (node (lf 86322065875085) (lf 8043555118842196099096) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311429) (lf 8855464075059188760628) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041039229092) (lf 1103512765085892696) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195205)))) (node (node (node (node (lf 548869) (lf 3391829) (lf 548869) (lf 548869)) (node (lf 2214830105) (lf 8043735262827291246616) (lf 2214830105) (lf 2214830105)) (node (lf 14564253893) (lf 9150566947541339553850) (lf 14564253893) (lf 14564253893)) (node (lf 135805726941383) (lf 7969669054559328321544) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293082253) (lf 3375485) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053944579064422562) (lf 9150503880653881835548) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1062963875027697860) (lf 8855473103149164445786) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449927759) (lf 7305604288900155785236) (lf 7449927759) (lf 7449927759))) (node (node (lf 46731190509587) (lf 12483354682) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174686353) (lf 126458065109076) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070630109380) (lf 1130514567211335702) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007269) (lf 8781532974780047196196) (lf 2007269) (lf 2007269))) (node (node (lf 972861642219094152) (lf 1053958870097805396) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516127) (lf 9150611975841031946284) (lf 516127) (lf 516127)) (node (lf 1126020317460381850) (lf 1103500667370799146) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3227927))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 8634112137980363456536) (lf 12013854883) (lf 12013854883)) (node (lf 14564335753) (lf 8486484170782192386124) (lf 14564335753) (lf 14564335753)) (node (lf 132506789404901) (lf 5682263784414951669772) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 253963) (lf 98965106622475) (lf 253963) (lf 253963)) (node (lf 97318390292645) (lf 8855464061865049227292) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1103473177297993736) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 999889287296352278) (lf 1974385) (lf 1974385))) (node (node (lf 99516339658901) (lf 16107233392) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074917) (lf 131956697071716) (lf 4094074917) (lf 4094074917)) (node (lf 122609976631447) (lf 134701180551200) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056427) (lf 999917875672842278) (lf 2056427) (lf 2056427))) (node (node (lf 87421711769747) (lf 1080989262411497483) (lf 87421711769747) (lf 87421711769747)) (node (lf 13356277955) (lf 7822338320538517733428) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 1103496271069052996) (lf 7181492323) (lf 7181492323)) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 6641602571436743295004) (lf 125906229436549) (lf 125906229436549)) (node (lf 99739700883462732043010058) (lf 8855401042256591503444) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098538) (lf 7453160222693544607756) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1140957193) (lf 963853888912556043) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 128654404042796) (lf 3288719399) (lf 3288719399)) (node (lf 16174948557) (lf 1103472078054785036) (lf 16174948557) (lf 16174948557)) (node (lf 132507057660081) (lf 999910178017591318) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5838675991) (lf 1116987273641295883) (lf 5838675991) (lf 5838675991)) (node (lf 4228276247) (lf 8855247897879028072492) (lf 4228276247) (lf 4228276247)) (node (lf 8120901719) (lf 134705744511008) (lf 8120901719) (lf 8120901719)) (node (lf 2105585) (lf 1071978770259099716) (lf 2105585) (lf 2105585))) (node (node (lf 18143888236565) (lf 112160387203096) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369543875) (lf 8412679166894570913844) (lf 15369543875) (lf 15369543875)) (node (lf 57731139264549) (lf 134705074225226) (lf 57731139264549) (lf 57731139264549)) (lf 3326257))) (node (node (node (lf 1188963496369373188) (lf 3441009) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 90068884478223274941366282) (lf 8486313007608072929308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173398212802) (lf 8412697199984778100822) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726061) (lf 8560036924712169029644) (lf 15906726061) (lf 15906726061))) (node (node (lf 936845489248239752) (lf 954848888546885643) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12819226791) (lf 119859250413626) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 1103490770289606676) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 1071953475719790624) (lf 2056437) (lf 2056437))) (node (node (lf 18143619768329) (lf 1116991671687872519) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911211163) (lf 8486457131592242069548) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711884953) (lf 1130534359360454692) (lf 16711884953) (lf 16711884953)) (node (lf 3260681) (lf 8560262142076933308496) (lf 3260681) (lf 3260681))) (node (node (lf 86321998758028) (lf 9150359763266782461976) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630687948871) (lf 9150620987438333214772) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 138004683014254) (lf 1892455) (lf 1892455)) (lf 3260743)))) (node (node (node (node (lf 548875) (lf 3359063) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 9150539907251877609496) (lf 2617548835) (lf 2617548835)) (node (lf 15638077639) (lf 8855473085556978401338) (lf 15638077639) (lf 15638077639)) (node (lf 9076870068535266394278) (lf 936823494652723208) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112710479093893) (lf 3473789) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 8855392004271011168284) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027648652) (lf 9150666044325327929434) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507192090831) (lf 7453367392674450538516) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801155093) (lf 14228185172) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959857203) (lf 119861129461846) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070629994644) (lf 1130534358420930582) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16712130775) (lf 8781695104366632828964) (lf 16712130775) (lf 16712130775))) (node (node (lf 118757524668552) (lf 1035945571099918422) (lf 118757524668552) (lf 118757524668552)) (node (lf 17248542897) (lf 8855491092258906521644) (lf 17248542897) (lf 17248542897)) (node (lf 122610177982622) (lf 1130534359763107882) (lf 122610177982622) (lf 122610177982622)) (lf 3277083))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 94568469331996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 972891882010476680) (lf 8634103159368411021388) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16175145191) (lf 6272559594774731063308) (lf 16175145191) (lf 16175145191))) (node (node (lf 1187975) (lf 702645113813434392) (lf 1187975) (lf 1187975)) (node (lf 130303739125901) (lf 9150620974244193681436) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714439) (lf 1130514566271811592) (lf 16040714439) (lf 16040714439)) (node (lf 62129454063665) (lf 7969741119849947774998) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136316053) (lf 810742499986800684) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363464594523139899412) (lf 136354877866086) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804653068439) (lf 138000520839200) (lf 135804653068439) (lf 135804653068439)) (node (lf 2105595) (lf 8781695105466144456742) (lf 2105595) (lf 2105595))) (node (node (lf 120407060603027) (lf 1117021358502264843) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 8486421107193269551156) (lf 13624729795) (lf 13624729795)) (node (lf 7181459491) (lf 1130534361507938372) (lf 7181459491) (lf 7181459491)) (lf 3195179))) (node (node (node (lf 73735) (lf 3359083) (lf 73735) (lf 73735)) (node (lf 1026919682161262724) (lf 7895981168451274506268) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 120410416455883) (lf 8855419056655101018196) (lf 120410416455883) (lf 120410416455883)) (node (lf 130307900137643) (lf 7231817308207136849932) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 2214731785) (lf 1026904284635267083) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 112162266251316) (lf 4228243499) (lf 4228243499)) (node (lf 1080978823360118928) (lf 1130507969470382092) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 141303419117745) (lf 747682203089240090) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 118207768879251) (lf 963869285364187188) (lf 118207768879251) (lf 118207768879251)) (node (lf 991257) (lf 9150422824656682041388) (lf 991257) (lf 991257)) (node (lf 5973385241) (lf 1130496975964553252) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 999913479773749318) (lf 3227907) (lf 3227907))) (node (node (lf 33537051025429) (lf 125354526933016) (lf 33537051025429) (lf 33537051025429)) (node (lf 14295867589) (lf 9150548929844295155764) (lf 14295867589) (lf 14295867589)) (node (lf 1603336999258325028) (lf 134705074274384) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391803))) (node (node (node (lf 106507) (lf 3391859) (lf 106507) (lf 106507)) (node (lf 102816082665643) (lf 7527109337371195686940) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 9150566962934502342742) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 8560054939110678544396) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 1026906483658555403) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 131953878499386) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 134705073782804) (lf 14698569923) (lf 14698569923)) (node (lf 2056439) (lf 1044949469739221024) (lf 2056439) (lf 2056439))) (node (node (lf 5972893719) (lf 981886979388424203) (lf 5972893719) (lf 5972893719)) (node (lf 1126004372998013082) (lf 8043744281021662281772) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 190221619183690) (lf 1130514568285077542) (lf 190221619183690) (lf 190221619183690)) (node (lf 3195149) (lf 1044957173837004888) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 7896017195049270280216) (lf 2214846487) (lf 2214846487)) (node (lf 12027736550504854511622) (lf 8486421110491804434490) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61029808365639) (lf 630578716770140168) (lf 61029808365639) (lf 61029808365639)) (lf 3195211)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 8412697165899917639704) (lf 6644097059) (lf 6644097059)) (node (lf 15637995657) (lf 7896161338824648720460) (lf 15637995657) (lf 15637995657)) (node (lf 9076870067985174806694) (lf 7010510420318724866056) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918820095555379332) (lf 3383707) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 33538393350181) (lf 9150548916650155622428) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449747535) (lf 9150639029324633423974) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994831) (lf 999913476418306068) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 83417800140907063963435012) (lf 14630838362) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170915) (lf 136353804124246) (lf 12148170915) (lf 12148170915)) (node (lf 1540279456911474710) (lf 1130496975293464602) (lf 1540279456911474710) (lf 1540279456911474710)) (node (lf 8121032793) (lf 999903582021468198) (lf 8121032793) (lf 8121032793))) (node (node (lf 50029725442067) (lf 1053962168632688730) (lf 50029725442067) (lf 50029725442067)) (node (lf 17181425840) (lf 7822257255745224917044) (lf 17181425840) (lf 17181425840)) (node (lf 5973352481) (lf 138003608895536) (lf 5973352481) (lf 5973352481)) (lf 3522845))) (node (node (node (lf 1409392645) (lf 3424613) (lf 1409392645) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 116558702215196) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1044953874766004360) (lf 9150621000632472748108) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16712016101) (lf 7305577262904345001996) (lf 16712016101) (lf 16712016101))) (node (node (lf 1302663) (lf 10200743947) (lf 1302663) (lf 1302663)) (node (lf 130303739076749) (lf 98967589650476) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465229) (lf 1103509461182251016) (lf 5436465229) (lf 5436465229)) (node (lf 1657386792259289136) (lf 7305766419586253045782) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 117110136283269) (lf 963864884028997643) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098977826827436180) (lf 6862999537914772619308) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061571222) (lf 134703462531104) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007277) (lf 1044957170749997098) (lf 2007277) (lf 2007277))) (node (node (lf 120409073901723) (lf 6641530511643681980440) (lf 120409073901723) (lf 120409073901723)) (node (lf 8338874188302428700867) (lf 7896161325630509187124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 1103500669249847366) (lf 15369789603) (lf 15369789603)) (lf 3391789))) (node (node (node (lf 1122439) (lf 3506539) (lf 1122439) (lf 1122439)) (node (lf 95668720124038) (lf 8633850931400998748188) (lf 95668720124038) (lf 95668720124038)) (node (lf 129207314784459) (lf 8855464092651374805076) (lf 129207314784459) (lf 129207314784459)) (node (lf 9224444023324234498250) (lf 891789696731185164) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 5436088337) (lf 1080947480969019403) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 125356405981236) (lf 7449600047) (lf 7449600047)) (node (lf 5704933443) (lf 134705073717260) (lf 5704933443) (lf 5704933443)) (node (lf 9445818464107209818288) (lf 7453250302382673575962) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7895918115861830975622) (lf 1026919680147488820) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33539064422427) (lf 8412634126500250615852) (lf 33539064422427) (lf 33539064422427)) (node (lf 136903762043093) (lf 1130512369127571492) (lf 136903762043093) (lf 136903762043093)) (node (lf 3318163) (lf 1044957172629045318) (lf 3318163) (lf 3318163))) (node (node (lf 10478020867438799962132) (lf 136349643374616) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14295801989) (lf 8855419039062914973748) (lf 14295801989) (lf 14295801989)) (node (lf 130307766132901) (lf 1130534362313244752) (lf 130307766132901) (lf 130307766132901)) (lf 3522875))) (node (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 129205167038635) (lf 8412553052910864777244) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495237412451287052) (lf 8634112172065223917654) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1957999) (lf 8781587004781436207116) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 1080949681536499740) (lf 14161191059) (lf 14161191059)) (node (lf 1369155862660497424) (lf 125358016593996) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 46734814781461) (lf 137998775877654) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056419) (lf 7969741127546529169444) (lf 2056419) (lf 2056419))) (node (node (lf 2214797321) (lf 1080966172666970123) (lf 2214797321) (lf 2214797321)) (node (lf 4094124061) (lf 9150548925446248644652) (lf 4094124061) (lf 4094124061)) (node (lf 1558295504352788506) (lf 138003608813606) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211535)) (node (node (lf 10671579287) (lf 8633886957998994522136) (lf 10671579287) (lf 10671579287)) (node (lf 15503777987) (lf 8634031091878768312378) (lf 15503777987) (lf 15503777987)) (node (lf 128108608643271) (lf 7674476113383164837896) (lf 128108608643271) (lf 128108608643271)) (lf 3457357))))) (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 14966841503) (lf 8486421091800106762264) (lf 14966841503) (lf 14966841503)) (node (lf 127008023109831) (lf 8486484160886587736122) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608413863) (lf 675614713043927048) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053937981860438178) (lf 8412634117704157593628) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 130305886871693) (lf 8855464095949909688410) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960551) (lf 675621310113693716) (lf 7449960551) (lf 7449960551))) (node (node (lf 14161240211) (lf 12080021511) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 117661971955796) (lf 11879686289) (lf 11879686289)) (node (lf 1531270608053633044) (lf 1130500273559961622) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1728691) (lf 8560081973902582349860) (lf 1728691) (lf 1728691))) (node (node (lf 119307280507017) (lf 963886877550231636) (lf 119307280507017) (lf 119307280507017)) (node (lf 516155) (lf 9150566939844758159404) (lf 516155) (lf 516155)) (node (lf 1126021967331868874) (lf 1130512369530224682) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3195157))) (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 8486529178191163850776) (lf 12013838499) (lf 12013838499)) (node (lf 14564237449) (lf 8043744298613848326220) (lf 14564237449) (lf 14564237449)) (node (lf 66528037642341) (lf 999907978054778888) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 253969) (lf 3539327) (lf 253969) (lf 253969)) (node (lf 11068316686594672508940) (lf 9150566931048665137180) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027448519) (lf 134699301470216) (lf 14027448519) (lf 14027448519)) (node (lf 1080995317913600174) (lf 972859988789952534) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 117108525670547) (lf 15435874315) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 136354072559706) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 138003608715290) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153058410315284696) (lf 8781559997477323096102) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85232590831888008332066826) (lf 1117012562409111563) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 8633913994989921583156) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 1103509464806129726) (lf 1859683) (lf 1859683)) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3424615) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 128653330300956) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979623499) (lf 8412679184486756958292) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 8559955859918876213260) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 954846692946640920) (lf 1695919) (lf 1695919)) (node (lf 1062946280693858444) (lf 119858310889516) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448525) (lf 1103466580496564236) (lf 14027448525) (lf 14027448525)) (node (lf 132507191877809) (lf 7674728322658879438870) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7822230220957683957892) (lf 1053936877918584843) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516119) (lf 8412526040109193527340) (lf 516119) (lf 516119)) (node (lf 5973401685) (lf 134704670638112) (lf 5973401685) (lf 5973401685)) (node (lf 25636487230) (lf 8781695110963702595632) (lf 25636487230) (lf 25636487230))) (node (node (lf 981886983818403986) (lf 94568200896536) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11953940561512599404548) (lf 8855392017465150701620) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15772442787) (lf 1130517869235929162) (lf 15772442787) (lf 15772442787)) (lf 3211569))) (node (node (node (lf 9739988966106397196292) (lf 3342703) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 7896017197248293535772) (lf 1400875) (lf 1400875)) (node (lf 1053955576194228418) (lf 8855491114249139077204) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16175177963) (lf 8560027917512914272268) (lf 16175177963) (lf 16175177963))) (node (node (lf 11879456905) (lf 810733698323546123) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 112162668904506) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 1103472078591655956) (lf 14430150867) (lf 14430150867)) (node (lf 679987) (lf 855777391849848864) (lf 679987) (lf 679987))) (node (node (lf 18143619768341) (lf 1080962874132037639) (lf 18143619768341) (lf 18143619768341)) (node (lf 11584834533905444192282) (lf 7896161321232462676012) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16711885013) (lf 134705073913892) (lf 16711885013) (lf 16711885013)) (node (lf 3178761) (lf 1044957172897480778) (lf 3178761) (lf 3178761))) (node (node (lf 86321998758028) (lf 8412490000317058220056) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377182341) (lf 9150611980239078457396) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003056068993060733092) (lf 1130534362850115672) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162439)))) (node (node (node (node (lf 286727) (lf 3424597) (lf 286727) (lf 286727)) (node (lf 2214830097) (lf 8412670144302153367576) (lf 2214830097) (lf 2214830097)) (node (lf 15637995717) (lf 8855464078357723643962) (lf 15637995717) (lf 15637995717)) (node (lf 135805726941351) (lf 999881589775319048) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479126669) (lf 3391869) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 8043735265026314502172) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 9150621008329054142554) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449927727) (lf 747678904554356756) (lf 7449927727) (lf 7449927727))) (node (node (lf 46732801122323) (lf 12482723851) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080961229026328720) (lf 128657088397396) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1098997070630109332) (lf 1130517865746268182) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007253) (lf 999910178957115428) (lf 2007253) (lf 2007253))) (node (node (lf 118757524684948) (lf 1053958868151468043) (lf 118757524684948) (lf 118757524684948)) (node (lf 12819325103) (lf 8634112148975479734316) (lf 12819325103) (lf 12819325103)) (node (lf 122610245099727) (lf 1130522265135022122) (lf 122610245099727) (lf 122610245099727)) (lf 3277079))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 8855491081263790243864) (lf 15235080355) (lf 15235080355)) (node (lf 15638077577) (lf 8634058123372137234508) (lf 15638077577) (lf 15638077577)) (node (lf 136904835916005) (lf 666609712812425228) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647199) (lf 116557292929035) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 9150611967044938924060) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 1130494775062216712) (lf 14966972619) (lf 14966972619)) (node (lf 62129856913489) (lf 6272640665065582018582) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108525703317) (lf 16107044875) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074901) (lf 136354743648356) (lf 4094074901) (lf 4094074901)) (node (lf 118211661586583) (lf 137999715434528) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056411) (lf 8781623047872106397734) (lf 2056411) (lf 2056411))) (node (node (lf 102815008792731) (lf 1080992560946429963) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624713411) (lf 7896125296833490157620) (lf 13624713411) (lf 13624713411)) (node (lf 6913024067) (lf 134705074176068) (lf 6913024067) (lf 6913024067)) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3211625) (lf 11074183301) (lf 11074183301)) (node (lf 810742502000967812) (lf 6862963500321660567580) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99740291179273090748661770) (lf 9150548947436481200212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545428901930) (lf 7674521151578461880332) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 2214731789) (lf 981868290710913048) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 131952938975276) (lf 4228259887) (lf 4228259887)) (node (lf 14027432081) (lf 1130493675819008012) (lf 14027432081) (lf 14027432081)) (node (lf 141303419314385) (lf 999917874599100438) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5838659603) (lf 837768490630152203) (lf 5838659603) (lf 5838659603)) (node (lf 4228177943) (lf 9150395803058917769260) (lf 4228177943) (lf 4228177943)) (node (lf 5973401625) (lf 138004682096672) (lf 5973401625) (lf 5973401625)) (node (lf 3162371) (lf 8781695121958818873412) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236557) (lf 116558433779736) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 8486466143189543338036) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 138003609108554) (lf 57731139018789) (lf 57731139018789)) (lf 3424565))) (node (node (node (lf 1188963496839159814) (lf 3457393) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 90068884532267570048622602) (lf 8633886960198017777692) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 8486484176279750525014) (lf 1679437) (lf 1679437)) (node (lf 16175177957) (lf 8781397853597086302220) (lf 16175177957) (lf 16175177957))) (node (node (lf 1204243) (lf 963856091224653852) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 125356808634426) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 1130512368053829652) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 122058944577568) (lf 2007267) (lf 2007267))) (node (node (lf 2214797335) (lf 1116991672695062580) (lf 2214797335) (lf 2214797335)) (node (lf 102816351084699) (lf 8634031084182186917932) (lf 102816351084699) (lf 102816351084699)) (node (lf 1117012018962530456) (lf 1130496976098770982) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3293449) (lf 8781623070961850581072) (lf 3293449) (lf 3293449))) (node (node (lf 10537304204) (lf 6862999526919656341528) (lf 10537304204) (lf 10537304204)) (node (lf 12027664488512300269574) (lf 8855491096656953032756) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029942616135) (lf 1103512766159634536) (lf 61029942616135) (lf 61029942616135)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3408215) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 8043744270026546003992) (lf 2885984291) (lf 2885984291)) (node (lf 14027382921) (lf 8855491099955487916090) (lf 14027382921) (lf 14027382921)) (node (lf 8781695141208057757862) (lf 972852292208558088) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112711552835717) (lf 3506557) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538124898341) (lf 9150539909450900865052) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 9150621013826612281444) (lf 1695823) (lf 1695823)) (node (lf 132507192090799) (lf 7674728321559367811092) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46731190509573) (lf 14227767307) (lf 46731190509573) (lf 46731190509573)) (node (lf 483379) (lf 125358687682646) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 134700509429786) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 7305766428382346068006) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 1053959967663112203) (lf 1269787) (lf 1269787)) (node (lf 1556656) (lf 9150638997438796218412) (lf 1556656) (lf 1556656)) (node (lf 122610177917086) (lf 1130507971886301232) (lf 122610177917086) (lf 122610177917086)) (lf 3375389))) (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 98966515908636) (lf 1351717) (lf 1351717)) (node (lf 1044949476048404616) (lf 9150611993433217990732) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16712016103) (lf 6493920523659648335884) (lf 16712016103) (lf 16712016103))) (node (node (lf 1302673) (lf 702645106632753163) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 8855491083462813499420) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 1130522262853320712) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792662138960) (lf 999890386807996438) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 99516339626117) (lf 837764092583575563) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 131957099724906) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 138001460477984) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056429) (lf 8560081977201117233194) (lf 2056429) (lf 2056429))) (node (node (lf 120409073885339) (lf 1117024658043895920) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161600707) (lf 8633995059783214399540) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 1130514570432561222) (lf 15504023779) (lf 15504023779)) (lf 3244331))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 8043555121041219354652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129206509478091) (lf 9150566961834990714964) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411962027) (lf 7305604284502109274124) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473609) (lf 1053925884748972056) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 116560312827956) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1130512367516958732) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014928) (lf 891797393312579610) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 118208171548823) (lf 963869282075574283) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120606745) (lf 7822338316140471222316) (lf 8120606745) (lf 8120606745)) (node (lf 66526426865689) (lf 1103478676735262756) (lf 66526426865689) (lf 66526426865689)) (node (lf 3252619) (lf 8560226107782356140102) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 126454038577176) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369609413) (lf 8412697181293080428596) (lf 15369609413) (lf 15369609413)) (node (lf 1603338648727093284) (lf 138003609157712) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3440955))) (node (node (node (lf 221195) (lf 3424627) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 7822257242551085383708) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388872717) (lf 8634103164865969160278) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 8560081960708442816524) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 1035913685262712860) (lf 10134659219) (lf 10134659219)) (node (lf 1369121227842879504) (lf 136351925076026) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698569875) (lf 138003608666132) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 1071971067906097184) (lf 2023651) (lf 2023651))) (node (node (lf 2214797333) (lf 1026922976333217803) (lf 2214797333) (lf 2214797333)) (node (lf 1126002723126591642) (lf 8412679162496524402732) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 190221619183642) (lf 1130517866820010022) (lf 190221619183642) (lf 190221619183642)) (node (lf 3244301) (lf 1071978771601277016) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 8043591147639215128600) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 8633995063081749282874) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 6124949611188743929864) (lf 61029808136231) (lf 61029808136231)) (lf 3375437)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 3422904355) (lf 8486484142194890063896) (lf 3422904355) (lf 3422904355)) (node (lf 14564335813) (lf 8043735291414593568844) (lf 14564335813) (lf 14564335813)) (node (lf 1908841) (lf 999890385868472328) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401540) (lf 3408255) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055082509) (lf 8412697168098940895260) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 9150666050922397696102) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994799) (lf 999917874464882708) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 86321931657363) (lf 14630469643) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170899) (lf 125358956118106) (lf 12148170899) (lf 12148170899)) (node (lf 1540279456911376406) (lf 1130507970409906202) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 206716307046488) (lf 8560145025396877279270) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 50031738724379) (lf 1053962166686400523) (lf 50031738724379) (lf 50031738724379)) (node (lf 2097328) (lf 7896044232040197341236) (lf 2097328) (lf 2097328)) (node (lf 23623041104) (lf 1130512370872401982) (lf 23623041104) (lf 23623041104)) (lf 3178785))) (node (node (node (lf 4630814725) (lf 3457381) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 117658213859356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 8855491109851092566092) (lf 1663051) (lf 1663051)) (node (lf 16712081641) (lf 7453151215494289850380) (lf 16712081641) (lf 16712081641))) (node (node (lf 1433735) (lf 774702701744422923) (lf 1433735) (lf 1433735)) (node (lf 792728653582860428) (lf 102266124582956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965261) (lf 1130531058946473992) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074449) (lf 7969849206241004863510) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6641530511650192507012) (lf 981879282806915083) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134152566636692) (lf 7527082324569524437036) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076770979996205891734) (lf 138001997414432) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140754267570412) (lf 8781695107665167712298) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 120409073868947) (lf 7895909108658213191704) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 8043735278220454035508) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 134705074192454) (lf 15772475619) (lf 15772475619)) (lf 3457325))) (node (node (node (lf 1237127) (lf 3539307) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 9150359765465805717532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416439491) (lf 9150611997831264501844) (lf 120410416439491) (lf 120410416439491)) (node (lf 9224444023324234498218) (lf 936825693675978764) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 5436219409) (lf 10470088732) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 126455917625396) (lf 11879702699) (lf 11879702699)) (node (lf 5704933395) (lf 138003608600588) (lf 5704933395) (lf 5704933395)) (node (lf 9445818464106941382832) (lf 7674611231267590848538) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 963853893275631750) (lf 1026919677798285323) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638576050203) (lf 8486421102795223040044) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441764505) (lf 1103492970386636836) (lf 119311441764505) (lf 119311441764505)) (node (lf 3350935) (lf 1071978770393317446) (lf 3350935) (lf 3350935))) (node (node (lf 10478020867438799962124) (lf 6641602569237720039448) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15369543813) (lf 9150566944242804670516) (lf 15369543813) (lf 15369543813)) (node (lf 128108474179749) (lf 134705074339928) (lf 128108474179749) (lf 128108474179749)) (lf 3350935))) (node (node (node (lf 42334217707533) (lf 3408249) (lf 42334217707533) (lf 42334217707533)) (node (lf 102816082649251) (lf 8486340029205837201436) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495239061920055308) (lf 8855491115348650704982) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856929895) (lf 8560262104693537964044) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403111059) (lf 1080949679992307723) (lf 10403111059) (lf 10403111059)) (node (lf 1369155862660481040) (lf 126457528238156) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 48933972254741) (lf 1130493676490096662) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 999890387747520548) (lf 2056403) (lf 2056403))) (node (node (lf 5972959257) (lf 1026932871938015243) (lf 5972959257) (lf 5972959257)) (node (lf 4094074925) (lf 8412697176895033917484) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066955) (lf 1103509463195516966) (lf 122610245066955) (lf 122610245066955)) (lf 3244303)) (node (node (lf 12819095707) (lf 8855247886883911794712) (lf 12819095707) (lf 12819095707)) (node (lf 14430101703) (lf 8855392020763685584954) (lf 14430101703) (lf 14430101703)) (node (lf 128108608643239) (lf 5534689829625983565832) (lf 128108608643239) (lf 128108608643239)) (lf 3490125))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (node (lf 999903581552459926) (lf 8633995044390051610648) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486466157489704943750) (lf 8634058113476532584506) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526599) (lf 6124994647185017716744) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053944579064430763) (lf 8486421093999130017820) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114912724033677) (lf 9150612001129799385178) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960527) (lf 7674521155976508391444) (lf 7449960527) (lf 7449960527))) (node (node (lf 7748434236364146507923) (lf 12080701492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 119860995244116) (lf 16174686381) (lf 16174686381)) (node (lf 1531272257522401300) (lf 1130507970141470742) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 9224480056518695862450) (lf 7305793448880598712356) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 119307280490633) (lf 1026937272333533268) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228341791) (lf 8486529189186280128556) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967331868826) (lf 1130514568553513002) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3277077))) (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 8634103130781108699160) (lf 15235063971) (lf 15235063971)) (node (lf 15637979273) (lf 8634040108973627719756) (lf 15637979273) (lf 15637979273)) (node (lf 1621357445551800420) (lf 7674755336560062316552) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 385041) (lf 85770966892555) (lf 385041) (lf 385041)) (node (lf 11068316684945203691532) (lf 8486529180390187106332) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14966989007) (lf 1103472077786349576) (lf 14966989007) (lf 14966989007)) (node (lf 1080995317645164718) (lf 122055857274902) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117110136283283) (lf 15704342539) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187605) (lf 126459138850916) (lf 3557187605) (lf 3557187605)) (node (lf 135804250415303) (lf 1103509462390210586) (lf 135804250415303) (lf 135804250415303)) (node (lf 1121531563521933528) (lf 8560226090190170095654) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 85232590957989897477251082) (lf 1053967664244621323) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5570617411) (lf 8855274923874838855732) (lf 5570617411) (lf 5570617411)) (node (lf 6913040483) (lf 1130534361105285182) (lf 6913040483) (lf 6913040483)) (lf 3162407))) (node (node (node (lf 10000375941) (lf 3457383) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 131951865233436) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979639883) (lf 8486466160781729382484) (lf 58829979639883) (lf 58829979639883)) (node (lf 58830516477995) (lf 8781316788803793485836) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 927837191354318982) (lf 954846689523597323) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1433647) (lf 125355869110316) (lf 1433647) (lf 1433647)) (node (lf 132505178595533) (lf 134699569905676) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057856721) (lf 999907978994302998) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7822230220957885309060) (lf 1080958476085461003) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 319511) (lf 8486313016404165951532) (lf 319511) (lf 319511)) (node (lf 66526426882133) (lf 16443490336) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018097) (lf 999913479639531588) (lf 17249018097) (lf 17249018097))) (node (node (lf 981886983952621714) (lf 98966247473176) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 13758931139) (lf 9150539922645040398388) (lf 13758931139) (lf 13758931139)) (node (lf 1876069) (lf 1103500669518282826) (lf 1876069) (lf 1876069)) (lf 3244337))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 8043591149838238384156) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053962173398221003) (lf 9150639019429028773972) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15906726117) (lf 6272640659568023879692) (lf 15906726117) (lf 15906726117))) (node (node (lf 14026940553) (lf 837755296490422283) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 116560715481146) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 1130496974890811412) (lf 14698586323) (lf 14698586323)) (node (lf 203416228479026) (lf 936845484885409824) (lf 203416228479026) (lf 203416228479026))) (node (node (lf 13745439023113) (lf 1080962875676033076) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276715) (lf 8043735273822407524396) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368537) (lf 138003608797220) (lf 14564368537) (lf 14564368537)) (node (lf 3211529) (lf 1071978770661752906) (lf 3211529) (lf 3211529))) (node (node (lf 10537353364) (lf 8633850929201975492632) (lf 10537353364) (lf 10537353364)) (node (lf 8412670172895966150788) (lf 8634112153373526245428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 134705745477736) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211591)))) (node (node (node (node (lf 155659) (lf 3473749) (lf 155659) (lf 155659)) (node (lf 10625473221738958618640) (lf 8486457120597125791768) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13356277897) (lf 9150611983537613340730) (lf 13356277897) (lf 13356277897)) (node (lf 131407143297191) (lf 8559964864919107715080) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 3416479) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 8412670146501176623132) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027697804) (lf 8855491117547673960538) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 110620845065368920025317422) (lf 891794094777696276) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 29139004497941) (lf 13691314252) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 131955623329876) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 134705073799190) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007221) (lf 999913477492047908) (lf 2007221) (lf 2007221))) (node (node (lf 972861642219094152) (lf 1080980466318344203) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819325087) (lf 8855473077860397006892) (lf 12819325087) (lf 12819325087)) (node (lf 122610245099679) (lf 138003608846378) (lf 122610245099679) (lf 122610245099679)) (lf 3195163))) (node (node (node (lf 1597603) (lf 3473761) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 9150638986443679940632) (lf 12013887651) (lf 12013887651)) (node (lf 15638143113) (lf 9150566957436944203852) (lf 15638143113) (lf 15638143113)) (node (lf 15638257893) (lf 6051198665889813790732) (lf 15638257893) (lf 15638257893))) (node (node (lf 647215) (lf 117656804573195) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 8634112140179386712092) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1130500272620437512) (lf 16040714443) (lf 16040714443)) (node (lf 62129856913457) (lf 7305658333195195957270) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516071190661) (lf 16644104312) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557072917) (lf 128658296356966) (lf 3557072917) (lf 3557072917)) (node (lf 135804653068487) (lf 137999849668640) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056379) (lf 1044957170481561638) (lf 2056379) (lf 2056379))) (node (node (lf 120407194837147) (lf 1117021358502264839) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161584323) (lf 8043699249423435006004) (lf 14161584323) (lf 14161584323)) (node (lf 6913024035) (lf 138003609059396) (lf 6913024035) (lf 6913024035)) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3228009) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682631049378) (lf 7527046286976412385308) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99740291233317385855918090) (lf 8486484175180238897236) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630361895557480490) (lf 6125012663782550487052) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288473613) (lf 981868287690473483) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 136350985551916) (lf 7449485359) (lf 7449485359)) (node (lf 132505178579089) (lf 1130494775330652172) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419314353) (lf 1044957169407819798) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 84023517438318590189256710) (lf 918833289090400308) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434201) (lf 8043618180232095678508) (lf 434201) (lf 434201)) (node (lf 66526426882073) (lf 1103473179177041956) (lf 66526426882073) (lf 66526426882073)) (node (lf 3187075) (lf 8560199086184591867974) (lf 3187075) (lf 3187075))) (node (node (lf 33537319477275) (lf 117657945423896) (lf 33537319477275) (lf 33537319477275)) (node (lf 125907840311491) (lf 8634040095779488186420) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339076) (lf 1130534361910591562) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3522869))) (node (node (node (lf 10268844169) (lf 3482023) (lf 10268844169) (lf 10268844169)) (node (lf 90068884532267569981440010) (lf 8855247889082935050268) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 8634058128869695373398) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177933) (lf 7010528436916257636364) (lf 16175177933) (lf 16175177933))) (node (node (lf 1543675923) (lf 981870486713761803) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 126456320278586) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 1130514567077117972) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 1044943972181000224) (lf 2007251) (lf 2007251))) (node (node (lf 1677910025) (lf 1116991671687872523) (lf 1677910025) (lf 1677910025)) (node (lf 1126004372998078634) (lf 8855392013067104190508) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1794139) (lf 1130507971215212582) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 1071978771064406096) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 7527082313574408159256) (lf 1302559) (lf 1302559)) (node (lf 12027736546106338197510) (lf 9150639001836842729524) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616103) (lf 5460866824533992112136) (lf 61029942616103) (lf 61029942616103)) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3424599) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 8412679151501408124952) (lf 2886000675) (lf 2886000675)) (node (lf 15638143175) (lf 9150639005135377612858) (lf 15638143175) (lf 15638143175)) (node (lf 9076843046387410583718) (lf 122054917750792) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112711552966797) (lf 3539325) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 8486466129995403804700) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 9150639028225121796196) (lf 5436465227) (lf 5436465227)) (node (lf 132507192058063) (lf 7674755343157132083220) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46732801187861) (lf 14362402902) (lf 46732801187861) (lf 46732801187861)) (node (lf 417827) (lf 126458199326806) (lf 417827) (lf 417827)) (node (lf 47834326425623) (lf 1103472078994309146) (lf 47834326425623) (lf 47834326425623)) (node (lf 136356019618006) (lf 7674701309857208188966) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 50029859676187) (lf 1080981565829988363) (lf 50029859676187) (lf 50029859676187)) (node (lf 17181425840) (lf 9150666019036560490540) (lf 17181425840) (lf 17181425840)) (node (lf 122609909481630) (lf 1130512369932877872) (lf 122609909481630) (lf 122609909481630)) (lf 3440925))) (node (node (node (lf 2483101701) (lf 3375461) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275619) (lf 102265050841116) (lf 55528894275619) (lf 55528894275619)) (node (lf 1044953874094915720) (lf 8634112166567665778764) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 136905372803301) (lf 7010429357724455305228) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1433745) (lf 10200743943) (lf 1433745) (lf 1433745)) (node (lf 130304007577765) (lf 9150638988642703196188) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 134705073684488) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657386792662138928) (lf 8560036930209727168534) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 117108525670533) (lf 918828887084204043) (lf 117108525670533) (lf 117108525670533)) (node (lf 134152566751396) (lf 136355146301546) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076798002144061571270) (lf 134703328296992) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105589) (lf 7674701312056231444522) (lf 2105589) (lf 2105589))) (node (node (lf 102815008776339) (lf 1117024657037197323) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161633475) (lf 8855355988668131672116) (lf 14161633475) (lf 14161633475)) (node (lf 15772459235) (lf 1103496271203270726) (lf 15772459235) (lf 15772459235)) (lf 3309867))) (node (node (node (lf 319495) (lf 3441003) (lf 319495) (lf 319495)) (node (lf 1026919682631049348) (lf 8412490002516081475612) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 120410282221763) (lf 8486529211176512684116) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411765419) (lf 8781343810401557757964) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5435957257) (lf 1053925882802143243) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 117659824472116) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 1130514566540247052) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107210014896) (lf 7010510430214329516058) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 118208171532435) (lf 981883683873701940) (lf 118208171532435) (lf 118208171532435)) (node (lf 1531963) (lf 7896125292435443646508) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 1130507971080994852) (lf 8120901657) (lf 8120901657)) (node (lf 3260675) (lf 8781587036667273412678) (lf 3260675) (lf 3260675))) (node (node (lf 33537319477269) (lf 128653061865496) (lf 33537319477269) (lf 33537319477269)) (node (lf 13758931077) (lf 8486484157588052852788) (lf 13758931077) (lf 13758931077)) (node (lf 128108474425509) (lf 1103509466014089296) (lf 128108474425509) (lf 128108474425509)) (lf 3473723))) (node (node (node (lf 352267) (lf 3506547) (lf 352267) (lf 352267)) (node (lf 102815948431523) (lf 7896044218846057807900) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920104516) (lf 8855464093750886432854) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906480301) (lf 8560181039900245147660) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 1053928083772227612) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 116561923440716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8043744303020015894674) (lf 1130534358286712852) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 1071984262045827104) (lf 2023635) (lf 2023635))) (node (node (lf 1677893641) (lf 1035930177937129530) (lf 1677893641) (lf 1677893641)) (node (lf 4094124085) (lf 8634040091381441675308) (lf 4094124085) (lf 4094124085)) (node (lf 190221619118106) (lf 1130522264866586662) (lf 190221619118106) (lf 190221619118106)) (node (lf 3293453) (lf 8781695132953935151192) (lf 3293453) (lf 3293453))) (node (node (lf 4228112411) (lf 8412526029114077249560) (lf 4228112411) (lf 4228112411)) (node (lf 13893165251) (lf 9150503897146556252218) (lf 13893165251) (lf 13893165251)) (node (lf 13208364209916567371846) (lf 7231754255613330292744) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 6644129827) (lf 8634058094784834912280) (lf 6644129827) (lf 6644129827)) (node (lf 15638077637) (lf 8486457149184428113996) (lf 15638077637) (lf 15638077637)) (node (lf 62129454243941) (lf 7010528434717234380808) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918828892453732493) (lf 3441023) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 33538393350157) (lf 8486484144393913319452) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449731147) (lf 9150666053121420951658) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317913796814) (lf 8781695095570539806740) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 99516071190675) (lf 15301927012) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824099) (lf 126458467762266) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 1130512368456482842) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956185305) (lf 7453376409769309945894) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 50031738740763) (lf 1080983766396960858) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 8043618184630142189620) (lf 1597507) (lf 1597507)) (node (lf 23623041056) (lf 1130514569895690302) (lf 23623041056) (lf 23623041056)) (lf 3211553))) (node (node (node (lf 9463472261) (lf 3506533) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499043) (lf 119857237147676) (lf 99517413499043) (lf 99517413499043)) (node (lf 50033081294923) (lf 9150639015030982262860) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621465828) (lf 7674512144379207122956) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1695879) (lf 810731504870522904) (lf 1695879) (lf 1695879)) (node (lf 1062946280693907620) (lf 112161729380396) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436448785) (lf 1103463281961631756) (lf 5436448785) (lf 5436448785)) (node (lf 132507192074417) (lf 999903580947726358) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7822122132367603810436) (lf 1026915279751708683) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 417831) (lf 7822230229749414133804) (lf 417831) (lf 417831)) (node (lf 9076798002144061472918) (lf 138002265882656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3129454) (lf 7969930285327948841008) (lf 3129454) (lf 3129454))) (node (node (lf 837756402579759250) (lf 8412417942723020161048) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 55531042021443) (lf 8412670159695316156468) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 138003609075782) (lf 15504007363) (lf 15504007363)) (lf 3506477))) (node (node (node (lf 1368199) (lf 3162479) (lf 1368199) (lf 1368199)) (node (lf 126455045701766) (lf 6862999529118679597084) (lf 126455045701766) (lf 126455045701766)) (node (lf 129207314800843) (lf 8634112170965712289876) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 7674584201973245181964) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731940489) (lf 10469212171) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 128654940913716) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 1130531059214909452) (lf 6107619411) (lf 6107619411)) (node (lf 9445818463007429755056) (lf 747687700647411744) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 963857191877664902) (lf 1035926879402246196) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11584834534455804051498) (lf 8633995055385167888428) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 16711885015) (lf 1130514568150859812) (lf 16711885015) (lf 16711885015)) (node (lf 3482023) (lf 8781695123058330501190) (lf 3482023) (lf 3482023))) (node (node (lf 10478020865789331144716) (lf 7527046284777389129752) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125908377247941) (lf 8486529193584326639668) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497435301) (lf 138003609223256) (lf 130307497435301) (lf 130307497435301)) (lf 3547567))) (node (node (node (lf 42333143932933) (lf 3424633) (lf 42333143932933) (lf 42333143932933)) (node (lf 129205167055019) (lf 8633913981795782049820) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724082885) (lf 9150639020528540401750) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211051) (lf 8781623033578455236620) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013723795) (lf 1116978478555529244) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 128656551526476) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522516036) (lf 1103473178237517846) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056371) (lf 7231889378995314442276) (lf 2056371) (lf 2056371))) (node (node (lf 5972893705) (lf 1053954470104891403) (lf 5972893705) (lf 5972893705)) (node (lf 4094074909) (lf 8486484153190006341676) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 1130534359494672422) (lf 122610245066907) (lf 122610245066907)) (lf 3260687)) (node (node (lf 14966579355) (lf 9150395792063801491480) (lf 14966579355) (lf 14966579355)) (node (lf 15503843527) (lf 9150539925943575281722) (lf 15503843527) (lf 15503843527)) (node (lf 131407277777063) (lf 666607513789169672) (lf 131407277777063) (lf 131407277777063)) (lf 3539277))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 286725) (lf 286725)) (node (lf 2214846493) (lf 9150503878454858579992) (lf 2214846493) (lf 2214846493)) (node (lf 14027382981) (lf 8855419042361449857082) (lf 14027382981) (lf 14027382981)) (node (lf 131407143526567) (lf 7674521149379438624776) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112709673787525) (lf 3219847) (lf 112709673787525) (lf 112709673787525)) (node (lf 1053944578930204834) (lf 8633995046589074866204) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306155323533) (lf 8634112174264247173210) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960495) (lf 6125012668180596998164) (lf 7449960495) (lf 7449960495))) (node (node (lf 1220629) (lf 12080021515) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 125358553464916) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307415701) (lf 1130512368188047382) (lf 119311307415701) (lf 119311307415701)) (node (lf 2040053) (lf 7674728330355460833316) (lf 2040053) (lf 2040053))) (node (node (lf 84122707067016) (lf 1035944471588290644) (lf 84122707067016) (lf 84122707067016)) (node (lf 516143) (lf 8634103141776224976940) (lf 516143) (lf 516143)) (node (lf 1126021967331803290) (lf 1130517867088445482) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3162391))) (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 9150611964845915668504) (lf 11476983971) (lf 11476983971)) (node (lf 15638143185) (lf 9150548943038434689100) (lf 15638143185) (lf 15638143185)) (node (lf 1621361844068098150) (lf 5534689831825006821388) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 647185) (lf 1105931) (lf 647185) (lf 647185)) (node (lf 11068316686594672459788) (lf 8634103132980131954716) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16040730831) (lf 1130493675550572552) (lf 16040730831) (lf 16040730831)) (node (lf 1076488969238724782) (lf 1044917583901622294) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 86321931657349) (lf 16107044871) (lf 86321931657349) (lf 86321931657349)) (node (lf 33538661834789) (lf 128658162139236) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609976631495) (lf 1130534358689366042) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410180968664) (lf 8781587019075087368230) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 85232590957989897410068490) (lf 1080989262411497479) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6644359235) (lf 9150422829054728552500) (lf 6644359235) (lf 6644359235)) (node (lf 7181475939) (lf 1130512371275055172) (lf 7181475939) (lf 7181475939)) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3506535) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 136349911810076) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 8634040113371674230868) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545429098570) (lf 7231799293808627335180) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187857) (lf 963853892201398296) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 126455380754476) (lf 3288719403) (lf 3288719403)) (node (lf 16174948559) (lf 137998104789004) (lf 16174948559) (lf 16174948559)) (node (lf 132507057856689) (lf 7674755344256643710998) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237015) (lf 1116987274648551468) (lf 1237015) (lf 1237015)) (node (lf 4228276263) (lf 8633886968994110799916) (lf 4228276263) (lf 4228276263)) (node (lf 48934106603545) (lf 16846143520) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105593) (lf 999917877686108228) (lf 2105593) (lf 2105593))) (node (node (lf 1286173) (lf 102264782405656) (lf 1286173) (lf 1286173)) (node (lf 14295802051) (lf 8043744285419708792884) (lf 14295802051) (lf 14295802051)) (node (lf 57731139264581) (lf 1130522267282505802) (lf 57731139264581) (lf 57731139264581)) (lf 3309873))) (node (node (node (lf 1188959098322862084) (lf 3408241) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90067113590792198824411146) (lf 8412526031313100505116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173263995074) (lf 9150666041026793046100) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15906726093) (lf 7010510422517748121612) (lf 15906726093) (lf 15906726093))) (node (node (lf 14027202705) (lf 954848891969896476) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 117660227125306) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 1130507970007253012) (lf 14295916739) (lf 14295916739)) (node (lf 2023669) (lf 1044931877552914464) (lf 2023669) (lf 2023669))) (node (node (lf 1677910037) (lf 1080962874132037643) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276699) (lf 8412670155297269645356) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762026649) (lf 1103509463061299236) (lf 136903762026649) (lf 136903762026649)) (node (lf 3227913) (lf 8781695125257353756746) (lf 3227913) (lf 3227913))) (node (node (lf 10537353356) (lf 8855211858086892765208) (lf 10537353356) (lf 10537353356)) (node (lf 1630279) (lf 8855473082258443518004) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 138004280361064) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227975)))) (node (node (node (node (lf 286731) (lf 3490133) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 8634031073187070640152) (lf 1335331) (lf 1335331)) (node (lf 14564335815) (lf 8634112156672061128762) (lf 14564335815) (lf 14564335815)) (node (lf 9076870068535266394310) (lf 747672307484590088) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 95118293049477) (lf 3441021) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538393350187) (lf 8634031075386093895708) (lf 33538393350187) (lf 33538393350187)) (node (lf 1062962225558880396) (lf 9150639022727563657306) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192090855) (lf 122055723057172) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46731190542357) (lf 13690830859) (lf 46731190542357) (lf 46731190542357)) (node (lf 434227) (lf 136353669906516) (lf 434227) (lf 434227)) (node (lf 1098995421161226388) (lf 138003608682518) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130791) (lf 8560226089090658467876) (lf 16712130791) (lf 16712130791))) (node (node (lf 118757524684936) (lf 1117009264881107028) (lf 118757524684936) (lf 118757524684936)) (node (lf 105015844126878) (lf 9150620983040286703660) (lf 105015844126878) (lf 105015844126878)) (node (lf 122610177982670) (lf 1103509463463952426) (lf 122610177982670) (lf 122610177982670)) (lf 3244315))) (node (node (node (lf 873787397950718084) (lf 3490145) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235113123) (lf 9150666008041444212760) (lf 15235113123) (lf 15235113123)) (node (lf 1044953874766020804) (lf 8486529206778466173004) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 136905372803303) (lf 6124985642184786214924) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81605370723245044590002182) (lf 128651921014795) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739125925) (lf 8855473069064303984668) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972615) (lf 1103486371437723656) (lf 14966972615) (lf 14966972615)) (node (lf 62129856716849) (lf 7674593214670058078230) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108257235077) (lf 16643981323) (lf 117108257235077) (lf 117108257235077)) (node (lf 33538661720085) (lf 131956831289446) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 138000118136864) (lf 122609976533143) (lf 122609976533143)) (node (lf 3113020) (lf 1071978768245833766) (lf 3113020) (lf 3113020))) (node (node (lf 102814874558611) (lf 1117021359509012586) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 8412634130898297126964) (lf 15235326147) (lf 15235326147)) (node (lf 7181459523) (lf 1103509465208782916) (lf 7181459523) (lf 7181459523)) (lf 3162411))) (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 7822194192156302082076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 8634058127770183745620) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164155175485482) (lf 6272586616372495335436) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5435957261) (lf 1026904286984699928) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 102266661453876) (lf 3154468903) (lf 3154468903)) (node (lf 16174948497) (lf 1130496974353940492) (lf 16174948497) (lf 16174948497)) (node (lf 132506789224625) (lf 8781695096670051434518) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 87421443301523) (lf 954862086109429812) (lf 87421443301523) (lf 87421443301523)) (node (lf 991285) (lf 8486340038001930223660) (lf 991285) (lf 991285)) (node (lf 8120901717) (lf 1130494776941264932) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 8781560015069509140550) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 119856968712216) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 8855401024664405458996) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727339044) (lf 1103500669920936016) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359035))) (node (node (node (lf 684626317392527492) (lf 3359091) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 96218878664867) (lf 9150395794262824747036) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535388921869) (lf 8855419057754612645974) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177901) (lf 7453250294686092181516) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812111379) (lf 1026906486007955484) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 128655343566906) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 1130522263658627092) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 122059347279904) (lf 2007219) (lf 2007219))) (node (node (lf 48929945346057) (lf 918836583665713163) (lf 48929945346057) (lf 48929945346057)) (node (lf 1126004372998078618) (lf 9150539918246993887276) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 50033349713947) (lf 1130512369261789222) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 8781695128555888640080) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 7822230218754297856024) (lf 2214846491) (lf 2214846491)) (node (lf 12027736550504384708614) (lf 9150666023434607001652) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 57731273252903) (lf 5682227753418909384712) (lf 57731273252903) (lf 57731273252903)) (lf 3162443)))) (node (node (node (node (lf 548899) (lf 3490135) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 8486466127796380549144) (lf 3422871587) (lf 3422871587)) (node (lf 14564253833) (lf 9150666026733141884986) (lf 14564253833) (lf 14564253833)) (node (lf 9076870068535266164902) (lf 1044909887320227848) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774704907479523460) (lf 3359103) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 33538124898317) (lf 8634040082585348653084) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436465223) (lf 9150666049822886068324) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058031) (lf 8560199058696801173524) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801122309) (lf 14362001419) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550840499) (lf 131955757547606) (lf 12550840499) (lf 12550840499)) (node (lf 1540279456911474758) (lf 1130494776270176282) (lf 1540279456911474758) (lf 1540279456911474758)) (node (lf 2039929) (lf 7969849215037097885734) (lf 2039929) (lf 2039929))) (node (node (lf 32437539397651) (lf 1035947770123173978) (lf 32437539397651) (lf 32437539397651)) (node (lf 2097342) (lf 7527109350565335220276) (lf 2097342) (lf 2097342)) (node (lf 1004422578034032798) (lf 1130517867491098672) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490077))) (node (node (node (lf 4630585349) (lf 3391845) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 112160655638556) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044953874766020744) (lf 8855473095452583051340) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16175145189) (lf 7231790286609372577804) (lf 16175145189) (lf 16175145189))) (node (node (lf 1695889) (lf 10201653272) (lf 1695889) (lf 1695889)) (node (lf 130304007577741) (lf 9150666010240467468316) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 138003608567816) (lf 1712209) (lf 1712209)) (node (lf 1657386792661942320) (lf 7674611229068567592982) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 117110136348821) (lf 954857684640038923) (lf 117110136348821) (lf 117110136348821)) (node (lf 134152566751380) (lf 136355548954736) (lf 134152566751380) (lf 134152566751380)) (node (lf 8191327264458147414166) (lf 138001863180320) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105581) (lf 999913477894701098) (lf 2105581) (lf 2105581))) (node (node (lf 120407194820755) (lf 85772107743256) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235375299) (lf 9150503893848021368884) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 1130517868967493702) (lf 15369789635) (lf 15369789635)) (lf 3375405))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 8486276978811053899804) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206375243971) (lf 8634103163766457532500) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 747674506507845644) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288604689) (lf 1080947482513244184) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 119858847760436) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 1130517865075179532) (lf 6107603027) (lf 6107603027)) (node (lf 8892402629997261095088) (lf 7010528444612839030810) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 711652314142883974) (lf 981883680853491723) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638710399003) (lf 8043699245025388494892) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384981) (lf 1103490771363348516) (lf 14564384981) (lf 14564384981)) (node (lf 3293443) (lf 999917877820325958) (lf 3293443) (lf 3293443))) (node (node (lf 33537050976269) (lf 131951596797976) (lf 33537050976269) (lf 33537050976269)) (node (lf 15369674949) (lf 8634058110177997701172) (lf 15369674949) (lf 15369674949)) (node (lf 125909316706469) (lf 1130531063778312272) (lf 125909316706469) (lf 125909316706469)) (lf 3506491))) (node (node (node (lf 614411) (lf 3252619) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 8043618171436002656284) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495239061920104460) (lf 9150611998930776129622) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8855504637150434525356) (lf 8781541968785162420236) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013707411) (lf 1053928081825431563) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 119860458373196) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1744981) (lf 1130488178931875862) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 7674593222366639472676) (lf 2023603) (lf 2023603))) (node (node (lf 5972893717) (lf 1053944574500093963) (lf 5972893717) (lf 5972893717)) (node (lf 4094124077) (lf 8855401020266358947884) (lf 4094124077) (lf 4094124077)) (node (lf 1558295504352788506) (lf 134705073930278) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162383) (lf 1071984269562069096) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 8486313005409049673752) (lf 4228112407) (lf 4228112407)) (node (lf 14430036163) (lf 8412670162993851039802) (lf 14430036163) (lf 14430036163)) (node (lf 13208364209916567371814) (lf 7453115184498247565320) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3440973)))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 8855419023669752184856) (lf 11208532131) (lf 11208532131)) (node (lf 14027366537) (lf 8634031101774372962380) (lf 14027366537) (lf 14027366537)) (node (lf 66527500755045) (lf 7453367386077380771848) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918828892453707908) (lf 3473791) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 33538124849165) (lf 8634058096983858167836) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449731143) (lf 1103464381204840456) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317913796782) (lf 747680004065984534) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108257235091) (lf 15301640203) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824083) (lf 128657491050586) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1130514567479771162) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445854497302812360920) (lf 999907980068044838) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 50031738707987) (lf 1080983764853276683) (lf 50031738707987) (lf 50031738707987)) (node (lf 4765294659) (lf 8412553066105004310580) (lf 4765294659) (lf 4765294659)) (node (lf 23622975520) (lf 1130517868430622782) (lf 23622975520) (lf 23622975520)) (lf 3244321))) (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565667) (lf 125354795368476) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 9150666036628746534988) (lf 50032947060803) (lf 50032947060803)) (node (lf 1925227) (lf 7969660049559096819724) (lf 1925227) (lf 1925227))) (node (node (lf 1433759) (lf 837753097467133963) (lf 1433759) (lf 1433759)) (node (lf 1062946280693907596) (lf 116559775957036) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7583965201) (lf 1130484879725854732) (lf 7583965201) (lf 7583965201)) (node (lf 141303419363537) (lf 8560145016600784257046) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7822230220957885309074) (lf 1035922479140667399) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 417815) (lf 7896017206044386557996) (lf 417815) (lf 417815)) (node (lf 9076798001593970114710) (lf 134704133701664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25636487230) (lf 8560262124484747264048) (lf 25636487230) (lf 25636487230))) (node (node (lf 981871590655615122) (lf 8633778871607937433624) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 55531042086981) (lf 8486457135990288580660) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 1103509465343000646) (lf 15504007331) (lf 15504007331)) (lf 3522861))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 126455515504774) (lf 7527082315773431414812) (lf 126455515504774) (lf 126455515504774)) (node (lf 129207314768067) (lf 8855473099850629562452) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224435015574619766954) (lf 7969732107153134878732) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 11879456909) (lf 774704900767711243) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 131953475846196) (lf 12819243183) (lf 12819243183)) (node (lf 5839151171) (lf 1130534357749841932) (lf 5839151171) (lf 5839151171)) (node (lf 811091) (lf 855775192826560544) (lf 811091) (lf 811091))) (node (node (lf 963857191810515078) (lf 1053941277911760948) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11584834534455804051482) (lf 8855355984270085161004) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564384921) (lf 1103496268921569316) (lf 14564384921) (lf 14564384921)) (node (lf 3514795) (lf 999913480042184778) (lf 3514795) (lf 3514795))) (node (node (lf 10478020867438799912972) (lf 7822194189957278826520) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 117111747289221) (lf 8634103146174271488052) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041039229124) (lf 1103509466550960216) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178821))) (node (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167022243) (lf 8855274910680699322396) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724082829) (lf 9150666042126304673878) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 1071978766501003276) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 11543830572) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 131955086458956) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531272257522515988) (lf 1130494776001740822) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1859795) (lf 8560054952304818077732) (lf 1859795) (lf 1859795))) (node (node (lf 84122774184073) (lf 1080976068271767563) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094009373) (lf 8634058105779951190060) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 1130500274902138922) (lf 122610245001371) (lf 122610245001371)) (lf 3293455)) (node (node (lf 12819095703) (lf 7822338305145354944536) (lf 12819095703) (lf 12819095703)) (node (lf 15503909063) (lf 8855401027962940342330) (lf 15503909063) (lf 15503909063)) (node (lf 135805324288199) (lf 7674512142180183867400) (lf 135805324288199) (lf 135805324288199)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p41599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa1a3cfc79f041944761ad81a0a2370144064808100ca446686b8772a22f13742b9511580ba40ea889c07504cd40be81780f503d54446394872d2219443e44d87d1911a1f42860c0df05664302886c22705c60a22885c7b5003220943ab510985ba0962883c72f10f622344455099816602e484c51058d861a8a881c6790c311d7e3af880ea0770b7481d51019136206e446881a90fb21fc43e50ff8efe02ba87ec381072d43e687a90f920b143ee40b8831114120264468808a1f307ec87bc2031a4543d63988396a1e711a46ce47c384da1ecc3d88877110e1ea43e190a90bd20be4354869ca1e3367424e8da4a1df07ec1c750ed806e019a875c73107290d7e189838306bd43a60ce8d22a1cf0bc41cd50e585e241e2871c4a7018943862598592a1bf0e8c00c50b981ba42e286ec0b3208d09560f68d2f03de07c468c82551a011ebe44287aea1b7037403747538e561ca46c28fc91b051d3602a82cd015e1dec3a987a90eee1d343e090a90cfe0be286cc8770f511e7e3cf90d790ee1d9a86ac16904191f3e44c87cea1a703041c750d18e561ca47e4846519a611fc6db50cf8f62426c17a50cd9ae217cc6d94771910e1dc2865c7c105f13e66372872f1f3221ba864c741218f1cbc7cc88968ec320d43b088970e8143167c38834a187173c832c6e520ca20d2860c047012d1e9e03a8055042a42a413487a7217f221c3d850bd80aa42a2851c4af214542ee024809aa17300f404b50938e5a1ca433e8c0ea0c712848314cb1893a127c6d94759a12642a43d587a50eb232c43f590a6a1271cb439587291a2e35c432183a3181e321c1f6819d0eb71fb4057875b0f011e963d287ab0e9a1d643b187eb212542de3bd80aea16b02bc3bb877b0e9a1d4c3b187e72127424c03350b3815e0fb43bd90b190ee1f9a857c2ad050942b63d588250fd542ae1078288a153085412b50a787460fb2831c72b0e52418a851c72b214542962f983eca14714bc2cb50a19f9236f284fc0eb01e241ac68c42f785ee02ba84ec08105e61dc484dc8870f85426601f806ea12f1284062509590ee1e2217bc77f05ee1f1e3ac87c6a12700241f650918c862c7a847c6431a11423603980751a31422e3418b44a113014c01a80d102d2412603180af20921d8a3c8c85f0f21421e43286b4a10b084c03a848508fe36c46e6803b07420062833d0670f49420e44287a4a1030164037507f8e5a0e3a83ec8870f1941ee399872d0e520afc16182e504420a2283cc731073541de2558592a0eb22143f150738f1a41c64438778a0df0314249906d841a02bc824879aa0d707ec81750698ea61d9c0355067910a1d8a3c1c20d02321e744438782a0cb2264437506388fe1192830c7590f55417e82c82031bd14176323905b9136214e4468852a0b31cb43989057a0a60e6a82ac72d20a70b7c1c750518f5602bc3ac877e84ab1cb43959050849b093400f8254a0a303ec0e2504f85e64136057904b8f824126442877699eb071c0e481cb19ea337c823c045012d41166e08fc91b99410e39680b901760e3a820c72d207f02cc05a838ea07b0174174903b843e0962435c89f0d6a1d763ae886aa0731cfc81bcf890e3540d6010802d049540c637d86e9206140ce25b8488a0630f5c284502f8e5a1cac0e2502d8e160f4428447238e161564391502b845208ac38250298e0e158c319871e8ebf1d7c441502784121672812c08b0921408e0618594a0231cbc2cf901111153fee38387451ff54086112802ea03f167426a882b203b202c27f501b808e093a80cc1290e0e0c5c19b50178c761b4a80ac59b20272024808c88d1051403e09581e49f6f1c2c271855b0256142a3e5c72f1f6e1f2a806c4b70da5402e26a8feaa0131c442ae90078e8e4016383872290e721cc37247958f2a202e43f880aa0071c1c317870f0e41400641088310fad3ffe4038819913220627fec819113221e27fdc62f0e3d3fe6383863b0e3d3fde372881d10fe21ca7fac807102322644084ff38e5a0dbc1b8831d05053fc643f87ca9fdf0c2418080c49fdb022c0f34feb8a963fa60a485189fcf1be4375873a9fcb0b941404fe385c60a0a7f0c67107ba12227efc66708b212227eec73d0d66225c44c88649fb71c6c2cd8fd990fa21fc4154fd78e1214227eac22304420dca7e9c36f06e608847e8c2e505053f3e297852702093f3602c80e300dd3f2e19980f7027514f61d8853c9f9312a41d88468866b1c3419a4fc781e604ea7e2c2f51f871e9444287c086e71cb41b94fc190be1e2a2fcc5f90bfe1c127dfc31706693ef605e802e9f77174c7dcc72f10723ede43f888e844b088c11287049f6b1c442c74fb38da61b741708fb1896603127d7c6f30dfe14e2393c7470e4d3eb638787249f571c1c3934fa98fc622143ff4fa7823a08f4017459185c21a9229ec4a908c114de29e86f50a6d163e2c880c10b1d3e9627684ef0e061bb419a8fa3849209040174fa18dda1cea7cfc4431f3b15c47cdc72f10323e6644c88889f2f0b9c1424f958886192a7c9c87b106f223441b4f918e5e1eec43688909f1f19d439d4f8d888615da7c5c60d04c13e2643c8f879132225a7c2c103037d3e0e37f86f50c2a183c17582589f0315242a78c489eff139c274802e9efb15944fd4f7b848a2b7a130c22705c609827bcc4dd0ae1) (q (ReplayFast.packedGroup 6 0x14487b806b1b4a360416980af018202fc05c872b0e52346a0cbc1971aaa080c0358d5520be1dd4888915322ff0b4c6c651539aaa07fc83c8775038e43dc3f1914b222242340f68051015e1ddc442876322d2072c8558cdb218242246b250ab80a233040bc90c122a633ea6aac1c721ee1f8c035907922961dd4888908d03da01446c08da51a660b4c0e481cb015e339c6688779218243744438d5505161d3c3d890aaa2fb42348be81a701e2343a8bec35b1b19346e68d8468a2f711ac2324ce59a5e072467251639a02330467d90dd22b7084c8b1515980a205a40a650f7a2961dd4888908d0fc607b4028806b227602bc3bb88850f3643dc697915922b61ddc442876320f21dd48888051038e43046a89179806a019a87bc06b21ee43e48a58775222242343f181ed00a244ec0578779110e1ec43c6835b22f6099c1459179002a0e8c0d08d3d038e07240e58ced21ba33528bdc775017e02e41078258a2f3452c3ba9111211a1f8c0f6805100d644ec057877b10ee1f9c05f80b922ef0fb48b7c5e904bd45b610e821b1f31113e321844ea2b7450c6c6435786ae3e628a1c775222207b48a151598eea4444697914b1a3207b466781cb1b1a450e10090d51a0144ee1689142a1ef1f8c035914b0eea444484681ed018202fc05c80510e561ca4234913b1b220b6487b513b8fc6452c3ba9111211a07b405f80b900a20b4487bc0af1a371dec43b87e7073a00b4028913d07d91f8e03583e70eea44448a581ed00a2127c24b8cb11a4e364482f8de91bb2418c6d2820119be0d6c6a58d1103961e2e0b4915a80d70f9c83c8775018202fc030872b0e521a8c89d86c300d6126c24b8dc30f0f11a41d5843280d701ac0608729017e1a9c2f4914b0eea4444028872b0f0e1e2c1f6839d074611a469e478ba11a07b43f388770ef602bc1688d2e8f0f014406081ed0eea44448a5908d017e1ca435385e900d61cac3c387e70fd221dc42f877b0f1602bc1688d191b1a08042c78d010a2605a4078814c8f0f014439583f107da144c1d1858f22d901ae8a5806b21ee346a035d16901821ca405f86a70bd207b4028872b00d6080c828816901e21e1c1f687e910be1e2c8ac478780121e1a035c0c1017e1ca435385e900a205e40358763110a1f8c1f683a322d9451e3949146888f0b441ad8015002e069c223826ca16b014485a516d8182014439587291b963f242348dbd073a0fb2879cfc91b9542ae3ba91111b02452c84680c100a21cac394803504260064134839d0c8643ca658ccb11b82126c6e650519b4208046824d238eee02ba681c76710ee1f1417c477f80a201aa3bad16f1a06030405f872920a21a9c2f48775229601443968d231a8e01cc06890ab0efe36648b6820f042a45da3bfc0c10e5202fc35186a70e561be4378877f0d8618546e98fc9092a372a855c1ed015e1dec43b87a9017e1ca43968cf7215242aa8bbc2891b1945d606980d51a621b0c6a0504b815e412c17c51739f92366a681cd0303fe1dd48b782d51b4145be3ba8d78a0a3340c0ff9051214b429416b82d91ad942966be82d51b4941463ba8de920a2340c0ff877522961cac3948d791b42348c8b78d8d06b642948b8c49d093e42868508dcaa14b45bc6c682152296348c03981ed018201443958729015e1de43bd888710ee1ec43f3826d0c86372c7e484691b7a0e74852516fa296348c03981ed018202fc028872b0e521cb4144802d044211a46b28dcb006a12748aac0af22a31ddc442876300cd44b61a38f98a0a31dd4685c0d11a8d340e3ba91551a1d33de82882568eff030405f872922591dd68aa820119fe1dfc8a58cf700e6080c68282d519f203440f680c1017e014439587290eea095c2f48d0b0d4e340c68885f31a0e3f24684849d015e1ddc3bc8885110e1dbc3d891511a020d6c321826c9a171cc43d5c2f107311dfe05f87290e5a083c10a82891a011dd61018731073208048aa8cf901a2452c67b807319fe080c68282d503da01443d588250efe02bc3d488770f661dd406080bf0e561be4378872922a2340410a835b04da1a1468886a70d461af436186151a163f2424a8d08a2a3452c1008cf700e633e406880bf0e521cb4142912f0516454466051398e561ca424e849f227145b616480c1017e1ca435386a30bd21aa412b916b9f860be28b4cd4722cf080c6994871911a21c43725165842a0d6c8b1c28b04cd45568aa820322c30d146bc515f80a2454a8aac34522a9457686b87c4a2b703c4039878f03411e1e8a58d1b01e2051c102816901a207b4028872b00ca1d8c442878722b11e3e395878f10ee1e248acc14d22af144c2c75155868635b28a9c03500c5454601981cb0101453e6c8911f1ad145360288064a29707ec87a5149818202fc394849b093a36f46f491478c1a1a9a8a2c6431b951e763ce820ca2870b646c851418686360289fc3431b4944f62f4825aa277030405f87290bfa1a9a855d0ab1b1944e669e8fc91a7544de367830a9b27364c1a58d02a12b42543c75071803202bc838874e8f6b20943da513585c21a9a88fc221223d44ce02d82010a460562898c221057d1fb63ed87eca25f1ca439682ab050944b635e86a2a257011c15691298442092a893c779015d44961ad9073815e41cc0d0512385c21b4a890c3c91f45447e394872d0552) (ReplayFast.packedGroup 6 0x1de4057878f21e20d6c602878b0d0a352a3f7c1a3034a03c41ad8d048f3b02fc060877500d6080c842914b222242340f6805120d233040574753889a065c1008203040a01ac060872b0e521cb43a9879d0fde3f243c790f106b63014342913e8fdf370469d8cb10932072c868479d8ea6113405f80c10eea01ac0cb8203210a080410290792296444484681ed016601443958729015e1ddc3bc8885110e1d8c3c687b10fe21e043ce8fc90fde03c40d3835b1a6636740b49051089d1fbe6828d09088e113a3cecd9b06b633aa3a9c1970406080486a444d817e03043ba806b032e080c84282012222451c6c187671b360d6c68d4197840a01ac8a58775222242340f680c1017e065c673908503fe417c1698d2f1a02427c0b4844d03461e34443879c889b1dd48888ce7032e02fc060806b210a417c1698d2f03fe34040b490790ea64114102914b211a02cc02881c719ca072c66790c1008a354404c803508d6018c3b188850fde1a1c2264ce7832e1dd483c806b208a08148a59111211a07b4028872b0e5202bc3bc88870f1a1fc467381ff20be33cc0d1801501e2341c6808fc9089e3422679c7290e5633cc7e4907919ea452c3ba9111211a07b402880af0ef2221c3f88777110a1d8c102908919f234f40b6908f089d4226394872b1f92071c8a58775222242340f68051015e1de444387f10eee22143b1820520f2072c8558169211e113c66a90c121123572847c05120a300240324cf3838e01ac83c914b0eea444484681ed1a76341c0e58cf299eb071c8a58775222242340f68d2f1a02072c66790c121123542673c779110e1fc43d8878d211a07b4395872919ce06940d180151b1a0d6c6cd8da51f92113c6ce4ce783da02cc3958729038e36343c08cf51b3634cc7e481c9039636746738cd10c860114226846b013133d639587290e5a0d6c67590f318091e066a58da519ea0d6c14581a70026099a3a8c781015d10f61ad86430ade09ac136837f22d90816035877503da030405f872b0e5208141018201087a4214828908f0ece3f248a390f106b61e3c3c587508f1f344424e8d088f1701443c547678402080c035914b0eea444484681ed00a234ec683876701e205a43c7508fa222360c8a39068a10b421416882d31b36451c6d25085a22236046c191472275414621e82050402080c035914b0eea444484681ed018202fc028872b0e5202bc3bc88870f1a1ec43b38fc9228e330482881a1002603c4136908f1a214146102843d19821dec43b8789040607b4395819f06b64142660c777110a1e6c3ba9111228634ba3b3cd071b06366c078911c887b0814100819b198202b468d843d0ea344e46a5443d8eea44440359069015a066c0e390792296423406080b300a207240e5843d093212748688d0919da33540b490c121ba357414580350426099c3d988770ece019221ec1cb015a06640cd87290e5a1f8c67a8cdf092a111421e828b056637645f9826b1ad242143d988770ea141a63a9849d1b21346e035907922961dd4888908d018202fc02891471a76341c6c1816919d641a43d94cc1840a080410187752222346c6608ce1a276462a660c2050406080468d819b038e01ac83c914b0eea444484681ed016601443958729015e1de43bd888710ee1e343d887f10f1243546758fc91982352c8b38d3d088e190c225826b08d601fc145809d198d33060cc819b038e080483c914b0eea444484681ed0e5607240e5918719c23304860916299d7071c69d81c9039633ac66990c121ba456c6ac50d58eea44448a08d009a37071c035907922961dd4888908d03da030405f91471a76341c6c18d9b03960b44679ccd3218242246ac420580d6452c3ba9111211a07b40288d8d208a346c102819720be0b4c0578777110a1e6c6798d0f21aa351a679d14b0eea4444846806b208a07b40288d8d1a3608140cb905f05a602bc3bc88870f621cac39481c7033633cc6de4d1b8eea01ac82291111b1a452c84681ed00a21cac39481ff1b420d6c16880af1a361de4443878d0f62065c0d0801304da36f46f490f39f924512822c72b0e5236f48a490f29a37071c3ba911100d636340ff8da105a20d6c8a5908d03da01443958729015e1de444387b1032e36f46f48cf39a8e3f240e481cb1b9633cc66d864321ba0a2c13547e38e561ca4822419780d61dd406080bf228e36f2035d0f921ee01ac3ba91110e561ca439681970fc630148a982031b02369468d86431b39454e39581970e521cb43f18c05230201ac1f3914b0df21bc4102905f0d0619f46018c071aab18c430747e3832e460487b81ed00a235543f1820322ce1e2c68247e3a3021f8c035914b0eea444484681ed00a2454c8c480aea2a735548c280f1230535568c0806b03323554101918922a5065e0cb918121ee1f8c035914b0eea444484681ed00a2463c8c880af231a45fa8c8d18122961dd4888908d03da01443bb8779110a221c3b1878d034600140788cf902f201928c7c197230243dc3f1806b22961dd4888908d03da01440cf9185015e46248c6c203231736041698da4a3131dd4888914b22ff08148bf905ea30b43dc0f6872b0ef621dc3c49185040641468b39051230f455c8ac51858eee22143cd90f703da45a486a91839a1e460687b814703fe414268dd14b0eea444484687e303da))) (q (ReplayFast.packedGroup 6 0x1ac394872d229e0b6c8af828902c20094014834b02ae3442226c06b042d0d5e1f38d850f161dd210bc72b21c106563958729032a085c7e48dbd06ae11344ba8da11a8e37a4035872d208a0b4c24f807300a20854685c5f319ed25d6226807303ea0d6c4ba444d8192035422649759bd20b4c394872b1f9236f424f8051015e1ddc442876f12ea366485a8d0b1ba6418c2508dad19b5342e39887330e521cb425b86af0db21a0c60949758e521cac7e48de91b7a127c1698051015e1ddc44287630ef621dc3f3897500ba1de444387b10ffe01ac16e8cf31ba6342c6b285e904b6083c341826c9a170b4c3958729073a005c233826d08d619f426049759bd236f424f806b00a21be4378872d1af218642f9897507da0fc41a580090a26343c03287c382c205721abc1951bd21ca439582171f9236f424f80731b1a44446bc82d70be61f0c1ab8da103ea342a3e1cd8d042e034c3e182db1b31342e394872b1f9242d46de42179a16085a825c619208f17cc607474d85b644ba10bc1951bd2372c24e806b0e5a085c6d083571b1a190c3a690459a3635e23a6c1951bd20d5c6c6807303261ca4396843d1b321d348748aee887b01ac82a435780d61cb4172838e842f06546f4849d00e601440fa82d9015e1de4443878d0f62085c8888d8d0c860d6c21e826d0026068210bc1951bd2127403981f500a20b640578779110e1ec46bc82171b1a190c1ad821504d9085e6bc81951bd2127403981f500a20b64057856f208a366482386af0d5a374c6f38217082236f210cc6411f31085e24e807303ea0b6437c86f107ce17cc30c8cf72126085c10c8356a08f0b6482550458ef2221c3a78777110a1dbc03980510e521cb416d912f050a0a2466d828b041e00cc21fc645010210fc0ccc199003136b61488dac9f53132c0624dada2f61912106cd2d02f20832679c72b0e5233ca6d2c38f1b3d34de06f849099e712840738cf308d1346e174838e99eb417c6d247c380d61ca439680c701a6032406a8d8d0512009406284a11b2e44bc66b4645806602120cfc5f321690656039806b00a21cac394819f032a3f2425684650f3a11a46de846b1b1a0e741d58dad006e19146e9906319b603243e182c505c20bac6cc8d790522085413380670fdf435c3d947c3895a1cac3948469004e33d4351464580e6014406a84970c8a0b141768da103ea4552322c49701aa1ca435186a70d5217a42608fa91ac906560cf807300a21ca46e58195094e191416282e105d60bb41738d991af236846c680d3042a07d43f78dbd1a3611143e14d1b80a202bc3bb8885080e1d8c8768dac8fdf129c394849b19ee17a42f7869d0d76379a322c195094e372c0cf807300d61ca435186c31b321fbc6c68d47058e034c39486a70bd201443228dbd228e35e410a90a919ee1ea422288770f6609b2322c0d3093642d20cacdcb0ade067c03980510e52374c06a8495032a030c16282e105d60bb41738d991af236846c6821503ea33dc05785e90ef21a7444386a90f620bdc136828f0c8a44b20cacdcb1ba6125469b81951b1a351c6e5806b0e5a35fc68d503b892a01448534d7f8e521a9c2f4849501aa01cc02882d1015e1de43bd888710ee1e343d887e70f52111c6b28dbd228e42a46bc4d6580a20fb20cac7290d461aa46e980d5033e01cc03580510e661cb48888285051235e41458025044203141838d9905860b2417b8089032a28d269bcdcb1ba6359469b8da09a8f07bc6a34d65896236f41d180b7092a03540cf807300a21ca40fa87671b1a0b4405787770ef21dec442888710ee1ffc3d887e707da17a434f86a9098211ac221846d08de09ac6d68cdb051642ea3b3c0510e521cb488882891af2088416a87671ac935460578777110a1ffc2604d3780d641fa3f7c7290e5a0a2401287ee9a57009c2344cf58e561ca467384648fdf1ccc394872d050a0a2406282210fdd33b6289816102b13356028820f002e08541f6913d1ae133060e380b70392072c676904719a9067e0ce819f19ea02ec1768cc11b4133d6035872d19ea346e1c78da099eb1ca4396835b19823634012828899e7009c0624ceb871e3672660c07300d61ccc394872d06b6363488882e7050a1e741448d791b96083c11082d51aca00d46758dd3094e3302675c0510e52035424a8cf7015e17a43bc86a7110e12c43a790df1b79339e26680c499831a8c06286c30fdf0384161479d8e5a1ca41738289005a1cac25684688f1f1a9c2f48cf68eeb0144394872d1b0a370c88882e701aa1dd23c5c4a70df21bc4394911105ce1a8c35386bb0c291dd61448d7104420b546ae8767815e00d48a8406b80d643e23a9c40f0a71121639486a3228e36543618db6889b336c8318dd2840b35fc3618d8680d701ac068875300d603440648cc701aa35048318d3d0eea444469782051a96190c39587290e5a34cc226835b0742301469b843f090a2fca3a9c38122d1113603580d10192331c06a8d4120c634f43ba91111a5e08146a5864301a634c4052914b211a02e4699835b1a8e080467c80f1089a40ec695444d80a200d4109910b04d9081603580d1018202fc39491750d4501ae03590f8832f0d6c0d3406b840a01ac8a58775222242340f680c1017e014439587290e5a065c1018201210a11343a987671f921e743f7878d110e) (q (ReplayFast.packedGroup 6 0x2041d2819484ab1cac3948468841b410c0624199965e1a0c599408180d6030c3968013032a12bc040838f1b35020603580c30e5a004c0ca84a51b4a41e400981950956030c035872d19d608340cc8013032a12cc67a808105a612bc2528493016e030c05e807300a21cc439987290e5a0e8c3218255181e17ac33f8c130da618ec12d8c15041e1d0413688970f66226443b88790fce1c6c2a483ea84ab1be437885e90c1e40ec31887e50616221c14587b104d508360ca84ab0186004c035872d19d6124c0398013032a12cc67a808105a601440ce80af0ef621dc3f3872b074610fa0ccc013032a12cc67a808105a612ac257849300e6064c02880610df21bc430c8199041a43343ac420d832a12cc0098cf50e521cb43218aee8333004c0ca84b319ea020416984ab0926030c039806b00a21cb40ce819b015e1ddc3bd888510ee1e6c3f3820d0be640ec6754081a0f2030c009806b0e5a0204888838f1b0102060098195096633d425584af094a124c061807300a21be4378861903321ea43b980810e9a35ac16b8d4704aa1d6a040c08103de331a3b9c73300f211bc24687728f531ca43968d85219a0a14849830518211dce394872d17e61a0c5f84199802606542598cf5092602dc06180bd00e601ac028819d03361dcc0cc80810e9a35ac16b8d2f02f241ba040c013032a12cc67a84ab0926333c0408ccc8ee7004c0ca84b319ea12ac2498d851ae2020616b8080833300cc1d1846f01061dcc43b87e70f51004e0ca806b0332031c06880d301aa34c40098cc119aa34ec69690a3069633e2660c4a5095e36da009c19901a2032406a8cc701a634c43c7835b018e01ac0098cd51982418c6a04cd580ba0b740624013832a12ac0094cc187ce1be437887290e5a15bc30c8d3d1a9634b432190468f1f34bc3a68cc68f17335c3a68d868adf1be4378872919f5004e0cc80d50192034c053819500a202f406184a509660b646e18d9719ae0e8c3a68d8706b6190c2b78013110e1f948bb40138f1a1ec4009456f87ce1be437887290e5a412c6b941998e560654035907703311136395872908d20eac01384650e660b746798d37018906660ca806b0e560664249859283430bac8a3419983320b440fa819500e601ac028872b015e1de43bd888710ee1e343d88789034211340098db3214612bc684859701e2144c28f814d02de371a226c1a10add0e96395844c84371cac035821b0b2e144c0288dc1074a147c078814d02de378a2b7c72b032a01ac10d8592874b37048518d10843b0144394878e843712bc2598dc083430664168807303ea0144057877b10ee1f9c3bc88870f621e341ad819500d61cac67f80130436165c28983eb0f621e340398015002e0e940d0826706fe3e7210dc19905a201cc0fa8051015e1de4443878d0f6233fc009878b00ba1dec43b87e706b6030c66a82670516030c02e807303ea0144057877b10ee1f9c3bc88870f1a086c8b78d64843701cc00a81a1198234f2009c35b05a207d4039856f0c8609b41358013043a086c0d0837f1f31341e023809e8f171e2c1a08d7099ff0654035872b0f1643846e64cfb85c21a8c35386bd0c291e2e0cc82d100e607d402880af0ef621dc3f38779110e1ec43c68195088e1ea216cc4a5096637620ccc19505b20662226c06b0b250b66395806b20ed06660ca806b089a06646658cb083331e2c16c81f5032a01cc03580510e5602bc3bd88770fce1e240cc91111b0a1f0c6c190a3095e34042cb80f10a26147c0a6816f1b151f0e1d187a980a21cac21fd15707d506663c582d903ea06546b48081033206540fa82d900e60144057877b10ee1e2421f806b00a21cac6b790a3095e33fc2cb80f10a26147c0a6816f1ae910fe16c8051015e1ddc44287c1070201ac394872d087e02ec3d490a31b261f0c143828b05e51f0e3bb88850ec60144110834b22f233ea3d4c777110a1f043b1806b0e521cb46ca87a905160a1c01482211ab20d2c8af8d0702c2055a3d4c2d905e510fe035872b0e521cb4142828b087e1ddc44287c105b20bcc6ca419985b201cc0fa8051015e1dec43b87a90fce1ddc442876300d61ca439683e7033235c48668257041e005c003834b05120fcc0318d090176144c3e1419980e60144057877b10ee1f9c035872b0746066468580c30b2e144c1f54d0b8eee22143b180510e521cb4144822122f2353a0ccc3a300a202bc3bd88770fce01ac39587290e5a17cc1f985130b2e030c144820f19ed02060398051015e065403587290e5a0b6c88f874d050a0a24145820f0102332c0cc8db299971cac21fc4af0b2506663bc88870e9e1ddc442876f00e601446ac8cd3006a10fa040c07300a202bc3bc88870e9e1ddc442876f033200d46658d71199a0e8c0404ccb80a2342a0ccc779110e1d3c3bb88850ede01cc0288d5d19960e8c0198081833202026b4c2d900e607d402880af0ef621dc3f3806b1b0a35ac6a38d8321460d2c6804d4780d6014439583a30be60fcc81d85131b0e12942cb478b832a11340358d911b9a44446be878b1a8e32c23c5cd91222235f41c090a503ea01cc0358051015e1ddc3bd888510ee1d8c3f3878b1b82351e851834b1a211e2e1d1806b00a21cac394872d07d6019c2898033006a165c66f8d69018642ba3bac777110a1d8c6c891111afa) (ReplayFast.packedGroup 6 0x1de444387f1032e360467a81a5089a36720cbc77b10ee1f9c3bc88870fe21e340329111002601cc03580510e560d5c2cb8513089a0fac1068015032d0d5e00980731bd236344ba81a51b95099e1f3806505ba444439486a30d7a0e946d084b700c21cac3948d8d1afe1e1c6e5408180ca0b74035872d071e02020d2c3a3089d0206133808103ea06942578d9a8103099c0408d9b095e3682040c06522220204670807300a202bc13384b700261cac39887330e521cb43b3835706b63014321867d0d06301c60186d30c0636f42558db286af36342578d8284cf019416e806b04ce09b60fa826c84cf0194888808119c2004c0398051015e1de444387f104ce368467a84ab1b3a0e8c1ab426780ca44440408ce100e60144057877b10ee1f9c3bc88870f1a0b7402e8013042e0d6c0d3801522ed085e8888d8d095608363bd88770fce44443e18d84810312cc04081a583ea3682040c4b300ca44440398051034a020405741a589660194888801300e601443bb8779110a221c3b1878d1b42225c6c640819b420b446c6406580d61cb4829801300d61cac39480650102367c073820d0926068c87881a522e5083603280811b3e039c009807300d601443958da11a6612940f781a30b2e42940d28513015e366c3bd90a310ee34143c48772834b33d46b6872b0df21bc4394872d07ce17cc30c8997190e300c062867d05b632246c082ff04ca2df20d1c72905c24412040c06500d61cac04084930b261cac39481a322e237a20d1c4930e520b8435186c31ba502060408065074a004c39586f90de21ca439680c3094a12bc25984ab05b233046b98dc30c3217cc64386430cfa35a46448305050902066bc81f500e6014403280810346429405780130e561ca4396820d07ce3f240d28217043b0d6c8a28c04842f017c0358dd31b1a039c04241a583ea01cc02880af0ef2221c3f887b10f1a004c6ec87750fc6039c1ad8215088e11240d2826708d601fc0e3828b013a337a106d0a500ca004c035872b0df21bc4394872d0c3236f410685f3132e321c601835b0cfa36343ff8c88841b1de444387b10f1a07d400980731bb21dd4073835b0f0206920d1c06b0e5215bc17086a300be1b0c3a68d731b0e0b5410a821c8103019404081a31b7a128c6e941a38df21bc41f386191af2004c395872d1bd217cc1c18c028103030c0fa806500e6014425684a70962370c6b98db707460b54057877b10ee1f9c1f687290bd217bc34f86bd1bad01960408065033f124c1d2406580ca35b4040806b0e56164c0098073095e12cc2558d9b19ea36742f983a320760d5c3f28195910e1fc2032c08100d6019424b8499092a085c3f14065810201ac39580650b25021616d80c480cb07d4040807300a212bc25984ab214a02bc3bd88770fce01946b787c31ae1019603981f500a202bc3bc88870fe21ec43bb88850ec61bc425986f9095e186425580bd002601946d981a3032a1122032c07303ea0144057877b10ee1f9c3bc88870f1a1ddc4428763002601ac395872d010a0d6c0d38c0301d6005400280f10be60fac0328ced1a21021603981f500a202bc0cf87748103020410680851b4108363958729092a4282042c08501021ea48528dbd00e607d402880af0ef2221c3c68777110a1d8c0fa801300e60144106876f112f0d6c0d3800500cd1dbe394872b1f921de444387f1002601cc3b747ff85b61d323d4c72905c21a9c2f48d7903ea01cc16a879b80a202bc3bb88850ec6019c0038cf68e9b1ca43968285060f0c1c0624085810a36821abc44f08923604237874d19a102162498081002601cc02881f5010a429405783571b791dbe6e58d8d08921d342378cda8ecf1de444387b10f1a07d403987e30eea111c3b343578e521cac7e48779110e1fc4106876703ea124c061801300e60d5a3b3c779110e1fc43c681f5092602dc00980730fc61dd4224835b08d611b423781a51b62337c0e3843f809202621abc7671b96113c6c6420d8eee22143b18194810b07d424980c300e61ca439684ad096236cc6b782d5015e1ddc3bc8885110e1dbc3c687b10fe2068c2248009088e360c3a6828519a60a2c04241a385aa02dc039846b08da11bc6d38cd30e9a01246c1916501350656028843e810336841f380810ade429424b807300a207d4057849707ce15bc3bd88770fce1de4443878d0eee22143ff876303ea1cac3948de9032a1194234846b073a130433f8d64832b125c0ca8d650be635e20cac01300e601440048015074601940d182091a7902066d0849700e601440fa8081214a02bc3bc88870f1a08342898357017a004c035819486af01cc0fa8051015e1de4443878d0186004c0c9876722f908363bd88770fce1de4443878d0eee22143b181f5092e004c039805107d60fc4004801500ca069c0d1835b0eea08242f98d2c810307d424b807300a2020405782d51af1020625680c3092e1ca43bc877b110e21dc3c687e7010235942f4869f0d7a379c2f78d78832b057c0fa80c300e61ca4396802901d603cc14481a703460d6c672408183ea004c03980150746069c1ad8356802701ac0ca80130102031c06880d301aa34cc69882df1a821294106477381e2456212ac39d074609546e14759815e1ddc3bd888510ee1d8c3f383eb087f0024033426d8e5a07bc1c78d328103)))) (q (q (ReplayFast.packedGroup 6 0x20a668c20102ad333e333865e999b16d42ef46d1885a062a364c6d10d921cea665c0c900664532663c38d0189330616f8203034532ee1c8866d0e7530461018c10996f0e4439d4cb3827a051407b833499631a9435185bb0cbd32b62ab84e3205932ae34880c4994f03cc0af40638066072c0314ca189662fca609c2c90bda1ab43464c1185da3ec2607c5b50cbd301e331865e8d973a5c2128e908d8b1b2c362873a85730ae439d4c05844a093a601c2c90bda1ab47e2825697e70bb43524bf18e6e0e6a3aacfd50495067e0cf8754932f197c2da85c304a525d61cf83ec9133128c20248978cd20af244ac1ff01e6055a449c2ed112312c4062488f89921b72446c2c7219e09a2445c6670e7522267dc85d0910f199c3368b32910b203c372487fa1ae1dfa3f7c2f310c61f123d1c7ef00cd0ebe1d783ad0e0908e611c87a30f6521de3cf88759042166a439c7fb0f3d21be020908090db42b41f64863a1ae019a430c0712139217e02a8cf680cb126c03247a580ae1e9242ec12d1f4d215e16582f8834b01dc0d2485180e2446a427c749200521363968fd2840b017c102484583e24562421c4971ac9191603886448f4f0b3c3d3406780a2019a034c05100d109a603a8268834f01cc0d343ef80ae0fba1f6c05707d9112e03b844a87d7015c1f543f380ae0fca1f8c05707e1095e02a8256810701c4041483f897611d2135c07504d51216383848480df016c037483b90fe21ca41cc87f1085205643f8814906321fc41c478f911a1e3a3fac88d0fe91ee644687b8905f21dc42647a390ee1e8a412c8851a451d2e442874a8fbb221442e47d98fba1f623e6c7dd0f991efe3ee87be8f331f743cc4821906220ba40bc8311041203e4188816900b20c440747fb90621fea3cbc8310f2d1ffe43688568ff321b442247f190da1fe23f3c86d10751d5e44c87568fc7226442847e1913220fa3edc7db10c51f0e3ed88048f77209443047b1904a213a3a7c8870e9d1ea644387e08f43221c3d0472f912a1cba3cfc8930e5d1e3e445872e8f1b2224397478b91221cba3c4c88f0e5d1b9643a86e48eaf21bc37240198eae00623aac75500311d3e3a780188e971d2c00c406381a20144031478780ba44223c2c70f20511c8e38887228f031d147fc477d8e0e3eb23bdc04b1f951c9e38387268bc31c242f043398e1a0ce23bcc05d1f15096602e82588cb71ca432d425d80ba097212dc05d04b5097e02e825e86df1cb41b7471f8e0e1c7a285c70b0a15161639585848cbf1ca432f45878e56161a2c4c72b0b11160e395858282af016c0ab415d80b605720afc05b02bd056e02d815a82b3016c0ac45df8e12177a2f3c7090bcd178e38485e28bcb1c242f245118e161442286c70b0a19142638585088a1f1c2c287465d8e521972330c7290cc119663948658866f1c3419b433b8e1a0cea390c7070e411c96383872486e31cb41b8436d8e5a0db23bbc70f1ff51dd63868fbe84c301741304013802632ca3b9c01319591dbe0098ca68ecf004c65d475b8b6e0ee2031c79f00c51d362e0802e8adf21b43dd44858aba1c4438f444fa1361ec2226c6750911112601e805921b5101602f8404888f164c2ca84eb0b1110f60098ca1068a32aa1d2d0f505be1cb41c781ff04064584687435780823f32037c03f00dd0b66264848884db004c65b4267805a0f9212ac21f049d08760a9853a84370ffc29d421785ce1a9a106c4af0c3102be3be80ae840b039c25180c48347039c0d0c4a5018901be0bf806e833f217c3c241978d5e1302040c0c501be07aa035d0750ec5004e00990f880cb014403b875b2075004e83c843d034201ac009806501a6032406a819f032e1cac394808119a233d483190911b390206396872b002602040d0c06501a603446988065019203443c741978e561be437887290e5a365c6cf8dd90f160d6c6028dd30c861a0c6e18c031f9212ac0cb8618833f067c25381a321d5067e03280d50192034c009872b0e5a365c6cf80810f15053635782f880cb019483c408186b62ba2032c06b05e2019402e911105ba0204249814d034212140cf8cf5093a08340cb419f8026067c10e41a1829a124c16e83e70936065c67981a31961065e2268dc2829b124c24b8499092a1f8c0d0844d1b65020603282dd00d609b403282dd00d61cb41c781970102019416e911100ba0bc4009807300d601441028485210a02bc3bd88770f1205346cf820d81ce0312102ccc1040a08746cf84a31b35081625384b11b6d065e03282dd00d61cb41c7808100ca0b74888801300e601ac0288217040a33840578779110e1fc40cb820c840b0bc402887290d461a9c0d182050bd2367c12a82d12165085e0408065222201cc028821b19c202bc10b8d9f094a368210bc779110e1fc4040821b00ca44440098073042e0d5c25284ab05b206946e1421b8966129c6e9420d9b02367c67a8cf3034a3672040c06505ba01ac136806505ba01ac396838f0102019416e807300d601441069085015e1dec43b878904ce05346d08ccb1b350536888801300d61cac394872d043a165c10d844d029a0d6c6028643199636ca0a6c51300a2360c297851f1a02362c078816f0299087639587290e5a36f46c68de91f920872133c1a1074a36f2106c08100ca4444009807300d601441338ce1015e) (q (ReplayFast.packedGroup 6 0x4776185839aa3b745142ce51d98aba418a8ebc313070646628eacf870e7d474e37291d1900a13f28e7c4ff239b201437251cb8cd61cea8e4c4431ef1471e85791c582621c0c8e1c5650a15470633c873ea37f21ec38d51bd8e020cd28ddc713043546e603f91b78e5e1e640ee51b58b4e173a8d9c38f21e946c62a891af89ae13fa8d6c4d50a8e13fa8d5c5191fea13fa8d4c4430c99469e31a871ea34b1e2c3ae86b2a34709941b086490ffe1f528d0c78b0fce17328cfc7ff0c91350624d8d40a33b09948cdcd9b0c9146661bb9182a32f3e6c2b9519589fe201c40c8572a23313ac2c446458066453488c8644a3271d7c27f5191907622728c7c4d7231b40743c4518ba0ce13f2361c6c3073515863888561200d462616e9174a30f1a0c8c2c78f11361cfa8c1c26523031e343e7835ca2ff1cd4398917d845a08bc382517b8e6a1cc418e91798e0a08bc1b951779ef2152440d88290b3945d610f825aa2e7165405984d0a2e3039c268516f8be60fc27a3c243025a0cea775cf470b323baa7b0cf611ddf1664777516d81be0aac04d516983f60da40de516785b60aa48b2c2210501453e02d914ea2c713ac6de51618b4e17428adc46f08da38da8acc6b522af1d744404d239a460faa0b7ce3f02de389a8a9d1010ae54546330866708c1453e02f85369a77125c69d83f0911b190c4465149809605028a3c60d04b54516410879ea2870b9406240f18cce196a076c0ed01e238a2243c487013619bc268514184260a54889513f860619d404682be889f0b1c179844f222544f62f286710ce6027a89dc2c704260a341345139893e17ac1f6512f83f203ec0af512d86d23f92892c649223f0e04131836ca237205c45091098cfa1cf215bc2b721e3037c04d46858d0a1cf27c4cf890e81435656f8ae10c462b62435c86b21a9436e236859a97ff43cc4038b979f0e1cf2435c86b14e315a4393486b94e21d1c1cb839b05e20e04095910921b6041c388861b0c762e5c33f886a972f2ffc8838bfa94e31d1c88490db020e1c445cb837d14ea441c53985670e4e186c37a902d0c7629c488d8a7e972f1d1c88490f1020e1c445cd8a5d06fe2ce45cb910717312e5e87891090e8e436c37386f10ace1c9c30d873b0cde19d45d28b97223719fc88e5109a1e2436c1bc837506ee1d1c884812b0ace292439383830c361d0444d88372235447625d8fdca2371b9c37886f50e7614243348673077629ac53385a90b9944268788747020e0e5c1ba83810e222b5486f8ad290d721ac39f501f8a86407a883d0fd21bd43c6388813121e20de45728107220a437c57351058e8e43f287cc3431d6143de2d285cea1e713542a184fea1e31d1c37b813121a2041c388839714760e0486f8a38a1db17dc3f08834a1c320dc2e750c38b4a430a86dc7110e1e1bdc86d837921c2434452050eb8b3a43a641088a0a1c30dd41bc8107179629a40958383177e437e26a85430e8213fc86ec80b1139436e3878aeca1ab1d1c1cb839b05be0e3c0ff8569031543460948336a19f08f419a50cd878e00ba857c131066d42b63a28720a15713ac2c2414581ea06f209fc145003a04fa854c67d0e7d429e1e985dea14b0f4428850a3877613f2850c6ff0bbd427e272902ca13b0e541c0873ea137139428450938e8e1cea848c6630e75423607084d0a1131734842c83110a941fe3a2873aa0ef19ac36e4dc79b8e11e2837c0e1013541a638085e4a0cf20143cf50638e22401282ac7f108f14146272850aa0970f44287504783660c5c1b95045901220dc2e686df09f9410e272850ea05318dc2ef4ffb862e0ce27fcc09503d53f5e18b83369fa716d422c8fb10cb13f2e3c687e30c953f16271850c9f7f0f5c2884fb18cf21cf27d6c80b09f93e9e3c58f8b8ffe193274bc4e30a1537a63f187b69bcf0f742f24de3848a1dd26ecc70d0e75375e13c83729ba719f43254dcd8b6a19626e5c4590b05371e3f187f29b87157c29c4dc19052166a6dec1b30b0936de1eb8fd69b6716e40174db180e601dc6ae8dad89ae369e80e881c9b4b0f4c2484da18e921cea6cfc1350a1d36762dc85b7005d366e3f1878c9b3312dc2cd4d978a9e13fc6cac10703d50c1e272858285ff0bfc1834d93822a07726c8c6230e353636182839a8f271f3c3c94d8b84f2196a6c3c78d06221f3c1b04d85a20e1c6a6c1c27906d9360613c8d7f862e0db26bec31106c135e62b187809aeb08841414d7380ee01c46b54d7180ee01d46b44d6f826e0cea6b6c71b10fa21526b5c4bb08ed35a62d3864c9acb0c4c1c183629abb135c2bb4d5985ca0da48774d4f80aa1fac8589061216e003c12b4d4b803a092a6a3c7710fc935061d18d3d87da34ee03580669a6f1c3438482509a6700dc698c0d300cd34be2dd86589a5b00dc1f68d2380d64532688c03d0131343e2c584eb0b05342e0fc80fb0379342633a848e9a0b1aac2f5868c99770b7c65d830a9a031c14112802f0b6e094a67fc5db07ca10842854cfb82ae057c291819099f309341278319066d33de38c8626981f19946074cf5837a07040818582911b0a34109888c99e700d4033474d8b861d32302c6050c121c12676c07505a24492675d06704ad339641d881d0ae1018e0f7806299c30c2c66fc749072d336e25784048f971f2c1984cd780b607fc0624cd3a232) (ReplayFast.packedGroup 6 0x1dc96192d50cd215d44cd52d5a5aa0dec3c552d580e601dc969c57512754b4696992d10cd225da969c3750f154b463c5837506f624ca967d2c50f164b361be837b11ee19a446f52cba58e24f43328942a59315044bd807700e20efc23c87f70fe220c4405850509fa13e4197878a91ab26c41a988d4a58f19cc33489a4a58b25ec03b80751ba621643fd8d72a58706cc94952c1903215da95fc78b0fe211da4bdc07700ea25ec33286730cd619c44be897f126a0dec95ecd9b1ba525ee95e897b0cea19b4333893d135226941bd8d9b256137a61528de91ae14af695e89010cea243a95ec07100ea08dc95dc37b25733e4415252b79f0e1fca95ac5570a114ace28486f50e3d4ac603b80751ba54abe2af8536a55b0b7412f52ab8052007412852a9843e0972953c5b50cca17828a8d1510cb54a9618b836e994f05746538190a547038404e52a1895a0b9c32a86a0a4932644924529f8966080c2c9529d8096050a741c3bf22c138061be837f169537ee7418e0902ce38020b8ce8302e205dc6fd529b86e60aa44264851806621422bec1030af9344606e8d10a53300fc079817f02794a5e5268a55077e293a94ac221049d4a4e2728584a52307f40a2528f8e0a0ebc946c5bf005d40de81b873ca517153c6c252898e921b62943c373071d3f8e1138fe2a50b05e4068914ca50717f412f403b8076172c1e15281895615fc2c9527f8cce170422b8658a4fb28c451f823714651a7e307871302bd1a7634e80c30d3d49ee13c82bca1db169487b867f21d949e637986eb0df21bfc81582dd04b5425684a81a6a4ef012404b49838a9e15244c152478be6491a93ac6ed0dce14fa939c4d709f949c6108924aa28b45142d040cb8d1e184a041c1d30196020a937c6f50a1549b62ef926b8dfe143a934c5b30bbd498e33f85f4a4b7017c02d86ff0de614fa8e8c6f70a7d1d7e3af84fca17b085442f4e25859e42f26fcce2508e237e28a7c5b30bc1401e37f86f30a753fd638992688c2f1d2491246138c2e1bcc3094ed383e2389a766c033209139667668ed3039e3962766c1d30392394a762c6e30a2d388e314871324a9386e22c86589bfb19d404a84909a7b19b433184628a0313548f485009323005c0038d3c930f19ac2ef4515806e45341e187a90ec90cf628a8569067a22da442c05b00b237f219ec5150ac6261c4c886390a2a157431989151222135448a891d12423fac2d2833d1109264628a855d1321351e6a380829323058402e805b00b2264492d8e049323017402d816d02f23a7a4c3c7470a2a401c25b805f00b215742b18433077614542a0805b0e421c3c9318e231c363b144c385ef02da3b324c3c987132213540a48ff49d8b016c02c83451c15388e02f805b00b2388c0b68ec49eb747e41284f578e2247b228ac5151eb6453a28acf5b0a293b2e26a84fc8a2b49ac803805f00b63b2c7ab84b700be016448a8515086e10c431d86390c66186c1dd8929123a248425d85a5121a17341e8883d23a22442935d007096e017c02d80591eb614dc48a8543122210dc218863b07a224a425d890c9a5b0e7c6964f2f817a02e402f805b0b2a3cbc2c9526980be016c271853aa4c702f405c87110b29401e931900724c61c9c387861b0c7624a44908f778cfe3f727adc0bd0172017c02d85950b261c44797c4eb0a75380e0b88e029bfb3a0c6fe817302d637ea6fec05b1d06016470181671bf93a0e0bc817502da3a0a70dc05d00b6016470d816d1d653c7e7ac8f2d1e3e17ac7974f599eee3d642f68f5a9eef17bc2f98f76a4cf19fc7b65265972e209a931c5410e8e0e5c1c092618e82497e43a88a0a4bb06cc0f25251a4a23faa458d22911613fd628c8ff509f9496e45b8149122941a6339824520d20cd292cc8b7069a241292bc6730bcd495602f805d24a716cc30a52519022209a927c4d5211e3fd47f5508f822243ca3f4c01f04b11da63b487e9211e0faa926c6550cae183a925c2c910bd49263d28256a48f0b5c12b52458a120502431c8631005490e3019174a4831a642dd860ea47f02dc05a86a6a47b120491dc3ab08c141b60f9906c8afb15f40e25239a056096291bc3b70e091b6e02683e50a0e10da36bc6d70e6e1b6a91ac0ff0a56057a919c3e300961792918c26308761982917c78b0ffe191a916c7ff103d48ae915922d137a0444546522d821a0454505522b93ea299c0878bbc916322c44618115117948a691488e10222239a914c10f021a253a913c05d01894896396873a913310d444c8438a447158c81652218b4e173290fc7370731487688d86df2437191c90cd05b0e79446e88d857089f31b7c27c85d0a41f0dfc907521783ce0794022809aa42b116424751e38b66478a909c7fb107948462da82730cb5483e03f920d8f161fc423d520b8cfa169c8448646a4130c6c0928338a40f19f48b092058b4e20d43f18646a40721cc41f52018cf616a432351ff8cea025415f51fd87920f6c01751fb8092027a8fcc6730e7547de1ca91f585e21ad28f9c6830bed47c64188868a3df1c3c8f6c7470e4147ae3a38567200933ae6758066a3d3201c8f3c8110a31479608791aca3c718b42ef4ec38b4a3e62725c5692009391e7618e4b08da391a761c46f08e23b0a78cc70f0e413af675e83451e3147863a38396a3bf052475281791c15))) (q (ReplayFast.packedGroup 6 0x1d1c6c387890f16303440587ff0a9e496427f48f991f24bd61ba837d14f923e60c9874711f14bce3118d84a5d74bac3a392111fa6153c978d2ed23464bbe2d386231ada1932976ca6d06f22e92908c72f0f161f643ff9210a5d72e8c8a3872f0fb20d861898360a5cb061c45e52d58c4235b46e952c785520e4a477d0850b9d233e3af845109964b8400d8cd900b60164477475f88761244467875f07a6064c1318bf7a5a229cc96a927b1b0e2fda3afc8cf09220f4c3af52598dbe19324c2cd8714f123ce17386d68ebf0eec21d87490e8e1d7c479837506fa29fc53e8a8114f2188c90548f38e8e48a466c8d0b0776064c13188f311ea23e493d922b12b3419c28248f9869e361c60a48f58316108c0c348f38a82153c2a8818b144e49ec516475f8e8e1d241dd826322de153c86a92c70e361b7c3af48cf8922115413181bb04ea261424883d3119d23be0c3925891af0d3c4d748cf84ea06ec248845108aa10ec1ea8cd9005e0eec13187490e8e235c4ac88cf06fa23e447788f511e6187490548cf80b60164442818711a649ec467495992b2257c4ae896512d6187c9054ca9977a49ec5e0498588760f4c1ea802f11cf253c4c488e7130a0df493d48d780be017402d805907761d248d986130c3610840c58ca911ae234c90588ce90a3214497252e985ce1b52973c30507294b962288fad25be0e5a941c42725051d4e3a9853ea5c720148795283881e184a914c01f003a0a2405f81bc9f5b02d40598289005206f266cc0f5028532be9418d8714f932a62a88dfa90a33bac2c0845108aa1cac131828b03760da413a873b10a24b840178c9f899621d61ea849090a31c2437387070876006c02d805f028614fc42884b710ea327c3838cf1022a0d3c47e4875929e25648b9895f0b4e193443a885890a31c1c24883bb1f5a3364678922910a2045464fc34f131d214602e805b00b221446578ca90696327a7d6c7090e0e253c4ac917312be25442d3864d09aa3eb442a4eeb88a2023477552e184e206e4062510fa21e1cfa539c37506fa29ca5fdc78d1b0e1f8c6e98bfa9a8b376c2cc8d44a5bf0b948b481fb0046031296ad28117f14b465de8a6117322f04967c5a706f23e9a966c7ff24014b1e8b7854f0e3621ec429878f0c9a451a962c68317cd4aee1af8ba2a507361c3c68a7f0fc6374a940c3751b0d49ee2d38fa6a4f3188c6e9854f1ad946de1be8115236d487633f9036a3670b9c3514eeb855646cc01181b722860e4a747cdd314d933fe2a08cff0b323bac27d8e8e99ff33fc7a252118c9a1b842d38361173d46ce15591690725468e5cf837914cd45ce2a7854317a145be7e98e98a28f2e8c1bc8a6a9fa729bc1bc8ba69d332fbc95e8bec99ff13ec74c48b1830e22c267dc04f19fd33b61008cfa90c3199c7e941f583ea33b2066c0cd10c143b630e90ec8ed303543b4513786ee468a0a6c0db0299444625291729a77035469d4d05893e3412032c0d500c93b6e334927a9db319f490e4de9893e45ba6c6c0e7226d15e626e8578911f19b4447485781ae215a0d2c49b0349349e16e92829a3f07f494040838072020a68ec7491b19346e33492109a3307fc68d4d178c3a43da45dc2eb228d1e7603987290e5601dc68f8fc91a3a01d468c91111a2e1e7469386f90de222ea6e6c72b0e5a452c0e04d9b8e5a02ec05c91b28f7b0dd43de4d718cca37322bec1fd0af917ee2fd92788f6f19bc331866d090e1edc05b809d013621cc01084668f6f19bc331866d090e119423188730042027a243c7b7134a026a158c4870cc60ac433289a9120e19a44a2823700e201d495d8944936b119423184e50756143a4d2c01f004225ee14180c308c525262d4864c928717cc92449378dbe15da46ac1b30b0d21ce0d9882d8b0a1c0c1b947bd80e601d46be47b7816a02dc141802d08c5121e158890712f601cc03b807100ea20b443989ab090e19ac4d28237054a1edc3de88190ff615d423c899b07760efc4c584e50a1215942b188d490e7241c158882d10e624dc495493b896624e617380c4926f19ac0388075123e24046f4891f046e240246fc5a91f4d22ee2f98619124521ce339866f1352366c6b8482d86fa0dec243882d11f619bc46f482d92f601cc03b8071105a2514335893d1ae221643fd881708f215d41dd83bf127624dc272850f0256142445d856306a62522416c97b00e601dc03886730cde26a46b888590ff6205c23c857507760efc4cf898d09ca143c095850911b2158c1a989b4890f26ac33789428563241c4bd807300ee01d496292c7105a24e42ba899b25a221cc1bd92cd259e250c0d984bb03ce0ac4044808f1db23b6c255848690e721cc96852c98976166a0edc72f0f32076a49cc97b103e1fc46b9482d920e20b496a493386d20e62416c669258a01cc03b837506f64b3449992d10fe61fc47c38819105a15d449d81b3127224dc27285890ca24b6c1b84939a58a4b2c4bd8737259212ec2cd85430a9e24e48318948a5ab21cc96a52d78c4640da96ac90725a335cc4bd52cf8fe24b42963c907258a25ec6b987f70fe61fc44058f8710324b3c96892d7258e4b540d9858525bb1c0c1b792db87021d02963c07300ee19a4963898b077e35744cd81b322c616144c984d325b3150c27e52d7a58a25ec6b987f125a24b3c3f9881900e6) (q (ReplayFast.packedGroup 6 0x29b495e8a6aa68710ec131930f266a09bc54d8e9908d64d1c9a1534987a6478a9a3d2bd0d094d1638d84fd0c360eec2ef468597b2258c2a7930b102e206c45088290e7a1a142ce859b0d0e081c1058d50a68710ec98f53418c361c6a99fc67f0c4240e299ec1f901f606fa98fd325260a0eec8f1531b8b523fda7ffcf791ffe43ca54dd335261e09bc131843b15354bee30d860ea4b312b4351518f8a8214d254dd31f231e2a6c92c837d15212a6e97d88eb203a153c76c8a9aa5df202c19584fe95374bbc54d501d9db22a8a475c37d022a23ac7d387890a9e1b7c80e52fba5f64c6c55452fb86fa0454475927b0a9e36b4641518fa31e4bce1a78c64a31f4cdc8c78a9f156a4bec553518f86fa045499c854f231e4bcc6405339a65a323a99bcc8d262632746d3d30b09ae153c6d3531fa66e4c7c99c933b0a9e4bbc76c8bd2a6773b645ed533997b22f8497bd2f726154cde5f68bdf17d62f5c5e092fb8a9e188c97d53358e8e4caa999c3812663064c1b7532f8c5616cc98a4dad9b5a4c2a934c62b24d14cb67cd930aa6571cb4383873a95174c4476c92bd06fa2a2a988d31118be48644a4532990a64c9e43386b2a64b2fac5e08bd717ca4c2c8809320a64718ac8f753218cfe1cf298fcbbb263b3b645e1531b8b4e49ec326837d10b24c34550531990363de298bc7110aba14d298ac70f0c1d4c4e559811518c54bfe97f842e95232a2c76c8a90a62319f43418c5ea58b19f4962530f84de24ca97dc71b09ae4bea986c8172617135c2b84ffd89ae15c42a78ffd0e354c26017831f260f13bc382530389ae4c0c6ae530597ae2fb426b854f0ae24c0e7ff84fc98eb169c63a85cca6031a0c81c52ff886615a484052fd8d8a124297dcffd0ae141fe383907ea5ef169c7c5cf8b103d24ce1388749060a4bc42348027075624cc97b92f8a5cf1d2497352f98e5a368424886ef099a331c1b752f7860a4bc4396808d018a36841c686ef06dd4bc626284ad251109be1378360a5cb153c2825181994e063a137d2e508a211548c080951ff209bc0f352c7a3020b9497881fb03cd460601280bb051109be0d881ad25e209bc16d92c723014bc614480c504424bae18182c2a1271c1c84952e5812a4b7e0d981e6a58f012c1614eeb899237f274dc749072931d6842864c94eb1cac0d985850dda36821b0c26308760d842c290ab0dda1bfc27988b114ea3a6c63a8a730e56098c21d873b25ca1d1c92c8c6518c6311c62b854925e531d65cc8a6117822f0c5fbc379257929d61b088b10b0a13cc37f86ed21561154395843b17ee3bac74d92c704c61cec3a38c7506ea0df453a8a7914fe2a042a192d78cfa4b5a63ad27b18ea4af41c18c0a9dd73a6c775516f84421792775c72b04c610ec39d874725ca45bc8b992f124f63bac7e54e9b8e924b525fbc3611162161427986ff0dea42ac5fb92df25ea1d243a38e9b25cb1154963cd0b258e460274dc4512366443497b8e9b0c321844208840b09213a6e9728e9b022a4baa74dc5431d354bde972845123664434240847f0126050c97b86110c361e7c40290f3022a2ad467f8d84a5ef4b94975811519fe3a6a975d06721e54b9663d8c7d18e6153c97952df8dda4b56395873aa3030a2405d802e9b0f29f4188918097ef13cc37f86ed228e2f3422a872b04c6150c39d87490e8e2fdc5f682210ea6361a963c2210ea5361e5f592f317bd22c62c284f30e061bb4855872b06de1cec4588d86993f19f481c48eba4f64af464b48b1870209d4138826308761d2493c837d11622a3c7e98a9091630df41c08c9f0036016402d88eb028622c486f4c9f88a211540178093071a327a93cc3812191496693d92bd18b131d693d8c7521be045495e8aa898eb49ec95e8c74993f327c0624d91809e12426c3c72b0b0a1bb439d870306de09d413884f32156361a5fbc43b17ee00bc6858ca91d321e343c787e310f649645f58bcd17be15146c85259a4f648a63258eeb8cfa2f826c3c45508a20e341c8815f1dd6006c6c34fd39ba619f47d7c7ff1f5b227c39f4eeb828600bc02c888525c9361e06280930586010426580e89a170f8466cc2470bc932be264863707a610ca5fbc95f257a25924c2cd8717f123e62d9862d0bc1216e33f873e90a30c14944475f8922013c161475387a617921b0ceeb0b02064c131843b10a21d7c23e88cf1a1623e41b0885b14e613248f187530e8e2fec6318c6518ba311c31085492439216e5308bc117320de48f188df177d0d8647c88cf245233642288fad25be342c3af847d0b02064c21d836109921d1c3a991e304c6216c5fb898506ea0df453f8a8114f619f43109036930b098c5fb8985195d2fde2a78543153230041be8d8690b7478c42d8bf71d372acc55a8e8f955a188490e4bf790b6261608a8985258e179a4c2c4271d351d4e3a986f30bbe1044213853690b715042a7854318fa14dc7d784110bbd193e2a0872486c323e4467875f08fa064c131843b0992478c1b087470c9e4bb47e9854f130a0de4534885b1d1d261696a8ba090b718846b6464fa57a2e945f386830b52193c42d87d906bd0d860c98ba3228e2fac5f2874717da153c310871b10f61f441b048f9919e1d7c21d819304c613245fb819304c64bac47c898506ea0df43a38a7914fe49e454049858326098c93d8985022a) (ReplayFast.packedGroup 6 0xedc1d591a28f2b266c47b898b136204546d3475f84ea1cb4342807300e2115445881bb0ebe1c2439d88cf055a120404985e5005e496c45488ab114a22b408a837d03ba1e54879475f91621a143af847f119e4894383836908a2098c21d931f115e4b840738398919f233c458475f916206ec228845504ea1cb434282630876424c99288af005e4b8404983030ebd22be45788a911ce23ac452532591624c7e1b492e6a63b11f4250850909ce13942345319a63221ea988c70f0c314c3605b8468a5f31c4c30c52f79ef2286297acf7f0a12142c1d592d1824600ba963d2c5207148a65f58bed267e2f92908c233066131be7c4871a943f31bc8ef8a1e95432a84988520b88d212842484fd98b3a3f6438d51a38bca0ab42485147803a00840df80c108d1367e1ef8d9e85570aac1c9510d90aa20c4910504ba21a03d4825510d87a240b4287856502753a6638885611f9214d429b84ed09de11a40608156929304547ff468584de1a1404a89491d31407604a8e9995223a640e281e69d3300a40158289018611a2548c0bf01822a42695c81b1b81320e0158021028129ce0108250930b0254182874925e24b1c1cc49498d0a09bc98787d3929234ac3e98263087626145828ed91619261621d8a73130a10ec5908dd310aa21f42a78a7da6b24d2458e4a73812a3f2421d8a7926ba29f464185a70a9e193442a887d25de1c6c26984d50c3e0d4c6378c89143e157c62c49499a562524396843b2126319c76c8c52929334ac39682630876424c74c8b2314e6374c4a4934c9d331cb4849843b1d3229cc32685a71ba6325a74cc72d21262c8a510c34d144134ae6958b0b012a10ec53c8b1e94f7009c53d4d2b8e5a34ac74c8eeba126319274cc2751f92135c396843b21263274985881d102e202c4509321193229944d785410aa2150c5168c7d255e1c4c7fc81510a6a049c6bec4ed005d34ae8498c8e9817141427e832d09f124de1388d7d060a24dc9788d2a94cb252427f47d384e2098c21d87d3173a4cd46058a65153e10ec539864d0b52374c9a48be69b0f4cec5f74a6597762f6c80e8bd88fa71cb4131843b0fa629948498e991dd6214c5398867177a2f0c5e286231b0d3bae32685a724513a665e98bdb17b2188c6e98d870fc62192539c0950876216440b8a729b0f19f490586b3077612dc6fe4a658e5a10ec8498a648fa709c413187d31afa361c4a789369b0f1cb483f80950876361c53c8d97a5ee2f8a6c3c955126d35f604a84ad08d2009c1d58dfd099a35f23e9c95f0fa624da605d2591f9210ec6054d7d818a317e0d581e6981729949979324973b1cb45ccc7091b4129ee05e846894cb2f5c5328bc094f3135c985881d1016365a539cd5d0326079a532cbed130b369c4a4c1071ff124de04a830510a24bc423e84cd25f206ac06247d3895a1a8c23483ab1dd51a161378fc904c610ec3428b990fa61f543eb8a7306fa0dd453b89370b52169c53d8a79265e4d0c54047d792924bb421d87d71db21f524a4c7d70faa098c21d921125a24bdc8d149378c9a4c3442c47d7973a0de453247d5a5ea451a3e9c26f0d0a3f24131843b126e40044c28d87181644343e992bd14891f4e95e861b0c722bc40cd8d7d0fa61f543eb887d0ffe205c6ae857718ce134c26e871b129231242a08c5f18b31c4c29a4c0ba4f64af462c8aa91d32302a6c3c26308764af45904a7da4f64af464149858d0a24dc131931d130a29f41c18d86930b098c21d898497f31c4429a498597f2066c6be87d7102e35744c24bf9a65a2fe298ec26f163d40065cc84c910a13a660cd8d5d200235f25d1c80510792e6625682e7152124de342826f04c610ec5d18b99177629845e0819b0f1a3e9c40c8936974709bc3428b9f2422098c21d846b17463a649a59347263d4aee7cd8d5ca42318dc886ce8f0512030c23483b70756177a5d1d10d1f92098c21d8ba324224d2c95d931d0e1e18ac929531da57a2f9c5d289490336216440b8d5ca5774af45ec52118e8a18d4747828905b64ba2747c22f044217825d1cba317ae29ac747819b10461f6495d4b9f84c610ec968878d10323a3c93d9211173e2f4c0cd8a669d1f2e8c5eb8a6b03363572548c289005a11a2342c26f04c610ec987933515363a3c3428a9f06fa2a445474a9f97764c745e046858d0a2a8499b8a9f26bb374c9aac67d24312a7e1be8a9f2687135c2a7930b25de207299bcaa1263e40769a48dd310aa21f476c8bd50a9e4d62550caa106fa407455a4aa1a6762fb2342d3110d0a0df455093368d0b11ac5f5868514d94c465f7837d156d3a3e9878a9b04c610ec7479311257a2c2a988c43b18c6098c9a493109d1f4d0c987826f266a2a6c131843b26a24d5495e843b26924d7426b854f26be13fc08a8e8ea6bf201c40c930aa6bb2a7c64381150a9e19fc310933f26b221ec44088090ff213fc36f935b868217da9acc6210e354d5621d933726aa0454550caa1269e4d2455753559b4e2c829a8c26308764d4495e9355191d4d5e37f86f30a694d569858817269222849a9d32119314d4621d8c9d19222adc08a934ca69f1a0c4a493311f5b1ffc1c08faca663135c2d4894910aa216441d8817061a4cc46ae534d89ae4c2c40e881f10161ffc28189490776478c64d5343a61e098c21d934b26862f0495e8bc2a697))))) (q (q (q (ReplayFast.packedGroup 6 0x22965ce88a49f9700b401090009aab16a4341864693473f2c2d389a3077e2fdc1bf8e011aaa19e434188eb16893f2e5f18b4306fe461c3c78bdd113647044754bf78b4e1e7c3c4826f0ff620c433c847517ee1732452c8a51a3a1cb4654843b0f3e1fec83f8be3176e2d2c1df807f08f132a683f8e00847332a44d18e5304713e8630d91c10da508e611c927a99532d0c1bf854f0f1e461c6c2889b17ba186c39f86790c1d229645787d31a3a0d5421d88a50e924894377836d070232a437586e7134608e4729c37f1571355682e873e93472cec1bf89a304de19e46aa4ca9968622a61bf90c884730efc3cf878904de1fec41882d308f23a0c03f807d042608e48a048a58e92489455c86ed0dce1bac1bf88a9231e2292546c48725bd297e3838745244925ee7d08584915f34744bd8e53090e22bc52f8ca9151a4b7c5474a8d84c610ec3a48cf1149e2a341bd927a9953347424392df14c1297e4578d1d12f6394c1318fcb06fa32a47f182630fa610ec52f4fcb88763474131897b1ca622bc4764ca996d6307c8e88c5694bf0df493d88df1f96315433c8a8a91db2cf41bf8ca8915f34744bd8e531fc6098c3e9843b0e9223b467888af14be2ad45358a59150e2a9c1bd8237077e1e7c3c58fbb100a1f9c30d8c0b210b15043934a5f8e9233c452f9085245e35a493d885506f620c45269297a4fa3a0a917ca5506f63e9c7e588df0b4619e44758aa4a10b2a24555908514b5440e4188e8294bf297c5248a67077e35a442a885910621fec7418479053e4ae2457c74919e223b468e897b1ca63f8c13187d3087622bc5358a59150e2a9c1bd8237077e1cbc3cf8fbb0f7e1fec30d82a108ea0bc425b86dc99e306cc91286ed0b0922be131843b115e489437686e70dd616140d98cf124f635a41bd8855252e20c4910861b0c3e185452b4cf194aa0dec46f8fcb22062a92457c263244a1bb437386eb0b0a06cc53388af0c36187c30a8a6891db34744bd8e53134a121c131872d038e050c67888ed25c20df43969093245d4bf65ae92fb846e1f2e18787caa5c3098c21d92e0a5e30c3c19852e1822a0df43a4927b0e5a424c9128b89186601fc65e48ed88764b943e9843b11da424c70048ed9f963e9c93d86790b4623b44758be299e31d247f182630fa610ec970811519e24892970d2e125cb2d1c1bf9146a5c32ae41bf8fcb1f4e49ec33c85a311da4be43098bc90c3615146c252b99f963e9c93d86790b46299c47681b30c321bd42c250858b4e0efc6b48237210a1742917cb93187a32548e8c237234701fc95c497b805200ac4bd5147968e2f7c5d9913d877e427603f901d8f3e1fec23c4e53934a394c0169001876e0eac72ac24b0bc9394e2318fbd045e088472841db968e2ecc03f81da9ca318dc2f04def808e02626d2c61f0e3531d60c991b697f71e7c40292e497ef12dc30d86d2973f1734550cf930e352a6e402850495233a0c9098478951718c430949b1a08a46fa4d1cbaf1762266e341826e932716cc31485e08db3128425686d8931747f42ef498589e606ec2c249578a8215144ab8a9692c31284231495789d631624a4c683213923b65ef88df17b923ae317931491d31d14473c63b1f5522c61df8eca914b229430d8d84915f297c53383bf18e922a693d8fcb0f1e2f2433c868310f615145ee92fb0e3522967e58fa724f619e42d185a917ba1f5e389860e8fab0d9438247d3876212a4231479d885e010c21b4795895a1a9a1b0c1c106c20ae23c9c79303f607fc8e883728f270db41b886f703f214fa15cc72d0e920c1415e82bf25e20ae423486ef00560dcc28ac36d03f606fa1b0c1c106c21154228882d037606e428a805900be32ba28ac2ff0a2a08fc15e436183820d823afc5a70d0b3ee42e7451585fe00bc04982be86c311443968da1060a44fc37686ef057a0afc2c2836d012606e41c580c5004a0942137c5a7245d070613781c1203a0d8413787d303810d860e0930f13090706342851506c22a440e0879d0ebe14541b086850f26098c21d87d50f2a1f5c5cf47d586c21454800475f8d0a145421d879300e6098c5cc88a90ebe22943ea8bfa9153238c4b38bf712952296039928111c91f560398071236d1e4e03980710faa258447b898b12ee364c3c987bc8f2b1d7c93d92bd13511d7e1be837511c914563968685087611ac3af8a9b0b8a1c24452847d094211fc39d8469005600841db81430bbe10ac97e88cf0a2a22a43a387948a2b0284008807300e239447148def0a2a044408688e891531c2423e847f0e5a128423483b70bbe4bf4138925904c610ec1b493491152248a452c8a515361d7c7e482710d0a01cc038893324b222bc7298e55269201cc03888b1124522be21d86850ebe24cc4678a9b266a1e5413182ad0902024c45785e70e0216cc30d836f12462a2c1c088e70a9e10ec550935091cf4d3c3419039134522c613085f31c9922b61da81031f7a11a2454ca8b00e222c433d8e7e914b1d7c8a38275153622942348fbd01f6040c45483691f921cb434282630876424c45688af1b49233e4ab89611db2259a457c2ad090244f2456c07300e21bcc2d9853f124622b44578a8b1162480442c91b7102e357447648b1a662267a457c99b11ee262c4a48992915b2a7c4b08967266e4af2455c6370da522a63af8932914b) (q (ReplayFast.packedGroup 6 0xefc2d3826f0f1649ec3cf82350d0e1f9c402800b2226173428287b3105e33da11ac3bf04de1e2c93d879f05a61f9c4028234927f18bc337866d11c21efc26c8737069e400c5b044db8c5e19bc33688e10f7e13643358737069e400c5c444d98cd60ac4337843b1336293426c8a571aaa2154418929689b30efc3378355087604541be87fd00fa0efc137878b24f61e7c34386830fce201449f82359d06140c11a914109b2136c8854a4d8cda19bc5ad8a4d0d060df4137499b8cd619bc52a8b8506fa47423dfc62f0cd610ec4cd8ad90f7e0efc475829f1ad20a5c1498a90853f0efc42a885910621fec741829f08f1266e3ab862e91c32a3443947bf8cda2b423abc66f1571192e18787568c5f192c3178a75147118be31789851a3a23843df48ed8bce17841f08db28f7f297c3df48d796ce266c5b447bf9a3a18bc32588ed06fa114421d8abf0f7e235c93e8c6491af114421d8c550a921d2462388d7215531563c587ff1aaa315411b87190ebd31562a08c550c2e152437686e7261e310a3dfcb0b08a210ec3df927d98b6263c11b93308f7f1e2c3f3872f0f7e361430d84c9160e08dc13791610cf20eec93e86d691db10ec68e862f0c96114459e894f17822ef41bf861711da1bb4377826f04c616141b6867903720e2c7f780c5099a4a22325cd1d0c5e192c4c288e0a247448c36e5135a26a1b728d3c1b30b0a1bfc381884d0bca12040f348e18e5a0f4c31b88e10bbe179c0d9901d8e022132680c3430a3123f63888745234d23861e984c90c6e12442ef90b90e0232bc02f870907a618dc24885df0bce1bfc37980471a01192e470864b0c5e347439688fd0e9233c483f8ab491fb29d49708451265640741bd823714be10ec47e93318e92185c376826f0ebe161433c861b03723fbc36a532b8e5a41fc53752e194ea297c555527d89220bc44bdc079054d23861a7864b11c229d453548e18c9618bc68e872d0e9225ec99584510876238430b854f0dda16140dc8fef0992169c97086dd0c3649f42e7532b94ea299a4bdc1b312f54b862d388350fce1f8c44086470cf24d04369464b8c5e114468e864b25c204541be932b26624bec396907f17254cc6396907f19294cae3a486170dda161446bc1b90e2e235c49852e19a3a18bc325837d08764cc4995826f0f1619e43ff874925c14cae3a4932b16554b8680b823725c21d7a80bd01725e64ae2998cd1d0c5e0d3c32549319fde0e6a325cadd0e92192c396843b126232a44a4d33104dd24c62d384510e5a10ec99d837f0e7624c4376858503723fbc84586470ffe227c4a48b450c62223a845c67925e6422a99dc43b17bb09bc3c4867910fa4bcc2a78da515b5192e21d8b4306fe185c377878f0f16226c3ff8d5517ba4bcc33c864b266f447c39f53318cf24bcc33c9017264b1a0c5f4531f8e264c3e1ff8534a5e7132461750178992405a970c61b09921b4a617c6310da522be23c92130ba11dde25b86790da518be45788730eee28e43bb8d1d0c5e2f046178fcb08c61284256918f25e530be68e87770c5e2dac60f807f178210ec62b823706f61cbc3cf87bf0ff60a9c23b82f1096e0d3c63287450c761b72317c7770fa6347421d862f1f96118c25084ad1b26463c617837d0f161ffc6aa834f18c130be59e8bbf06fe4742317c7771a3a18ba4abc8310b9e186c8f6462f88761f4c4ab8c2f06fa1cbc3c587bf0ffe3554317874925c208dc137875f0cf2186c36986d509420bc423182a7005a01fc3c3861318394b863a48c5b20bb400c62a4a8388ee0a9c25b8a828c5f1f4c21d8b6716de2da413787450e1e18bc33c86d320ba183a617cb3d17522ef45e2837f00fe09bc3a2879f0cf21a0c3fd8bbf08ee18bc8064957869e255a541c2f10dad255e59e8ba9177a0dfc03f826f0f3e19e434187fb177e11dc25b8631114b1d243694777915e21cc3e98d1d114a28cc5418a8714b213f45538fcb08c61284256918f069e2ad227ec37b046e0efc4ab8ab50f3e1e2440288310ba21b7c2d284fd155a15043bb49578f3e1e247dd88051062187c2e88aad0dbe255c27e4a83973a34744578873114a28cc1a78a33087640741bd878b0ffe1d2454188eb155635544278aa495070dec3c48831150630bc2d3823709f24b7e1878f98a03b1cb483f8a5a98eb1bdc8f648eb877e1e7c3c4927b0ff620c423c82951d05229668e88a51f96118c25684a111571d2445548a59a3a2294475834f022a0df43e9843b228e31d403f901d192a1d143cf87fb100a11e423b83bb096e18ec242842f18e6150426a84fea03b0efc80e5237876a48da8a3cb5d170e2e4c1df879f100a1414281854109a613545fc8b7498eb4bf461848eb88762d1c1bf8b9d228d229645787d31a3a22944758fcb08c61284256918f1b260df421d834f245e1e2c3ff8c75257335545c7522f987247463c587ff1aa9463e3a286350da5364e31489930c26445436b48eb914a22bc68e88ea8ffb04541be84790fee1ff440587990a06364c26981930b0923ae1a788eb06fa04543a48c75185f1e2c3ff872f0f9a10ec6aa8bf7046e4bc25fbcc33200630ba475c37d0e921e2c3ff843b11d62fdc5c48d5520062e12475c78b0ffe1f4c21d8b5916c209bc6aa867916b618bc47586d320bb0edc4b04c75905a01fc63a50018e3213fa5fbc3bf17ed) (ReplayFast.packedGroup 6 0x19e42b88f790da61b542698c4b09421e4c7f74c818dee1852638c30107293156062893385060d861c6836c857319b41b0893305710d86182866d06c124de616866d0e92070421d8bbd0b4e2e1490d8937177d30b60e0800b1f9210ec232846701861284256802d15a6302c62d8bdd16de0dec13787b70d06186c63082590c25302e1a78ad297ef11cc7304bdd8cde2142552c54915492e766aa861f1ad92e166aa905b127d2da626a8c70954b3de440e881510760cfe19f851895230efc9814a5fa6321c6a526c35113e9266e1bd82371e123c147838efd1f760b4c89c8d050f761faa317cb5d0c5e30aa11ccc810c5e2e1a0e0c00b038219b423384651f9208e4455c0210756128405b84d88c5f0dec99644d98c764bfa11cc00b038219b4335866f087608e419288ab17be4c141df8bb2847310ec00581c10cde19ac33682390c5e0d3c5268c2d09b22e0a3dfc2590c3118be31787be8473266c56c41c194be08e400581c1173a2a4254dc5b922dd2a4621d832511562b72417d30b0a9e3ff440b881b0c36228441487778e7a1ddc2cd432596fe2f5c6408c8f06f608dc2a7882f0f3e1e2c54888050fce0c9460584f90b8f171c7cc4a9196fe2f5c647837b251522ae4558a8397260dec99c423994be08e253cc26306e529d631b842e84732e7411c493f8d061cf2151c4d7231508e611c800b1f9210ec0e082a3069e1efc49f8a4d89ae4c2c2d389a5902e268e18786e4927f1d245c1837b046e09bc3af86790d06186c7f38c8b0c2e1b9c30747bf97120dec3df462f91562c6a151c43b0c5e2f8c5ed8d970b4e135c9858263103a205c450874107020a8c41d462f8e9210ec317893f13372b5c4abc4d70b4e4c2c40e881f102e20ec3ff88a1061a25266b4911f0e8124fe21d8a6717a64c2c7fe8a79102e186c23f88a11f621b4a317c7490876119425084ad0da6186c56c85a71ffa2eb42a7862e8f6f0dec3db49378cf24bca46bc3251f3122ae98593431f351b6627c8f9889b30dec47541c180161d2418286d9038211921b0c93723fd07061b081c123fd0a8e186836c8473002c15182391f9611a423384c5095a22aa11cc2a30472002c46b811506fa136449f92fb11bf10ec5bf8fff11be2dd249fcc8108763ffc63988df8aba3a6226cc8d706fa045421d84d9267220be41782370f123fc4418880b06621b8437190010b9d136626c8c9491af10ec5eb8b4706fe4cb2417cda716fd0a8e00581c706c20a8a26ccda7190108e611c81c7001613641b088d7173a1d241be811514f610ec41787891fe2237c93d826f046e098c33c875f0662186c18686d30daa0db4250838d1fdd237e21d837d0e5a424c3df482f8e920df408a843b105e09bc33c843b06fa1e343f18749202d20be41787be91af0df408a843b0f121e3440587e311ae19e432386df0a9e13fa46bc74914f61cb4945861b0da61b5425083011fde1b24234838d0dde00b4141836c905f2dec7ff8b730c7612123fed30b17051efe9968c848f6f08dc3af44d9838e002c232846701860304016802b037e136414183730dde185a26cc00b0547119425684a110a108e60e3800b0e5a08e426c8361054632a43a4843b12911ece37386eb0c1d0a8e396800b047213640e3836119520a8a3cad1230f2913660e38fc90876119423380c301821284256802d00560edc0df874910a23fcc7e5828307024a1c37b89a28473071c005843b0e9208e41b087b30b4e2f741bf84d92116191a26cc37f10b2205c26c47b3838e002c11c836105460dfc5ce8b428547002c21d878d10322e741514239838e3f241aa843b08ca119c06180c1094212b4016802b076e214414181bf1f960dcc1b886f7070208e2317c3bf173d13669858b4085474c2c5e9400b801618bc336866b0cde1cdc47082a309b2307c5478b6b00fe315c11b837b0f1615bc87382a689b318bc337866d11c2002c26c8a3889fb15bc3f887ff054e11dc32382f1096e136e33c86d689b3136c151837d0c5e002c3358737087613f43d9823709b208dc1be866d1842169c3c4826f12ae1a0c3878c1c8f670df4335866f0e6e10ec5b7900311ad13f61be8c5b0f1a1f8c6aa905c89b70d3c15144d980fe1e2c137875f0ade1fc433c861b15050a8e0058ad2846b098c6b4400b8c5e19b43e9866b0cde10ec470800b046a2a9c5358a5909fa2a1a11ac66d0cd619bc39b823525ca04541be82a3046e13643c5879f0f121f9c4028ff106621b8437185cf09fe186c2a087191f5630f226cc37d22790a8e1be8115069e451a11acc3117be2e1c03f811506fa46dc3cf8193100a42ac8798c72801710ec3df800b06f608d4475862f0cd619bc33688e105461efc005837b0e6e10ec3c587ff1aaa2a941a7900315550a8e11a87bf001618bc337866d11c21edc158807f022a0dec4c2843b0f161e7c8db856f0fe21e5c0c9847703be161441681ef01b20ed41318fe3134a118c46f82a3054a050c24992711c5d08d6317866f0cda238411a866d146d08d63df800b0c5e19b43358737087608d411b811506f649ec3c482631fe20cc4186927906d908d61bd843b0f161ffc6aa834f17ed002e3df862f0cde19b447084d9001618bc3378737069e400c52d407d953620f2005c4db127e0efc317866f0cda23843df84d90bd20ac43548355087604541be87fd00fa))) (q (ReplayFast.packedGroup 6 0x136403d92c309ca16141a78bf9032610ec2878509020e13843dbc8330f3e1e5c3fd8821126e076410489490f6e31dc5c94949987a159c50249378a824b2454344e180f613949618585069e1382419c541193a2acc49b85670f3228ac419902689c3139428486710a82143c0838bf903261e7c3cb882109c2077403c8d99092124de64e8ab30ace07641048a2a89c3488c55a42538ff61e5c61d8b910f6e2aca03dc4d90e5a3f241a7807b09c2119423380c3016e1284256802d00420e741d582530506026c33b9093129113861e884e08eaf3e743c486df09ba20c46398b75046e1742270c4d9069e01ec270850f0eae488c6474757820e10ec9118b93192a0dec11b87890f1a3fc440c90550661138621d86f509c2323c8f5834d1439138627186f509a63e741bd8b9316ea47ac2b889e503eb207440a8fea80f701ec1ee83ab08cd01ee7e4843b126e119423380c309261284256802d076a01ec6468c8f16fe4cbc618407b8506367c03d837b16ba2e4c99184bb24ce2e2a03dc78d1f0e20647bc807b265e1d5c9908c7880f71e7c3fd878d10322e4c4d68c3d097615c42ba84771e6e138403d807f03ea43226cfcb91193a0dec3ab8f9d09ba31ea49bc671126e32346478b7f24d230c61bd8c8717ef1e345a3c67f172d29ae2718756926f24dc2878509020e2d1c1bd8a6a968f158c5c94a6b8f1a20643c48ff10ce210ec2b886e3066208cc4cd8de6937f205440e49378ce229ec7e4870b0876134c37a86ff0e06139c2f285df08d2030c05b84a1095a24dc2488047012e3dfc912821f1faa0db430c819303c20e042bb8511102e1c744508c9d10b632624cdc3dd0a1e19c453d87010b720edc7e8846901ea03042508d9f037d136626c84fd15b913660ed913d08ca12b42508bdd09b1239e0ab853e89b3076c89e846707560e74010802d08ca12b425080b701863f2427e82b90136094c14188e709b225265c98c95187a08dc4cd8bf71e19239e89e84fd03b6119c23280c30056030400588e7037e3fcc1c08bf92191239e23383ab076a143c0958cdf070243241bd835113c9076e00584e50b0a064c96184fd0e161cb421d89490e8a3e9c47390930cd63e7c4df89f914d62d1c104837f03b526fe618834d137d30c61be84e50f3e1e5c3fd8c310f6e3c1c4f2820903b130c61be8c31140a043497e4f9f8ace23a2783c107021a414463bc56713c9252600584e50b0a064c96184fd0e1610ec7d386170cde25245358bb3168e0dfc78349498e16185c33792c312922fe61be837b14b1252627285850e16185c3378193258610ec1a78c3d156a3c1c5c948e78cde4892454c37b046e405a27ec00b09fa1d142b188e68f7f139491147578ab22fe227ec757227a119c1d583b7005a119425680c311523f2421d84fd17b62e145f490030f7e2f8c37b871317a23de440f88170ffe22844a444fd8eae44f423284ad09422f7427e4b9d9fe21b8419844fd8eae44f4454800b09fa119c1da83ab0a1e04ac01082b908ca030c1db84ad094202dc7e4843b173a337c1c0918f228231dc1bd8db3171d31de2d387890f161e343ff881920aa4ae411b8f04973b00b46198b89190a2e741bd87bf1f3e1c4c26e8c76a31f18c4840843289fb1d5c89e88a9231e119c0158465018206fc15c802d076e12b47e4843b222613f45ce518f86fa2ac61bd8a5a89fb1e3c3c5922f11361ffc95c84fd127e2ac28b7c19307021d048808574a28f1e3496091419b66322a5cecb85192522a63ab913d08ce0eac1da8021005a119425684a1069e29ec7e4800b08761e4c45492f50a1e15040958a4d173a2b6c31886d70f0e184a454c4650186119c01684ad09422f741db802b01823f2421d81bf1fe6444c1c08db3168a22a4534513da15a002a844c5a71aaa187c84451139fa21bdc30c87bf1fc60ba41b84d9f9b3e00bc1d58491221707842874fd186e63f441b74a5586fa0dec52a50ad8e16422e3368616a0bb1bdc1b750558dc615c2825c6e31e093c261c0837095571c041b6475780161c2c21d84e5258616140c986170cde19b43ab8aab14de2edc5a58e011e0d2aae3ab800b09ca1c2c30b866b0cde4b0c7848a5b15560dec11b85a720953c263ab800b0e16185c3378acd00161d5c784837d046e169c272904b8f120c3c78250178f123c167f8883106623c142e84f0986fa139438586170cda19ac337843b171230cc03f834d144e1594284878b077641523abc00b25860d3c519834f1e12002c38587570c2d3c2621d800b09ca16140c9870b0c2e19b41bf878b0e5e1fc43cc8ad10f6f0dfc78444fd86fa1e2c2d387b700fe08dc30d84fc9f4f002c27292c31f4e1612801c66b0b6618a42ef500184ea0b027ffc3bb22c13f2e38987049e0f1e7c03f87970ff63c1a7d3c66d07a2412c264850f008a1242784c07f1e0f11e40ee8f058776041c2874efd90aa20e42fb4e6189ca013c025850e9157207444e857503834ccc3a0400b8382002c58542b98cd63f2a005c00b0cda4cd415c400b8572002c7e484651156119a6d9c6831f5e35526b6c66b231d32a631d90ac85730ae4616c709153719ac30b493795360a0a428cb85177d1e4e335846508ce128425688511f950ae63a481c1001629ec7e4843b185a19b449b82b9069e314c62d8b6f0b4e0dec7d3879f0f6e09bc13188170c36) (q (ReplayFast.packedGroup 6 0x1504959432590660d3c61683250e3a31dc6478c2b0f1a1e7c25d8f8710424c842cd8c870a8218ac38792690e6e1c7a38ecc8d19221e347c3893f17223222192c325185a0c8c33884e11fc2123c25b80911332267433e899b067a1c724cdc9a11566266c2ef4a219f6e28824cec09109c219c44ce8c910e3b2acc38e8de703c21d524cccc8d191e26649348ab3190e2fe42ef4833869e0c946168c3506f6367c6ca88330cfa3b642218b6112822d5426e830f0e7a226c44e8871102a16a47f58b5b13ba1c3c8f5483396be2e5422187470f0a20ca6cac72d0ce236544138f872212424c5ca4d9f86f62b2261acc2d0f1a1e7c7c388211b2a30d43db893f0886442461f8b91186d30d63cf88210f1a20647c38789102a367c9908c35097640442cd854102f6142428886f5025628b45148e998c561c9261acc3d172230d26cfcc9d128231ec26e91170e82064c1c0836f0e063fac2848567145536563388fe1091e12dc2cd85410a12144437f870303c221346f34c8b8a92320692f873c98ef19f4639d0c70e79315e09585650a2130c639b8047056e0e625fdc67f0c423f725cbcb9710c92fe630d8f768d8b19ac384872d1fc2123c36285df0bce1bfc380910b10992e46315870f24d21cdc3904b6d8cd641fa559c6ff0b7216dc968850e954f19f42218f952152191c13183810dbe0dc40c98f8c952f177c80e85e6950f1d5c34e499b8c363f7238ec5110a1e1c7485049898e6e0e5a4a4c2db0725250627185590a1124de33f86210d6523861eb9002864b0c942558d1f0b26237e05f82031fe50c96191832480f701ec26c843b064a26b446f8b6d1db22d9246fc07b064a237c1bd84d908761edc62893230f164b3462648df80f60c941bd843b0f6e0d3c62947578ce24d22270c7090ce24892192c07b09b210ec9618fc9064a1d5c2708465095a4cbc4198b8516f920ce76c8b8517191d5e19292c300f613643ab834f17051d5e21d8ed9069e2e52192d2c31f9201ec26c843b06f60c942708465095a4cbc3db878b0f1a1ffc7c38d5522123222270c7090e5a19c41ee81d90e76177c38e931d0a12144424881e109c10c9626c807b25860dec21d878b0e5e1ffc3ae87cd0f6e0c9433e92bd0eae191c23385a30dc20ed41d5850f020e0cc4119828d0bc6186c35a47b78f1a20643c587ff0aea15c40c986df0c9a43241318f088eaf19c41ee843b069e2e148f18c8a8c5f152481b4325869e324211cc2250495076637f899a80f708e45fc807b1616076452c81150f12202c8798b75069e2e4c1a6856113c9076603d893704722c2c5fc832503b208dc3c48bf91fe2290c08a92f083b32a9c08a87890f3e202c3cb90f318e613ac2c2819303b208245128561069e3252192c4d900f624dc11c8b0b17f210ec19288328907041c0f2423989b224dc03d843b1292120c47083b5075636f42328833047212841bd8b8716ba12ec1df8f448473136449b807b087620cc3ab8239077e18ba241c07b126e2524396898906f62504543837b08761edc5c9909311be120c6ca4989931206cc43984510b0a1c0c1b78fd105ca00947f68cc6931310ec26c807b126e25244c48325265a2dfa192c2390f121e3411b88311032345c9858c87064a2a3e31991ee8efb15a43be475789b224dc3ab8a8f16fd1d5e21d82a30eae15042a78e9926712a3e7e4843b04722a3c11b84ad0d461a748d98fbb08d20e2c175861b076e32041b64a8f84721e243c68237106220647dd8d170ba24c2c30d8c870b464c541924989972220cc1bd81b30f1a16147c392dc929313646318b6b18ae0dec11b894910e62624546494988763f2462787890f1a1e7c4188f87103220844a485711ef2134c36f8c470b9e1cf438985350d5615042cd498993122a1e0d9887308a21614381836f1fda0e348a14a1d8c661df249bca1d17f22a5c1d583bb00f6136421d8c3108ce2a3c559843b17f224dc08a8bfb150d30c61e98a9691c323842334a97943a2fe403d84d9087617c46188a8f15660d3c543c7d317f210ec3c4879f10161fec543811518ee43cc54b8c3b16ea13ac98b4a97984a15841a68a04950f1e7c4108ab5150e1d1c25d8639090a2a5c63cc5430b3531de5c98c3d187712ec03f847695672fe45478b9126262acc61d807f0f121e7c405879721e6077c63d8209145615841a78c9c951f318c5b58c1f151e12ec03f92be9863136403d8a1d17f219c41a78c3118ee1cb48498ab5022a31e42d985e504661f2a63cc78d1f0e4d4a63bc72d21263272618c6710e5a3baa541c3b70bbd28762f889ad90e62a3433891a68be3136403d843b1f920d3c4d68465094212b44198a1d0c5e12ec541837b16fe2e4c26b930b265e0c3c7a88f6d103a2e2c2f8883a95071e3499c8f8710324cbc9859321190d28765b58a1d06f6431a419cb9106f620ca50ecc65265e25224d6c7090e5a19c439d843b0e8e2a0c6324949a6423172419cc63265a32323dbc37b16d64d0c5bf44e18dfe1c0c1da884d08ce19c42f242538e5a00bc18e928e80f701ec9618bf909ca16140c9870b09b210ec1a784e10f6e0eec1e886770f3e1fec129883f106630f249bca8724062aca419c74724491ede26c834f00f64b0c5fc84e50b0a064c21d850f0a12041c3db807b09ca143c08384e1069e4b0c5fc922317264bec64a44e187ae) (ReplayFast.packedGroup 6 0x6cc4d68586833f25240cf8ad68be324dc8ab9358833f25240cf8bed00f62edc22181d9178a25ac6c3930b0cd6482c5c2881f032606ac0d78be90fe216cc80189930f260eec1ed83c923fa4c0c23a821f22e63bbc2f88e22897b16cc8b7419f80f625240ec81c7186221440cf894f0886233c221854f09ae4c2c6d38ed91a56205c40d8963097212f445088290e821cf42ce868702e641b24a7c54f09ae2ed433e873d113620be404881b230d067e335874915a2110c4174119862a067c08c485183b22ea44a7844310a2268454f50db902e0e04450874098632f044af8bb309ae153c86d8beb0976166c5fd88291056209c5f28809103621f47c385b30c5a13fc939934519fe1d0408383bb03260e042f18c3103d1436e2a7866b0e92482c417819319fe207440d880b1052436c93950298cd640a2914c1112361482e31b866b23a33d1454b831d063e47f2892c7132279252603d834f12922c8a3ebc7d718530bac12c494983b225241bd8b6f18522d82786c3ff086d30a65c98443128e2d7c985866b0c6e1d245c2881f171e1fc48f1899307760f6c1e484751e1a12dc7ea86dd0da606ac34a8fee929330a43c68f870f3e205c67f81930e820e047f9894906e1431e221930a9853076486347dfa24a30a23a5c22118690f0e3a587df0785469e2d985e2a31f206c67f518789fe041c8bdc1e5032633fa8bbc6790c5a45be1ff87d6a28f19ac4c95125a30e1a0c2d49124a28319ac2f3513d87fe18524d0c66b0c6e400c4c983db07923c3477589a11faa45bc1b64d2b9a5615c288dc7f11019431e63290171841429e26b8f8c9e8b37ec42685e099ff135c2b94a878b7216dc78648c7879a179203dc07b1bf619c41e985e50eaa024402581e880f719c446381b30aee0c9403d90a68aef19c4010809107c2321a03dc8c7064a01ec1e985768be31c4c2c98527096618622bbc6710bca44a41258403863a0db203dc3d3118e01ec192c1af035606cc2dc85b71f7a0c94786407b871606ac0d987090ce2185c46385e5049640f4012802d190e022c0f080c5150e01ec20192f880f70e0430d81b30e1219c430b81d90986122421d8d1f0aee431c67f807a8aef10ec0d98f451a3e10ec0d981930be201ec1a78576a18f33fc54f4577a282135c2bb9147103e0dec3ff92b89bf71c042dc8fd082e305c46fd48c7918e06cc86388df0ce216541e9910b894a114424450c78ce2469c46a41db83b6237c0ed8e8f89561652463c3d3118d312662891171891268674789a0a1433bac1b65011804a08c413d80c49cab0794897818a9343404478648cb80b601640c648c78ce207643ab8e55190e4284048910b0ad61c5486389a10046016402f8141086212dc12585e50e023f440c98885118e232c46185432039442e3388e55190e42843ab8715218e268402c805b14f612240c78187084e07842ef87011fa1395601680210b6e3952863c671190e428404889a11e19002e00582d8a1431bfc38184f50bca06bc42641d987ae0762711c7091c461c7282ac8330b36110c41588151ef9407669591169f4f0d444f94f7d979a27e47b8c4dd1fd532462a08511025627c45e8854b13f9266e2d4867b0c9107660ec84e5258606cc284858911be12ac2ab85948d8b04dc19b41d983b21b142a085090dfe18e44cd87370bbd1b160ec86c50c36158c4cd89418a121cdc85046c583b225042b186391ee107664cc81d8864b164c92d41d9864a1b140ec8c91025604d409b8f7d0e020c747d3824b0bc53ed65e78bb517b247245f54fa79b0e27c430d8fb504960e044c485e49efb0c9436281d9192204dc0958d8713e23e9c2848f7d15ae2b444ce8adc9efb2f3c5da8f7d17b22fac26e844322ee22ac40a816b0a31405e22187b6a02302ec1414fb598de361a7d3cc9109a60c94362813703b22b7c56e8ad715a2110c88d49f18aaa15244f84c918a1e1c0c19b83250d8a14440ec854115be2b7456b8ad119222b527cfc2f107250ade15b839a9ea3037c1854d8797da2f6c5db84431b0d076636286711ea207642ef85e70e0216dc7cf41d98d8a13847a88fa70a121d5c09b81350ce2109c244849103b2078438a8de722f6092a7d3c6710dfe1c0c2738de71f3f21340f08c869ea319c419285110a1e150437f870309ce13a43ab8de70bbe2134643861b084e0244244843b14f622b47d1822106da0e047a2d229258e361a4aed12f030d255633e90368d8b163c192866b20061b1431b85df0dfe16e42db850f08ce048c09a8137005e3ef405d8955129a257c4ae86a70d06110c7b246c58cd61b140ec84d91bce0c5c1208249026e2134456850e9e6f3bac1b74f0d9dd600bc784c1af1fa13c1e5c1911716f13bae18e831f005d367e0f580dd031136562218ec8992312ec2218832990f482c2474c3585b60a0a5c8c26306e10c9619284e5258606cc2c484ab11be16545c892b497f3327461e8b9309760dec43b4b9187ba2ace1d584629283163c559894096bf110c3db8ed906f62e52559c3e3079e163c2718fb5067a15642858123005e2686384872d063a16e4382499d88863b624cdc5630c724aca4ccc4e3256920ce6958f78864b0f5c192471d8e26094a315c5a90d06449439f4325869e1cb4419832506f62dfc5c190930e8e2db43388b8116ae19f439e84bb11423f74410861b0b36)))) (q (q (ReplayFast.packedGroup 6 0x49442cd41f5818213420cfc1f50e2e067c15183d30ce229ec1518671269207d438b819f062e07648688777163e2f946318c5d141e188433f8555206d1dde33893490eee2c1433883170a9e2c8453e887b10f2214c7c3862b16391dde338934907a61dda3c9c4ed07ee0ee23bbcbe5161a3b6421d8489096e2fec58442a383ea1c5c0cf81d905462c7c5f28b0a85471c2454d81d903ea1c5c0cf82a3164219f4582877709762bda3bbc54f0be2322c18b89630e121cb448c8b11163a2a1c5f3416382c61672151c1d903ea1c5c151819e864b0c5c86842a397ca30720fac1f5054613843a38b34854707d4151819f135e257c0fa82a3033e0c5c64781d918ca30f464e84bb21a228b42a8882f1b810a8e0ec82a30c720c945eb8c4f062e1d1c242833718da18a60839106864b18e40ec82a3064a1d143358485067a2fe45e08bcd2416150c0c9918f0aed0c9631c81d905460c945d98bc117d612ec3a38a71090a27e45e6855120a90c9618b863903b20c943148c1f09761d1c24283350e4e311c426854103264072314c3170c72135c19a83370e4e2134083854103264652192d0190c72318c51584d70aa220bc3a38813090a3fac63d41f583ea2c8c151832515ad15de414889b0eed0c960ec8b05062e18e43a38485066e041c1cb838121be2c420fac1d903ea13842bb8747033e2c3c18b90d109c21d1c3a4867126920f4c0ec86291db219f421d8b970912123c25b84490d66186c54b85df0b6e0c942b588988c53326c517893f0aa222844d088211b3107d60ec81f5033e1e4c610898f088618a24afc63717f11e4e0fa819f0e12257c54d879292bf0c5c8688ed90886281c2a8882f113644223c9c31721a230fc517844326162074405847788ee46c20fac2a303b218e43a38a71090a27fc0fa858f153e2ea45dc89ef0f26257c2218149225e3b220fac72d09ae30945b681f4984b3b6422189ed1756442487d8fea83eb27ec5e781f51f6927fe3a38317066a1c9c426854103260e5c1c087411136227440d882f102a15d422189fe94f7132431b848914f62fe2314ced9170a319c3148bf8983b2bd44ce8b0c97f30c5c4b18a870cd6482c81485e1035e44825f3c7131f4a1c125f2c4d7062e153c5ab881d113a2dde67f874116e3064c1c092a496af202c5ab4b6388760eec24449a1927e2e1444d843b10122684244462998c218a4633482f89ae20ba5abc47709fd2a7e5d48bbb1782110c54f4b53862e277e426877492c704cc124833888ef041c19b42a383b20c8c23b8963054606cc63a8fd103ca007c0148a7102811f7e231802102820792151c1d9064611dc3a389630fbe0dec1518b6b090a29c45ba924f13c926b680a927285471f7c1bd82a303b20c8c23b874712c6121453889ad13be2d945b1844313cf13740fa8f78935b264c22184d71db24c2c40e8815135a279c7f58b76935b1cb45b6499396e2493c4f047df85460764191847712c61f7c3a384e10f1a1e3c3c488111052202c4c9895f16a626b46274b539326257c3c4880b0f1e20a43c688110e8e12142708b53135b26b439349938f1a20643a384850326264c6279117188d264e0c9878d103233fc3c788290f1a3e1c3a3848513262d4e6468c6d097631e2553c81d101649ca3efc2a303b20c8c23b874712c61e343c78f87103220443f18829090a1f7c4af8b53160a2a9c5f34b53a18e2d4c58847df83261f7c5ab8b5b888615d25abd1ed127e1c3c62647df8e8e12140c990a713262d4c8f686f70e1e1f7a5a9c54309aa1cf428b893f0cf219f41f3932f1911264e3a384850cd62c442a187768fbf18ac63542a383b20c8c23b89630e8e13843ef8c1f18562d741bd90c90f1a0e0440c8cff0326417415147df8e8e138424287df06f62d4c5aa924f14e227723efc74709c21f7c3c68f8723de44245f247df8e8e13844af819323de1f7c1bd8b5316ae33fc26b830f26362d6a3efc78d0fc6264c63a87de93271e7c40b878f1136264a5f3d01718a12f9649f8c3693ff30647b889fe935b15042428569135a2ed426b84ff02224b245154bb5988e3dc450749ad983e30949278a0493430eec93949938f6e33fc221893f18390a8e3c4880b09ae0a8c39b871f0a82120c27f42a385462a5a4b2c3db0bc5258e31c807a92bf19ac3a286351e8a1bdc390494f8c7219c41e98a96929b087c30a464f8e8a18d424242a38776193c15148cf87a6122203dc19f036601ec4678477129a2fbc5db84bb17da25ac33e9109113e3f743ae861b0d6e0bc45f891d0929b07640cf81b300f6233c23b8ad30a9e253c4af89552212186c45088210b3612ec0f281e7129a4744022896292bf257c5d984bb17f6166c5f288270c5a3e1c8e887410e6e43f24a7c1b31bf625944a7889d10fa1c6c1a8861b13f607940f3812723a2258e39b82b6929f2fac3a0893f0e7a0e044c98be688ef01ec0ec819f119e06cc1a7894f06f62dbc5c98b61172a12ec884889b11421fd4410859b0a8611dc5bc494f836637ec4a7878f1136258c88489a088ef079c27580790b1210ec23b49a18e8224fc1c08c9b0e7a264e1b8836f0cf23f8c38186f70c321f4c2c44963993a2fe4990854319321cf48bb8c7c929f319463b8c66919f06cc46749498956118a467cdfb0cd618dc8148f4507b60f24381831d063e3ef4231858890a3) (q (ReplayFast.packedGroup 6 0xe042d38a2b03660dcc7f1836f07023f444268baf03ca041c86f81e717a2121c88c4baf83660dcc117826306de0e347f6901108a21624376908b11de2fba5bbc3ff085d11de5c389ff062e43440ed8477191e28b42a88a2f100e209c8d881730b3928be7c3881916ed11de0ed8b87062e43443868baf0eea08cc426819319fe207440b88311016228474184772212281c8458a2e975f076c4ff8b22972f13b42de8fca971b0efc03e8e82971733fc8808740970f076c5874b6b913a1d02515c37b219123be33e910920b619221e0c623052d0a7e40c8cfe852f0f043c7878d0ebe219c3f186b5051a2f9a149c29f0c9a0a4c14b43c191de219c41b8853236a0a4c5f343bda21a2f9a0a5c14b0b4e2e4c647837b183d052e96f837b134a3c1a08ccbd117b625b44b48bed22e6135488b85a716d628ac4df881d077a0f040a5880b10760464879482fa03a20bc5154b7b8e363e4c8da4aa588862a925bac81110f12dae0a489be96cb205428c4b5d89ba26fe4df857296b3475443248afa39a140a14bc297115d2d5630d908496a713748a98740951b00a47844a1f812207aa4fac8311a2d27ce3a3872293cb0c3c4ee84d31e092776187883a83b7076c4edc747132749e41cb484f91361d023a1c6330909076e80481da864f02141ca41db8e8e01ec39681db064e1d0c427899307360e5c16f83810e82226c404881b13b60dec5c38b73222e3de40c9844316b22fac7f6830a93b72f2488b819303ca041c09590f31779264e396899306f60d344f1499397922f7c4fa84dd1fd6204c407881b114215c4884844317c22fac5d7484f97a60dec5bd4743864e1d1c5b686f509ca13cc72581b3129d0c9e3a3807b062e40645a98b7d066a0cdc0c981b3026e163c1cd839706ae0e0419387411136206c67f911718850c9e50c91df18d1076e3a3807b03b6163c427874313260c9c4f2839707021d0444d880910362a341bd8b5d16ea137418788710b4a2e2c38791eb200a2dac2a083bf24e50c9e19389db065227ca4edc747072e0e043a0889b1036214c4f989db167e472459d49db85262b442218d68864f169c5be89db06f6287c26c89dd064e2b0426e88711386204c7f549dd93ba2d54221824d1e1527761268ea91e16110c0a489dc943f2df45b249db96fa287c4ed84d913c32b444f08d94943f2df450f4b7fa1d61d025bed12f02b600a418f8fd09327076c42787430e8e1c1c396899313ca0e5c1cd83810e82226c40d8a8d06f62dd488b81931fda32ea546cbcd222e064c8078c4c93cb2a341bd834d13c92a363a38f7d101e228487e874093271cb45f581db109e1d0c2c7874700f60cf44c9839707360e0417889f306521d0444f875d15be19f454649f38e8e0e5c1c08741113620dc4f991b493271cb45f5899316cb2d9419489db93b619f456f49db8e7a226c44e8853102a2f9c1498b3f1ee2276a5b2ca1f06f609347548ac10292270a50fc24d1d5227864e2814915a9264e897815b02ba3fb4014831f017e030462a47438e8e0c5c80c8b53066a0cdc0c98233026e07841cb838113261d0c3a0889b1036445c67f8575088630624c9c7411136227440d881519fe2ed23a1c72d17d61d1c1cd82f1072e0e043a187411136206c67f8c488e873b6433e843b0e862e5c35b889b096e20dc7ff848a909f076c3968a1f16fe169c4c98b6517d62e3456b837b061e213c5be893f113621c4269834d183a27825c6c747072e0e043a0889b10122e34611cbc717762eb460dc54311612dfe5eb837b16fd264e3a3867d2212226c41b885317ce264c5c68b4105261e1468b8bd4971b0dec56149938e8e43f44c94b818736186c8fa4b6597b20dec5c049938e8e19f43a18b97113a20544c9839b05e22a3635a89f38c3629c24c9c9f306f6264c5b249f3978e2eec80589f2943f076c2c78747062e40645a98335066e07848978233020e04dc1cb839b07020bc41ab8b8d143e1d0444d8837151a3a0c5824a8d9846441c60d4a1f8e5a2fac5468a1e971b31b48838c4e951b169c33e8743172e226c35b883710a612dc8b08647077610ec24541db8e8e1c1c03d872d03662db45a9922509a61bfc38184e506e60dbc7e8838d004a2e3433b8a8d03b6111c05b9216971b0e341c08fe304c606cc5a9872d1fda2fac8a1845111aa30442579311171a31341bd874117160c3c44d85a510e131365e68bc1186f120c86f4b8d97f219f434192c506f62e32618c44311d51e06388855d0f0130ae119833491df169c35a828f053223bc5f34c258cfa49942ce4c1f9f36445a60ec12b0ace142a5fccfaf17cd2fae336907e97cf169c3244bb38e5a45e47e84a8d83662a342c34b6d836636f42c488df1d1d2a7e7dc9220953747c435c4a978f16169c8cf49df8366277a543c3d118ad26fe4df851894fb130c7d4489180be224253dc37b231528ae5538cfe88eb110c23a4a0fa2061e22406c2330ee908d622183bf24e64c0c40681930ffe08d41b9494f83ca079c022814090a30bac91c47df8bbe013c12541d989aa47a20cfc0b70b2901ee0cf81b3141e01ec4a78a0f033e0764428807b036637ec384872d14561c442b084eb0b161c142c4831f0fbd28ae3a381b311be165425585890dea18e43904a0f833e27fe0d98b529343437c5bc495f8ce21d4a417c3bb20651dde07f815a8547) (ReplayFast.packedGroup 6 0x2e145f4921b06cf19e432087490dde185c18f831d0e021bdc09a802f0802444c30783670d8e0e62510c9e90232002c18b831d061a1c0c0ed92c3036616242c589b5026a2884515894713f128ae2d388a8944325ac4fcc55725e927a608c85a700160c3438181db16da27e45bc8b8309ba21c441d8813103a3fac78389f713d127e60ed800b061a0c5c2d381190e062db44548bd117b61374438883b102620747f5911713fa27de0c9900e936b143c0f48481136927be389870513db16f494642d98cda0f4416c4483868e120a4d0c1b306dd1ede1e5850e88ef43ec28c414b8d8a0462005c00b069e052a005c14b08ee002c2a485550a9e1edc5e689f91f6e2f023dbc7b7029611dc00585550a9e150454681db105e1c747db8ad2878319f41e0471d93de22f438584e31d2e32b4284813513da0eec1e3844321121c744fb482f8a9215042b688df13e232442c7812b150e0f1c1ec81eb1756119c83784431ec23d7a005c47700162b720e0c87b10f2206c7c381c10ae508d65a4908b1675002e2d387b7029611dc005823502563edc0f2819325ae1116222833f979e137419f89a10e8111168568ad1105e2b5211ac14b08ee2792005c7b7029611dc00589e525ae15b45158ad3120e240c4ab8235088a2b448458a210cda1d246d28adb072e157c979929f1bb528ae96b8ade944321ec43c888310363e1c4108cff0e8216742cd81ef070e27ee06c8d5093cb0d444e249df86a227ea005c47702961edc2d3800b137e08d456849bf97722ea4417c4dd1549002e3db856d0b1e052c23b882f0e92422c3368ddb00160eec2108ad324e626964048576905f4b5c2d38bc3179e255c26b833f0e8210ec1c0836f0326262441749a1868626fa3dbc14b08ee1edc1a7834715ad1ede0a584770f6e120c3fec34f15ad1ede0a584770ffa163c1a78bd70b4e2eec5e384d50f6e2684897833f0e82442439e893f07022f6433c8bd506da3f8c4d2908b1aee0d2c68649a597ae169c5dd8bc709aa2eb461183bf0c62201c8e9861310220f9c762433f913622744388815067d26865dd8bc706de0e0461b47fd829611dc0d9836f069e06cc5b684d303b61ff446fc54922e62ee23fec38103ca041c3a0889b101213fc56947b78a92153c62046d9a3ce21e20a5c47703b604643db814b0e16138c36c88df0326268411b837b0f121e7c40b87fd0ae526865c985a71342098c1b683810e82226c40d8575088632b45b049a191de2e548568b6108863e2c2ba48df86de0dcc5d9838104c61c4c3a090c911360dec4298b93171e1a0c5f346d98e16138c5f689a10326237c131836d07021d0444d881b0aea110c36c48df97da169c47788df17de2164856881716b62eda4d0cbed06de0dcc5d9838104c61c4c9928bf88db332b45db414b8f6e04640ed84771342064c4d2814b18fa1b645bc49a597a22d4c88b8381103e0db43ff826311bd26861b783730702098c3a0889b113a214c3c788df06f62e4c5bc85a711d713744ee48df97da169c32688ef0886237c5f7414b8ada13740a548dfa15a2eda3fec6df20951ede08c81db08ee1edc1a38a2117b50d1e0d9884d1fa20dcc7f183468f6f04640ed847709062e0c6478bdb0db308dc1bd85a713ca1e22241c4e516d911de3628119090611da320c5571d2d121e7db8c7c8907277c5f290d106a2273a23bc11921a20a4e1a889ca843330ac5bd411983b601ec08c8b8918b632541498703061a1bbc3808317063a2f8c1bd878f113611dc64284d70f6e08646394477992a06cc2c4893f22121cf46498c970cf2422c3e99112852701ec0ed811918b632545c48293190a135c23b8be306f61e243db8c730c82277223bcc9521a2289c51788072362041c19c884d032633fc5c58817070222846bf91090442325c141874918e10a4e08c81db00f62e240d989ff06de2f8c1c08a2a823311dc0ed8b8702322d2c5c985a705261c0c37786f70e02120c5c184d713ba207444e87fd2212110c5ca908b16c1120e0ed8b930b4e06cc5b68dbd0b12237c2c5843b170a2e3c2418ff306e20b9c1318fe311de18645ca908b0fa5120e4a3838107161d04062889b1fda1fd45b081e7077e01e423c429383b60a4c5c184d70906064c4d28cfe89070dbc1c0830f069346443a0429383b606cc1b78373109a3f441c08fe305260d1e0d98373045e00b41b7838d22c613ac2c5858920223fb423142938906268208ccb8708ee0464377830d0e06076c149837b046e1cbc3c687cd10320cc40838347069245ec6474349846e0dec3c587e70e5e1f3419884f90b4e3e621a3c23706f61cbc3e68331020e4972149c1db17da169c1498bdb09ae20ec40e889d0ae244242218bef21162eda149c1db17da169c0d98b6d1b7a162446f858b08760d1c5db83bf052623aa1a3c96b1fda422c0628bef07162e444774119970e11dc0ed848702322fb4647837b0f1e1e3444d8819038233fa08cc5a702320dec11b872f0f161f343f3830f0db20cc208cc5a703b601ec0e38bdb09ae2ed40c98cff02322e2c40e881f102e0e0441d87ff11420db41a383490c56442439e82631fc62fa45f786791b2e110c5db908b0dd633f46bb852f25f12ed62d3836f06e60e041318d9711de2fe42218bef0cf24c945db8749175f19b4979448783660dbc1c0848714562fb2243c1b306de))) (q (ReplayFast.packedGroup 6 0x41c0c34dbd89aa145a6d3c3431e25369619e892c9b2f0f5c8144d9586860d047594d8b80b601640c74d87a3261c6a6bbc83710a643dc6a5cbe70466098c15e4d238cde1d2418286d49a1b20247654d0b8ce649ac2f24d0199fa09e45554cfd8cd2362a4c7c3d723c5260e28989830a86263a668c2030c2e0e3a0a6c2cd0299308e3318c22998f02546844cbb8cea342a649c6711bcd313e333921490db19cc62747698be621b4923401582d21da47e08845002a00146914c9180824082646c3ff0abe10da644c30305fa031263dc54d0e3531e618d833698eb44d43694c7185860b0417e828898db272c1a98ad298d702249754c69809201340f14c638dea1bdc0824c419dd600bc08d81af09de3102630c0dd013531562db83cf0bbd25764ae81e298a7135c2814c5182a6063a627c5b9047e1782626c1eb03ce03d48a44141809a0502624c02f035e3cda621c4ed077131060a88104971309245c44aa7954e4c2a150c265054130de025824a98570f3c273850e98471a3c32d4c1f8e264c1a60ec66b1ca13066101836e97d306bc09081e88ee743943b9482d836220b25f0c73b205e079a15cc2b908c52f7e16d82e10cb52dae2da85e116d62f5e02785de97ab088414347df8e02088c3ef4bd383f203ec0ab41c583f607125e6c0291a952f1e1d5802e97870c14161453f896214fa5e0c64304d12ef6014906b21e92eee1da84609773016c0ff80ff1afa057a5dac703066d255e381870112ad2eb617686a6975311542444b9189e606c45c889490b112e462c1858508c606c47de4b6982962da46294b8f835a16125c4cfa316ce2e225c1c66b050e2e0c6b84b8982420cda5c3d1bd0bc12e0e32f869305012df62f087010b6e16e419c8b6d824200ba5b5c5b50cbe44a42f04b6786320c6c0174b5f8e360e047c44b498d4e1b5a59dc2eb04b52a960d88588951b482419c8319005d293608d81e2835306a40f14a2f9efe00bc091850a9457025424649b382520cea07bc0f701f21c124c0c08903cd20b6279858489c316d433482790cb6197c25686790e121ca451084e10dee2a3451781b3105a28ac1b890930c2e304465092550c3626042a08a4c9303260488e89b2945f28bc546c70904f216d4334865f0cb612b451084e10dee342c8ff845721163bac2c8862d24a9293651086790e1206cc41683710c2e304465092550c3640da517c2790b6a19a432f865b095a28842308027145a0dc40d580c505fa0e4a516c38b198d28ae51081b3105a0dc47978c10944f16445f9839289c30dcc1b681ab03660e2c062802708c213841c891fe9443022418182be9433011c04d4a0b8cfa3f724ffc4d7232d27e66ba8d7e93ef0d344ec49e98a76334429a49e1a25e07924dfc263137d277e0d98588937f10ec32649b5846e2b324d7c6f72009255e1dc8eea929f169c3234947869e2b72498c35113a9234e26a8b10917b327c36287ab87021eaa38ec87b11363e8438d46c58cfa456438d448789ba3fa2241c837264d111623b873c867f13748a9873c8297135c26e8c4a8233187433d829680f748b47c6400b80f6002c593800b00f6052c08c83170469052e19f807b0296046400584451f6e076a222c33f00f6052c08c800b03b604ac1a3c5651ca90cfe362814a856f088480d414b8232002c03d814b0469076e1a78a4c8297076c1a3814a83b7002c03d811903b608d61a78ad883b7076c0a5c07b00160464868814b06a22f9450541db80f6002c08c81db03662db41b784d3070227fc11a90c906f62d9c9778b6a846b2ef461b8bc883b7153c2a48c4282970d4450c411980f6002c0ed8b8902962f8c1bd8119056e1c0c11a800b00f6076c08c8b6d1f6e0d3451342b78016076c03d8b8902962f8c1bd8119090608d664290170f1e30cc44d90ad2212325a0a5c3170295002e005831f063a1c0c0ed8235067e0adc2a0850b0a1204ac09a84450aaa0f1c4698eea888b26bc86642b7856e0d3c15b833f046a002c186870303b62e4c1bd90c911521e241a1834d0dbe20545168519090d0d9e09591c2867f04641a782b780160c5c56e8235888a0cfc11a82b706ce002c18b831f1f6e3e9c7db84f706a2155c38e423586ce002c18b882f056e0cfc1b3800b062e0c7438086f70dde0c3445e8b41167a255c96b8443046922f62d38ad715a6135c438887b1b4a1c6c30d88bd0e920e6c56d8787227922f61e08ade856f0cfc1b3800b056e0d3c38191630b1606cc2c489b5026a3edc18b831d06a222f44fc42b786ce0d3c15b48df8e9224c215bc00b062e0adc55c482f8a9e2b4a15bc00b063e0c5c1b381b30dde253c0f2812703ce0f0456f908b0e920adc30b433f867e11161a78366867f002c18b870316da237c1b3858f0b4e076c56b882f25ae0cfc85684fd088a2df44f04445825607940c98444867f0cfc4fb89de91bf002c3818b6d06ce0c5c377830d03b6237c4df8b4125ae251c8458b48937f169c4f483c1128e422c51049478b4e26fc26b895710e2110c409889b128e2eaa510c33f17862f3c0c984d703ca1b9408392e293d3169c5dd8bc7078213545ec86e52116201461149479a021d021b3ca2f144227a408c85a700160c3438181db1456251c5c18cad16c22d7c2218b8524360d9c5c74a2f80160c5c0ed8a2117b625ac4f481190b4e32b46c38bb70886) (q (ReplayFast.packedGroup 6 0x28b46f290d50da617440c1853e9a430e0430d8c6e99870efc9104bc99946041c0c8855f22e525466518081020e25445e481910a46061a5e4c735072e0b7c07180590dd61ce43868bc90306335c60884ab1bc219646e28cc31ab236243218adc9987350c083870d03ca34840e48a329793041c2af818a92a3328c04081070e6a0e5c4a88bc9030d254610183810e1a0204083912f03ca298c6618c6f01be25425e4c2030702038c63789518e1a254439a87390c362f22651c0811a8e458c0ba817306a6350c6518d35231d2f267d98bc89a6b0d5c694842d1a921c2438684231a6a172c56c51638e1a27141a78d479a8e458a8c7c7350735351e39a817502e6328c6a3832d1a52461e1ab839a9a8f041c383870b0e1a2f140878d4714dd45ee176865aa2f312b45f94a078976281a8bbc4530cb114fe05e86e70dda304429f4bc98e121c345e48623179d45ce3868ad4a2c71c1c4ec515da0323ee28abc7070e162c3c1a7870b0e1a2b4a8aac3fb0a7536be66a86109aa7357c3678d529b5309c41b64c6d895612cc32c408198da15040838081032101ae03583f098b711ec90985d289f70acc126408198da02042a081070e6a01640c584fb00da45541cd839705be1bac373870b0e721c343768cd707f614d460884ab0cb22b4c195832d069e316a27dc4fb010236a420f842b1b5d36a6040915d22ae10942cc8da8a2bb35242128d34a2af16646ea4c6d82ee31b26a3c1eb0892328a636c70713b231b438689c498db1c2c3868c6d010213ec6a3870913a1351e1968d46a0cb41942e64d4786563eea62dc7070e16316c63243eb819e0fac2378d46a24716948d04c5b8e121c1c385875f18b5174639a87390da6448c2e886e70dda3ecc06284b10a69367e06087350e7212947d947f79526044453745d18dce1bb402d805f0a7514e639a8739098e1b4c25884368103150404084fb22ae4552040c707010245542a78b18810315048ab854f0a82455c30d81070e121c1c3868ae1165624b4088811513b2291c6cf90731662169429c85d1010201e40f545d18dce1cd439c86ed016e0fec2638fb30a690206383892d0e122cac3868ae10e6a1ce40409123096e1324580847b0fee20c42e88233046e2b3417f86d505ce0af2040c7350e7202040629159899e1b726cfc7070a82455c3868ae1022a291c08889d90c36041c37586e70dda0ffc29d85350c1e18540a991588a731b9c37681530a72367c29d46978d2e1b528acc4b305d645640f580e101ba10da6cfcd9f0e6a1ce40c481e5082607f47d9515980b603128abc61b0e121bac37387350e0e1c2c39c86ed12222c1c58786230c3e2c3458483ff0a76183c29a820109661a5c06284cf0dba038c21b51558e162c0a817c0db205d454e1c183792309431685490c5236945262dd865aa27b09e413f824ea26b3ef495686d4a2430bc46a5511b8e161cea889c589221b4a442c142a186ee0a82881c61921fb40ac68950fb84ea0dca876c045013d43ae18c8334a1cb19cc122914ea19b19cc16150c78ce6178284cc3dd0a112a6e54d85d2a11b116446a5089896612ac6974c1983fa3062842c4eb177541be06986b120390bce179915e98c31c2c96a447788ee1d0201ec03d18c13dde023906e9e9f01342844f4d87060c4c1ae46498cfa1922791c4b320d5308e2dd8c229e4319c42f34f1d8c3a3dda746c68f1a5d39360e981c91c993a2e22a83b89a270ba412c4943893e250a662ccc51e423d342f98f66998b331478e85eb1e4533162f785ed1e9d330e6628d1303a6330a662c1cf03923312744ce891c713a1e7438e2e9d133a340e58e889d0f3a1c0e58e8a842338dc7178e39093e08441cf8768a0e741b45958b370c3a2cc24dacb2b136a2b82836d06d16521884592506d8c3e188c597506b85da1a8a704c16b02f205ec704505d805204ea67ac1fb06d233d282dc4ab247541562b681be85e74574179504d8746126c1f6504b81fe057a559c4a1156540ce0fe81bc82bb08040ae502f859a41340a6444f84260a34227501d858e0be26d3c3451b4d406e0208251049619cc2ef5019844e0b8c12c4fc781e642640ab403f807e3f1a80bc4a90762101280acd4f07da4046008801710bd3e9e7d385890b0a178c805c3ab12913ffe24c859a9ca319947284ff3872a3fb639b82bc9fd719bc15e4fe988b216227e0c0f302b53ef6175825e864f28b41938d7e9f731c4c1ff8618898312542604fb596ce00bc08e83369f5f13542a28d869f5304c42b2850c9f4f1bfc2c28589076e25227d0c72b20fd3e4e25584609f1b1ca43339092890719f424191b49f170e0443391f69f131bdc19a47ab8f5642a27bed0ed0682345a7b8c5bb0c213d86277853a9a2f216c8628d169ebf183421a4f4586f21e3a797c34f15b5352e2d387e70ffe352c2e74f138e563762784d3290c8d3c1e23f908c9e0b20a444d859b0d561cf2002c543107e446c765400180e600040029072865f20dc404878f0ba60cbc2814eef84fa09c4005419781b6065a764c05122a93b1610f8258807711b401d4eb381ca016410181a087d7126c1d183ea845f0a14140822f0cb13aa632a91b29cab0384250847f013200842304e518b6a196a725c3d70ce6478a711c5bb19f937ee24f82110ed1369621d8658920b24141a78da49bcf15940c44dc1a1e6) (ReplayFast.packedGroup 6 0xd0c71a40d39bda38d416580d101a638b401a82f305160a3471882270ef209841418e390bd219546a08e3a99ef0aa418542f98d5a0be223ec4071c6d034e88a83928147017c062914305d20b7c7188e2f1c6601d410a847d01a6028c9254bb9895e39023eac2031c8108ae2588404802b0b4c72282c71c6608ac00a40a5814a17a47de460783fe057a052c0a50c0e38cc88a8cf71c59181e1d180ad07da1fb43b680a5197e32f41638d410efe38c4018822704c2182c303816d1c4e34645dc87d4912700d4559876320ea1e8472285eb20761f6e71d84ab1c811e862598e408ea30e8c1f6451d8686389a1d0c40f1c7900ee1d0803a88fb17bc2f68e391126391217bc2e31c6201d416e8e3305d6391402982c5018602fc06d84990d5e1d4489387db20fa1a343218e3b1c82165c2b6857f1c5203b41ad81a684af0b7416f823b9c5e0d2c71a422b80ea183471c80570bfa390c06380b7016602d41158ded01ca436471e8e2b1c66125c35882c7051a3acc17b422b842608cc3068e390bfa390c2f480c7016e00d40338d410ec61d943b58e3b0f5e08ac3d087c71c660b1c146913b04760bd431f8d470d620eac71e847d08c508ae0738e3d016e02cc01a85e9045638e428e8d3a845738ac0738e3d006a2acc2f482330ec61dac84187b1045638bc30686031c8a390c35586250b32351c2048e3e8457084c1678256802b039c71e80b5068a38bc00a919f04b500561a28e2f016a005471c822b04b5005671580e31bda039c71e80c7016e02cc00a851d8a261654720422b81ce38f471583451c5e08a4115802d016e32fc65e84050a3a340a8cfccbf197a125424b8e3b1c7239047019016a32f05840b4919582ae389a8c9c2c7051a0bca8c8c52f1c81460e101865522d716242cb5133868a38ba86cc05901c6031285ec1f30596209282dc07505a242da759c1f103de39047138e2901f616646a8ce3f030644ca682c42d1a07166471f4cfb9c66036c16686af04c20bd41468e3099ef00d46a04417882638f420b8e3f182716647154c039c6238b471982bb051a2b12559c0d500cd1ed63d88cf6851f210c81d828f1c761ed4720484980ea42f2313c42b1c861ab42f9849f085238fc38c8627109241d48418ab2829b300c3e2814c980717cc24f90b121b22ace1f68017802e491a42fc0db05ae250a3e4ce37050b11f455940a3814617b471287ad0fb6001c31f86431c761f247e440078d5a0b2460984991c7a39041428007042a38c41728eb31a0637b2142c6ad0bda0b248b58256801f1ab42f682c910be01d4039800f1c6238a4601825706d20b9414587ad050a1f6c31f868c90bf0b2402a885f21fe0bdc10782150f760a2c718868d225a3f9431f83651fa11f26326857f1c811e6e71e85e9059233ac03082f1197e32f43cd8497093238e47228e4100be03a46088e350696389c10087c899d7000c0078cea8f930ffc3e447f3868a389a3e4c15f246a03f430247c38696389a3dacd1f0c9b38a42bdc1ef1c550e9e80c8e30851f0e8c71d839f1c6e00441ce81971c860b3435780db092e015c3a890ff1aa21f6c3da846b051e1a342f485f31c5e390482d857b19f638b489d82611c610a3e1d1839f074e004406d849700ae11e43f987f10fc61e2c326828f05ed065e0a682cd092e1f143e087c921621f743e191391a0a065c1ce83a30c7e11ac71d89491c81340e6818066a2e7085420c92471c7140ae35586ad1c7a38cc16f8204811302240f54ea382560512709c04b027914961bb831323051476292851d0e09380e293852d205505f60be8e1302da3a8a0bec17d1c05456e0a9818c9d2b456c749486390c63a542388e3c90c711cc2368e3a9003035443184c08c8b013c1f2444b819219120a1c46d0982190c40081950895013602681429a9b17bc6a644c188da1302133c7090e16007c1335163938a272c08a89b6a27b06e49524f718d1e3dc275ed2ad2032308a6cacd951d7941fe3808653250d41c61d5865ea067138c7e54fb3880e177a790c3d31a693c661e98f208b4312ec2d04e8989aa151427f4e5987ae26626f0c0db089d373e7a2889a8c1f1bdc380860e996332c432e41cf839e395a6e2c74920ed362672c8e889a931d1478c4d479c5a172c71b4d45a1620fb2476c67111d9350e2b190a49a6b19c42ef4d218cde41fa684c4dd0886277442a864699b3047c0a8855b0319328e1ee926b19252fb601584f117c71624819858295432a849104bdba4460f442738c8697a304ac7fc4bc9971609d48504b8b805e06ec79b496d87961154684496b8b6a00ac13c831f19fa303c1b984ad037611824b4c67307c633624a8c2791db61a1e160853f81be026227dc5b9047e324a18ac7751fae012c89e408186fe1e3a000c001069e1cd41cd9157000204541968ca30102041c3838b190e0e291c0f580ef0abe3582077c7090e1a13ea000cca301021c1c386853f17a2157c3868707020e463c4b4896d0e162f143848be312d61bac39a87391b9e350c0c8818b1a8a036407181530a5e36e424b839707020b7c66b8c1120a612ac2c58de10e820d546e2865917b6226c1d18bed09ae2e2c2d3868710e203bc0e481ef00020c54838453f8e6a0e6c651808112a22f248b986e70dda14fc0a98dc28a7f1cd41cb8d210e6a0e5c07180590e121c1c39c870d20a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x406481e81f11c6638c471a8d1920b5084e33c857b082e184c0d28e3d083e469c80c857b1c86069471e841f1a8e38b420b8e39093e38dc1cf83ed0fca42fc07287d51c62300c1098cd505ba12842638e3b06160a2c3d141a5982638fc20b8e390af6390c0cb8e330d56449c2118e37075242c47208803034a130471d457b8856341471e45339c56003c2cc8d511c8114be2fe8fbc8753125c4ba414d9c7238bc0a6838484b738cc3588d19096212a47228e3b04b6087c1138e2d111a38c20a1d2ad095e32fc65e8e3302861014701825c8287449c016839d07520ec471b8e3b092a098459d8e311c8a1abc0a1452390fe1f121f9d1931c610bce68c800f0faa435c3bf816102ae05ba12bc4b71a321e6a075ce37006e03ac4008e3b202e390429787f283df16d42f241959c861aec25382571c5e07bc0ca42579c86109c2158191001e1f541a2919483df02d42fe86a4832b1f54175922681db346471991271c7a1f5403080a71c4e390407681a2814f37b468c8e33224e38f4053800f0faa0b8416e82db1c8a38bc71885ed1c4a1eb43f681ef1c7244e46f48195073e144c0b08e3702b2106c0b741ef9bda346471982dd1c5e0b8472285ed05b638c471290830ec6449c71e81ef04760584034803708f908ee00787d5232205620f7ce271a32095c71941a7a17a38aa003c4071c6e00dc2088e430946017c3ea80c5040a29f40638e330fa6019c71586ad0c7e1d8c3b587dd0f8e001c42b8e3481a7034c720419d81ce0672069c0ed0faa034c17081a281db017489940d39c5638cc1a28e2f01da37b40d380d281db38ac6f683451c5e124c3ea81a7018a03b468f8e3b093638e430684cf17e503b63ea81a701da38a40f78355071d07be05584930b2a4a7c289856d212a21120d3c2eb05da08ea082c5f3002f353c80883f2801f003c71391330052344c00b8e3481a705a406940ff8f8e4072075c6a90d5e328472240af83e238aa00bc51d001f005c0078e4505d638bc176907c801f005c0078e3305ba38bc011c2df20f9003e00b800f1c5e0ba47cf400f9c82003c24c82f3093e351471e8e3f1c7217a42038413082238dc6f68e430d5a34cc3da876a801f015468c80af002e03ec714807301fe03f4082802b21fe418483e8d19018602d4172800f1c62390c10a9173248e37b40118e38815f03ec32640238faa32fc65e80a30a5e390c2fc8404802f38ac2bd8e390b2e391401187d5002e031405784991c8238f42978a7d099e4442057c0fb1c5207bc2bd8e3919a238ec07e80af0bd234f480b40af8a4638bc02a80fb1c5201cc08280230faa005c06280c721fe1eec05787910af638e46688e3b0b2e39146798e3501fe03f4075802b197e32f44248e31071e0d540d3856d08d218fc32b868d0e0a40ac2998e430bfe10122bdc5971c8a008c3ea8017018a031c2918e2f01f638a408285f3093e15ea668c0fb01fa334471c8d3b1a7b3f3c7204d3b88761f5400b80fb01fe45ac7204cd18b2e39142918e2f0be634ea2cbc7d519e638d407d80ff01fa32fc65e8cd10b2e41fc3824597802e1f5407d80fd19e638d466892871c8214c42cb4cd1802e33cc71a80ff01fa03ec0158cbf197a2eb435185e90c0a38e469d8e3b1b1a34f46684d3b80461f5400b80c5018e148c71780fb1c52041424d857b8af64052252cbb91c71005e25280168ea334ec6f644a5a24e129200bc0fb1c5215ec24985231c5e015407d8e2900e6041487f90b720c242c43d08e450ea212a471c85f3002e124c1f6475181f638a403981050926148c71780550f42391485b90b11c7639042578e390be61d426c6c58508d1129671e84a51c81351607e80fb093e12747208e391c763f3c80b4cf38a4617ee1a08e2e820b0b1401482590209148e0148258820b0b1401180290faa38bc16b82c9059e39147198e310a46041414182ff0d45041671782cf1c620b5471a85fb06d200ac011801d1dd6148c16b8e4500521f5465f8cbd0ca639042cb84ef261214c40824597a30613cc2cb45fb9c5e0b2471987d5058a148c16a8e35004603141678e3100520c0c7f245239c5e0b5c1c2c7a11c8909ae16d8d8c834b38dc71c839f092e015c89387d5095606947228e2b04d6016407190d919aa021416f8e2f1c6238d42f981f31a8a416a135c1a51c8a38ac71c8e371bda09ac2f485f305a74ab4717426b892e449c0bc8d2c834b12ac71c8e37096e1f5417090d9086610c471586bd0faa12ac17090d91bda125c89381a50bd234b40b081691c4e148c0ae41a5806e125c89392a1194238c471a807503e60b44764419d85c2438a0cac7ad21061fb43b183ed001201a2032c2dd06160a2c33c85fb07ce32fc65e84ab04d238ec81d87e5217e06548c4860119e638c41698643034a01941358355070a067471a8e290afa440a679c4ab1c7640ec3f6876d224e0aa46798e2ca313098412d8bc19c62083c3d1c2d3178109a689387d50bd234146f6919f1c5e0b748c48261244e096c1858e2d1c6212cc255820f051600d47228e3b05a6190c3d18268a33f1f542f98e4509660b84062913b80b61fca682cd051c55449e06c8e2aa0fb0d0471a4eb3882238e26c6c2a91b1934ee0688e2a9a33035c7154d039c86391417cc2cd05f11f5668187d51c69340e1c08e4104020b2c71342f3893e12641d08e388597) (q (ReplayFast.packedGroup 6 0x38bc02e8e3d002e008c16480111bda346492440178be6019a004c06500b6005c24d80091c75005e02e8e3d004600c471782c91a32005c08280678bde0654722400980ba38f43ea909700ba38f401180311c5e0b240088ded1a32250c722819505ce17bc7188e250f5a420c3f6876307de0024698406580621fcc717405d87ce008c0188e2f059200446f68d190faa217c0a684971c8a017471882e7018a016c71380af114e014441287590ec605243bf405d806238bc0088ded0046217c72283e7029a017471a82ed00ca02bc66b8e2680cb00c47178075092e00446f6802305923464028800f0faa20943ac87630a261dfc0b0814902b2389a02ec5fb006301741758e450046019471e82e31c620ba471a82c51a3200446f6800f0faa019c71680311c7239040a185e907fe057c71381f705ed00c601885e9255100c60cb80311c85019602e802305c638c403a82e91c6a0bac72282c51a3200446f680650d5a390c208841d1c7238dc24f80371d9202160f98e2a80cb0b8c71882e91c6a346403280850f824072042c0751a3200446f68051034d01961758e4505c638c40088ded1a32127c71c840700c9019e01a828d0fdd019671b8d3301fe1daa02ec0651c7a01743ea81a11c81019602e802305e21f540328e43018a019c12d8e39032e0e12033ce4300ce0ff471c40678bd200446f680230d6234640cb8e45095a1a6471d903b0fd61f1c83782fb1c620a2c7f140658046019471c80670bd217f472282cd00631abc0428d19002237b45598031001200dc01a88431c6e38b43f585db043e1f1c127828b05e902160088ded0ec641d4147406780460bc40088ded0faa45d4716803515661dac3e38cfb070a489a032c60302863902011ce3300ce390c03280231c5e180c95640239c66019402f87d5010a008c06240859c662ee40324069806a2aca032c0671c8638e403281951c8a055c717841d1c6e0e7c24f87691bf60854716826b1c6101960328e3900d21f5471e80ed1c7607c47188085002237b481d87ed0eda449c442877e83e338e403480111bda38f40768e3b20761fac83081571c4a38ba0abc0650faa3352076ce3d02ae01943ea8cd51c5e38e403480ed1c8a07c47548e3083e3125c0088ded224e0b3c92441a585b633da0abc0650faa33547178e3d1c72019c72186bd1c8a03b616b80111bda449c4a140a7a0324454160406580d238e40088ded014e38f48938065095a0692032c7db092638e403480111bda029c71e912713221e9472292471c5e019c7218cbf197a10ec25a80650d9a1b1c39d40a780ce01a40618e43002237b40ca86cf094239141858e3b014e00dc20e8e36814f0a2c0768e2f014e38b41358e310c861e9a076c0ed0ec61ebc3c39019178103b60088ded250a38aa053c3a31bf501a60348e2f00ce390c3ea80a70d7a0c0472285f301d9029e0348e2f014e008c18540a78faa0bf405380ed9c72017c72084af0189029e03380691c5e029c71e8e4304d23902053ce43032a39142f98eb280d317a4956406780ce17a416980670faa17b42f78e451c720b84448406780ce017489d8e2e80cf084c722861b002237b43ea806700d238bc3098417010a031471880a705be389471a90830ec61dfc0b0823b0f8501a603382131c8a00446f6800f0faa33541fe8e3903e238f42508e3b074644e43f6876d222a38b401a84a500d203b40b0815683e3449c25281f080cf019c16944a5802237b401a8d411c7612844498e3c80cf084c72280111bda1f5416b8417010a031471880a71c4a420c3b180671c72127c9244067802237b43bf806702c200dc11d8e37081205ba20bc2d7002237b424984172492129220bc0110ea1084e0088ded0faa06741708e3d042603120d2ce3b20761fb43b681a4842712b471d84b11c7240ec3f6876d224e06920f8d1151c5906960088ded001e1f543bf91971c55004600881a50bf238ca0d2c011042617a420b8e39034a391402c800f0faa07c471e84a7083e031471b82eb05ce0bb41cf8e2f1c6238d471287ad06961fb471383ef0983144c0af41f180220694722857b1c8601643ea86b10c4e0bac260401181ca38f400885331c4d004610985971c5e039471e80e31c66031c2f484171c7215ec7218e2b00220b1c1d3401183e2125c02b85ff20ea209400883ec8bff1ac48654597882e38e40728e3d092e038c71980c7042617a471582c90bfd084e20b8e390af6390c71582131c5e17bc2cb80c701c603947198e3d0592125c2ffc5331da640522cbc213034a391402c87d50bfe189c2cb8e328c4f38bc20b81a51c8a01643ea8627018a129c0a68e3c8c4f15ec72184171c7217bc0d28e451c560b9c1768e311c6a38947e188568bff15ec72181a51c8a01643ea85f91c661ac471e84a7018a0bb41c945f9834a391402c87d50b2f0b84260c7a101890ea60219080842706947de8e448423464471341a58af6390c0d285eb082e38e20d2c417034a38f420f82130752084471643a9834a38f420b8e39093e107c71b839f07da1fac83082131c5e039402c87d50c4e38cc1d48e251c610ea604282db0552131c18542138426098471892ad255238cc15d8e2d051a2b1a109c4171c72127c2bd81a51c7a107c71b839f07da42c402b86791c56016400787d50c26084c020821f005e16f434f8e27222a) (ReplayFast.packedGroup 6 0x160445647eb8cb2197c25889388fbb138c7db8583037d1f6e025902080630acc01847d583f6450a3e4c4c70cd61a541fe8d928a471d1c29142e985d2097a3e3c3bf0a9e26c23e2c12b0aca3efa3e1c2f1096e1ae23ddc5a5183618745d182568ab31c442ac871e8f6b19bc88d47af8ea2002a2d6c6f51af10f0e2d285ad07851eb61c1933e8f4b1d24184866b0c6e45623d1c38321911e8638491ca893b19bc182849d17851e6e88b81cd0b391e4627283668efb04bc1ec850c8ef318e47ab476b878e142236cc6d90e351da61ff871309c614d23acd09b050a0c1a3a8c67524491b361bf87888d7b1c248fc46bb8c661df234fc68d19361a0c64e468d8cfa19fc64c405180e201440648ecc8c9b16a48f941f383e631ba321c58d171d189e1bf807f1f220a9a306c0fd0641182e2da860387a640a22ffc65f0cb20b9c35245fb96b21aca0b7c67f02dd17e65e6929c8bd716cc7e545978a7603cc4f4457b84fe08c2299c1b31fa1148e4d7833480f7110c03d86468a3f00f40c341d5902e206c3cf882903aa167228ec667244907be33281ee89830c4c43844b58b46470432d44a59fde3a6a24ec24d04a219bc898449b8e9a301a0e1c37f06f22d420dec1bd038607f42c144959c4211bc70f44819c8e3b0223ec01f005204f220ec67d17cd105e31b92a687e7079c02281e483d3012c02381e887df03e46be43a7842e2eb41b643a38cd2424a1d0c5df199a16dc643439f8cde31821c2d10d22310bee6ce824502090be607a81be85ef011404c42f589e613c47d1421b8abe086a179c65f058212b491e42e38cce386a16bc02d05020a1c173927e85a717ac28b42cf8b860222165c029003a093a163c66904f20b02162c4bb0d650a6e1248ffa842304cc108428f8e524242135c7490cde0c1436e42698d2632aa130cb670671096e2f187010671095e1df85cc847716cc3168964844f16ec010801f0c32096480c80c322a10856099833884270ffc929421184863fea0fbc10f231907c65ca84bb16c1008e0118e731cc60a3473841a78a9615446254175834e3a140ba8e06834f059c0b68dfe834312ec5fd4197832e3a940b68e14832f05e40b58e0a832b35542d48efc82fb1ca4791905e82df18742d286b323e217320b4ce0902f905662ad8e9682af0dfc84e414d86fe468a0a1c3d70a1a1bfc81441058ce6179207fc7491bb103b69538fa681d718c469140d384ca0c4c1c1837706b9031e2a288b0815f046c7fc40ad98323a3a055c2030b29029609081e4814719a413c865e811311646674085847a4002033c24302720ce2032c6670cea002a02ec737006f122424780e1012d00d633a8a2a8063037c6d0830a8047008c79982951e05008e14d82911dfd005e0248bc6802b1a7435284ad0cbd0046229800f8cce34ba004c4812175001e00b8e27059600d471780171c4e001c004800f222a38b400a83a6801f00d471780171c4e00446f68e2b02d2001c0568009018e38cc07482cd058e003c7228e311c72065413080a50c3617a43058e3b1a5a49343e4400f800e0b1c71882cd1c8a0b243bc8e2e800f003c008805d001203a40328e3b1c5600c471c80171c4e02d46f680371c5e001c0114065802e389c008849d004500de00b8e27002237b40b4805d1c66003c0188e390012031c05a80651c5a087c92188bb1c863914291803680cb005c71380111bda05a402e8e330012031c8af83f30ed61f1c02e8e33001e00c471c8009018e09843bc86031a05017600780171c4e00240738e3d226600c471c84991c8239143068142806f002406382f88063005c7138011092e127c71e802381a63912007c0171c4e00446f6816d002e389c0578023006a38bc0078009018e00446f6805100624122007c009001e01d40398e311c52089c8b48089225900d600b87f2806300d4716821f001202d412c40239c6a147400bce410022003c6764009801238e45dc80311c5e1fcc00b800f0faa057a00bc0091c720ffc01b8e3500ba38f400b80091c72017c0088ded004600c471787d51c82304472280a31c86102c0754037806e002471c81f7042100de00b80091c72017c01180311c5e0b240088ded1a321f540338e3100ca38dc01b8ec900ee38ec254914320f901960338e31002e002471c805f004600c471782c9002237b468c80510faa019485b80771c7612a406282e71c8a02142f48cea810b002471c80311c5e102c49185ed1c85019e00b8023006238bc16480111bda34640288075216e01960088ded0046017471e90d700ca38dc0048e3908120bca032c0371565017600b80091c72017c01180311c5e0b240088ded1a3201443ea84a300ca03141738e3100ea019c85b90d700b9019e03280091c72017c25187d5018a0bb40428e3480cb39140048e39004600446f68d190822103c1798e430f8a0be200bc0091c72017c01180311c5e00446f68d190faa124c00b80650f8605bc71a91431c6202ac71e80671c8a101c71b8037229a10443b18e43210617b471240ab9c8200c471780170f8638d40048e3900be12646088e4480cf39040188e2f002e1f0c71a80091c72017c60840659c82002471c851f074200446f680ab001238e401180311c5e125471d8257202d0176699847c802f002471c800f0faa46440af4009801e1f5400b80ab00ca130400440178062))) (q (ReplayFast.packedGroup 6 0x2df25b3c01b178d2aae00d8b88945b006c5164a2f803628ba546c01b16cd29f600d8a8c9307006c53e48df8036237a496c01b1dd524a600d8f3684a7006c12948ed803623b2490c01b23f9247600d914285ff006c17f4919803633020d1c01b0345245600d8fee90bb006c42e491180363e8a486c01b1f49031600d80c4805f006c017490980363dfa482c01b1f05133626a854516ad0a7e36f825683ab19d484941d184c6196a0e6c1d1235e407c40381cd053d07460e881d519fd126e33a809505810da63ae91210d69021e00d8fe90376372c22c866306d2126c32e8c11099a021c24648ff84f22aac05148db91960da47f448d58966111a465c66708b2022432e85bb194121ce6e5908d0dfe21ca461c13724b922de0838fd690e711640448cf50b0d194646a8cf10ca221ca3a6c705092b006c3a6433d8ab641420bcc257174622c20bac6690e7502f60d78a4c81770f2c28440b9803604cc5b640b1892a37d200dc33d0035016e39a839680b338340bc8ea6804f05b40b58e168037006c6cd892c803724b400d861b1aa224542a4871b10f6202401381071a9204c44824027925a006c6a889150a92230c02d80591bcd009626a918c803724b46c58027017602c42a089051a9e232c2af8911122a236c26a801b004a0c2c02fc2450ce62e1a012c02705e2017c02c8305195e19ac47f890d170e08cc313401b9a9e236c013801b004a247405c8929060a23fc127837f0676041c8c640b98c461c6c6c3887b020e3d147eb8908804f2414013892d1b3612dc6a788cb11b624442a78d8b0abe245426a859b105220ac5ab83171e8a2422013c059004e016c0c7892d120a009c02f8059086210dc30d80b91222153c30d8dec81730eec1eb8ce7123a22dc2aa80b91fea24842d28b9e8173155448a8c7b10f2220c7c38811104202e2013c92d004e157c6cd4027920a02f402d8059122a009c45b856b07ae0f44283890d067605d469b84bb1251009e49680bd08420eec2a085651222260c4028809110620a438d802707a624346e292c91251009e013801b123a37a41f240bd8a8224b402f8059086602f42b2855f1187186c02d80591222245438d887b1012370205ec05900be10cc30d8541120a24b44618557116e245463d8883104237ea05cc915017a02e42ca88a7090e242448c90272586236a6fdc8b7176a409c46d48c38a8224b46fd8351118537ee496805900be10cc30d89051bdb1c6c44188211bf6135c45b8919204e236c6f68b5f134137ee30d871b10f6202427f81071fae37b605d80b9071e0e4a6f4c62312521d244474d9b86a222da4a1c703128535f66be83389a6f1d246cd801b004a34dc6a3824e9a6f006c0128d370495369e334865a9b4319b407f48cf8ce2233a69bcd9b0036009469b8f5a9a9f016c02c8d4e9307260c7654d998a8e3b2a6c9c56d08c135f6381850e9af304dc2884d55812a19d416145c78b8e462a465c5650262232a6a8c05b00b2157c0c74d4f8252061a4d0c31713412ed609b8bb50a1d352648a8e891221351e3378dd89a8b0d0c1a08eb49897312c78d4d419b4e3ae41a08eac8b5719ec35943c38b560f0a5a1c5a50c3a1732533c27f06e5295652a8b4306fe299a67bc4e51f0921461bb837914b5183e38086f70dfa1c0c30a88510c1d339e09888cb215e1c0c6738cf68a3f44bc28f4cf78efa3ed41e38cf699cf0c6485744c5898a339a69ec67107ba49b24a0c63907ae158c4a0871e9a7718d46a44d338dea158c6db41438aca050a698c5b9043e1782696c7390e6a1b4a358c6ab0d623d0224cc499205d34661ab8bf09a0b01d403880771cdd340e7bf850e992f0efc906449f992e325476c8c8480af015c24f90b299f71ebc2864cf38e5633ca67bcf7f1f5133ce3828ced89e613c401744818a9e2c321f5ce47090239242398ec683a700e40e983ea99d70eac1e98e5108c5338688a903d0725335677a8eed0be63b82515c639145533462da89910bfd05f60be90f4999b4a7402685e4997f028c2568cfc997b0de41ba8a6e995702dc05985210b29327633485c304ee196a64dcbd302e132666cc8fde89b313641834c91948e187c5204c4b868a3afa609c1b70b1a42aa525c3751495010e02183e4980f170422f86609807010467c4bfb9eb23cb25f6c1d10f1d2f9e7b586ad1e792f0e05f80b303fe33825e0c3c517512ee613c8e5080fb0efc03e82568afb15f4948850a97231bdc380861096eb123493b848896b3426437f8c92967715948524ab38aca427a35cc4bb0d7129fe3478bae94570f4c4214a118a9e46ba4fec5a310e127061e981ee935f12b423049918d3634ba4c5c86d131510462088fb28fef138c284410d93221fdc087810d1789264650889c1022a27f24bac9751dca1ab477949758d621aac77449658bca102c2f049438dee14ea49cc41b080e401a45dd2ed06ea0df453f48ad86fa0de45cd40fd81fa181a453c3830e81145e26e871b16ea145a3d7c11f025e00ba28ec51d0f5d086e389821a91271c2c819489188aa2fb2400c02910011df62b2877c873f1d241cf43a38e520e8a446c6751e250ade15682b6807f05fc01f4885860a3faa43fc17f1f8d217e2508f06909312b475448458cde2f0a421c665199920963318e8c900701646484801803a2e423f9c34f13ed13f631f84fc8fdf) (q (ReplayFast.packedGroup 6 0x1d241cb83810f1e1c72361c2550086002c64b8c030f9219ac34b861b2006451c1e490bb0d8606a61208911017206a2361c5b30cd610448a3900307b61d241258d310d86184a601c043180630c264bc0b5016602dc1c784a481fb1d2407e4c038e92002c5d780fda1a2367460183970abe03f25d7c3511386271c8eb89d4887b2a3405c833684ab186c33680430eae1d245d7888f0d2a24546188dd90dfa434437e833517863c0c12a8357087930c60218b7780162ce210ec71307fe087259cc34f1e6d240e386861b0c1e0cd419b82cb009609544f6861490970cd419b82cb1c25010e71980431206212c59c8f3d14692ce6481878d0f9e290c51880d31469240e0218e3106fe0de455d890310970c5c4258334929b02fc14184da92071d2430d8775072a40f41c68e0d11bd212e180861b222a35d470684db122911f618c847c8e9f253448244db871a35fa220c37f06f22ce215cc5652135083e30d8381071a0e2c39f8e2909b5010e2f4804311c21d5c3e49003228e0ae41dd83db23f617e41259129041e34142e585c50d521102109c71304251106312884b069e2b74519890315a22b4c03f8157000e110408481130e9d010e02185cb869e2ae223cca3106fa2ae20eec4c907a20b6484f8eec80871c644f28f9f1f4a010c2b280c78c3600f47cf824d046a0d3c56e8a3315a201fc397879f1cbe1e643fd85cb08f210ec2218ad709ca077482840438c36302c4a38789069e202c56c8a3315a20efc61880c700fe325c2828ad715aa12dc000872b0e260ffc2af8b77191a183c1d78042807b4a8c01e4fa59f3e1d245d78fa38cf231ca7cfc37b06fe28ca7c8cac706fe2902746c1af03c92d3e74682bc94d32d3c5344f83a1520e045d041dd8b12041c0c981dc9eff38dc8284e8585e23a127b5c6752235147e7db812b03d6147c0f24cf58e1633d20acc7af02b127961a789e49eb7382419b4f59948a0dfc5654e73a34e0eec739833a9e5b3cb466f49f9817e0e344fc4f4f994206dc2c44b4196822ce46cf8a489e8b0dfc1bd8a5c9e832bbc5218d9f163d3cf61bc837714613cde56e8f339572475c5674f2d871a237a791c335067604b47894f1b86a22742789c70d0c36183c2008a8c9e0f0f3c5174c898cd63222782c3cd1a691236046848c9e07011c02581ea9dff0f7469a4efd86fa1e3a5d0c4bb1f3e1ada5a2cca10b0529a65a2837706fe2e840058a68969f0dec1ba837d169e002c52b4ef38cca263a776cfc9085d3bae5848621161915162a28b030a9a272a2a2c5450aa62732169cb0d165e2c5c1698a449dd32b6c3108ade9dcb178c37f85089c7b12043108e3c9dc3186c2f1825b1da716dc2dc8e089d9b19cc4c54ec9817e3b1e059830a9d83274c31089d69d7f437c58b435395be0d4c4eb4eb9816a030c2684eb599c2178a479ce090a1d0b6e14182db11e53ace30d89211892177a147c749051d3ab6348923a9d53153c2aa89ca99130f5c2b28c889d4f157c8aa4ea58e620e9483b4e9b99c2494a747c0f703193a366f782be9d0b12dc6e24c898c3631542ef86ff0b7232223efc7010fbd39ce08389588f2b1e5436947df8fbe1782738d10b0b2939be30d8c5507ba34f42ef8e498b721eba723ccd9005d00f68fd803d087139161be81152319381e2b290511c0e426a721c4d508ee437c0838147030d39062a78b069c7f187c71ec54f161138ee0168021049d373e38b861f19221d046e78aec9c734a4c2558e368f3b155c1fd879c835b06b490b464389d6190a117c22f0cb938be717837b06ea2aea71bc4e5222538d618486dc9c671d241cd46978e92186c48a8697018938c63a489929c5f2b3c1bb8ab8833f02cc0cf4e2d8aaa15244e64773874a1dca715c413031d38a626384cf01893436686889a9c4f0eec7654e258a9e15245814e21889210ca3cec4370f3a4202704c1391c11387e70d850b0a120f2c3d74e1b89ce24243d783df0a21385e2ca81fd0b1138567a7850a9c1b1a541fe86129c1745c41cd4e09824a00ba0fbc4d503ed381e1e387ae85a71c6408a84d521e6201c7c3881105a61cf2701c78f1e0937fe38c8f451e0937ee42e83349bf30fbc7e54df789da27ba6fac0f50279017622b805c9bdb117c0514de98cfa0b126f3c4bb241d37065168bc69b3f0de41af41c999fe16740e491ae980704a419d8d1d180606426cec1290676347460181869b37117c32c4d8b812a079a6a8c26517f10d7e0cd835e896b098c25a4d4f8cfa0da21afc78d0f9e0d7a6a4c5bb01e134de34c869b0189340e34c9241095234ba67dcce7109933d627189ee89d3143c6be84e909ce090c11e802e99e706ac5d140b1816237e423684731bed1f0e3e18dfc99e3013c67c4ced8cea0da223ec47d0671339e0df82f905963fea660c0df0139006e00d8d029277006c49d44c580361312657c01b19e5328600d8cec9913006c67d47db80361f6a3d7c01b0f5d1fae00d87ea9317006c4c547d580361f52130c01b04c10bd600d82f485f7006c17d43ef80360fba4f6c01b13d927be00d89ee894b006c2524269803609a263dc01b212d005e00d8016833b006c0ce4bc980362f225c5c01b1715312600d8d9c9883006c9844c118036367a5e3c01b21412e8e00d8c88864f006c1934b9f80363ed25c4c01b18912df600d8c4092af006c4ab4b6d8036) (ReplayFast.packedGroup 6 0x186c1eb91a7003208ec12089091b6e15047014525848211f20d6c0b30359133600c861b12061d5c26682d30f161d741a78add15a2284425e87d70cf2002c55c8ba10a4a2b3a508c75715a212ec5d544cd920608ec2d784cd21a209624aec213185212f2266c79f100a1e242d9870906a2272c19b8335020e13341208a11139a273c3958df8920700643108f2f00260d4476089030aca04c47df49038032004c30d862106a23b0471e879f10422aa49648afa8213049427389108033042400c890300261c5c741871720e6183e094870d0c36434419d860f0b5e0ffc020804712b904260098e4d0032240c009805f8c3604a4868833b00be0c6418d82491d661cdc1cb839b03d60b7c7a8401992060b4c0848a5d238e006252ec01320da04264818a5d04b2042252ec903238e0b4a084c61b12060b4c2d880131c7a3bac59785a900be042458b8a5d15530f4c69a8f190b7216dc1248b9e94bb157c0098acb14b2186c57f803d00fe1a740cc8e7c8213135408487889493080c82949a986a2275a4d3c2b321e1040e0818911120b00b41d9890492070d4400989d68ed3155c3b447b194922aa2312d1810b8f07fc0c7425985a6186c2e3823b0b5e189425e8259042518963128e251c0516be386861b0b5d18962e382d30c3608ec31284bd04263c4c12cc2eb04b2090419a423b849208ea312c0131f020b4c2e38789162e2c3430d870d1ce6133412485ae8b8f00643118b070a9e380a00cc2d300261204522801907fe186c5d787130f121c3458689031e460cdc5ab8243047a047426b89ed195e2c8200cc0131f0216c42f48b0d00322c5a2d8c013166516be307811387f22a32084c4cd061a3e6200cc7891016004c26a84cd1d120c3408481131f32171c2d885af1352269c31287b1003129665228621148129263118a4488831104524837714b90b4e1a780131dd23bb41a782d31c423a1c59f8e4b15a228cc52c8ab89c43004c768834f00261c5c7378e26811b19d42488489012602342288e209c4f0d3c5198e871c4e0d3c56e8eed0c360dfc5688ab909761f5c7528ad49c4f0d3c00987171c4e39be3ab90d49c4f3bb41a78e870e3228cc3c4880b0c362b4c5688a59157219cc3eb91e31c4e2b5252cc4bb14b138865168bc89763134c2af931e967f0f5c30d8cad0eae19c47f084911cde3882292c3810a4929662d9861b241e0eec2f191e304661cdc528d0e70c4d0b4e74382d300261d5c76842d39dda188474382d3096e004c30d8eb91c822ec453484bd14a22b7452c837f1d4a298a52ccea5167d29461be837b14a23a9452c4bb180263ae47208eed0c423a1c30d834f15ba1e343c58f870eba3e4425e92c51f062ec27c8c4b717571e347c390a9070219f43c5875d1d4a2e845d54eed802639361a78ade85a7004c30d8e8705a61f5c76842d39d0e004c1698e4b1da10b4e0098e871c9a1d5c77482d30c423cba726c0131d0e186c75c8e411c9a3b461a78ee89c9b19cc43685b31c993a9633e8c8a9d0f004c38b8e83869e435272fc549179d1f5e1ff886d0b661f5c1094e53832203cc0c74da99b520312726c2590822184a720c4a70d45388680b8e209c7f0f5c8a04e3587a21242709c3d9009614423b5c5650a1615943b587ae9c1b13241354dfba54a35fc0d58eef0189311e2a78549188d373e30d805e9b3b06e46ce85870e0630626cec1b90b1106d6015801d178e24a413881b501893626121812d1ff52efe18b8dfb1fad004e68e8012975f1bbc307421d87fe157c10e870302a630649574b77881e0ee2074c4cf061201b407440438c3e010a473c4cf1c69073e6c485ef1d0e39340e78ed08fc70c4c89b40fd8cd6132478c83d3111e4304248404386a2274a009c0fd002619ac30d80430f3a258c5b682411d6600ac555479d8e020c6418d8795924240a2127c6030df2239a07ec0fd0026002c5d7420f95d6187c57640fd802603f402140c78fa60a1421a404396ee004e38c861b0086004c1eb91411b2e16e438086ff0cd6186c62a8f5b04961df44f240438026010c0638479238e3e4430f8f1a818f186c02180130e921e5438587170f1e226c6ce872d018e0c5c8e38fd70eea04e40929295049e21344fc836d005a33dc1c5820f0fb638a418489150f3a1c52063c0c70aca2792063c34f018e2ae23cac66d09921e5416c40138026373c3a4872d00861e84706462b8a9e2efa009c62b0e92010c30d87e30cd644d4009834f1ca628ca3f1cf910c3e2b141bf8a3e8c57384c3c78dcf0c5619ac3a4861b0aed18ae021878f0f121e3444d88310fc60d3c71f861f15b22c9c18b862a9c7f2b6c5928afb16122cb43ba82331d05384e3a480430c3619b4264888f18ea1b4c18484ad16e911e67cf847899f71dd418b8cfa9b9f1c646e74e0d9c7e39026e7c7490086186c6ce866b226a2ce4009c7a50cd6186c5c3824904823acc0158b9f210203fc37c80132052106c7524d9d808638c46ce8dcf1e7a2baa6cec383146b28d41bf8aba97333edc5cc4d05826e2ed464bc33718630f641e38a8c97331c4c1ff855709c6165c32048e78cd62e62321c64309d620b44734c0382a6086a3e4c703063627a2361c335067604cc546469781720ce212ac20303fe14da021c2550086002c64b8c030cd61f2480191470d2e0f2485d81a91c5e1c64601866b0d86)))) (q (q (ReplayFast.packedGroup 6 0x231e35984b7118d017609c8e090cce01726bbc68f127f16ec8b74933927e1a0c6bb889a85f33f441f582f88f9319b42648e3487d702fc49943cd879a00ba17dcde10d69095e1df82fb04ad0596389855707fe1f2444940b190c602c40b283ea9f130f1c7044f83994216127c0c1b309e2117c2c44db78e0636da4acc701066d13e63c5895923161f9c27c4f758b820b5e16b8f049eb702d405b86a4850f1954143427d84fa3c127a8c45f07713d1633e8c6687eb0ec41fa85fe8d0f1a1c15e4f3f8c461f1a73ec667199e39f432c4e7384d239ca445c72911153c8e18b8a8d05ae3c8a02ec7290796017488d4f3d97a622541b74f238e023c145464b9397260dfc55a4f17972a0dfc55b4f13912200ba62ec54f18b93c1622b8cce9ddb155c1e38eeb87ee10d20abc3bf02ad10a639b90b90852108c2484ee183563b4e1c692a499670cd419d8aa90aae32ca768c6c3047a090c21e485188ae303a0e1c85103862a02200c401175d0b7616e92389d8f030c05b830a854f0dfc03f82a68f5b274c4eb89c70f5a2762760c7290b763a5236ec6630db93a5660f8e919bee00ba431c8631d2a3a42449c7290b76224a64fcc9f13b1096e5238b231b3e2bca05cc5e304b616e42db80b89d7704a40c84defa1ea41ec8208dee9b3336644ec4c9f93aa327c4eb4eb58cce123a67dd0190a5e3942647cab5182a367c64749f993f233ea752d0c107353a865468f5a9d3f3a842f78e9e9d1703543bf4e87a52a39ca741c0150cb539f617382809ce7125432d4e6f8e8e0e6a71fcf8923d9344e3c38d13073138f637b884a80b301641a283411d75016687c8f16804f009c02c4e398c4a0e5a09ec02b004204f271bccb306751d2e2de861324b20ee2154c2a90e95389e90291b49c1f05ac1a28e0e8e9f1bfc37a874e9c4319f42fd4df9899a3dd479f86af1ed1373e06180b723b936de38083b89b33052458c4d7d9602110c5914d55a152226c4048d989947030c8694c2b840602ac061838e95df290c1bc8aee96c70e6c1cb905305be3b1a27dcca307ba19c46158c87008e006c27d8097016e03842348fe0918f20dc429922116c6253a300c5491b091736436823f04ea1804118432f8b9a0bee36f8502853f0a7c1974261848a0984096811d05f60f345c64261848a19d419c82610e02231a130c245067209843808cba8fef09141f0455b8ab61fda4aec62d12b929e61868a7887c319c419a870106360c642f283cd07c200ba649cc2b1afa0f8c53e464b89ba192a63cc12b17b61eba620c24520d20cd41e483db1519304627d8e1b21312ffe11e826097cf0f748214bdb863a09d45dac37306c20be25d5c383193d2e86490810482132d6484c83dd0212144252cc24507ae2962555cb6b15552e36546833496db0ddc94547d78c5a1f5a5b5cbb5079e1eaa5abc1350246312259fd03d203235fa599cdfd16ce00d2555cd6f026e33c45da47c38f863552554c6f70f920fdc54649638ce61784380896316d929766498ed31945296690482fb020a1c040334a358f7e2f6a508c72b1115145e2a4851693d315247ed48ed92a223b225ec62d097926fe31b8e3e842718b4109498f86ee3d124c5c0b718212006015880092a316dc78247b789ce1eda179c2f30cb525363968c40832b1a0c0ca43a18ce20e821c2c4eb0709241606b90bc920719a44a847b18cca2daa3d5caab0d8516c624d89bf198d056e7e08c7902b5151609b8e9688cb38dc23180c1028a38e2169c71307fe138c2ab89e884b300146c241038e5613ac4f740bd8cfa219c44d87ab0d69004e28480130a2100661ff871309c6165c7e2401389ce3822002c01308ca040c0028dcf1da1001623281030ce6186c2d990e5229e262c1698005035e0c7c1b982ad017a2792002c0130c36040c23290e50032001456f837515e1001630d8465020643943eb86730b66262c169875723c60f2440083bb1c96006412c854506ea2bbc5718ae7000a2ba22a2cad515ba2b4456b80058886001212ccad306ea2b92081c01902060b4c0058e2e8207004c2328103003216c41bf8a5900be0d44760410388ca08ec2d787570b660064009861b04b2017c19a8621066e090442689f9023a3acc490802f02060be439b83f90772116c705832700da10ca12cc01904b2002c1a889c306ee271a292cfd1129a0be419b425980321884232823b0b5e004c30d871704b214944ae856b1fa215140dd8921005e0fe421a842f01ca42022a2c3510a891ac651c837f157d188679e8a348a8b15144e689cb139e07344db425984761d5c2d9861b07ae263c77087370482242400d8e0907f20ee412c845b1c16461c21945b19596188456344cd8d622f9a232c0130e2e41cc38b801308ca133448185b10c1e3a0a2d8c01900260b4c8e385b10f623d642408b0d06f22bc43ba8fd7177e08cc0838be5171a2c845088afe920713340098b28899b004c38b8e830c46119400c8b270c1e1c34311861b147e0de41bf8aeb158a1cb418b8d89238e0cdc5838bbf020e0474482867d13de2ffc58944658026240c4d442598b66119475a84ad0c25006626680130e2e3a0c12c91c70031240e3118f1a84b309642668e8684b3240c00c860f04b128462de83f9078a13c474540198032188c2668f1a92071334009906c899b133448182d30f8a2792481c4cd1206) (q (ReplayFast.packedGroup 6 0x4a2c433889b0a82155484a91c7023a3efc1fb853b253210dc25b8ff5126e2c2284ac9a921074c844e94f9f869e1e3c4338e9b9d363d3e68e8e4c9e0b38c40218e4d0f1e219c1a78e9b95a212ec49b8ada83bf198c05f82e51f3105de0bd817703bd237e05b88de9aef188c72640438e2e1dd402148db91b609325abc15316ad15ee2e1857a9a6700747a740ef8cca03ba679c72b1b4133c63188d7684fb170413e4963848a258a668c5c11e0902ee27380ba928334cc4a049eb8c5a3a6a46dc33319e107de2a381f6810f021c46d887281df030c668403181de00c24dcc9b906f227aa163c6691db60b1c635808f19e628b465f8701092a06bc6eb490384f2240c0248f9f003a0084821907d0e0214546eb507d814632fc230429f906e0a7a7f1cd5903cd352e5ee86791a95321638b82b91caa187c31180050c3632147f18d230cf21a3c1079153148139567568d1d20e52bf660c85948a7b2bf43e38b0a85130a2463840179b36344437b87010636196429e80171caa186431e8432a0a3348c3478ada99e709e447f83711a0212b46794f7f8cd209e467e83611a6e3a0a784c6791a013ab619d8335025a16ba6d2c20903bd3336386828e853f0efc14f4cc1877e174a1f1c66306121d240d692d5122a09a437583e296af1634957439985da0e625a2ccc12546027436b86dd247d292e5b38b4493e319e46d24289808a0a224c7c5b50cca197c7568e50910b1bfc5ab850e88cb3dfc828909b07561192220c0f71999105e220898f06fa292a1f1c45d0cb10ae64f882b906ba42541a7841715ba221478483e31c9a2b4456784bb07063882784c34f06ba20bc1ae834f082e27c444290950e36220c4108e4d25922b424f8c2b9082e0d7484a834f1e1227c4005871b10f638bc3c74f09882e0d7415c800b069e425456989559c5e4a2a20bc1ef07ae0d3c20b835d105d105e1ae8417069e07bc1dd909512aa1c6a1f1c6730e121cb41f14f078ce623e2746c3db07922e221f1ca63079e0f8c5308275057a32dc5e34a61945e00bc2838e8c910b451c530888492ab2b7c4aa8ad09a1725a47834a63820a2d5c68549f19cb21f144f84a618c6e348c13584a7042d2556440875d10f61fd483e42b985720d7484a834f15a6298c5308e4d0a9e255456e4b3d9f0e4422531c2b906ba0d3c5698a33212a451c56d841715ba298c1bf8ab925ce0e042a7930094c74254945420b8416081c8274a6186ba0ae40f792a713ca109421081911ca60132456c8ad14c50ae61ae909507ae26fc0f783e1069e2b4456f8add15b6279425d867b0b520ae4784844315ad293e530837d06f6293a530cb3d06fe2982179c27905e501264818049058d2dd622c82e30bfe3d6c2538b74a0fb20fc1628cb3887619e46b843a7874e0bfc36b42898d0e0bdc05a828886bb31043ba835c84f709ec6e043e18c5a469a1aec3e11ebe0d7465986978e0216dc2dc86969967420c1f0c35d07921eaa1afcabf15ca034c585435d8eea1c5c1f08043808641f419a833b061a1c0418c862106ba0d7c0028623212e1cbc3ec861b07063d348c282630cf224fc32d866320e50d7e3d1835e980f0cec8e3813919650d7e7e491c720410d763108aeb158a28fc78d872f070646641af9153023a1f641ae8b27163619e41318c06a12f001430d820f1aee2bc284ac61b254e0012021c04303861e8c57950918a96409a744c3832309010e19a870d008641f4744833b025a3efc3108d85000a16bc147906c9d13010c8e283348087010c84a833b020e1e24405835113963a244e64043866a010c84a833b0f1e04e443d85af20761c6a021d07d1e3642540219090a12b3f241bc9000a12340ec6c2507da0fa0cd2841c5e520ff1cdc5b1507d8e020c6c18c89210bca1cdc3ce8b62a0f71a3c6118825203214f4309474d8e521d320fac0b303e941de13b82f2a0df27642a88b0ea0c3260c248505f989232ba7afc637228117f62fe8f5ea0b724440f74c058e1a3012824c0c108c540ee71689d90a962c62819ca47160201fc5664f8593ae12ec4e44ba997920f145d44c959a220622642cf9f1ff530ce6198c850886325279fc4530189047608e812d005d339e7e883eb1f0906c618b837306c2339a052c1b101492ffe09b84e907b20f1c5ff802e95c72bc45728aeb1e7e2b8a1acc81b10a61e3c1ac90a6a05f0d444e58b6d138540ae094833b073607ac4d3c047134d3e562a789ca86b30d647ca502195ca1f1c571501d86f2404651f8a390f8e28da7f1caf1148a2ca44eb83790aaa3f8a800c351136d3fd69458b0c9fdf4a2c5824feb84c610ec6074ac9a1363e24828423b96de150c5bc4113847618b40898bae94872b240408a429fc70d446c2862313ad3f3e2d385a91649234e26b88d29f97097495490ea9f930d444e34be78dfe1962033c067066a08f475044fb97ce13ea63ecc7d0a8631927e3c2410f2933ee332825d19f634c27e1c139024a31246cb4fc187ae07ba7dfce251632150c587479598921e52743c2cb1d0d3ef630d88430009190e38983ff0c853ed613c8bb4975319d46bf8bc9227a09c44c18ba89f6748dc2474fa78c361a124fac9f50f11325e2ab84e3192e14327d2cf51005d3e7e4818045058d3e66134865a9ea332847a842d7892a0b5c0174d9b892a366c01745f78b4a17da7c8c4b30bfd) (ReplayFast.packedGroup 6 0x140422c8d9d0cce1c6c6c2887b1106293c8228821064e0eec1718b750b423f7a1afc5cb0032240c1af84f7238e12d484f822912623f242a08baa86bf240c2e58019070a0d7c3108aef08fa12042a7867d15ca454c51c447d96f62a8411983bb08f90d7e00c8d850e5e1e2c3ec835f0cea12046a7928b16150d7e2a7835e870b240c00c871708b20e147df871b18de21e41a1838310222b9457384d50a310e16275838522322f8c080833692070d3c5678a3311970de43d145cb9a3a00646798b39003233cc2e58417069e1e8c56745cb8e92172a448ce690be639d2246c5651c3d08be13f8bc681d708bc1ea80eb164108be2dd86670a0208bc22c88911322003c0448277005e34cc69b8983091921ce13f8bb488fb0234448847d10bb0cd419d8319023911f631f867508fa31c40498e36844f1c4c1ff870d24fe32741138a8d1d81191633a83050992352a2e5c67508b2284437686eb0b06162417181fd0d2609a4262c4c5091916862658d36811b19d40468555862e130c2658a2d227a36a2046cbc101190f5618b84fe845f024c1ea8c4e838321e47c3887b103628f439e867925120c042aa853d0ae21c0421d81c1045d155626b8a388a7b1cf44f885708a03116405188ff0dfe021a27fc2791b0632fc89f8a2c896b116433384e5195a0f441838fe903fa39c2241c2791b02232c43943278dfe17042e18c99010e0f545c540eb9b3e2bc200cc5c500320c9c24186230c3e001457d80eb15fd120e2e285a1002e0c9c11980191caa471c57a854f0e3621ec41b88091a3a173c94586df15c622dc27f43278b8a006400b84830c46187c0028afb064e2bfa241c5c50b42006472a8a37238e2bd4945837f15790c9e34786311206308c41287490cc61b5422e8f2d22cd006600c80050e52188c38b85a10e1a005c38c8327047a090c68e9073045216ec2d783bf1d2a0cdc58b81070a020d0c86f43278b4200643118005064e13dc6668228864f006438c85a10c46005c119820b161a0efc7ac84f88417333400240198b42005c1198327238e00641058d1d135212ec24189308417005c121823d238e34744d484b506a2400445a88b906f2082c7508fc90a8217045648de8896b1e346c28f870aaa420c0b28e2c8033168419391c7003226a425a8cdd06a240041bf89c2803312ec1a8900113860dfc040920f1b0a0eec2a08f051c5a00644e944b58b42471c00b82330e92198c630890306a240044e989c30b4a0dfc3424327a022168400b8233064e33741bf84b50f8e347429e8b0d0976120a25ac7c7157d0c9e2d08017064e090c25a83171bae09e47eb80f51bea21745da84951bd912d619380171a3a08cc57186690f1a1a147c387cf20420e0c25a8f4c864f18fc80885a11d360c9c2d185cb062e3f5c18a810706e6064c3e386b123722afa2e5c5a1002e08cc310879f1f761fec1df902104522afc80891530cf2172a193c0170b4238ec32282cb0e521c5c38682330b9e1a1441a87e70c423e1c44083171fae0c5438d884b00962ed46bf84db0a823efc24a8381071613ac39f89ef0cf218f474186610e6e11741938e0b00da10e274dcccd0b4103ae34780ea95171a541fe8a8a9cab0d444e44df79b3e2b926f4c31704f2375c83e8361005606fa66ec351002e08cc66e91c70ebe275266ec01704661d7c7dd83bf1615224e4498620990b00ac6fb4c079fae0c5418b8bb491270c540d845a195a20d3c449861f000a005c38b861b21aa4144126420b86fe1c6c44088830eba208416286b90b423ffc166820a91270d3c00b823311262b748da883710ce09346f48f4e91270d3c00b8c07190a09349558adb1a3a393425d8fdb1fba152433c8ad51c4632741908892990b005c11985e921ee20dc4338e9b0499301e3e38ad292af0d3c51949378e16138c7768cd90e2608943be802e920718c483d457b863a15ea281c02120f90a261df8502808719e464e403d95b20df451f4017802e0ae438b82351e361dd402189571caa471c57182b9002e1c5c11a80431e3639541444017807a0ae449b8903002e0d44568877515c6471c4e44903926e00f43118e4d190a3d6200bc90300861c5c49b803d05721f1c114801710d221f46034ae3a0220de45714c078eea0ae438d85550a9233748e38c071399337680e8ae492071f1c49b8e4d007a0d3c5198ad306f20dfc5678ab912062b7425d8a0a926f24dc4abcd1d008524de01e834f14660dfc68e8ab88b9740445858c3b2462053201ec03d0086321401e82898e2e010c68e82b91b0a1e3c945855510ce08a400b89c9238e2bd200bc33506360c643ba833b058a1ae433c82f117e20b0c15e8289008a406400b42299352471c586403d926e2b4401e8e4d0c461f1c1148ad10976361430091a50a8219e433e834f13ca2b4c56a8add09c646ec4498903193a0544190422995a2393425d86231b0a1e7c30091a50a821fec33c867d0b96188c3e3834f097627945198ad315aa2b749078c3b09c60ffc8dd88930b760eec21d877d25f205441148957064100f668e87490f1e00f430d80050e32198c2bb403d95a224dc3e38d850c021504318803d0b960d3c4f28a3315a62b5403f84e307fe46ec66e877d175e054467a4f0591364c82568c34f15a124de78282b90e2e3e7c19d8d1d20e618f419a83190dee1c0c38b878f1b0a))) (q (ReplayFast.packedGroup 6 0x199c22b83c509110a4e0488d90845f02547fc841703cd08a60488874844f06bc1b942199f221962105c457005d071616786ff045103c609384a501e104ce00c808702661d240e2902b045e021c1058132838b04cc3a480870032341438685c5041e222c6d08293000a24c437e854f043104ce04380190b8a04cc1138623000a07144d442278b8a021c099871700323414386822f025226cc192902b21a20f8c0e281eb04661cc438186f70e02089c1598fbf07260e0465190fd20d63ee43b08482845f021c00c8d051caa1f1c14941c5825226cc81590d107c607ac39b87011da20ab483881c4844f08bc4d48227126108be04380190b8a04a44d983e303d60acc5af83928267021c00c8d050b8a083c75480870b8a006410789a90c461c6c2aa887b110224c441b875d0cce04cc11985d30b9e0eec2d18347045e3f242808cc708ae3b42117cee1062a08bc1a98ccf22f235fa280c087003234148174133866a0cec0998f230f860f1436141c58cd2090c11e8129064a434476881eb06360fd40f282b31ea207141c943e382523c0c67c438588ae0f142e08792868f132c812420f825226cc0938ff919f1021e00c820f0c3e0d1c043861b1a3a1d24002839b1e5e0f8c83d43479aee083e4f28019041e04ac7db8346841f168410780191a3a02545e88ff903ce041c7268c0b0a020eec66383851f5e347c310855b1b0e2b545d88ada8c431c6c6c28d8710f60ca436f90e0841f279400c820f0a3e16822e5c789173a1a122d0cc0b0f8e2b42107c9e5041e2a1c00c455b8e3622043fc85a5267e19fc9ad45558e3622f433e887b11021cdc3ae88c6841f083c1dd850198160e144d844a5835e046c0f2420f803214042aa820f094915564f280190a02049c252855503d6079404581af035612541a980f10a32289a2aac4a50032049c28086670236125407885190aaa010c22b848f03c20dbc1fa8db68aab00641c5838d018a022c83045198cce114c25384888a03006400584a592aa302a241d0f7236a3172210d057072d0fd61fc83f4882f03d40a041c983921f6a1e0cc830282321a1afc421084e37f2078d27f01e209fc01743539a6e08ba093c127143d0c9e2298a2c859f11644ef422f8cce03c432c8eef1e7d08a6394845905c642340d98d9d11a9083e33387491fce083c1c688df071a199c516826922ed083e14786ef0e920e541b783090356199c3a48fe704d245dc25241dd8cd207ac156865f0cb612b45dd41c9805a29ca0e0ca21145903ae44188212591010e1178b888033010c38c80050c46006438b85c503820774114907313523ab411980eb09ee0722075c5bb01d629120e4c0050c463d643c787890f3e13e4414880b102e0eec64c81c883bb010c00280190382187c2e28cf30e9229fc603820f163a367c52041c18086188c72680430c3e0064043c0050e9229fc79740438032070404391c7195a38b404380430382471c49880190e2e2dec1198775066a3f2437e83831b420d4464f4087808607040438019069e2b742d383270a8207748568cad205a42943818bb504c623bc72f41dd864e1504021834f15ba021c0e0801903ba0b3c33e83c122122d04676889e83bb2b7416c81dd087618c45c28ada864f010c1a78add010e070400c871b1b0a2a84113887b11060eec40d8821064e42b41a98a6d17b2156c3cd8bce864f22ec68e84168087070404385c50086471c6038fc906a240046cf89ce808707040438019008627942b2832680870d3c1a881c10032010c656835f0a9222b21afd0c9070618045cd40439b0a26e420b8565205a386c0219036864f2cec816870310e6386a167cbd914da367c5d2422797560c9a0e0c08700321c5c2e281c1059e3efc1c2870d06a2089c7ca854f160a28e46cf8ae50e5a0c5c3ba8fd713f236245df8bb50cea3214154893316110b3e04381c100321c6c43d88811106202440d8821059e089c5bd8d8504661dd431086750c8a353c0e4422796162c7c5f28f408383021c2e281c1070a301c113847d0a9e37dc51c42278a9e43241c18ae48383070404380190cce1c6c43d88791106202440d8f8710420b3c0e48d8506be120c3588a390e7a1e6c99086791606089c584435f947a11f404083171fae3ed41af4483a35e135c08389590a7911f651e837915d107265868b2103922912167c71b10f6206c404808718160d3c5198ad7235e2fb467f41c1810e00642e2874903820e1468e8a7f11261e247f788310a9e2c2451c8d9f21ee203457241c1810e0064333871b10f60b3c2648d1d06be02040e0435f95862afc5188d9f17ca2aea167c87b1a3a11e43c7408786be0d5400c8087215a12d416791c7213e24c44d48541064d0b3e00c808715662792043c35f06aa1cac00c8717010e0b3c23e87751fae08cc02584831f7e120427585010cea15545d4823d17820e045cf90c51261140611983170e1a1714165929513de35fc1c090c51a2e2cb2241c71b16f621ec585904514860eec046447d9c9a302c2a78947064f1c6c440875d10f6214c5bd867d0d8a10746f086b2859f021c1af80190b8a0c9c18b84830eea3f5c18a884b1c760b3c08e4327864e0e162a78c0a864f00641af8327010f0d7c00c866d19e6185c8ab80870a9e1c6c43d8881069e28cc56e80810c8a2ae2043c66d0c2e1bb40438cde864f) (q (ReplayFast.packedGroup 6 0x1f5605a82e11b5d1f0642b89050f811dce70b858e827f332c0648cd2827704fc09d80f90a11141e07985068c8734c4614423589d64c7c2af8642810f021c11a475399422a9401746d18cf2366a361c23f048e417a2edc6110c2a12c48d943cd870635421e0c91106b90d7e269858916d108be87a903d0ee502be11783cd0bb6331c11f82470fee02bc7fc8d8b01ea1fbc1e0835f24890f061178d8b079a176c6638dfd08561284339835f068e0f045d181f9031d0f066c591ff0faa0e4a117c7f7015e19cc4aa8ff91b1603d411781270ea508be7fc8d8b01ea0254339822f078226c40d986d0879b25444768ff901ea362a057c0950b6a1fdc1e68eff218e02bc62643cd8b6a32ec7fc8d8b01ea1b0c24d81ef04ee0f32361c5db0d861afa4f8cbdf169d182e31b860b131e210a4dccf5b0b222d3a413c675130608a459947c78ce609e446b42fba152227c3ae8bf9218a0bec710477f84121dfa3c8c63713711aae1c189f08b9712ec93041dd945a010a07ec63701f900f659481dd147e00f42e589d10f8e409a2e5c03d03ba28fc5948b130f222274450887d10424b2457c85cb164a4d64595874703aa15a41cb8b1b0b1e0e0417484dd1e520d1423b45cb8f22228441092c915f2227443e86bb16561c6c00282351bfe16ec1ea8aea807b2ca458985410a922cac01e9321143a2c9201ecb130a862c1c2a589d103ba226c8e3803d0f1d077658986ab0a9615242a189d116562c1c2e581dc8d572ca435587c7904e3e1c3c8d1090e7a4c845938679164a388c4538aea8d572ca4589879125922cac57c87c722121cf49908b270cf22c94007843b08b22c6c26e8d2b0d5628ca3e3cb2b113a21f438d906d046a183c78d479196522c4c2e58af92592152c2a189d1160e07763c881dd0d91172e58986750b962c1c2a18f8d146a2ca42648fa10f8e2c6a2e5c7bf150e2c6c4e8854b0b9528d604a8675164e28d48848b07113613542a1880914c929fe58c8a73869e2b52537c57f1f25141e283814094db007c82e4a639a8a312a52fcc491a69296e2b6858e949f30e49908c3e905720ac5a54a438352307251bc2190b0527de12689b51acd2586781824a90eb04d4484485b8e9228da3f0c8751c0229ba200c4011d2917de33f8f870fc2216c1a085f692b3080c48e48518e1e3a6227fc5b5197609e4428892d09fd0bce26e8ce4809319cc2da84e104f207bc179808900911dfe2a889588dbb09141ae46d581a60e0c88746c995f22c9c594899d16351a4e4fb8ae085270a4c3498dc48d7f091c11f802e8d271a4c36083968d2719ac14988a48c1b088c30642dba2ce1b52149c66b052625841428a8281a303443bf42938e520a4c16d86bf0f410b6e33587490da90a4e39487090d910a1e36e8b4885032cd45988d7d170906a611081a90cda132414992950c0618dc2da82da835306a47819294835318dc11086931086013c1e482871eee0a047778e290352092a140c6370e920a02143c6370d26210c1108a431d1a459c14386d6948708846168fe483d307a494a469380162f52140c2210502459c5ea8693146f198c36a4a338a92297a518ca2d06dd16c654f875f0f160eec11987ff0b6128be6eb87010145289e1be878a94430f4c2da86030eae19c42ff85191ae1058e2a184d50e7a111444d88a1101220840b191ac8a5b0ffc38985968a5314a429882248a4f14b429382248a7b21ec43c881b1f0e14f2508cbd30abe44ba0dfc3eb037e3f424fcc9090a191a9625386a4841b12cc10649758e9219ac6ec47678c7a41cc3b346af92ea3bc477a86af1dcd127e619849e87eb0fd47d2475398921d4a0c3c18711ea177a4f8c69f2309218e09f886293bf18b480b863707ea08ac6b848639602043443149b987ae22142ef40af92a202bc47646d18ce626e20c3c6d1030d23b6436802f048e23b24dcc1ef18e126c633985b9047e17924c8c6ff12d224222e2cab31c0e139400f82250b8925662ce9013235d25561ee8a6292672f346244931812e007402388ec92072cdc9908b30828719ac31b8d970286315472448df8d0631ca46bc5b51d05194e2d4919a850f3e5c3298287170523561dd8842918f3ec46b8423989ca1cac3858e61047122f62da82e28fd7166c8749320895312a43f546c78d8e18f245dc5c11bda3ed215fcbf1057d22b6523837915e5224e4ec8a4721222c62445c4431e1509a6263866304d21b4a43ace01156120ce08a8b0e90572dbc08a8a5a8a030dec280416789aa059a3e3cdfd006a0eec21d8aa68f8710ec7ce45cb87a237f466384b70b950cbe1df832e82e72a1c0ee416b93260cac883416782ce05cc0b591aa82cf13542ce901f1056059c5b2479ba1e6404c84846dfa3161b7c8d0476193920efc4e545a18b42270a30fc61d0c3d1c6622984888d8b199c1fa845707711b0e22b8cc68d6702ec51783df026a1442358c5a511110cbe7dd8789065a20c4405832e8d4f32f45d3837d150119163228b4b06ee2e9a322c37b06ea2d420eac72b03a918ae686873c8c4308dc342461f8cfe46922e5c43b1065009626a88d7004917168be86868b4308dc4e2455b93060b3a2aac21b0c55140611b85ca8907198c7cc44178dfa1bbc7c741dd8cd204ac62b879106ce0f6437f890903ba41da0bac72902e90f8e05f80c10d4d0d4e484876a859f) (ReplayFast.packedGroup 6 0xe04566863f2152002c44d808105fd05de0b083a9188205dc39b866b0ce2199459b8acd16022cd433e84bb0daa2bcc3ba800b1a0e0e5c6e7903320d6382c73c417782c20ea462084cd166e09f423584bb159a134417f903304120dfc3cf91450f2e05da268c161075231042668b3704fa12ec55587ab20de0f248f187eb166109f62688161075231045668b0106fe0ddc17f8af30f563b84005827d0ab513462668b010f1e1d5c44d8902899b05841d48c410c6e1d243ce8b87066e08cc1248fc7020e2b34090812505fe2c3c3bf8b2314a233cc58042fb8cfa0bea169c3ff0e260b4c2ab8f60897b04cc78d44478b761c4c49f83ff0d362ebc30a8ec50669107e2a58c2483b704cc0ed40fd8e9203f21f4c07b048200544908eeb12210f8e0ec908e8753279434943458466294217fc351148d0bae1f48dbc8503270415c427387763ef210bc27107160dc20f1c4d70a79074e1eb8fbc812f321c04b930d006d073e1ee8fbd13d228cc25b843b1fc1066631a91ed0de6180a0bdc8ed03310576303818a82ab311c63e411b8c7238fa076c5a90d064672072cbd302ba1ddc2c240b9810e26d203dcf1905723d5c05c8acd00f63d7c072841b04d503967ab8f19057201ec00a92a71ebe451c33583db01722b3460e8c490df2039420382851272131c9ab815501f6111a072c43707f631d407286d705fe304c14040e58d82085c15e40b99e320ae47ab807b183a4a9c59a91471662237c1bd837f15c21a5c523407b9e320ae49538f570e12039459a8b3716022b3408d8b310b5219ec0bd85e30dfe1c043798e59161e02e45918d7d09ae01ec90081930ffe2ecc57983770f1502e678c82b91eae05ec72c8b0f0bc616e438086ff254e2cd459b811b166219ec2d480e5159a03b40c981cf017214cc717919d15e5073e15c85e30e0240cc52391b7066a2b820bdcf571e320ae49538b35166e046c598867b0b5203945668b01077605ec0e78a471bce2cda0e7c4eb05724a9c59a80ed032606cc3f18af282f72c041dd8b35166e35f4900885902831fec41f411b9eae3c6415c92a7166a2c0459b87090e2612f447c821305d61ccc91c84eb133a2c8a072cf571e320ae4953886d24ae431c33983bb07b624842d185b31662039403c811b0d0e200459a8b37160235f433d8dc70c8d046e03c8263166a2cdc580899b10b21fec25d847a81cb19cc86385b305722cc495390cd05820bc41318b35166e2c044cd867b10a6219c25d86b6802b039400a811b0bce495c0a081ce8237039408d867302f601b40e7c73717e20e5c16f830a82f70ea40a0c0e317e1046e21183d707b6103420f83bb01ca005478c82b9254e3d5c28985e1229e046c3808c4926ae401c59880f301f6402c0a8833908920ea40f180b5016e04340e786a104e61b2a08dd14f1a620972072c0151ebe307420683db0846401c62481510f4a420200ac0e5002a19ac08d8ce1042601043848c490f2a261c3018221083e10343d28dc5210205047398b57131d05063a483e3072e416465b40e5802a19ac08d80411892261c20f88a4802b05ec2ee85d707920f4c072811b19c2084c7ab89210d7e244400a82210cb601b420f840d03a60014670814117f642ec670900b0aaa33120e9c65b21761a7c5988ce103a605fc1a241d38d3e2cc428981d3198a118c763839303d60e043f0918483a7074c580890508de39dc2f78e6a84e7078c0e78a3503a622442378c3f0cf630f200ac17b0236248411085dd0bae3384109827305da0052139c11b02f6248467085dd0bae084c11080150d3a2f7c1c9417b81ca046c0208c4914be3b342ef817b00da134410ccec717e105ee02080e500da046c6248ecd0bbe1cdc2af842f07f60fdc01782211b822d8a0a0cb3114d200143c788671c9a2b4447682c481cb046c0208c4901ca34642ef40e58236010484080e5016e02d41ab8ce104263d5c20683d307ae0f2449084230bba244411081411eb6235c675827321023d6c07284490a2633144f28218823701043f7840d0846218c2eb85dd07ae0f4c20f8ce104263d5c08d908106ae3d6c0bd827396623aa46fc8b2e82f701048408f5b06ae33840bd89a91d5237e20bdcb370d5e37e4139817b140e28d2139d06f0999073e0e78a4684331a7c4b281d399aa28d47ae8e9d03a63a0208dc423081a107c277802b005233840a8806d255e3d8437b895501ea046c08e85f9087e0864805869d04e633142aa869f068b25941a24555800a28d47268ad10cfe11bc74042738aaa2cc210cc219095648ec2c68ba3018a09cc5a745558aaa001494d8a4914c5155634e8e4d1bf20d3c2aa4a6597de0dd460b4a359e4a3dbc2f98f5292cb2c0448284bb166d25560a888f4920b3c9c2f78f5490c71fbc20f802b005201043d2826b07522e7c5e647ef8fde01b40a8802919c2210c277821300823d5c42b8bcd203634743798ea710c6001434e8e4d11da0d1679883451d9d23b633f867d165911c67a58e8108e23d9a431c04110ae2f3468e80292036168c0158b35166e23bc1318dc10d572b8457983750d55215e0158029173d1fde08e83368fdf210c01580411eae11248408357016e03943f78bcd0ce612442318e59189a279443147ef816602d4421802b005241a45468283066e0e4c07a92868a570fdc384852b02a200bc11285b912c9))))) (q (q (q (ReplayFast.packedGroup 6 0x6640958e3f04661334122824104921c84015843d0de638cc4c382f10776106c36986790aee18ac3dc8af5157e0a9c51c412b8ad215044a086350cd61d142bb812b027a0d344e5413d9012135476583bb061e27f4814412b8c6a19ac3a289c515a6058c26a8679201a0a8a03ec0ed15be01f4522837d069e276c59b407d81da01f4083813d02562c347268b3723c215841c08ebe827b04f44eb413f827e2cda03ec13f166e01f40768adf069a275c2b3926f23d501f6076807d03b104fe0768e4c80fb2c340768adf1256249c187807d14e2158435d861b0c722c5c5978b2909aa150c2d2834910e205e41c38389102620a4175859b13f6167203ec7470e0e2c340768adf13ae04442a8924f162e1de42ae84850e862ca4677861b165e169403e850115fe3e3c565413d81da0d3456f40ed827a2cdc3a39009162e03b48e38569161a401437b8629066d03b609e8b3720122c5c5478fcb13ae056c076854b02922c342b18d051d6229141a0820916fd04f638b8323027a13044eb91c7090204cc594835d1ef609041248f59173e0f247de8d84827b0c8c0998b2906ba3dec09e89a8806700cc09f45478a5e190a29ec10f0efd0f8e18e83e28a6700a4699452b9c9a2fba008c6990021141e3748dcd0e661cc45de89610566452c5f044db8a92380a268c70319cd13361248fc682db05b470743e38b7e17321f0c9eb07c107667268b3681db402458b84d50a8e05240ec80ed1642121c8d7880f020e0f8c19b830d0dc903b68048b170a8e2a3c59787470e0e479452292d501da2ca4332817b02c503b64588aff111a14744438acb15e20ddc07643e38982133458b8149090e204c1f1880915be46b43a38a8f020e0cdc59786f70b4a1c8431c8b28899b4024260c351166d09f613e92a6896b0f248f1436987ba2424479435986f61e7a1a2c38316a50c6e33187090b6a290c96a860a85c71b641a18c6e80bb04dc02e42db8fb645fc16042d396862d1c41a410d821a006491541db8a12144438184e710e61eba07fc67d1901003e00785630aca2762007c565001e26a407f80050cc61ca43a4911a81ff076c09985570aca15041698a15137619ac6cb86f90e3621ec77e80ff13890b4e0ed81330aca1504169866b1b2e1be407f89e485a71c6c43d89bd0c5e3f6c0408679096e2f744f141db8aca076c68289c483b7159419181db059719ac3c8400f8aca150416582d30e3621e47c3800f05b644249908a050eae28a216dc00f07ae1504169871b10f23e1c16585570aca210c31689cd0b6a18bc990867914060b8c0e78a1a801f04cc2a082d30e3621e47c3887b10360b2c2ab8565140228543179109264219e45128a23001e12d421d92f685a7159431181d313a10b2e2b2854105960b4c31189d085a712ec7ed42cb8a8212ec1eb8fbd1fb50a0e5eb85e084fb198c16d8e50808b01140238ffa846b1c242f5417d844205f20c0c1810a0d07e62d089d083a328b41b6417d850630d4974417785863fb40498275005d05d626a88ae827b434418d87010dee1bf438189b3048209240948fd70f3a24843d58b630e6e061c0f281f902be14ac50887931a3e14d2081c7492055019e0338b371a3a05840338b3702060ea4386813d0c2e2bca09ec161075205dc0818175027a0bfa0bac17d1599019e081817702c20ea40338acd02ea05f60be8af306ee1e8a0becaab161e1dd47eb82cb020e012c005906f252a125432f9047087636b4591417580ce2b340bb8b2b02c20ea417f813d15e60c5c3ba8fd71e7a212c1198f7d16620b4c4498081105104f6566837f0f45019e081817505fe019c57988ad22a61e3433c867d0cfe1f3c59a8b311e9a16ec0e8406782ea0bfc0bb8b2b02c20ea418b87751fae3cf411982431efa2cc409e806705a622ec58c8209083e2cd209ec13d1bea375c1b98929166a098c1c0867d17f105d60bb8b2b02c20ea43868ed11a0a00b40158021161e05d4579872d062e1dd4119906f1efa059c5988e91163105d60b083a91a0a2c3c768838302ea2cd4837816716320e142664175870605841d48d05161e3b44010802b02ee2cac35481030e1a169c33e90a91136227c260836909a6135c26a90730b5e2c8c58c823502fa27ba081c177165605841d4870d0e661cdc13e8d4702ea19d459b8b35160219f41a28ed11a0a00ac0108b0f077e134457983832152355444d8b19106e0d645a1922116462cc42d7810289a319d43ba8233055e481c8238d7c868b058439b83a90e6609f46a38b370e1a05d459a867d02ee2cac17f915315e60c5c3ba8fd7167e08cc121823d056a0abc7be921f09b60dcc5da8b3107020e2c0dd8df519ee0bec0178f890c360fe43a5427d82c20ea43868acd04fa2cdc1478b3509a20bfc1a291d715e50d163368b01159a1cdc1a2877489a32cd456691d700162bca13ec7370d522d8c0b083a902ee2cac566827d0c36134459a866716021aa431e85bb0e6e0c5c3ba8b3f062a38ec6bf8373070214cc33c8fb90cc22c6421d8a6f109e05841d4831702ee0c541b98193103602042bc82ff0ca22c8a299c4bb0bf5134639b85a70cfa02f41e6883715e620342e7427d8d521cdc5b1816102ee2cac1d487751fae08cc0258f7d252a2cc46bf838104fa2cd42238667207613362e58b0084fb05841d481770eea3f5c02592951afe) (q (ReplayFast.packedGroup 6 0x1bc45f5815c828f12640298747143a042c1a6816b1419044626e829e8217014c3a39005020e1bd450e90630216142c622410b8e8e401437b8107066e418c50e8053179604540888a950216285a029c0530e8e401437b8107066e3eac24c8ad306560cb431d8639161a27d4583411785d24ab41ca40538e8e418c0298117200a1bdc083833715a9045e088811500a61d1c8318a3b020e004c085c8e902b9014e3a38fab00a618ec03e405389aa1d1c80286f7020e0cdc33f80530a86058c4e28445028e062a029c6a9020e1d1c7d581150216045c088805302ba004a029c30f0cfe13542a193210c561fac222889b0976014c43885a5078618e447844998e8e401437a81070a1505763a390050dee418c8f086250736062c0ae82df01c644bc0ff801d149a0c2c6c5916d250d05763a3815d072d12062a5926088cb152423243dd817613ec1ee8671025e426c04b446594e638b48e38e24883f188c598441793da083206ad167062a0aa2067c4e30b2d032606480d5019e37c2064ce110192396a1c3cf1506863aba197d2e7093a40fc04c42eb8412107a153c4db0c010a8e2da8da711ae3d6c4f8429f8a960a8a13ec7490636002a127c5a50c41081e1ee84fb16b2012c09d41f98e9209f20eac4e5205a119209dc13b0a2105e61c1873e82eb05a4009c1190752074c4e8817903aa05d400989cb1392046419789c482f32d540fc81d313a20754009817513961d8436f4175857205e40ba81070ac616b428541f98c3605e40e981d51392046400988b9116a093c4db91db18e6081c33c88771a4612644e181f90c4d093e30d82b902f21d143548175020e074c0ea89c90232004c45c88b523b61e2c864878f10ee15bc2bb84b90cde1f040f589c303f225ea0bcc01300fa0ae43c7889b02f21c3c841417985721d1c0098789106205d408c89c5065a093c390417583aa272408c81d313a20ea454789d302ea158c474817882eb074c4e8811907522a3c4e985a50e8e47644e689c5061e07544e5876102e9093e0e989d10c3643dc17541d5854e27641278119138a004c0e981d503f21cbc3e6830f0662041c6a1916283ab0a9c4ec8747049e26dc00981d313a207544e7829f13aa169c3c48119138a367c4ee89c709ae1cb47b589ca853f0a9c7c689d8849f04641278f8d0751093e00989d5049e270c00589c704ca1cbc3ec8f4c849f074c4e889d50b4e004c2d88675002600144ec93350f46271a08cc1d313a2093c03e829f054e27641c38f8d0e8e2a3c19a89d513a6105c08c4387854e27641c3829f03a6274400982330ebe3e344ea4387849e01f40e989d10c46276430e8a8f13a50a7e14f89c885d718cc4e9429f8572093c03e819903a627448048a8f1a0a27344e987bb1395093e15c8ca90026074c38789d3219231cc3d183810d06271c6bf831513a907668f68d1d1c79066600989db0331046608c89c2833327640e9801913a1004e0e989d105d6004c4e481991396003c0e989d1151e1c9c4e9863b02f1004e0cc89cb001e07641e887bf214a35e400989b706f20dfc4e38bdb138506660ec81d313a20a7c30d82a713b2066454789d323da18743788da100f9066614f82a713b2074c4e8838713a6187403e8781139a1d140ec819913860ddc12789c68333074c4e8838713a60a7c15389d90c3a01f43c089cd0c361d1427b87610cde13dc0cc854313490e1e1538a8f13b10bae09989d8853f0a7c15cc9d9054f074c09989d0853f13dc0ec81d313a240243a38a8f139a274c26a85a5053e271c1bb83131386430c83282330ec2105c19a429f83b2093e3148fd683b327141bd89c3075207641d189d483b327141ba89c706fa26dc1bd89c307520c3c0e989d10e8e1c1c28e89c90e5a169c12789cb0ec2076430d8485139a13542a191d2849f074c4e887b50f0a05e44e941d9938a0df44db81d313a20dd44e383a90e8e1c1c28e89c9053e330c433883d100a306c4e687810e8601f47c285ab13a5074e0e9863903b2074c3a387210de63c820ecc24f0d523e140ec854103a61fac07f8c8113a6275433c884308124cba127c1d300fa076409e864f139907660ec89cb03a6093c03e866b11fa1d1431a89cd0e3e13542a186f30aee177c40490a2849f074c15388510d523e140ec89cb049e27342a187eb13a50a9e0ec89cb049e27342a186a903a6214431c8a2b07a63c644a8817b0d3a22647b98041033e4202127c77903a507664a081d383b2074c72c903a83a707644ec89e5049e074c8df424f83b2276436e8aab136e02044e141d993b2093c15c823313923aa44f286dd048207644e189cd12ba274c15387490f3a133419b812114a226da153c07d1f0a17c2127c9d91d52272c4f286dd0eae0f4c4e189d31f7a093c38d807d0f5a21f4366933f17ca26dc1c089a1139d07664ec8513207622e445a81d908d61d5c1e989d31f7a1c6c441882110f23e1c2ce862f264207cc345868913f6166a0ecc9d903b20a9c1dd83c90332202c4f287ab0dba400436689c2854f276415c89c90a2607642b5903b1f7a1c6c43d8883101220840cc82a7259201f2153d0030c6e40a42db88990892010473d908108e6133c7b441d9801e0f5c84d81d3139e27a428b81cf096e3e141f38a748333272c26a92d882f311ac03e8f851e3904f603e812b8c6a19ac2a087451282) (ReplayFast.packedGroup 6 0x242c18b8d6b1156243c0e2891a822b000c099835d123d042e1a78002815302bc6b9896e8147125405140a1997e003633482790381000e001892f00a60284804800d0ad2242c0548917123601dc4f340a980e623341a288c88143014c0e480a10152059c2b188c4815302a44e2805300ee15744f38952815301dc0398d5d10461f6440f87f1103a202c029854126060eec40b8db109ae1d1c3838071245204543de88bf116614744608a911ad6234446c90290b46268a050c1c902ce2332001c92f0e8e1c1c96a80030562003602990090ac63f5c08389170216244a001c0530a8202840068003015207540ec832320122a3c2b185691246242c0ae88c51192042c46583830f062dfa0aec91302ba245a0ecc7470e0e0ac496a41d583aa07644bc807300ea0c4c1c183630fb2228c3a041d98e8e1c1c33192d483ab014c3a3807300e201d40ea81f7045a2a3c6548cf30ac615a431d8d1d0dee2d140ec8e3f066e2f541248df51c9d08b603b8075045a23944a5897706fa49ec4b98d3b11be248a116c22d00ee01d411888e315ba4b3c4ad423180e601d4940422d80e601dc03a928115ba0e0c6d98d3b124507de0ea88fb12f20de402990090ac615a44ca898d03ee23620eac07703aa26ac5478b85124507563958beb1a4206b43a38420839315a402940918cce122424880910415069e0cc81a70aa6153458141a7834e06620b3c34d06a2019c02985410ac64024569816715a9057633f816282a3158c02940cf8cfe0572063c151019e031c1d44189a2620b0a0a8c999018e155c27187110c82165c2058724819f033c11e8999078e382464b40cf93320f641e38a7d018e155c09c8aa90669031e4cc80c70e160a3c06383c709c61df4320811f092a00bc0638669078e3edc0678cad0e1609dc64e865f088a11742e287131371031e6568fb709c61df40a8818907ae031c00b855700a6471c0ea86a706a600a406792e70392098c1168cf502fe323c34f8a968393262434341898aae014c7db8cad02a2005c06383c707ae0eec271877d12522f1c5e4933d04c631e48dd8c95108a127c34f9073077a2cd20a8c0c7078e0f5c271877d02a22f1c11091c704a1054606783c709c61df42ab870b0312089401787af02a20f0c0c641899f6e155c0e48151023e318c2be92af081a06220e4c7111f6e08cc1e383d709c61df4017823d010e1a9c389871116620f5c1dd86b102ff1e8c6064159805e24b487d40c79f6e155c656815904aa031c0bf8ca305ed05fe0ac80c70c82047c2ab8255078e0f5c271877d1f6e033c65687af125a09d45ed8cf50d0e1cdc0e4817f0e460e2c5f8823106061b1c6878c7b0db508c65d18bf08393401c1748230818f0f1c271877d019e1c2c0638713043608940a8802e818f155c0ac8255078e138c3be8fb7018e109413582bf067a164c6518cd903910afe135855702b209541eb84e30efa3edc15f82d31946164a169c13117b6094215fc11f018e0f1c1eb80cf09c61c2c3ed8711073e18f2135c0c70aae056412a83c707ae3edc6568a6b0c8204c41358c7909b218f2135d03f1946414c21f891d057d0726196802e818f19042ab815904aa0f1c1eb84e30efa3edc656813104a20884063806d1a2201bc29b894903920b7c15f41c9871e03146878c78818f0f5c09884e30aae056408f870b019e072437b8cad086e031c0c7813107ae138c3be82510442047c2ab815904aa0f1c7db80cf195a1c2c29487590fba31e4943832f1d7105662ab840d0b8e0564206840b07fe0f5c65684e3080e1f4c1e380cf0e160b4c014823d0446089429382210e221f74183837304d61aac09986c885a7138c3be8e4682b332b47db83fb02b20bdc271877d06a60fec1ff83d7195a138c3be840708160f1c49683a71f6e005c1dd82750d0e1cdc2ac8b31027e0b4c59542f7a07e414c21f891d05750566206855718a1033e2ab8cad09c61ccc28589991c2a0f1c87a9041019e3edc0ac848105ee1a1c1619019074912066f7821f0749033e2ab872d0e52266487a805319461bc4271850b206214b40678bad081610346918766888b196c4d7865e878710342118f60809f013c0208430849f0dec12743a396f204cc5b9432d8446088428a8fd4865318ec706429f9fc60aea143c0b5016e133c184828680a71d1c7d5863b00a5062e1e286c480a701f40299321113e1d7433f874717023eaa0aed1850f1e3e2a0a3cf7d065217dc3c640538e8e3eac31c8747028e014c50e8fab02ba186c2808b2482bb051c0ae816b86ea1e8a0aec7471f56401450e8ac70c7601f430d86f715da0e8c5968fcf02ba447c477415d80fa2cb417d8b24828f287456d81470e8e401437a8a1d02ba40b4584415d943a2bec0ae8147143a2c243a38fab0c7218ec80286f7066e148c50e8fcb0c361bcc831813102b603b459284bb1fba19e425d823302d63184564909b047a08841dd86770cc2174c21d8141107905ae2c78d95070212040094147828e05763a39063143a2c520a3c0530217441486f40538e8e401437b8107066e014c50e8adb0932042c50e80531611042e3a38fab0c7604540b581470216014c08387471f56186c8028a1d02ba2abc54284bb0a86282c7ee887724c22ab433c837b10d60e046808a5682d71264083814702d6014c50e8b09022a29020b5c747200a))) (q (ReplayFast.packedGroup 6 0xfec10280010e0e1c2c3868fbf161e2b8458c8ddf09aa103c2048e451baa291c25d8dfd160100ce384870d010e00cc02dc7090e1a0c141268707136a000453f870b0e0e0c14386822b00020bc437787350e721e2c1d2856f1ac6055411d854313162bf41508bfc806700cc384870707fa0342019c1610066020c17e810d07f2016c086808305fa031437586e70e6a1a8c30883970e0e1c3438490d50e1600043768a2d040607ec88a8af31b1a0dd4188835f02fe1e2441d85c91ac5016e062805b0397080c6f2419d982e19f460a410d8e121c1c06840838e121bac37387071d923b1c18582050faa41ca019c7090e0e1c3405980b701c6039c06f8303081626d46af8ca51a52332401987d3021a11bc6ad40339992332c3b287710e161ce4386846b092200cc04181c70396338c68a80f5009906061df84f8821b1c1c58040d1a0e6060a05ec6eb0e7231b2035c0c1016e09a2000c06b22ae1c3438480870e0e0004030810d0a261bb4601821b0abe0344318807d017a102c5d189b5194a21fc215841c817b1bb498f870d0e0e2b84187870916561b9c39a873905da42245918b3509ae169c43880bc81a31bb408680610abe4c7c60180010dd632e48b783d909664362035c061021a1bac376861b1806157c8b783d9263e067425990d91919000639a839700021bb408680610abe4c7c1ff870d02ce17a428989191a7234fc24b806b1d150006376810d00c2000410d40618e1a059c38382b880031c340b380d10ec641d439a839705be04342f485130e121c1c0ff843f00020fc4249849708162e8c04389b51abd00062898735072e0b7c0ff843f000204341ff80610e1a36d42098ce9030216646dc443f821a0ffc376819d03461ecc2138c588827144c000843119d2157c44a440b8e121c345d1824c87b31bac37380c30fa9081638487070e1a27da0c1c7070d3a1a7c6f5410d8306081438383fb16620434178807d0bee19fc84342058e0e0434384907283071c1c1fd87091655043621f840b021a2454061898b040a49d2086c70b07b2038c03783050e121c1c386824d0826060c2248087136a07ac0868ce28827102c21f83d901c61b9c37685d1082614d44c58914887f0f6407183050a261b9c37686cf085a106429d806f083b1c24386824d0e0e021c00089b519c5102e18287070e1a2f0c1d486e70dda337c1018dc2840b08142588d2c87b31c1c1ec870d07510f66384870d060a093417887070abe0f641fd89b51aa635842cc8d2887f71c24386808687b3157c29c8c5112290856121821480e701cc67f410f821e1e6a1e1c4e101510ebe33e8855113a4cdc20e4399801a16ec65f42e1863a299a115c64500161f82104c2e1073105b61d78fb2827b059c007412b8c6a29c402987450c6a19ac35484851a7644d41de82c31c7e056c266802b04561eac0098027025604f40b682091d3e2c521dec167002508ae115840f1ad90e9e4c28a4a874b1e3c2bb412b825628ea1cfc4e70eb50e563168014871f1c242204003800642d202bc00300ad0d8e001904e868b12cc055433d987a2d841328bf4865f1c042de87f6865b4524598432b839218f215ac775056a424a11ecf47171a08f45cf42f7a20215c2176c4eb07f6162c29a42d39d920e4a161c7471c7e07248c342bf88d233cc23142b1984e437c610423184620e52157d20f1d0a189a152c6370cd600742668b868547083c81541d583d6269c04d81d5072509ae22b8a2084631dd406a8d7e803b007442b422d82ce28220fbc38315d107661d883b70c3107567eb903e838b1a745f982ed0f8e328a0e0c341207105761579294822b20cc570402586560092052c1150272049405284e712222e3208ac3d71926092412089f90217019c00740a587ae3ea404fc067057101de55b867d156901d625d81ef254e0eec30d920319664692039d22d23510116022809e80e33c7c59840498cce114c28c86588007000c099891f009201dc1a88071123604641ae82410492471c5cf891307923ef47fe4049809201c6001834f120d0126039804919e6000c03a891f121e1b741ae84cd120208cc052814d11b901260398049000601dc03a8071000a1c6c23280ed123e24941ae82411fa605744ae834110821934491407180e6000c48f835d0b6a1994120824906a2046442b8b9f12420fd2024c04900e2247c039c133000501c643c8f8710f621f4001807500e201cc36e835d0466042c4a28115133e0704430897f029a23ec0528f81122107064a2800b010223ea08ac31700ee22aa085c72d12e901ce0388c2d00060d3c4b3407190f61c2440d87d100e601dc03889790e9219ac2ba92d512e1012600181330092247a038c07300ea3592024c00302660454145887b02ba4b2c35488791f0e1b74038867902162b740bc894b09c2070427f804912d612d435f41c18d3a02a613c84ff054501c60e0811510f605743e880710151070643d815d0b6a2492054c0030dba01cc03a8add177235944a5407190f61fd43e8887d00ee01c43de8d6b015207041be8788815302bc0548cfd12f9070647b8bb911c9045643d885300ee01d46e9811482bb214c9584115924a000c0998115127a21ec40d807300ee4b4c43c8f8710f61fd44308d731269045643d87f50f7221f403b807100ea042c483811504660a941bf837711ba) (q (ReplayFast.packedGroup 6 0x1d4c2c48583222604040db80fb0b2a218c657852102e2063415c405180b20144041c45d0966161a02cc05900c7000495386f50e0613cc2c082f50d861ec202cc6650b6a28dc22e80518b220e4a026c1c5040640fc68d80c4807716d43328283254e254422c88bd01120b9c1108ca1005e3fa46e58533037612cc49d8e7d098a17fa001c843079216d477980190e8e199414192a70062084c00183fd08121044206803b04423284017804d172201447c18afd22ce07e409f8fbf1bf1014689780f5066e06341de404d80021cac32a86050202162201dc843003200c4001840d0b6a102410983c91e423bcc7288609000200642da866505061cac01d804d0e0a2a341de404da54e0bd41de403b800216d43328283254e1cac01d870309e60bd43618191071e06b48c0403b80021c141128a8d125a0c843068e8e806319942a3803a800700042da86651e424a9c3a78baf0e5608d406586130d321a6c001804d1de61d1c7df803106ae32dc86c82d31d9a053c02c4031a54e1d3c5d7872b046a184c34c8ef30cf2210c1c980ab0b0a44bc018833711ea0ef2026c43703ea329c8c081748007184c953874f175e1cac11a86990106210c33c8ef30e8e15ac0018585142223d4018c843079216d495380f51d9a244402681b31c5e31ca001cbaf0e564a9c3a782351de615ac0b086130cca032c42488430846106c34d86990bd218fc2bf8595015608040f682d307260a2c018805100063502028c0510f4e0b5476b8ee31c3a018c736405180a2032470c8ed500c63b7a064c2d106863aaa028ce6505a2399a001c0c9070e125c0288e571be60364001405180a238641a18e0481931e9c0648f3506963ada064c497202a036406440838ee6160a00cc0192012020c00c81c9151e056c08c8b1100321d1c08b80530ac615042c78b0511a605246ca838108ed020e00c81c90106059c4e240838032014c2b181c9010608b49278012819f1d0486e8c1a80bf1d2418d4019964604cc00c8b1b069e0d4456b81d30dba0c945b582a500be2b0c5748b6d160902f660d90dd114d029e261871880d319e433f832c803301a459180190ff901a6029856303921574034408382ce284a034ca3d00d2004a00cc0a70032020c02987470392158c42586f7062e32a45b1408380322a3c05e80d10032020c029874703920ca407685410f1e20a40678a9d204e286a067c61d019d03460538b1b1a3a034404180ed15ee2c7425d861e81a32a3c00cc019164502f658d80a79882006459180a70c721d1c71f91ed04821bc437b8dd9066e199417c8b62814f00640958b228033034405e80a7003207dc5748ac316360c4c1a8835d049209048cc81d3163e215c16b40d1802e08cc05e80a70106034400c8b1b147a2b0c0fb8af7230a053433c826304ca394458f40d1814e2ba205ec6dd00322c6a053c019163602f418b80a6817b301c1ae824104661b7418b8a3d15860d447eb81d3176a0474131826b029a2bda041c0d11636020c00c8b22810711f43968083147a1d1c05e82b50735034604180d101c61b7412280e706f2046c55140e782363022071c0e314a60de45a640e386ee0dfc53b40d1947a02f46f18082817b0dfc56140a786ba1b741208524810728f41be8ad680d32c440878b0480c3170c014827f063a0b84044851480b745242dd915c807740648a440338c3a107a012cf4518c900068c787390dd600cc01d8d272032196c00087070e163efc38487070e1a29fc0439157166a2b8459584d50b4e0c3c01291ce80771c24386803b0066018419583050c3600043838a7f010e455c5708b2b09aa2cc44da830f218500ee01986eb0dce00ec20c842d0c32000439a8397068a1c1c38581548077000403087351c721cd41cb83810a821c1c3868a7f1c86455a019c7070e1a0ea401983fb0076038c0738437086615041dd870b01be039c07180b70166058438486eb0dce1c1c38683090606102c4da8205194a33246ab8d5f161e41cc86a8ccb092e17a430a87630f0e41d413383ed07e211ac26f8a7b089500ee1fd80330e121bac37387070e721c3401d8bdf00b601a4126830b136a355c75e861501a101a602d86eb0e7200ec5ef83fb00661c2437386ef0e6a1c1c376830520e6340c30a8ba31efe029c88a90190f0e197c00f802d010601a4524839681071c1c230849b04b501a65c78dcb0a7d016e01d83fb0066016c05e8de480b708141828dbf0dd61ce45ef86e70dde2e8c7bf805b0c2a40646c780690396368c1ad8d2503fa3792034c70715e5016e10283050e0e2cc412f85911af617cc6f5403b87f600cc01d8205060a0bf402d810d0d461eca02dc3fb040a0bf4019805b04be1ecc2598de480b70fec102830500661bac3738615030500ee01980010e121bac373870700b641cc2f486150f66020c25384ad096637246dd8dd1209a1f943f687a90eda00ec6708d6280771c1c3858069007632d46d5842302ab3efc6ed408380661c1c384805b20e61ecc1fd808305fa1a8a02dc3fb00b5034639a87070e722cc489a8d4c806700cc00087090dce1cd4383870d0dda0fec068830500d609344da8ebd1ee2405c3b98d6281a30fec39c803300021c2437387070e1a03448398d0302aa3b2412689b50b2a358a0aac7070e121c3486a86eb0e722f7c37783031efe05ac57940d180fa) (ReplayFast.packedGroup 6 0x2c2202fc1c11e5501361a881d2807b0d442da866500060d74120895d121a092408c91c7003a0a945cf89211d6603b40c583f718860fd421d80191ffa2bd40d08b08802f36cc1a08194802b005c00186dd002a347430d8005088e41b200bc0030dba04cc25e91c7160e153c00a8d1d01da08f40168f47003a1c6c44088790eba3e1c8848b27092a19a41c281e315f2006436882c4802b000c36e81331a3a00f2001c017051601341a78717002a14ac0438ad10976000c53f87d7018e039441785f080070d3c38b80150a56013400b8ad10976000c2a4926101fe232c6458381128e3c245674017810e017c00a834f15b6005c3168003009a1c5c29581c715a22ae423c8de711aa096200bc62d0006071c026801702ce0d3c4e287170a82153c2a48c0b14fe40c41ca893680bf000c1a78015038e1c5c295847917ed01361a7801b0e2e00542958087105e1d5c7978ee92439005600181c7002a03f4043401582ce0d3c4e280150abe021c00181c7002e3474683863704662ae4568814300fe0abc41782731cf500561a7808700061c5c31b866b1a3a1d2455c8a7f010215242bb400382660d3c0b389c512ae02240268087181620bc001871b01d6393468e827d00be3cda001c61b000a3ef433283bb002a006400180a881131f1456c404d809a006c568404d809a021c56883d31f7901361a7810102ce27140438c0b15a220bc14086650b6a02bc093871b225202240264101869e2b740438ad1015e002c79940fba0860062065c3cb019503de2c1801881cf4a4c00c40e595b61b74563406f8e620e6c03780e50dfa0cd41de406f80de038c136406f81ce079480780e50e6631ac37887310e5a1bec0378185072e07245248dc31f7e3772073c2fd0e621cb4877839681cb1bf407290d120f20acc28381e681cb1cc48c3822e81c71cb452490f481b3340413c86690cba44fc19340d1805a02d413d40378cda1d2401b40cb87be2982000c00108010326000828e817700043a640ab80023b02054c00125a9029e00082dc814b00045cb40978002307a046c0010ea1020e0008cb680e300044f7406380021812030c00112990176000880280b3000407b40518002422a023c00104a500ee0009238806f000439d402780021c1200dc1510036009c09e8058804f00ec02884bc803700ec02884bd0002009c656858f00a2011c1e887570ce2042452c8a5d0e2a090412483691212006c01b83b712a21dec216826d0e0901663388051008e0f4428490a502761bfc919405180762cec09880870076009c00c8b3b026232b40e78a7e8077011c01d802704b5011e68283d118ae0ea201dc03b00a204dc023405187a201941a387b7143e07ac04a80510015011e1e8803b004e048c09a80470d6621d40178059012a002c22b82cf092a2dda02cc03b07a2019401380470d6604d40918e35091e109c10583a10016016462f882680b33bbc128849a808f04d41e88065068e00b40238c8700a3029c0ee4047812a0784170800a807732b401d86710cea199c023813308ca00146c2806314a9011e01d866d0cce19d43388027195a006402382b900a201742a08059214901763c4878f102a20a481384871531016601d86670ce2011c01383d10cea142438184d1176a007c536815d0ee9011e013803b0cea00641e88565167604bc098850901761f84269879f0f1a205c7c3857303264b6c494403b808e00ec02c83a88077000430b803b004e32b402383d10b1e0174288850f09d23fec0d88b3f04420adc2688eb51c6a2124038405d80020c5c30b803b004e32b439683d1176a4064030802d0176017445d8271010638d40b68e4125061c52041c2b70ee901c62078427250601c202ec31700ba0be2030c1391c1201845ed809680b30f4401380190aca2cec097848d0a122f6c26987e10f8600da01dc027008e02941de83d10aca076c01d4047a15a32b40998027008e1194002871b10fa016403184bd167612345ed8a550f11018e8e38f1a80b300041e8872d195a1d5c27d87150076016452c8a5d01060c5c1249237006d00ee2b2803a80b304f4103404787a2018424684bd0eae07bc054884304d601641258e13008e109c71a405986d2020c14d405197263c5c523837f05d60e8a013cab3004e1d5c25e810b213d009e013909f084e014422a800f07a2410c02c8063010704941e080a480c704f484f40598c7a33cc0b34051919e0b6431e402787a22acc656802708920164028843280b3139465684c308fe1dcc1834027a13e003c0b3800109ca0f44821872b195a04dc09c81250e2a009c33a808d1bb225b416d8f12804f0f448218139026e2acc84f87c9004e3f34214839a804f0f448218139024a297c656909f156603948398027001d01462729017060e12bc3b9404d83c6006201dcc1107b9005655392730876201c6b88f871f61000e00c80030cca16d401d865b254e210c1e48221050600545c591670725005695386650b6a00ec32d82210506196422e82e50e9200548b2804d1ab23e0a00ac00110860f2495386650b6a00ec32d82210cb2117449082e50e920a0c1e183a7125a306465780c51956165400a85312252394c0b487ab033100ee01d86650b6a1d245f991790106018c51b403b8002210c1e4803b0e8e16d43328283254e01443488293181e088465089211716)))) (q (q (ReplayFast.packedGroup 6 0x2a20d6c981044a006425581e7145a0aac1b8419583ea065400c41058366362a047c99103d9018639680610366094c35e81050956089438181f903ee0dbc35f81590722023c14f41058366085c4c080c5146228b462f87030e020c7c18e837107e60ab41128b67020906560fe81ff0189018668e8de301da138404f80af00c2296c063819508862e143eb8198832b1f5c0cc85a9032901860308de30f8a0ef2030c0af1a3a378c07684e1013e01840e783bb047e1f5c1f1814b035a3a34221838105ee1d0211fc09f033216a412e8195829e0c3c26b8871113606520e7c4e1015e027c33991e304be0662030c261033216cc05784e1013e347433988f923c612d4316823f048e0eec114806108863d8c0e788f884c3138404f80af04bf042412ec4431709018603081ac839f18b48f185b31d663a340e7903d0bb506b609d814f027e19f40d6425b827e031c0a74259a3c60662129c1b3044e021c00c86ff076a19cc0ac86bf18d21792113c1b3044d094600d8085062e04e4075853d057208f47eb8261117609440e0809f04c6169c477425186c20dcc07a9054816b09c40618317016a0742042c675012a08445f480851666130c2658dfb04a2031448e82df23fd09460d58d8a800f17e40c680068483030405b84a88477310407642398cfe01f2069c10301a6054208ac1150271011e0dd80468287364c412809f0b4e05ec444878b02861fc423a423180fe142a117c4a11b2508b62b684f4845715b42c942298ada119a00cc5850031089e2c38018844b162400c421f88a2006210dc4590031082e22e8018837306e400c420788be0062102c45b0031080e22a801883ff162c00c41fd8b1a00620ddc1bb003106ce0d9801883f313c400c41f789e600620fac4eb003107362a181cc83e716fc19741f18e920a1a09bc5b5026d072e26381ca83bf0c6486741d38e92239a0d6c5430c55034600f80d0806300c467d4191879e0e7a0c5c1d3035905b605a81de82cb165488c8592826f19944ef409d92620272040c5c10315009630d81c1004a027c07e867d052d009607e802502160ddc0e340258d5207c4075863d01fa00941bd837f01da04e48e38165026e230c080816d03ca006481d819316b90096354863d03e203ac04081c10c3611ac3c6872f0d0a20643e686e1004a03b4126834d06621fcc00781070322147c688842b031a12ec72e40258f3e20848e381650202009400c88c302fd020607e8233017235bc8e3816502720204414817e83e3070430d80fd03e208cc05c8299051a1e243c6883110161f3c12b8f4d020e3fec08541f183820efc30d80fd198220c43c4829d0976316a0f6cd0b0a11013633482791db632fc163804d0a061a1a0f5c649223e42a20f1c749062e0cd40748231167e2a2c51641e182761cf488481950cf2388c04f41dd9a5e06620edc1171a1205420e9cd1d0305050e0a182370291073e18f822683971a5461741c78f46042a0e2c0eb0387006c0844025a1922dc488b4003800600920e0c003165501a60018068833b000c0ce41bf800608aa0dbc003067906c600182b080ef000c03b4115800604520d6c00314c90686001882a8333000c59841958006293a0c6c0032065061600188ac8307000c322417f8006224a0bdc0030fc105d600186a682e3000c0e1416d800636620b3c0030d3d0586001868c82bb000c0f8414b8006052a0aac00318fd05460018c00829f000c610414980062d820a1c003176d04fe0018c268277000c61f41398006291a09ac003151104ce0018ab6824b000c5d3412380062f1208dc00316dd04660018b94822f000c5fa410f8006305a086c00317f9042e0018af28213000c580410380062de2080c003163103f60018acc81db000c57040eb80062c3a072c003152502a60018c6680cf000c033409f80062cd2044c003013d021e416801880ff139400c406b892a028202fd01904ba0ba420140578cce08a41678042809b0c0c5d18a2d03720dc201ec3d72052012c7e18932802f257410f8212802b2f3437985b9047206fa002c20f205643444d987310e061bdc7818c048007000c00b800500fa0a94026400580be005c00a871b1106208400180050036471c9648e54802b000c1ae824104923ef41e48b9f0099001601e805f000a005438d887d0d9a2afc56084d505c500f602f8003002e0d7412082490e2e00f401584cd00ae03b202fc00508c9015e00b8717000600541ae8249048200f41e48fbd000a015c51d8ac106a204646c2832506ee2b9a02bc0170e2e000c1ae8249048200f41e48fbd0e3621e4408839d0c5e31bc340867f1fb63f6425f81f300ae0d0c28d403d887a2e7c17f81d2802f001400181330e2e12f458991c70a922c1c26a82e3002e28fc107860f020641ca00bc133002a00145898ac506fe0a9c4c9874916510016001801502661c5c00b84bd158a471c2af8b070a9e001401e861b088e41cc3a48663050e0a8c1cb839b00d628fc1c082df122a020466b82551c561c7201ec017000604cc25e91c7160e153c38d887b002a2b14945808106ee28fc1928aea800b005c0018133097a471c583854f002a2b140028b270e36475c43d8aeb0102002c51f4017807a0014001835d048225747e58249009a471c00e82a50abe2e7c4908c490d3a05ec1fb8c430876017c2a78b0b002e) (q (ReplayFast.packedGroup 6 0x14b4079803f0efa3c347768435096e131c14283bb0286059402381bc80e3018c320855709c604c4296406393e6031c2ab80630a8a0194031807304661cbc3cc85570a8a031c00d89f300ea30c419c8107026201c415c40758aae1514063801b13e6138c7d48fc50572041c038c071027101ce03189f3038206642d284e311120eec7d482b913e6155c0318545038206642d2801b018e3f14083872f0d0a1e646488071831a3692031c9f30036031c03080b90e92018c036c10901fa294409c406393e6031c00d802280c3018438983ff00c60f5c1f040638c82155c27180610a5a04c45cc91bb007e047c09783ff018e27cc05c824d0ede018c30d8baf00e1018e27180610c82155c2968131018e27cc05c81c100c22e644f980c70c82155c271852d026205ec4cc83bb1f7501864f980c70aae138c0cc8e59038241cc2d280610a8a018c032c0fd06fe04e2031c1c122460eec284406193e6070405c86850023060c008817a80bf0d8482a837280b7030c01d841680a30664028809e80af1e2c03a87f1046630ec7f5814c80934c2c2ba819b01c9010e985810c806b110c0db401f8006002600880090cca002a004c0110006016c02f85b5003e00240d581af1e420f4c4af826b068e012482d80c5145a03440218057186e049c020842719360ae200fc05b00be00d400f80eb002201ac018807d021212ec03985511f7e0ae41098325033203b411c806280bf000c005405b800609f4008405182ce194a00fc01b0006008a008c06b003e0dec008805100ca00d4004819313fe006c075401180d60704001801f046e0dec008810900b6008e033802280b703ac7df81808047147c15c401f81da0c9404440118006002c04480110366018417083f316f90046001800b00be02142dd80891f6e1cb40439019002208742af80230e6e344c00f802d07ca016c33082191b25016e69b806d0bf9008e80c87130b76016c32f869b0d32421401d40118006406400585bb064a0934035872d00ca049c078801119a2333c00480eb0a5e010c6e0843b0326020c04592bb00460dec86a40878006002c02f808501120c94126857b010e0194093800916fa02ac1b58cd0810f16ec7dc8679224a186c03e911d0211021638985bb0cc6014461188250d1e00d480c81d91b26090497c405f81120c9403581c10332017c0428091010e03b41bd8c730bda093a043c1c103323edc001800b0cc603ac01a84d700be02e412680871db902463a48eef04120e2c18082ee810f01ac2af8ef9010e0c34761837b01d9021e2cc8ef71df6306471440858332022419281c100d641cc12780ec810319fc0cc4079895a364a039c9ad0fd60eec12c406b800603f2031c37b18e5016633c867f0876077201ac1b300b10026001800b05c2002405b81e507e6485c039803507de02240408b7c806b000c00580110e2a025424a802f01760eb402440098006002c02c81e703ca0fcc08380350876217c00480b3011603741158d9300560ec41d584310a82018c0af8dad032e0ae428f83250296046c091837b1f39018e033855f057100261708009013628c418f8090806b000c00583f303ce016401a8a5b045602cc1c6809b070a010a01ac003001601ac65881e5020e0fcc0f382e100b20214059808b01c2037c06e80870702018c43a83ef01f2412c11681b1075a0ecc0cb82b9064a00d421981e9017201f40128f0080c7000c005806b19620d941c081e700f20fcc170872d00c60256252808880c700bc24a85ff0cb2018c1dc83bb00fa04243a084bb256e11ea043c1e707e6021406f8392810b000c005809b146201ce381808112590166001800b00b2082c113822509662f9a035ceef06e60dc4380917a80b3000c005806105c21cb40f381e507e62e24496802f06e6021c0fb80f3094a25640cf82250572037432b80590a4205a2030c1f9040e089201ac27f12421d540f7400d823205748d240038006041468e80610382003404f85a7000606cc01a838100d60894269870303f207dc1a48159042a0c3c076406b806a0e0400181b3042e2604006809f08761f4c92c8db3145a066410284ab035a021c37a86ff02b21fa430c4035800606cc1b787030359003600181b304f228bc1b8820b0019000e00180351a3a027c039806b000604ec22180610382169c04286e3061a15c486d836e80e7000c6c5406b8006362c001806b013e01840e085a7133a01cc09f80c7029e135c04a826311dd02561b8837307020c341a44073933a1aa426e81e11136214c4388a790c9101ae001803584f2375c1b887010141000e03081c10326347403580ed00e6027c2d381cf012a19d4396800304ea100c0418188800701840e081931a3a01ac0768073013e169c0e7800300364424054830f09ae3fdc67f400380c2070404f85a706aa226c44f88a1106e206c3ae88210aea33fc21d8cc7006a0eec06584b722c202a4001859f0d6e23bc06b844e839f027c1878085133a19f4884833f113604fc40d80c719fe053a042c13b0886339417984d702aa031c0544073832601cc47f8d01087619e42ba881711421cf2039cd1d070201840e082c7073208cc0cc8d1700f901ae68e81af03260c5c108807300d6360a039c085013e01cc44d881b19fe445c5ad825a80e701840e085a7062e44243a0813b07020db41318bff00e6) (ReplayFast.packedGroup 6 0x7c085400781d6042c00080071f7e04040018fd7020e13548c6800100c9000e00180ec8003000c076800118820702000c0eb005e04241df80470072000415c85510a0a202441492c8800300e4075802f02120efc02384bb02de066401d800301da157c0f9823d09da4c7c000802d00861dd475681850065010e19980a501c637ba016c00301da3d1c075802f02120efc7eb833b066e061411985af1f7500060168f470abe01bc75d8129000210ac2128e92807303ac0178109077e011c25d816f0332000c076828b020e22dc085838300ce0ae419d8f47066e08cc2d78c5b15363eec2fd81d700720b34066403b805e0424075800301da011c080803b03823efc25d80bd019e03fc02d810a8077000c11d40338f161e243f3880b04ad00be02a802f021600ec09c402f806610ec023800301da077c021804904a2027c18b8009048609140e0802f254a0dcc1c0826317f100be0dc81bb005e0f1422680b51305012600180ed062e011c1ea87751bae1bfc3798251048606ec05d404380ba011a019c04700860124019805d8cf219f406c809e8067000c0768009048a070411980470066017404f9355129d01762dd83d4806706640198d171c4e016e1c08d81013d0126024810b0077011c1bc83830075012602a81388087015402480430271012600180ed04a2011a021c055008604341bc8f9b0091010e023800301da010c1bc853d039a0ae40a8805b1db2027a02dc3850479010e3c692bb1032066c0214055800603b4057820f0111000e0b5810b00060df402a40038006011c02d82790cd201a4639405b8f1a027c59e804680070174001832302f6001c833805a80bb03ac0b5810b05160174191800714fd017626a80030a86391409c405b80060c8c08d81a121e6040a02ac13900070154001816b0215015600f81c70646060c1bd806a809b12ec08b4047808e03b403e8d1d01fa0dec718404780fa011c3a48d1d01d603f408091071326041c1bb8fd70215011e044801d0abe011c31b83e8808f157c68e8007009a0cd442e83f71286054c023404d9a3a001c00281710382157c00e82331c76015438186fd0dee1c04026833311b601740cc915b0b4a016c7d3843880b713247148cdf02da027c0758a0f021101563a48d1d0466001402a84c900d9015668e80050e920cdc75280e9025a041c00381710abe015405f80c102a6337c0c7838104aa07ec20681951a3a38ec0e0805b0cc63a1c33c918480b7347415f848b00e1015668e8007008d013631883ff175d0116295818b06fa0dec0358132807700dc0409184806f1e348c287cf0cf219f47a6809f04c6352200cc07f0aca08c428483c700c20062014c067001d009e0018138801300241c681b906e209e404f80c104c63b4c07680b314620c743808703036a000c112843b1742070402f927a8013002417e838b04e23fca004c0031a3a1dd407680270dee1c0401b8045009a00a4396870300760154039800900b60312039c7010dee1c0c68e8ba3014e015402dc0f7041a01ca02ac1c1013e10ec92c87d30c32059c02f826e803308944a48018806f009c3808037174632fc02d40378042009c38187750006015400480c50132081401b82ba80133b6c04f80ed005207040048fed073500263818d1d0006098c1b58225003210ec0cf927b1ad200fc1be8859026604d4004814080b700843ba8d1d004e03b418f86f70e06000c3968ba3040a03dc02d807382ce31cc02fc37d0271015601387030cea0114101822501ee0dac15e81a3078a1132022c08d0cea0c7c381892d02ee024c5d182c1043e00de1b5822480531c0418e831f1741009e3ba80271a3a01f2013c0ed0052027c00180271e0e070409c85a706fa289c3c787ff113607aa013c09f0cfa000c14581990b52009c01b81c10ce6011435a82f1057a098c90c899a808b19cc33e861b10da3c6492b83db12421a1c0dd826306de3eb44cd4037833216a4013867d06aa0ebc019883905f619342d586b524c6015416480db092e0e241b140298e5a19a413c8d830106225a013c86710ca214c7c381ea801303941df8134800f002401f802706460454013832302f6011401b803f004e00a419186370f4a01ec04e8006808b02e43e540378e5a00dc014c07d008a009c191817b007e03f41ac8789100a3fc402f8029013e4bc41198237038207bc1dd8c5301d5017e07e8045004e017c04f80298cfa00a202fc32302f61e347c387cb046608dc0e081ef077604e46f381090436231a022c027007e0c8c08a4029804e0c8c0bd8c72804f0194022802718e608e40cc402781da1cb418b8027121a08d2013c05f0e5a03b418b80a50e2600a401385bf00e604747eb402989de07d4014877480e703b418b803f1095017e39680ed062e1c4c2dd8097004e07d418a831700bd0116064804480e301943cf880501d6135c144810880530c5c426802907d64152022c0ed013e01140cc868300e20e046bf826300ca194a038c065230901163a48071062e00fc039804503c6212a039c6310e920c5c336888f0396074c3ba82a903a101c639687a080c703b40ba837d014604d409980770589018607a81bd20920512023c749084100a6014831d1faa08841b09054807f39642ab8e9700e2018c3b484e30aae46ec10080610c6233c41ff8713173227cc0e0801b018e))) (q (ReplayFast.packedGroup 6 0x402473781a5033e065a001c00103921d1c3ba91870026402400181b314b6065a001cfd702420c5c3ba83731faa000c000877501aa39ba002c00100a6158c0e48a8f025632a431d81f11a3a1bdc3798e3f109606a4002838d0906002a002c0010c7607248048c2b0586004c0ad81968007000449086391086258c0054001801e001c0068003000a00240c1878d1032004408780010e6e264a008c003000e00240c187a280130034002800f000e000c0768009038d0006000803f02a231cc02c8f788013000400d8003007e01140ba837502e60544026811105710016000801b001e001c0068005000600fc04f801101da392c0e085a700120dd40ce81da8013027c3c48017133a0022008c09f000200fc0c1872f0f1a005c3ec881908863de4069400f800201fc00783670111003e000801b00fe001c0018175002203b4187872f001e1f3433483a90efa15943b5823104ee041c908868680230004003800500223bcc00740118002001c00181750e5e1f3400a830f07521594118810701720cc2007c0010036006404440078002006c0034009800200fc4758154800f000c076801f00be001c00780051f46388a003c00d000200fc04f80070f1a31dc004881902aa04ec8e4807e800f000c007800701d9002604f8003001e03b400f800d000200fc397878f0f1a1f34414881918ee05540999091061e0ae400491c90275002600180ed000200241198331020e470a007c00d00fa000400d8003003e0424007817b01fa1e3c44d813900ae442404f400f82f602e4007878f10ce042412680b90d7212ec0c680251cc64a8c787400f821204e407e8c730d5a189a006c001003600340008d1d000a000c01f800f038218c405c824d0022032404f85a7021200740108a5b00fe03b418788a88043222c016401d8fa613f45d780ac80233474001800f0022071a00bc7a3022d00563d18124801f00044708004801b347407e400786fa009a002c00f000200140038d1d00060f5c3398199007e405c00a8167001a31542db8021000200fc1eb8015013e16a400d83e70c3610542fa8841107221a400b400d800e3474000803f000a0f5c00a81670d3a405c00d800d19b600b200bc9b1000200ac04780630f1d005609b8842801f001400380011a3a000c1eb89b1001e1a742da8014801f003c0038001000a000c2da83d7136200564b483530779003e00280071a3a000400d819902ce003c002800107ae01fc0148508801f027c000800d032210ec5c2400d800200fc52d809f000603b41148c731eca0df41ba8443004e045a003c0050002001c006803d000a001c4df8000801b00140038637000e001400080030e9200341eb80011a7a19ac3ef8c55007e45044c3884301f605f44428015013e08a452d8f63006a3ce2006c0010c36003400789870dfe04f4286400f87ae0002006c001059600345368c37137d00366448000800f001c002800107ae186c42181670045001e000800507ae006c001803f000e003433c81670cca16d47e08e51026e35c481a9129246603ec1178029009d003600180050002003434e8fc1206a00fc00381370b6a19947ad83d70036003c1259129132e088c74184ad00f2074405f803b01f6039c75183bc801f000400d8f5b000a1a747e08a1900062f3481a85b50cca0f5c01f9233008203ec03c80ef0bfe1a94060843102be0424058800e801b00040028003002e00347e0912b1ca1005e003801d002d00b603f80f6803b001400185d50bb20074011c0030019007681a800107ae006c01f8e511ae244a491980fb14b608bc7b68f491cfe11cc00e4017800200140018fc1001b06fc63940078002006c00283d70332000c421809f0d3a059c2d48007002e178c78886ff110a06fc28790ed2336003414a8e80802f000400d8003206a005c7a18ec7134e118c2388108802f3d2c000801b002e118c7b3801d08e211b47bb8f6e803b070c00040178002006c06180b7018235d479d80171eee31ec2388e810522052200bc433085e1594437400780020f5c42181670d3a3d2c0cc809f0b52006c01f83e70fa617d47b388470ff2208444f8007206a10142518f6f08da4c8409d400780020f5c01f8ee50bc61594442817e800b0014001819920e603b40e0814700f90016003800109ee071400d8d1d01fa186c00180b90022008c09c80050c4e31cc04f82f10cf2216a003c1990006000468e80b90382169401f85cf106a29fc07680fd061e192c03f88a8800b237c0cc40038002471c0444001808e001c1aa8001000a05c4001878d0f9e1e3c44d802d03320e0c0bc80371e9a42a433c8263013e16ec330843b0382001400080fd01d604e40ab8108800700b40cc8005000e0d540018001008e1aa400b862d003a00cc33c867d013e00c49538e511086184c8b38409080e069c6fc401d8226007419a891120fe12d2016c0470cfe00ca002c0030002011c0178089000a43440168127002e3c8c0b08032802f005c316807a8067001c00080fd06ee3a22017c001000600bc019809f000e0d5400180011eea02243d58004806700e4019403b817e408a01cc003000200e400290d1025219c438089e1030d00e6023867d0c7e001c35482b900720ddc13283cd03821d5c02840398002046c0b1810280670004001802f811200b600289b3025209240ea4007800e) (q (ReplayFast.packedGroup 1 0x30ac00980070586065a003c001000a40240e4815b000630ac0098053085a065a001c001062e014c2b181c91fae1dd402580031bea0dcc3a391870026) (ReplayFast.packedGroup 0 0x1000607241de400380021d1c1cb8001201207240ad80050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41599 : (runProg 6 (evenMask 217) (s41599,get4 s41599 0) p41599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h46 h47 h48 h54 h58 h63 h64 h69 h80 h84 h91 h94 h96 h100 h110 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z749 71),Z4853,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1805,Z5557,Z1805,Z1805⟩,⟨Z2648,Z6744,Z2648,Z2648⟩⟩,⟨⟨Z268,Z3862,Z268,Z268⟩,⟨(R Z1070 u69 69),Z4977,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1957,Z5824,Z1957,Z1957⟩,⟨(R u63 Z2834 63),Z7036,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4123 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1217 96),(R (R Z5146 u20 20) u84 84),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2160 u58 58),Z6188,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2962 121),(R Z7519 u47 47),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z576,Z4546,Z576,Z576⟩,⟨Z1553,Z5289,Z1553,Z1553⟩,⟨Z2339,Z6460,Z2339,Z2339⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z4881,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1858 100),Z5715,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2671,Z6858,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z302 7),Z3885,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1098 u54 54),Z5033,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2007 71),Z5964,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2874,(R Z7195 u80 80),Z2874,Z2874⟩⟩,⟨⟨Z472,(R (R Z4170 u20 20) u84 84),Z472,Z472⟩,⟨(R Z1282 u91 91),(R (R Z5169 u20 20) u84 84),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2221,Z6278,Z2221,Z2221⟩,⟨(R Z3119 u92 92),Z7621,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z620,Z4642,Z620,Z620⟩,⟨(R u1 Z1666 1),Z5335,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z6592 u47 47),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z899,(R (R Z4916 u20 20) u84 84),Z899,Z899⟩,⟨Z1877,Z5753,Z1877,Z1877⟩,⟨Z2731,(R Z6898 u47 47),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z331 71),Z4007,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1127 u94 94),(R (R Z5064 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2053 u36 36),Z6036,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2913,Z7266,Z2913,Z2913⟩⟩,⟨⟨Z490,Z4238,Z490,Z490⟩,⟨(R u28 (R u27 Z1346 27) 28),Z5200,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2242,(R Z6332 u80 80),Z2242,Z2242⟩,⟨(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),Z7729,(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z649 u69 69),Z4749,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1732,Z5378,Z1732,Z1732⟩,⟨(R u121 Z2550 121),Z6652,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3545⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,⟨(R Z969 u91 91),Z4942,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1919 u69 69),Z5781,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2771,(R Z6956 u47 47),Z2771,Z2771⟩⟩,⟨⟨(R u71 Z364 71),Z4058,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R (R Z5086 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),Z6104,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2946 57),(R Z7421 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z546,Z4299,Z546,Z546⟩,⟨(R Z1472 u61 61),Z5266,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2278,Z6386,Z2278,Z2278⟩,⟨Z3341,(R Z7837 u47 47),Z3341,Z3341⟩⟩,⟨⟨Z683,Z4776,Z683,Z683⟩,⟨Z1757,Z5405,Z1757,Z1757⟩,⟨Z2608,Z6698,Z2608,Z2608⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u48 Z771 48),Z4860,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u100 Z1846 100),Z5564,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2656,Z6760,Z2656,Z2656⟩⟩,⟨⟨Z287,Z3873,Z287,Z287⟩,⟨(R Z1075 u69 69),Z5010,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z1971 u110 110),Z5829,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u63 Z2842 63),Z7061,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z447,(R (R Z4134 u20 20) u84 84),Z447,Z447⟩,⟨(R u96 Z1228 96),(R (R Z5152 u20 20) u84 84),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2183 u110 110),Z6212,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7545,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z594 u80 80),Z4574,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u63 (R u27 Z1572 27) 63),Z5301,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R Z2346 u110 110),Z6478,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z4894,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1862 100),Z5727,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2693,Z6885,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z308 7),Z3911,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1103,Z5044,Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z5978,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2878,(R Z7212 u47 47),Z2878,Z2878⟩⟩,⟨⟨Z478,(R (R Z4178 u20 20) u84 84),Z478,Z478⟩,⟨(R u28 Z1299 28),(R (R Z5180 u20 20) u84 84),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2228,(R Z6294 u80 80),Z2228,Z2228⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7627 u47 47),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z626,Z4683,Z626,Z626⟩,⟨(R u65 Z1689 65),Z5363,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z6610,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z910,Z4921,Z910,Z910⟩,⟨Z1893,Z5758,Z1893,Z1893⟩,⟨(R (R Z2741 u54 54) u61 61),Z6911,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4015,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R (R Z5069 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2068 100),Z6046,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2920,(R Z7280 u47 47),Z2920,Z2920⟩⟩,⟨⟨(R u27 Z503 27),Z4247,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u27 Z1353 27),Z5205,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u48 Z2248 48),(R Z6342 u80 80),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z7816 u47 47),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨Z653,(R (R Z4757 u20 20) u84 84),Z653,Z653⟩,⟨(R u100 Z1741 100),Z5384,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2564,(R Z6662 u47 47),Z2564,Z2564⟩,Z3551⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3828,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1046,Z4947,Z1046,Z1046⟩,⟨(R Z1923 u69 69),Z5790,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u126 Z2807 126),Z6969,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z386 u80 80),Z4083,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u71 Z1172 71),(R (R Z5107 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z6142,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2950 121),(R Z7443 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z551,Z4305,Z551,Z551⟩,⟨Z1487,Z5272,Z1487,Z1487⟩,⟨(R u100 Z2288 100),Z6400,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3355,Z7844,Z3355,Z3355⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4782,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1782,Z5410,Z1782,Z1782⟩,⟨Z2613,(R Z6708 u47 47),Z2613,Z2613⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3716,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z4866,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1850 100),Z5578,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2661,(R Z6788 u80 80),Z2661,Z2661⟩⟩,⟨⟨Z291,Z3877,Z291,Z291⟩,⟨Z1079,Z5018,Z1079,Z1079⟩,⟨(R Z1976 u110 110),Z5835,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2854,Z7146,Z2854,Z2854⟩⟩,⟨⟨Z456,(R (R Z4150 u20 20) u84 84),Z456,Z456⟩,⟨(R u57 Z1242 57),(R (R Z5157 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2188 u110 110),Z6232,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z3047 121),Z7566,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4602,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u96 Z1641 96),Z5307,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6492,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3446⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z859,(R (R Z4904 u20 20) u84 84),Z859,Z859⟩,⟨(R u100 Z1866 100),Z5739,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u100 Z2698 100),Z6889,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u71 Z319 71),Z3974,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1112,Z5049,Z1112,Z1112⟩,⟨(R u71 Z2022 71),Z6008,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2897,Z7223,Z2897,Z2897⟩⟩,⟨⟨Z482,Z4190,Z482,Z482⟩,⟨(R Z1313 u58 58),(R (R Z5185 u20 20) u84 84),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2234,(R Z6308 u80 80),Z2234,Z2234⟩,⟨(R u126 Z3195 126),Z7632,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z632,Z4715,Z632,Z632⟩,⟨(R u65 Z1698 65),Z5368,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2525 57),Z6628,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z914 u84 84),Z4928,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1899,Z5765,Z1899,Z1899⟩,⟨Z2755,Z6924,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z339 7),Z4027,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R (R Z5077 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u112 112),Z6068,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z2924,(R Z7294 u80 80),Z2924,Z2924⟩⟩,⟨⟨Z523,Z4278,Z523,Z523⟩,⟨(R u28 (R u27 Z1404 27) 28),Z5233,(R u28 (R u27 Z1404 27) 28),(R u28 (R u27 Z1404 27) 28)⟩,⟨(R u48 Z2255 48),Z6356,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3321,(R Z7824 u47 47),Z3321,Z3321⟩⟩,⟨⟨Z658,(R (R Z4762 u20 20) u84 84),Z658,Z658⟩,⟨(R u100 Z1749 100),Z5388,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6678 u47 47),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3835,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,Z4968,Z1051,Z1051⟩,⟨Z1931,Z5794,Z1931,Z1931⟩,⟨(R u126 Z2815 126),Z6980,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4099,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R (R Z5112 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z6158 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2954 121),(R Z7481 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u28 Z556 28),Z4391,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1497 u94 94),Z5277,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6428,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3373,(R Z7849 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),Z4790,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1790 u36 36),Z5537,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2625,(R Z6716 u80 80),Z2625,Z2625⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z827 1),Z4877,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1854 100),Z5708,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2665,Z6809,Z2665,Z2665⟩⟩,⟨⟨(R Z295 u69 69),Z3881,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1087,Z5027,Z1087,Z1087⟩,⟨(R u7 Z1987 7),Z5864,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2863,(R Z7164 u47 47),Z2863,Z2863⟩⟩,⟨⟨Z461,(R (R Z4158 u20 20) u84 84),Z461,Z461⟩,⟨(R u121 Z1270 121),(R (R Z5163 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2212 u47 47) u59 59),Z6248,(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,⟨(R u28 Z3091 28),(R Z7602 u47 47),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z606,Z4634,Z606,Z606⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z5330,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R u48 Z2472 48),(R Z6524 u47 47),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z885 u20 20),(R (R Z4911 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1870 100),Z5745,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u100 Z2706 100),Z6894,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z3979 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1121,(R (R Z5057 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u48 Z2032 48),Z6022,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7258,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z486,Z4219,Z486,Z486⟩,⟨(R Z1339 u94 94),Z5194,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2238,(R Z6322 u80 80),Z2238,Z2238⟩,⟨(R u126 Z3204 126),(R Z7685 u47 47),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z641,Z4735,Z641,Z641⟩,⟨Z1706,Z5373,Z1706,Z1706⟩,⟨(R u121 Z2542 121),Z6638,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3808,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),Z4933,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1905,Z5776,Z1905,Z1905⟩,⟨Z2766,(R Z6939 u80 80),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z343 7),Z4039,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R (R Z5082 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2091 57),(R Z6090 u47 47),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2928,Z7337,Z2928,Z2928⟩⟩,⟨⟨Z541,Z4290,Z541,Z541⟩,⟨Z1455,Z5262,Z1455,Z1455⟩,⟨Z2271,Z6376,Z2271,Z2271⟩,⟨Z3326,(R Z7830 u47 47),Z3326,Z3326⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4766 u20 20) u84 84),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u100 Z1753 100),Z5394,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2599,Z6688,Z2599,Z2599⟩,Z3596⟩⟩,⟨⟨⟨Z247,Z3858,Z247,Z247⟩,⟨Z1058,Z4973,Z1058,Z1058⟩,⟨(R (R Z1949 u46 46) u54 54),Z5807,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2825,Z7030,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z422 65),Z4110,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5142 u20 20) u84 84),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2145,(R Z6176 u80 80),Z2145,Z2145⟩,⟨(R u121 Z2958 121),Z7497,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4411,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u62 Z1510 62),Z5283,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6440 u47 47),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3384⟩,⟨⟨(R u71 Z742 71),Z4795,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1794 100),Z5547,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2642,Z6726,Z2642,Z2642⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z751 71),Z4854,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1808,Z5561,Z1808,Z1808⟩,⟨Z2649,(R Z6749 u80 80),Z2649,Z2649⟩⟩,⟨⟨Z269,Z3863,Z269,Z269⟩,⟨(R Z1072 u69 69),Z5006,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1960,Z5825,Z1960,Z1960⟩,⟨(R u63 Z2836 63),(R Z7038 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4125 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1222 96),(R (R Z5148 u20 20) u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6192,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z7520,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z581,Z4554,Z581,Z581⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5290,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R Z2342 u110 110),Z6468,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z4889,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1859 100),Z5717,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2677,(R Z6866 u47 47),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z304 7),Z3886,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1100 u54 54),Z5034,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u71 Z2010 71),(R Z5970 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2875 u127 127),(R Z7198 u80 80),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z473,(R (R Z4171 u20 20) u84 84),Z473,Z473⟩,⟨Z1288,(R (R Z5170 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2222,(R Z6284 u47 47),Z2222,Z2222⟩,⟨(R Z3120 u92 92),Z7622,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z621,Z4643,Z621,Z621⟩,⟨(R u1 Z1672 1),Z5336,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6594,Z2507,Z2507⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3787,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,(R (R Z4917 u20 20) u84 84),Z907,Z907⟩,⟨Z1879,Z5755,Z1879,Z1879⟩,⟨Z2735,Z6899,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),Z4010,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1128 u94 94),(R (R Z5065 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2057 100),Z6038,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2914,Z7267,Z2914,Z2914⟩⟩,⟨⟨Z491,Z4239,Z491,Z491⟩,⟨(R u28 (R u27 Z1347 27) 28),Z5202,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u48 Z2243 48),(R Z6334 u80 80),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7732,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4751 u20 20) u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1735 u36 36),Z5379,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2551 121),Z6656,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3546⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3825,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1023,Z4943,Z1023,Z1023⟩,⟨(R Z1920 u69 69),Z5783,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 Z2800 126),Z6957,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4059,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R (R Z5104 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),Z6114,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2947 57),(R Z7425 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z547,Z4301,Z547,Z547⟩,⟨(R Z1473 u61 61),Z5268,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u100 Z2282 100),(R Z6390 u47 47),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3351,(R Z7840 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4778,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1758,Z5406,Z1758,Z1758⟩,⟨Z2610,Z6700,Z2610,Z2610⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3710,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u48 Z773 48),Z4862,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u100 Z1847 100),Z5574,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2657,(R Z6761 u47 47),Z2657,Z2657⟩⟩,⟨⟨Z288,Z3874,Z288,Z288⟩,⟨Z1076,Z5013,Z1076,Z1076⟩,⟨(R Z1972 u110 110),Z5830,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u63 Z2843 63),(R Z7069 u80 80),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z450,(R (R Z4135 u20 20) u84 84),Z450,Z450⟩,⟨(R Z1231 u84 84),(R (R Z5153 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2185 u110 110),Z6216,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7554 u47 47),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4575,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u96 Z1581 96),Z5303,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2438,Z6480,Z2438,Z2438⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z4898,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1863 100),Z5728,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2694,(R Z6886 u80 80),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z315 7),Z3935,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,Z5045,Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z5980,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2884,Z7215,Z2884,Z2884⟩⟩,⟨⟨Z479,(R (R Z4179 u20 20) u84 84),Z479,Z479⟩,⟨(R u28 Z1300 28),(R (R Z5181 u20 20) u84 84),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2230,(R Z6296 u80 80),Z2230,Z2230⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7629,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z628,Z4711,Z628,Z628⟩,⟨(R u65 Z1692 65),Z5364,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2521 57),(R Z6618 u47 47),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z911 u84 84),Z4923,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1894,Z5759,Z1894,Z1894⟩,⟨(R (R Z2743 u54 54) u61 61),Z6912,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4018,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R (R Z5070 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2069 100),Z6048,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2921,(R Z7287 u47 47),Z2921,Z2921⟩⟩,⟨⟨(R u27 Z509 27),Z4259,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u27 Z1358 27),Z5206,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u48 Z2249 48),(R Z6348 u80 80),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3317,Z7817,Z3317,Z3317⟩⟩,⟨⟨Z654,(R (R Z4758 u20 20) u84 84),Z654,Z654⟩,⟨Z1743,Z5385,Z1743,Z1743⟩,⟨Z2576,(R Z6664 u47 47),Z2576,Z2576⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3829,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1047,Z4948,Z1047,Z1047⟩,⟨Z1924,Z5791,Z1924,Z1924⟩,⟨(R u126 Z2809 126),Z6970,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z387,Z4086,Z387,Z387⟩,⟨(R u71 Z1174 71),(R (R Z5109 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),Z6144,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2951 121),(R (R Z7465 u47 47) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u28 Z552 28),Z4306,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1490,Z5273,Z1490,Z1490⟩,⟨(R Z2291 u112 112),Z6404,(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3357,Z7845,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z4785,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R Z1787 u36 36),Z5412,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2619,Z6710,Z2619,Z2619⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3718,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z4868,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1851 100),Z5581,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2662,(R Z6789 u80 80),Z2662,Z2662⟩⟩,⟨⟨Z292,Z3878,Z292,Z292⟩,⟨Z1081,Z5019,Z1081,Z1081⟩,⟨Z1977,Z5855,Z1977,Z1977⟩,⟨Z2855,Z7147,Z2855,Z2855⟩⟩,⟨⟨Z458,(R (R Z4151 u20 20) u84 84),Z458,Z458⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5159 u20 20) u84 84),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2189,(R Z6234 u80 80),Z2189,Z2189⟩,⟨(R u121 Z3058 121),Z7598,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z599,Z4607,Z599,Z599⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z5308,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6500,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,(R (R Z4905 u20 20) u84 84),Z864,Z864⟩,⟨(R u100 Z1867 100),Z5741,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2700 100),Z6890,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z320 71),Z3975,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,Z5051,Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z6016,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7224 u47 47),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z483,Z4199,Z483,Z483⟩,⟨Z1322,(R (R Z5187 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2235,(R Z6316 u80 80),Z2235,Z2235⟩,⟨(R u126 Z3197 126),Z7641,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z635,Z4722,Z635,Z635⟩,⟨(R u65 Z1700 65),Z5369,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z6632,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,Z4929,Z915,Z915⟩,⟨Z1900,Z5766,Z1900,Z1900⟩,⟨Z2758,Z6925,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z340 7),Z4034,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R (R Z5078 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z6076,Z2083,Z2083⟩,⟨Z2925,(R Z7300 u80 80),Z2925,Z2925⟩⟩,⟨⟨Z526,Z4279,Z526,Z526⟩,⟨(R u28 Z1410 28),Z5258,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2258,Z6358,Z2258,Z2258⟩,⟨Z3322,Z7825,Z3322,Z3322⟩⟩,⟨⟨Z663,(R (R Z4763 u20 20) u84 84),Z663,Z663⟩,⟨(R u100 Z1750 100),Z5391,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6680 u47 47),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3837,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,Z4969,Z1053,Z1053⟩,⟨Z1937,Z5803,Z1937,Z1937⟩,⟨(R u126 Z2816 126),Z6990,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4102,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5113 u20 20) u84 84),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2128 121),(R Z6160 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),(R Z7482 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z558 28),Z4399,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1498 u94 94),Z5279,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6432,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3375,(R Z7850 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),Z4791,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,Z5538,Z1791,Z1791⟩,⟨Z2632,Z6718,Z2632,Z2632⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z828 1),Z4878,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1855 100),Z5709,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2666,(R Z6815 u47 47),Z2666,Z2666⟩⟩,⟨⟨(R Z296 u69 69),Z3882,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1088,Z5030,Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z5866,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2864,(R Z7167 u47 47),Z2864,Z2864⟩⟩,⟨⟨Z467,(R (R Z4159 u20 20) u84 84),Z467,Z467⟩,⟨(R u121 Z1271 121),(R (R Z5166 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2214 u47 47) u59 59),Z6260,(R (R Z2214 u47 47) u59 59),(R (R Z2214 u47 47) u59 59)⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),Z7603,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z609,Z4635,Z609,Z609⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z5331,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),Z6576,(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),(R (R Z4912 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1871,Z5747,Z1871,Z1871⟩,⟨(R u100 Z2709 100),Z6895,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 Z328 71),Z3983,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1123 u94 94),(R (R Z5059 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u48 Z2044 48),Z6024,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2910,Z7261,Z2910,Z2910⟩⟩,⟨⟨Z487,Z4223,Z487,Z487⟩,⟨(R (R Z1340 u92 92) u94 94),Z5197,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2239,(R Z6324 u80 80),Z2239,Z2239⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7687,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z644,Z4742,Z644,Z644⟩,⟨Z1712,Z5374,Z1712,Z1712⟩,⟨(R u121 Z2544 121),(R Z6642 u47 47),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3809,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),Z4935,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1908,Z5777,Z1908,Z1908⟩,⟨Z2767,(R Z6941 u80 80),Z2767,Z2767⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4050 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R (R Z5083 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2093 57),(R Z6092 u47 47),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2929,Z7338,Z2929,Z2929⟩⟩,⟨⟨(R Z543 u91 91),Z4291,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1461,Z5263,Z1461,Z1461⟩,⟨Z2272,Z6378,Z2272,Z2272⟩,⟨Z3328,(R Z7831 u47 47),Z3328,Z3328⟩⟩,⟨⟨(R Z676 u46 46),Z4768,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u100 Z1754 100),Z5395,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2602,(R Z6690 u47 47),Z2602,Z2602⟩,Z3613⟩⟩,⟨⟨⟨Z263,Z3859,Z263,Z263⟩,⟨Z1060,Z4974,Z1060,Z1060⟩,⟨(R (R Z1950 u46 46) u54 54),Z5811,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2826,Z7032,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z424 65),Z4111,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5143 u20 20) u84 84),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2151,Z6180,Z2151,Z2151⟩,⟨(R u121 Z2959 121),(R Z7498 u47 47),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u28 Z565 28),Z4531,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u62 Z1518 62),Z5286,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2332,Z6442,Z2332,Z2332⟩,Z3385⟩,⟨⟨(R u71 Z745 71),Z4796,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1796 100),Z5548,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2643,Z6731,Z2643,Z2643⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z754 u80 80),Z4855,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1817,Z5562,Z1817,Z1817⟩,⟨Z2651,Z6751,Z2651,Z2651⟩⟩,⟨⟨Z270,Z3866,Z270,Z270⟩,⟨(R Z1073 u69 69),Z5007,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1963,Z5826,Z1963,Z1963⟩,⟨(R u63 Z2839 63),Z7048,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z436,(R (R Z4126 u20 20) u84 84),Z436,Z436⟩,⟨(R u96 Z1223 96),(R (R Z5149 u20 20) u84 84),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6200,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2964 121),Z7539,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z587,Z4566,Z587,Z587⟩,⟨(R u63 Z1569 63),Z5298,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2344 u110 110),Z6472,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z4890,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1860 100),Z5721,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6869,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z305 7),Z3899,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1101 u54 54),Z5042,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2012 71),Z5974,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2876 u127 127),(R (R Z7199 u47 47) u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z476,(R (R Z4175 u20 20) u84 84),Z476,Z476⟩,⟨(R u28 Z1291 28),(R (R Z5178 u20 20) u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2223,Z6286,Z2223,Z2223⟩,⟨(R Z3121 u92 92),Z7625,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z623,Z4679,Z623,Z623⟩,⟨(R u1 Z1674 1),Z5337,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2509 57),Z6600,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,(R (R Z4918 u20 20) u84 84),Z908,Z908⟩,⟨Z1885,Z5756,Z1885,Z1885⟩,⟨Z2738,Z6900,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4011,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1129,(R (R Z5067 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2059,(R Z6042 u80 80),Z2059,Z2059⟩,⟨Z2916,(R Z7275 u47 47),Z2916,Z2916⟩⟩,⟨⟨Z492,Z4243,Z492,Z492⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5203,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2245,(R (R Z6338 u47 47) u80 80),Z2245,Z2245⟩,⟨(R u126 Z3301 126),(R Z7809 u47 47),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4752 u20 20) u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u100 Z1739 100),Z5380,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2560,Z6658,Z2560,Z2560⟩,Z3547⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3826,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1032,Z4944,Z1032,Z1032⟩,⟨(R Z1921 u69 69),Z5784,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u126 Z2803 126),Z6959,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4067,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R (R Z5105 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z6124,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R Z7439 u80 80),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨Z548,Z4302,Z548,Z548⟩,⟨Z1484,Z5269,Z1484,Z1484⟩,⟨(R u100 Z2283 100),(R Z6392 u47 47),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3352,(R Z7841 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z4780,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1763,Z5408,Z1763,Z1763⟩,⟨Z2611,(R Z6702 u47 47),Z2611,Z2611⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3712,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z779 u32 32),Z4863,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1848 100),Z5575,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2658,Z6762,Z2658,Z2658⟩⟩,⟨⟨Z289,Z3875,Z289,Z289⟩,⟨Z1077,Z5015,Z1077,Z1077⟩,⟨(R Z1974 u110 110),Z5832,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2848,(R Z7075 u80 80),Z2848,Z2848⟩⟩,⟨⟨Z452,(R (R Z4146 u20 20) u84 84),Z452,Z452⟩,⟨Z1235,(R (R Z5154 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2186,(R Z6222 u47 47),Z2186,Z2186⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7558 u47 47),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z596 u92 92),Z4579,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u96 Z1582 96),Z5304,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2440,(R Z6484 u47 47),Z2440,Z2440⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3761,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z4899,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1864 100),Z5730,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u100 Z2695 100),Z6887,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z316 7),Z3939,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,Z5047,Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z5988,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2885,Z7220,Z2885,Z2885⟩⟩,⟨⟨Z480,(R (R Z4182 u20 20) u84 84),Z480,Z480⟩,⟨(R u28 Z1302 28),(R (R Z5183 u20 20) u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2232,(R Z6300 u80 80),Z2232,Z2232⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7630 u47 47),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z629,Z4713,Z629,Z629⟩,⟨(R u65 Z1694 65),Z5365,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2522 57),(R Z6620 u47 47),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z912 u84 84),Z4926,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1895,Z5763,Z1895,Z1895⟩,⟨(R (R Z2744 u54 54) u61 61),Z6919,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4019,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R (R Z5071 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2072,Z6052,Z2072,Z2072⟩,⟨Z2922,(R Z7290 u47 47),Z2922,Z2922⟩⟩,⟨⟨Z515,Z4270,Z515,Z515⟩,⟨(R u28 (R u27 Z1397 27) 28),Z5227,(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,⟨Z2252,Z6350,Z2252,Z2252⟩,⟨Z3318,Z7821,Z3318,Z3318⟩⟩,⟨⟨Z655,(R (R Z4759 u20 20) u84 84),Z655,Z655⟩,⟨Z1744,Z5386,Z1744,Z1744⟩,⟨(R (R Z2581 u54 54) u58 58),Z6672,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3570⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3830,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1049,Z4949,Z1049,Z1049⟩,⟨Z1925,Z5792,Z1925,Z1925⟩,⟨(R u126 Z2812 126),Z6973,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4091,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),(R (R Z5110 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),Z6148,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2952 121),(R Z7472 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u28 Z554 28),Z4307,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1495 u94 94),Z5274,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2295,Z6416,Z2295,Z2295⟩,⟨Z3359,(R Z7847 u47 47),Z3359,Z3359⟩⟩,⟨⟨Z705,Z4788,Z705,Z705⟩,⟨(R Z1788 u36 36),Z5413,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2620,Z6713,Z2620,Z2620⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3719,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z4870,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1852 100),Z5582,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2663,(R (R Z6790 u47 47) u80 80),Z2663,Z2663⟩⟩,⟨⟨Z293,Z3879,Z293,Z293⟩,⟨Z1082,Z5024,Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z5858,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2857,Z7158,Z2857,Z2857⟩⟩,⟨⟨Z459,(R (R Z4154 u20 20) u84 84),Z459,Z459⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z5160 u20 20) u84 84),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2204,Z6238,Z2204,Z2204⟩,⟨(R (R Z3069 u91 91) u127 127),Z7600,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z603,Z4611,Z603,Z603⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5310,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6508,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z873,(R (R Z4907 u20 20) u84 84),Z873,Z873⟩,⟨(R u100 Z1868 100),Z5743,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2703,Z6892,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3977 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1115,Z5052,Z1115,Z1115⟩,⟨Z2024,(R Z6018 u47 47),Z2024,Z2024⟩,⟨(R (R Z2900 u54 54) u64 64),Z7225,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z484,Z4211,Z484,Z484⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5188 u20 20) u84 84),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2236,(R Z6318 u80 80),Z2236,Z2236⟩,⟨(R u126 Z3200 126),Z7655,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z637,Z4723,Z637,Z637⟩,⟨(R u65 Z1703 65),Z5370,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2538 121),Z6634,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z916 u84 84),Z4931,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1902,Z5774,Z1902,Z1902⟩,⟨Z2761,Z6931,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z341 7),Z4035,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R (R Z5079 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z6080,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2926,Z7323,Z2926,Z2926⟩⟩,⟨⟨Z532,Z4282,Z532,Z532⟩,⟨Z1447,Z5259,Z1447,Z1447⟩,⟨(R u48 Z2261 48),Z6368,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3323,Z7826,Z3323,Z3323⟩⟩,⟨⟨Z664,(R (R Z4764 u20 20) u84 84),Z664,Z664⟩,⟨(R u100 Z1751 100),Z5392,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2590,Z6682,Z2590,Z2590⟩,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3840,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,Z4970,Z1054,Z1054⟩,⟨(R (R Z1945 u46 46) u54 54),Z5804,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z7020,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4106,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u20 20),(R (R Z5138 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2131,Z6168,Z2131,Z2131⟩,⟨(R u121 Z2956 121),(R Z7488 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u28 Z560 28),Z4402,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u62 Z1507 62),Z5281,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6436,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3378,Z7851,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z719 7),Z4793,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1792 100),Z5540,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2634 u59 59),Z6723,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z830 1),Z4879,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1856 100),Z5712,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2667,Z6820,Z2667,Z2667⟩⟩,⟨⟨(R Z297 u69 69),Z3883,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1090,Z5031,Z1090,Z1090⟩,⟨(R u7 Z1993 7),Z5869,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2872 u127 127),Z7172,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z469,(R (R Z4166 u20 20) u84 84),Z469,Z469⟩,⟨(R u121 Z1279 121),(R (R Z5167 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,Z6268,Z2217,Z2217⟩,⟨Z3114,Z7612,Z3114,Z3114⟩⟩,⟨⟨Z615,Z4638,Z615,Z615⟩,⟨Z1659,Z5332,Z1659,Z1659⟩,⟨(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),Z6580,(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z895,(R (R Z4913 u20 20) u84 84),Z895,Z895⟩,⟨Z1873,Z5748,Z1873,Z1873⟩,⟨(R Z2714 u84 84),Z6896,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z329 71),Z3986,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1124 u94 94),(R (R Z5062 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u48 Z2045 48),Z6030,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2911,(R Z7262 u47 47),Z2911,Z2911⟩⟩,⟨⟨Z488,Z4231,Z488,Z488⟩,⟨(R u28 (R u27 Z1343 27) 28),Z5198,(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨Z2240,(R Z6328 u80 80),Z2240,Z2240⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),Z7723,(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z646 u69 69),Z4745,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1720,Z5376,Z1720,Z1720⟩,⟨(R u121 Z2547 121),(R Z6644 u47 47),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3533⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3818,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),Z4938,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1911,Z5779,Z1911,Z1911⟩,⟨Z2769,Z6954,Z2769,Z2769⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4051 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R (R Z5084 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z6096,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2930,(R Z7398 u80 80),Z2930,Z2930⟩⟩,⟨⟨(R Z544 u91 91),Z4294,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1469 u61 61),Z5264,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u100 Z2276 100),Z6380,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3335,Z7832,Z3335,Z3335⟩⟩,⟨⟨(R Z677 u46 46),Z4773,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1755,Z5403,Z1755,Z1755⟩,⟨Z2605,(R Z6692 u47 47),Z2605,Z2605⟩,Z3620⟩⟩,⟨⟨⟨Z265,Z3860,Z265,Z265⟩,⟨Z1064,Z4975,Z1064,Z1064⟩,⟨Z1951,Z5812,Z1951,Z1951⟩,⟨(R u63 Z2827 63),Z7033,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4114,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1210 96),(R (R Z5144 u20 20) u84 84),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6182,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2960 121),Z7504,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u28 Z566 28),Z4539,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 Z1519 62),Z5287,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2334,Z6448,Z2334,Z2334⟩,Z3386⟩,⟨⟨(R u71 Z746 71),Z4797,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1797 100),Z5549,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2646,(R Z6733 u80 80),Z2646,Z2646⟩,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u48 Z762 48),Z4857,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u100 Z1845 100),Z5563,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2652,Z6759,Z2652,Z2652⟩⟩,⟨⟨Z286,Z3868,Z286,Z286⟩,⟨(R Z1074 u69 69),Z5008,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1966,Z5828,Z1966,Z1966⟩,⟨(R u63 Z2840 63),Z7055,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z440,(R (R Z4127 u20 20) u84 84),Z440,Z440⟩,⟨Z1224,(R (R Z5151 u20 20) u84 84),Z1224,Z1224⟩,⟨Z2177,Z6208,Z2177,Z2177⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7541,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4570,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z5299,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R Z2345 u110 110),Z6476,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z4892,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1861 100),Z5723,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6884,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3903 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1102 u54 54),Z5043,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2013 71),Z5976,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2877 u127 127),(R Z7200 u80 80),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z477,(R (R Z4177 u20 20) u84 84),Z477,Z477⟩,⟨Z1293,(R (R Z5179 u20 20) u84 84),Z1293,Z1293⟩,⟨Z2226,Z6292,Z2226,Z2226⟩,⟨(R Z3123 u92 92),Z7626,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z625,Z4681,Z625,Z625⟩,⟨(R u1 Z1675 1),Z5338,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2512 57),Z6604,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3791,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,(R (R Z4919 u20 20) u84 84),Z909,Z909⟩,⟨Z1888,Z5757,Z1888,Z1888⟩,⟨(R (R Z2740 u54 54) u61 61),Z6909,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z4014,Z334,Z334⟩,⟨(R u7 Z1132 7),(R (R Z5068 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2062 100),(R Z6044 u80 80),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2917,Z7278,Z2917,Z2917⟩⟩,⟨⟨Z493,Z4246,Z493,Z493⟩,⟨(R u27 Z1352 27),Z5204,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2246,(R (R Z6340 u47 47) u80 80),Z2246,Z2246⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7812 u47 47),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z652,(R (R Z4754 u20 20) u84 84),Z652,Z652⟩,⟨(R u100 Z1740 100),Z5382,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2563,Z6660,Z2563,Z2563⟩,Z3550⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3827,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1044,Z4946,Z1044,Z1044⟩,⟨(R Z1922 u69 69),Z5786,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u126 Z2806 126),Z6962,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4082,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R (R Z5106 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z6136,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2949 121),(R Z7442 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4303,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1485,Z5271,Z1485,Z1485⟩,⟨Z2284,Z6394,Z2284,Z2284⟩,⟨Z3353,Z7842,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z4781,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1765,Z5409,Z1765,Z1765⟩,⟨Z2612,(R Z6704 u47 47),Z2612,Z2612⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,Z4864,Z811,Z811⟩,⟨(R u100 Z1849 100),Z5577,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2660,(R Z6780 u80 80),Z2660,Z2660⟩⟩,⟨⟨Z290,Z3876,Z290,Z290⟩,⟨Z1078,Z5017,Z1078,Z1078⟩,⟨(R Z1975 u110 110),Z5833,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2852,(R (R Z7079 u47 47) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z453,(R (R Z4147 u20 20) u84 84),Z453,Z453⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5155 u20 20) u84 84),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2187 u110 110),(R Z6224 u47 47),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3046 121),Z7559,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4582,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5305,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6486,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3445⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3762,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z856 65),Z4901,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1865 100),Z5738,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2697,Z6888,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z317 7),Z3959,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1109,Z5048,Z1109,Z1109⟩,⟨(R u71 Z2021 71),Z5994,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2888,Z7222,Z2888,Z2888⟩⟩,⟨⟨Z481,(R (R Z4183 u20 20) u84 84),Z481,Z481⟩,⟨Z1305,(R (R Z5184 u20 20) u84 84),Z1305,Z1305⟩,⟨Z2233,(R Z6304 u80 80),Z2233,Z2233⟩,⟨(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),(R Z7631 u47 47),(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z631,Z4714,Z631,Z631⟩,⟨(R u65 Z1695 65),Z5367,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2524 57),Z6622,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z913 u84 84),Z4927,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,Z5764,Z1897,Z1897⟩,⟨(R Z2745 u61 61),Z6920,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4026,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R (R Z5074 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2075 100),Z6056,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2923,Z7292,Z2923,Z2923⟩⟩,⟨⟨Z520,Z4274,Z520,Z520⟩,⟨(R u28 (R u27 Z1398 27) 28),Z5230,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R u48 Z2254 48),Z6352,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3319,Z7822,Z3319,Z3319⟩⟩,⟨⟨Z657,(R (R Z4760 u20 20) u84 84),Z657,Z657⟩,⟨Z1746,Z5387,Z1746,Z1746⟩,⟨(R (R Z2582 u54 54) u58 58),Z6674,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3589⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3833,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1050,Z4950,Z1050,Z1050⟩,⟨Z1928,Z5793,Z1928,Z1928⟩,⟨(R u126 Z2813 126),Z6976,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4098,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1177,(R (R Z5111 u20 20) u84 84),Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z6156,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2953 121),(R (R Z7476 u47 47) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z555,Z4379,Z555,Z555⟩,⟨(R Z1496 u94 94),Z5275,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2313,Z6424,Z2313,Z2313⟩,⟨Z3372,Z7848,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),Z4789,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1789 u36 36),Z5415,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2623,Z6715,Z2623,Z2623⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),Z4871,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1853 100),Z5584,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2664,(R Z6791 u80 80),Z2664,Z2664⟩⟩,⟨⟨(R Z294 u69 69),Z3880,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1084,Z5025,Z1084,Z1084⟩,⟨(R u7 Z1984 7),Z5860,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2858,Z7161,Z2858,Z2858⟩⟩,⟨⟨Z460,(R (R Z4155 u20 20) u84 84),Z460,Z460⟩,⟨(R u121 Z1268 121),(R (R Z5162 u20 20) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2210 u47 47) u59 59),Z6244,(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,⟨Z3071,Z7601,Z3071,Z3071⟩⟩,⟨⟨Z605,Z4630,Z605,Z605⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z5329,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨(R Z2453 u127 127),Z6516,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z882,(R (R Z4910 u20 20) u84 84),Z882,Z882⟩,⟨(R u100 Z1869 100),Z5744,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u100 Z2704 100),Z6893,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3978 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1118,Z5054,Z1118,Z1118⟩,⟨Z2030,(R Z6020 u47 47),Z2030,Z2030⟩,⟨(R (R Z2902 u54 54) u64 64),Z7233,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z485,Z4215,Z485,Z485⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5190 u20 20) u84 84),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2237,(R Z6320 u80 80),Z2237,Z2237⟩,⟨(R u126 Z3201 126),(R Z7679 u47 47),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z638,(R (R Z4733 u20 20) u84 84),Z638,Z638⟩,⟨(R u65 Z1704 65),Z5371,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z6636,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3527⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),Z4932,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1903,Z5775,Z1903,Z1903⟩,⟨Z2764,(R Z6933 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z342 7),Z4038,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R (R Z5080 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z6084,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2927,Z7334,Z2927,Z2927⟩⟩,⟨⟨(R Z540 u91 91),Z4283,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1450,Z5260,Z1450,Z1450⟩,⟨(R u100 Z2270 100),Z6374,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3325,(R Z7827 u47 47),Z3325,Z3325⟩⟩,⟨⟨Z669,(R (R Z4765 u20 20) u84 84),Z669,Z669⟩,⟨(R u100 Z1752 100),Z5393,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2596,Z6684,Z2596,Z2596⟩,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3854,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,Z4971,Z1056,Z1056⟩,⟨(R (R Z1948 u46 46) u54 54),Z5805,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2821,Z7021,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z421 65),Z4107,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1206 u32 32),(R (R Z5140 u20 20) u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2136,Z6172,Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z7496,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z562 28),Z4407,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u62 Z1509 62),Z5282,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6438 u47 47),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3382,(R Z7852 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),Z4794,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1793 100),Z5545,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2635 u59 59),Z6725,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z4880,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1857 100),Z5713,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2668,Z6857,Z2668,Z2668⟩⟩,⟨⟨(R Z298 u69 69),Z3884,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1093,Z5032,Z1093,Z1093⟩,⟨(R u7 Z1996 7),Z5962,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2873 u127 127),(R Z7189 u80 80),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z470,(R (R Z4167 u20 20) u84 84),Z470,Z470⟩,⟨(R u121 Z1280 121),(R (R Z5168 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6272,Z2220,Z2220⟩,⟨Z3118,(R Z7615 u47 47),Z3118,Z3118⟩⟩,⟨⟨Z618,Z4639,Z618,Z618⟩,⟨(R u1 Z1663 1),Z5334,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),Z6584,(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,(R (R Z4915 u20 20) u84 84),Z897,Z897⟩,⟨Z1876,Z5750,Z1876,Z1876⟩,⟨Z2719,Z6897,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z330 71),Z3995,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1126 u94 94),(R (R Z5063 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u48 Z2050 48),Z6032,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2912,Z7263,Z2912,Z2912⟩⟩,⟨⟨Z489,Z4233,Z489,Z489⟩,⟨(R u28 (R u27 Z1344 27) 28),Z5199,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨Z2241,(R Z6330 u80 80),Z2241,Z2241⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7728,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z647 u69 69),Z4747,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1729,Z5377,Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z6646,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),Z4941,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1914,Z5780,Z1914,Z1914⟩,⟨Z2770,Z6955,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z363 71),Z4055,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R (R Z5085 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2097 57),Z6100,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2945 57),(R Z7414 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4298,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1470 u61 61),Z5265,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u100 Z2277 100),Z6382,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3337,(R Z7834 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R Z678 u46 46),Z4774,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1756,Z5404,Z1756,Z1756⟩,⟨Z2607,Z6694,Z2607,Z2607⟩,Z3632⟩⟩,⟨⟨⟨Z267,Z3861,Z267,Z267⟩,⟨Z1067,Z4976,Z1067,Z1067⟩,⟨Z1954,Z5814,Z1954,Z1954⟩,⟨(R u63 Z2830 63),(R Z7035 u47 47),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4122 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,(R (R Z5145 u20 20) u84 84),Z1212,Z1212⟩,⟨(R (R Z2159 u46 46) u58 58),Z6184,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z7510,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z574,Z4543,Z574,Z574⟩,⟨(R u62 Z1520 62),Z5288,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2336,Z6452,Z2336,Z2336⟩,Z3388⟩,⟨⟨(R u71 Z748 71),Z4849,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1799 100),Z5556,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2647,Z6743,Z2647,Z2647⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41599 ok41599)
