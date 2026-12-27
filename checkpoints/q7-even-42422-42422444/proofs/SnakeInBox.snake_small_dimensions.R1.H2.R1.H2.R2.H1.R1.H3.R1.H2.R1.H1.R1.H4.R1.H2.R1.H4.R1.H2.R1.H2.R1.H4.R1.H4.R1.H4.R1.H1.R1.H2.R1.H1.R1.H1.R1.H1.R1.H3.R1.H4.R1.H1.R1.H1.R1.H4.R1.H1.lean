import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s38951 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94563771711499) (lf 7674701303260138422298) (lf 90117)) (node (lf 22542605918217) (lf 9150666023434607001652) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301381) (lf 1130494776001740822) (lf 121510062301381) (lf 121510062301381)) (node (lf 679987) (lf 7969876220142187741192) (lf 679987) (lf 679987))) (node (node (lf 112161730035853) (lf 16643981323) (lf 7305658340891777351716) (lf 112161730035853)) (node (lf 3288719403) (lf 136352327729216) (lf 3288719403) (lf 3288719403)) (node (lf 48934106587159) (lf 1103478676869480486) (lf 48934106587159) (lf 48934106587159)) (node (lf 3260681) (lf 7674566187574735667212) (lf 3260681) (lf 3260681))) (node (node (lf 10134659209) (lf 7527082322370501181480) (lf 8191327237512327004198) (lf 10134659209)) (node (lf 8120606761) (lf 1053968763756265558) (lf 8120606761) (lf 8120606761)) (node (lf 6376054815) (lf 1103500669115629636) (lf 6376054815) (lf 6376054815)) (node (lf 3260721) (lf 7010438369321756573716) (lf 3260721) (lf 3260721))) (node (node (lf 6375596059) (lf 9150539918246993887276) (lf 8191327250706466537534) (lf 6375596059)) (node (lf 46734412128323) (lf 1130507969201946632) (lf 46734412128323) (lf 46734412128323)) (node (lf 131957033582760) (lf 7453160220494521352200) (lf 131957033582760) (lf 131957033582760)) (node (lf 3424615) (lf 7674593214670058078230) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597603) (lf 1008908577555300359) (lf 1044949473094664218) (lf 1597603)) (node (lf 128104447385737) (lf 8634031091878768312378) (lf 128104447385737) (lf 128104447385737)) (node (lf 1958097) (lf 1130491477735243802) (lf 1958097) (lf 1958097)) (node (lf 1728691) (lf 8191291192222633558024) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 8043591149838238384156) (lf 7453367401470543560740) (lf 3288473609)) (node (lf 91880723694654925561987088) (lf 9150566957436944203852) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6510288981) (lf 1130534359494672422) (lf 6510288981) (lf 6510288981)) (node (lf 3227925) (lf 7674593209172499939340) (lf 3227925) (lf 3227925))) (node (node (lf 32437539397651) (lf 8633941009990616088616) (lf 1044943976610185258) (lf 32437539397651)) (node (lf 1126004372998078618) (lf 8855491117547673960538) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025113761) (lf 1130517869235929162) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440961) (lf 8191120062033862934548) (lf 3440961) (lf 3440961))) (node (node (lf 123708011454621) (lf 8633913994989921583156) (lf 8191327254005001420868) (lf 123708011454621)) (node (lf 5436399685) (lf 138004279656456) (lf 5436399685) (lf 5436399685)) (node (lf 9224444023324234301610) (lf 7231844327605877866504) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506545) (lf 8191210135125922136086) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13221568645) (lf 112155958018059) (lf 7305703374689027883040) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 136351925076026) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716473473078755344) (lf 1130493677161185312) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 136905708437720) (lf 7231790286609372577804) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12013723795) (lf 8633995046589074866204) (lf 7453250308979743342630) (lf 12013723795)) (node (lf 3959857203) (lf 1117009263874195540) (lf 3959857203) (lf 3959857203)) (node (lf 1558295504352788506) (lf 1130534359763107882) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3473693) (lf 1044931879968833548) (lf 3473693) (lf 3473693))) (node (node (lf 119859250954395) (lf 8265123222106065813544) (lf 7453367408067613327408) (lf 119859250954395)) (node (lf 1573055) (lf 136355548954736) (lf 1573055) (lf 1573055)) (node (lf 15772442787) (lf 1130534362313244752) (lf 15772442787) (lf 15772442787)) (node (lf 3342667) (lf 7969903248337021779988) (lf 3342667) (lf 3342667))) (node (node (lf 12013887651) (lf 9150503893848021368884) (lf 1071984267951456326) (lf 12013887651)) (node (lf 58829979607107) (lf 1103490769752735756) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449927727) (lf 7010510420318724866056) (lf 7449927727) (lf 7449927727)) (node (lf 3391869) (lf 8191291199919214952470) (lf 3391869) (lf 3391869)))) (node (node (node (lf 106507) (lf 131948912230411) (lf 1044942876427452448) (lf 106507)) (node (lf 1351106279510458380) (lf 1008911876090413120) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 981901281160872082) (lf 1130494776941264932) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 25636356158) (lf 6051225687487578062860) (lf 25636356158) (lf 25636356158))) (node (node (lf 117110136283283) (lf 8634085118581622439964) (lf 7674728331454972461094) (lf 117110136283283)) (node (lf 417831) (lf 9150639019429028773972) (lf 417831) (lf 417831)) (node (lf 14832853149) (lf 1130512370872401982) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 8191246158425383026700) (lf 3227943) (lf 3227943))) (node (node (lf 121506572230805) (lf 7822230229749414133804) (lf 1044942878440718398) (lf 121506572230805)) (node (lf 5033746499) (lf 1103463281693196296) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 7305541231908302716936) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490135) (lf 7231844335302459260950) (lf 3490135) (lf 3490135))) (node (node (lf 810740302977712260) (lf 8265123228703135580212) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1679437) (lf 1103490770289606676) (lf 1679437) (lf 1679437)) (node (lf 132507192074449) (lf 7231916385199915925512) (lf 132507192074449) (lf 132507192074449)) (node (lf 85767678558219) (lf 7674593216869081333786) (lf 85767678558219) (lf 85767678558219))))) (node (node (node (node (lf 548871) (lf 837768490630152203) (lf 7969876230037792391194) (lf 548871)) (node (lf 3288670245) (lf 105565599039546) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323533) (lf 1130507970141470742) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 7453376393276635529224) (lf 2007267) (lf 2007267))) (node (node (lf 385041) (lf 6641584557038233780252) (lf 1044926384021225508) (lf 385041)) (node (lf 3154468903) (lf 9150639008433912496192) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470535) (lf 1103490771497566246) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244301) (lf 7010501415318493364236) (lf 3244301) (lf 3244301))) (node (node (lf 14563860617) (lf 98967321215016) (lf 7453277332776530870314) (lf 14563860617)) (node (lf 34638576115739) (lf 1117024657037197398) (lf 34638576115739) (lf 34638576115739)) (node (lf 1843297) (lf 1103512763743715396) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 6051225691885624573972) (lf 3424567) (lf 3424567))) (node (node (lf 86441664369572614550798358) (lf 119858310889516) (lf 8781650082664010203198) (lf 86441664369572614550798358)) (node (lf 116561924366530) (lf 1130512367248523272) (lf 116561924366530) (lf 116561924366530)) (node (lf 61030076801099) (lf 1044917586049024008) (lf 61030076801099) (lf 61030076801099)) (node (lf 3441003) (lf 8781397859094644441110) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409359877) (lf 1080966172666970123) (lf 8781650062872800903194) (lf 1409359877)) (node (lf 1044928033423917192) (lf 12482953274) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1827015) (lf 1130496975293464602) (lf 1827015) (lf 1827015)) (node (lf 958549) (lf 1044953869933281288) (lf 958549) (lf 958549))) (node (node (lf 5436219409) (lf 9150395794262824747036) (lf 1044942876695887908) (lf 5436219409)) (node (lf 91882494649641645491159056) (lf 128656551526476) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 136904298930389) (lf 1103489672254357546) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227927) (lf 8781397853597086302220) (lf 3227927) (lf 3227927))) (node (node (lf 50031738740763) (lf 112161460944936) (lf 8191264189316566958122) (lf 50031738740763)) (node (lf 1564735) (lf 128657893703776) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 1130525565817438282) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211591) (lf 7305766418486741418004) (lf 3211591) (lf 3211591))) (node (node (lf 2617548835) (lf 864790090273521716) (lf 1071984267817238596) (lf 2617548835)) (node (lf 5436399625) (lf 1130484879725854732) (lf 5436399625) (lf 5436399625)) (node (lf 15906726093) (lf 1044923083607244808) (lf 15906726093) (lf 15906726093)) (node (lf 3473779) (lf 7453367393773962166294) (lf 3473779) (lf 3473779)))) (node (node (node (lf 11074183301) (lf 1053954470104891403) (lf 7231979448788838760480) (lf 11074183301)) (node (lf 129205167022243) (lf 9150639005135377612858) (lf 129205167022243) (lf 129205167022243)) (node (lf 131956429430988) (lf 1130500274231050272) (lf 131956429430988) (lf 131956429430988)) (node (lf 2056411) (lf 7969660049559096819724) (lf 2056411) (lf 2056411))) (node (node (lf 7748434236364146507923) (lf 8634031075386093895708) (lf 7453277330577507614758) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 9150566961834990714964) (lf 12148170899) (lf 12148170899)) (node (lf 121510733439131) (lf 1130512369932877872) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178785) (lf 7453340366678639755276) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236565) (lf 123156577386536) (lf 7969885249331675054128) (lf 18143888236565)) (node (lf 4362592289) (lf 9150666053121420951658) (lf 4362592289) (lf 4362592289)) (node (lf 1612349146651181126) (lf 1103512765085892696) (lf 1612349146651181126) (lf 1612349146651181126)) (node (lf 3490125) (lf 8781587009179482718228) (lf 3490125) (lf 3490125))) (node (node (lf 29140078370853) (lf 116560312827956) (lf 8191327260602071187536) (lf 29140078370853)) (node (lf 12175328519691862294538) (lf 1103496267310956556) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 7674593206973476683784) (lf 16175194343) (lf 16175194343)) (node (lf 3506557) (lf 1044957169407737878) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1155085) (lf 1053962166686400519) (lf 1044943975939096608) (lf 1155085)) (node (lf 97318390292621) (lf 8265123235300205346880) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308436063486623764) (lf 1103489671851704356) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3219847) (lf 7231817308207136849932) (lf 3219847) (lf 3219847))) (node (node (lf 12147925125) (lf 131951865233436) (lf 7674737338654227218470) (lf 12147925125)) (node (lf 319511) (lf 1053962166686400598) (lf 319511) (lf 319511)) (node (lf 14832804045) (lf 936853183950094398) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 7969903243938975268876) (lf 3162411) (lf 3162411))) (node (node (lf 121506572181645) (lf 7084387488397454164012) (lf 7969885257028256448574) (lf 121506572181645)) (node (lf 6644392003) (lf 1130488177992351752) (lf 6644392003) (lf 6644392003)) (node (lf 9076870068535266394310) (lf 8190984947447971807240) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473755) (lf 8191075027137100775446) (lf 3473755) (lf 3473755))) (node (node (lf 6912548903) (lf 9150566944242804670516) (lf 6912548903) (lf 6912548903)) (node (lf 44535388872717) (lf 1103496267847827476) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057856689) (lf 1044931879700398088) (lf 132507057856689) (lf 132507057856689)) (node (lf 1053928081825431563) (lf 7453250302382673575962) (lf 1053928081825431563) (lf 1053928081825431563))))) (node (node (node (node (lf 548883) (lf 98961818288139) (lf 1044943975536443418) (lf 548883)) (node (lf 97318121824421) (lf 9150449853951027707962) (lf 97318121824421) (lf 97318121824421)) (node (lf 8117504253868195217548) (lf 1103492969447112726) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023651) (lf 1044943974328483848) (lf 2023651) (lf 2023651))) (node (node (lf 385031) (lf 8264898035527627112476) (lf 7969786163542802956324) (lf 385031)) (node (lf 7449468967) (lf 981896874993303628) (lf 7449468967) (lf 7449468967)) (node (lf 12617969311018801217558) (lf 1130514568285077542) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3162383) (lf 7674584201973245181964) (lf 3162383) (lf 3162383))) (node (node (lf 14563942537) (lf 837761895439482920) (lf 7674701312056231444522) (lf 14563942537)) (node (lf 1414164371814629402) (lf 8855446081551400173658) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287299617) (lf 1130517868967493702) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277113) (lf 6125039689778361270292) (lf 3277113) (lf 3277113))) (node (node (lf 10625612834976808796176) (lf 128654404042796) (lf 8191246189211708604484) (lf 10625612834976808796176)) (node (lf 954875284410613892) (lf 936823497136144392) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630363545429098538) (lf 7231817306008113594376) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3162479) (lf 7453277321781414592534) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2483134469) (lf 981890277923356683) (lf 7231871362397781671968) (lf 2483134469)) (node (lf 32438747504683) (lf 8634058113476532584506) (lf 32438747504683) (lf 32438747504683)) (node (lf 1712209) (lf 909811794976522266) (lf 1712209) (lf 1712209)) (node (lf 2007221) (lf 5534689831825006821388) (lf 2007221) (lf 2007221))) (node (node (lf 1812127763) (lf 102265050841116) (lf 1044943976207532068) (lf 1812127763)) (node (lf 132504104607913) (lf 9150639015030982262860) (lf 132504104607913) (lf 132504104607913)) (node (lf 136354476007636) (lf 1103492970789290026) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195163) (lf 7453250294686092181516) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957988797898440714) (lf 116559507521576) (lf 1044953872214982698) (lf 85232590957988797898440714)) (node (lf 4362592287) (lf 8855491120846208843872) (lf 4362592287) (lf 4362592287)) (node (lf 1013430876934635680) (lf 1103500669920936016) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3342663) (lf 7305793440084505690132) (lf 3342663) (lf 3342663))) (node (node (lf 6644129827) (lf 8486367063997741006900) (lf 8191291226307494019142) (lf 6644129827)) (node (lf 5973254153) (lf 1103472078054785036) (lf 5973254153) (lf 5973254153)) (node (lf 15906480301) (lf 7305649318299359805448) (lf 15906480301) (lf 15906480301)) (node (lf 3408249) (lf 1044942875756363798) (lf 3408249) (lf 3408249)))) (node (node (node (lf 188423) (lf 14227767307) (lf 7969849211738563002400) (lf 188423)) (node (lf 1053944578930204834) (lf 8855355995265201438784) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5704933443) (lf 1103492970118201376) (lf 5704933443) (lf 5704933443)) (node (lf 2056413) (lf 7010438364923710062604) (lf 2056413) (lf 2056413))) (node (node (lf 10182836931262867980292) (lf 1035913683047989276) (lf 7305766428382346068006) (lf 10182836931262867980292)) (node (lf 3557187605) (lf 9150593983432754987092) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956933029675210) (lf 1130517867491098672) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293473) (lf 7453367388276404027404) (lf 3293473) (lf 3293473))) (node (node (lf 1279039888305635348) (lf 126455112319016) (lf 8781560002974881234992) (lf 1279039888305635348)) (node (lf 106115691323553) (lf 138000118751274) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777123) (lf 134706148212846) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375445) (lf 6125012669280108625942) (lf 3375445) (lf 3375445))) (node (node (lf 99517145063587) (lf 9150539922645040398388) (lf 8781650092559614853200) (lf 99517145063587)) (node (lf 120410282221763) (lf 134705744805900) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856716849) (lf 8781397851398063046664) (lf 62129856716849) (lf 62129856716849)) (node (lf 3408255) (lf 7010483408616565243930) (lf 3408255) (lf 3408255)))) (node (node (node (lf 81000834017446539126980612) (lf 15033171979) (lf 8781559994178788212768) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 9150566950839874437184) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237829) (lf 1130514568150859812) (lf 121510599237829) (lf 121510599237829)) (node (lf 3318163) (lf 8191048000041778364428) (lf 3318163) (lf 3318163))) (node (node (lf 117110136348821) (lf 9150638988642703196188) (lf 7969903258232626429990) (lf 117110136348821)) (node (lf 532533) (lf 1035951066443415638) (lf 532533) (lf 532533)) (node (lf 1826911) (lf 999903578733396030) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 7969930265536739541004) (lf 3309867) (lf 3309867))) (node (node (lf 990878240020267148) (lf 8633913990591875072044) (lf 7674755366246876266558) (lf 990878240020267148)) (node (lf 15235326147) (lf 1103473177297993736) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266164902) (lf 5682272789415183171592) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 7453223278585886048278) (lf 3318163) (lf 3318163))) (node (node (lf 11275657378) (lf 126455917625396) (lf 11275657378) (lf 11275657378)) (node (lf 1495239061920055308) (lf 1130525562193559572) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1085498367919587504) (lf 7674701293364533772296) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 864783491727163403) (lf 8781415875692177211418) (lf 864783491727163403) (lf 864783491727163403))))) (node (node (node (node (lf 1335429) (lf 864793387331960843) (lf 1044946174559731738) (lf 1335429)) (node (lf 128104984289447) (lf 8486421110491804434490) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707854109071898083468) (lf 1103500666028621846) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056403) (lf 8191264170624869285896) (lf 2056403) (lf 2056403))) (node (node (lf 2214731789) (lf 9150341751067296202780) (lf 7453340379872779288612) (lf 2214731789)) (node (lf 62125695672361) (lf 8265123241897275113548) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882133) (lf 1130525563401519142) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 8781388846397831544844) (lf 3293455) (lf 3293455))) (node (node (lf 118757994446984) (lf 9150422822457658785832) (lf 8781505956480817807402) (lf 118757994446984)) (node (lf 105015911276699) (lf 131956025983066) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401054597152) (lf 134705745281094) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3506491) (lf 7010510426915794632724) (lf 3506491) (lf 3506491))) (node (node (lf 10625756967207516225552) (lf 9150666019036560490540) (lf 7969930296323065118788) (lf 10625756967207516225552)) (node (lf 6912925767) (lf 1130522262853320712) (lf 6912925767) (lf 6912925767)) (node (lf 131407411765419) (lf 7969687068957837836296) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375473) (lf 7305766419586253045782) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630814725) (lf 1053947873035026443) (lf 1044926383752790048) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 8634085135074296856634) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7584096337) (lf 1103500666297057306) (lf 7584096337) (lf 7584096337)) (node (lf 206716307144792) (lf 6124985642184786214924) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10403094675) (lf 105563585773596) (lf 7969930278730879074340) (lf 10403094675)) (node (lf 131954281685160) (lf 14227783764) (lf 131954281685160) (lf 131954281685160)) (node (lf 50033349713947) (lf 1130522265135022122) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326235) (lf 8781415867995595816972) (lf 3326235) (lf 3326235))) (node (node (lf 120409073885339) (lf 1008898681950879784) (lf 7453340386469849055280) (lf 120409073885339)) (node (lf 4228341791) (lf 131956831289446) (lf 4228341791) (lf 4228341791)) (node (lf 15772475619) (lf 1130525566220091472) (lf 15772475619) (lf 15772475619)) (node (lf 3490121) (lf 1044942875622146068) (lf 3490121) (lf 3490121))) (node (node (lf 15235063971) (lf 7822338320538517733428) (lf 1044953874094030918) (lf 15235063971)) (node (lf 1477229061658411016) (lf 1130496974353940492) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 7584211051) (lf 8191093033839028895752) (lf 7584211051) (lf 7584211051)) (node (lf 3506553) (lf 7674755344256643710998) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2751602697) (lf 119852807929867) (lf 7453367399271520305184) (lf 2751602697)) (node (lf 26941055131661) (lf 8265096213702441074752) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 1130525562998865952) (lf 14295916739) (lf 14295916739)) (node (lf 137455329968348) (lf 7674521151578461880332) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 12147925139) (lf 8634058096983858167836) (lf 8191210143922015158310) (lf 12147925139)) (node (lf 134152566751396) (lf 136353669906516) (lf 134152566751396) (lf 134152566751396)) (node (lf 9224371956382669815962) (lf 134705745100848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227941) (lf 8781532961585907662860) (lf 3227941) (lf 3227941))) (node (node (lf 88521223397525) (lf 8634112146776456478760) (lf 7305793463174249873470) (lf 88521223397525)) (node (lf 12953452704) (lf 138003608412254) (lf 12953452704) (lf 12953452704)) (node (lf 131407277777063) (lf 5903588682303826657288) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359063) (lf 8191048005539336503318) (lf 3359063) (lf 3359063))) (node (node (lf 99517413499013) (lf 1035926877187522612) (lf 1071984269159415896) (lf 99517413499013)) (node (lf 15772246211) (lf 1130488178797658132) (lf 15772246211) (lf 15772246211)) (node (lf 1657386792661942320) (lf 7674611221371986198536) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3539327) (lf 1044925283838492698) (lf 3539327) (lf 3539327)))) (node (node (node (lf 112711552966797) (lf 15704342539) (lf 1044953871543894048) (lf 112711552966797)) (node (lf 1062946280693907620) (lf 9150593972437638709312) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002018649834406036) (lf 1130525563267301412) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3383707) (lf 6272613637970259607564) (lf 3383707) (lf 3383707))) (node (node (lf 5838725143) (lf 8043555127638289121320) (lf 7969930279830390702118) (lf 5838725143)) (node (lf 991297) (lf 15435874390) (lf 991297) (lf 991297)) (node (lf 53332690001951) (lf 1103490773510832196) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522861) (lf 1044953870201716748) (lf 3522861) (lf 3522861))) (node (node (lf 4228128799) (lf 112161729380396) (lf 7969930293024530235454) (lf 4228128799)) (node (lf 14161633475) (lf 1103478674856214536) (lf 14161633475) (lf 14161633475)) (node (lf 136904835915945) (lf 6493929528659879837704) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440993) (lf 7010510428015306260502) (lf 3440993) (lf 3440993))) (node (node (lf 15436406946) (lf 8634112153373526245428) (lf 15436406946) (lf 15436406946)) (node (lf 121509793849541) (lf 1130488178931875862) (lf 121509793849541) (lf 121509793849541)) (node (lf 958563) (lf 8781505937789120135176) (lf 958563) (lf 958563)) (node (lf 1053934678895296523) (lf 1044931880908357658) (lf 1053934678895296523) (lf 1053934678895296523)))))) (node (node (node (node (node (lf 155653) (lf 981879282806915083) (lf 8191210137324945391642) (lf 155653)) (node (lf 3288670247) (lf 7822284280641524072506) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323589) (lf 1130496975025029142) (lf 130306155323589) (lf 130306155323589)) (node (lf 1666395640378834994) (lf 8191237149027105013768) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 918828892453707908) (lf 1080992560946429963) (lf 7453232293481722200100) (lf 918828892453707908)) (node (lf 3288719399) (lf 8634112159970596012096) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 1130500274633703462) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293449) (lf 8191075021639542636556) (lf 3293449) (lf 3293449))) (node (node (lf 14563860629) (lf 7822230227550390878248) (lf 1044953871946547238) (lf 14563860629)) (node (lf 8120705065) (lf 1080990361923141718) (lf 8120705065) (lf 8120705065)) (node (lf 12913153249393756520478) (lf 1103503967650562116) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3309873) (lf 7231799298206673846292) (lf 3309873) (lf 3309873))) (node (node (lf 4228112407) (lf 1008900880974135340) (lf 1044953873557159998) (lf 4228112407)) (node (lf 5704884293) (lf 1103489669972656136) (lf 5704884293) (lf 5704884293)) (node (lf 136355080093864) (lf 7674521149379438624776) (lf 136355080093864) (lf 136355080093864)) (node (lf 3457383) (lf 7969741119849947774998) (lf 3457383) (lf 3457383)))) (node (node (node (lf 106663500726404) (lf 12482723851) (lf 1044953871141240858) (lf 106663500726404)) (node (lf 128104984289417) (lf 9150539925943575281722) (lf 128104984289417) (lf 128104984289417)) (node (lf 1663175) (lf 1130493676758532122) (lf 1663175) (lf 1663175)) (node (lf 9224480056518695862450) (lf 1044949471886704648) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957257) (lf 98966515908636) (lf 7674728330355460833316) (lf 5435957257)) (node (lf 91882494649641645491191848) (lf 123158993305676) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 66526963769429) (lf 1130500274902138922) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293461) (lf 7969741114352389636108) (lf 3293461) (lf 3293461))) (node (node (lf 50029725442067) (lf 7822338313941447966760) (lf 8781541985277836836906) (lf 50029725442067)) (node (lf 1126004372998013082) (lf 9150639022727563657306) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709890961617) (lf 1103500669518282826) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522881) (lf 7453277320681902964756) (lf 3522881) (lf 3522881))) (node (node (lf 15101075617) (lf 9150422829054728552500) (lf 1044953873959813188) (lf 15101075617)) (node (lf 5973270597) (lf 1103512759717183496) (lf 5973270597) (lf 5973270597)) (node (lf 9224435015574619766954) (lf 7305631303900850290696) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3359091) (lf 1044939577221431318) (lf 3359091) (lf 3359091)))) (node (node (node (lf 10000375941) (lf 981896874993221643) (lf 7453277327278972731424) (lf 10000375941)) (node (lf 102815948431523) (lf 8634112156672061128762) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101206733) (lf 1130494776672829472) (lf 15101206733) (lf 15101206733)) (node (lf 1121531563521933528) (lf 7305577262904345001996) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14161207443) (lf 9150503880653881835548) (lf 1044928583178731558) (lf 14161207443)) (node (lf 483379) (lf 8265123246295321624660) (lf 483379) (lf 483379)) (node (lf 12765570287405265141786) (lf 1130507971886301232) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490077) (lf 8781442889593360089100) (lf 3490077) (lf 3490077))) (node (node (lf 981886983818403986) (lf 119858042454056) (lf 7969876242132420296752) (lf 981886983818403986)) (node (lf 1564858) (lf 8855491124144743727206) (lf 1564858) (lf 1564858)) (node (lf 1892455) (lf 1103503968992739416) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 8191264177221939052564) (lf 3375437) (lf 3375437))) (node (node (lf 15235113123) (lf 954862082821095476) (lf 8191291228506517274698) (lf 15235113123)) (node (lf 12175256454401242972170) (lf 1130512367516958732) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 13503521126143666995246) (lf 7231871349203642138632) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3416479) (lf 1044949472826228758) (lf 3416479) (lf 3416479)))) (node (node (node (lf 221195) (lf 136347495612427) (lf 7453376406470775062560) (lf 221195)) (node (lf 1351104630041640972) (lf 12885606464) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1744981) (lf 1130496975964553252) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 6125012663782550487052) (lf 3162371) (lf 3162371))) (node (node (lf 10537312389) (lf 9150593952646429409308) (lf 7969876236634862157862) (lf 10537312389)) (node (lf 417815) (lf 9150666041026793046100) (lf 417815) (lf 417815)) (node (lf 15101305045) (lf 909831586185822270) (lf 15101305045) (lf 15101305045)) (node (lf 3260711) (lf 1044943974596919308) (lf 3260711) (lf 3260711))) (node (node (lf 121506572230797) (lf 98967589650476) (lf 8781532989073698357310) (lf 121506572230797)) (node (lf 5570617411) (lf 1130484879457419272) (lf 5570617411) (lf 5570617411)) (node (lf 135805726941383) (lf 7453115184498247565320) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359067) (lf 7305631311597431685142) (lf 3359067) (lf 3359067))) (node (node (lf 810742502000967812) (lf 119858847760436) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921925) (lf 1130512368053829652) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192074417) (lf 7305703361494888349704) (lf 132507192074417) (lf 132507192074417)) (node (lf 981870486713761803) (lf 1044926383350136858) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 155659) (lf 864790088797028363) (lf 1044942876024799258) (lf 155659)) (node (lf 26940786647049) (lf 8486367067296275890234) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793800333) (lf 1103489670912180246) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 7674737322161552801800) (lf 2007251) (lf 2007251))) (node (node (lf 90119) (lf 7084306414808068325404) (lf 7453250307880231714852) (lf 90119)) (node (lf 4228243499) (lf 9150666030031676768320) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 1130512369261789222) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 7231862344203410636812) (lf 3260685) (lf 3260685))) (node (node (lf 10805747849) (lf 8486313014205142695976) (lf 7969786166841337839658) (lf 10805747849)) (node (lf 34638576050203) (lf 123159932829786) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 1130534361507938372) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178809) (lf 6125012668180596998164) (lf 3178809) (lf 3178809))) (node (node (lf 1318945) (lf 123156845821996) (lf 1071984267414585406) (lf 1318945)) (node (lf 954875284410613892) (lf 909801899371872264) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076604459) (lf 8781325793804024987656) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 7453250300183650320406) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483101701) (lf 918839882200645643) (lf 7453223284083444187168) (lf 2483101701)) (node (lf 1044931881915957384) (lf 8265123232001670463546) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1958087) (lf 1130500273828397082) (lf 1958087) (lf 1958087)) (node (lf 958517) (lf 8781623031379431981064) (lf 958517) (lf 958517))) (node (node (lf 1204243) (lf 7084387479601361141788) (lf 7453376408669798318116) (lf 1204243)) (node (lf 106114751766697) (lf 131955086458956) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101272277) (lf 1103490771766001706) (lf 15101272277) (lf 15101272277)) (node (lf 3277079) (lf 7010528436916257636364) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 9150503887250951602216) (lf 1044946175633473578) (lf 85231410240267290920763402)) (node (lf 4362592315) (lf 131956428636256) (lf 4362592315) (lf 4362592315)) (node (lf 1013431976714764448) (lf 134705745313866) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227975) (lf 7453340371076686266388) (lf 3227975) (lf 3227975))) (node (node (lf 2885984291) (lf 8043645206227906461748) (lf 7674755370644922777670) (lf 2885984291)) (node (lf 5973270537) (lf 1130485979237498892) (lf 5973270537) (lf 5973270537)) (node (lf 15906726061) (lf 6125057697579801018376) (lf 15906726061) (lf 15906726061)) (node (lf 3539315) (lf 7674728322658879438870) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13221666949) (lf 1080976068271767563) (lf 7305766425083811184672) (lf 13221666949)) (node (lf 102266125508770) (lf 9150666026733141884986) (lf 102266125508770) (lf 102266125508770)) (node (lf 1728595) (lf 1130507970812559392) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 8191020978444014092300) (lf 2056379) (lf 2056379))) (node (node (lf 1220629) (lf 9150539909450900865052) (lf 7969786164642314584102) (lf 1220629)) (node (lf 12550824099) (lf 123159530176596) (lf 12550824099) (lf 12550824099)) (node (lf 121510733373595) (lf 909823889604427824) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211553) (lf 7674701295563557027852) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236557) (lf 8486511172588747358248) (lf 7674755358550294872112) (lf 18143888236557)) (node (lf 35738356162593) (lf 137997837049864) (lf 35738356162593) (lf 35738356162593)) (node (lf 1612349146651181094) (lf 134705745477726) (lf 1612349146651181094) (lf 1612349146651181094)) (node (lf 3539277) (lf 1044953870738587668) (lf 3539277) (lf 3539277))) (node (node (lf 88253503491431971867082756) (lf 8486457135990288580660) (lf 1044953874765119568) (lf 88253503491431971867082756)) (node (lf 13758980291) (lf 1130517865075179532) (lf 13758980291) (lf 13758980291)) (node (lf 16040943847) (lf 7969741112153366380552) (lf 16040943847) (lf 16040943847)) (node (lf 3539325) (lf 1071984264730230806) (lf 3539325) (lf 3539325)))) (node (node (node (lf 42334217805837) (lf 1053962166686400523) (lf 7674755349754201849888) (lf 42334217805837)) (node (lf 130304007577771) (lf 119859653066816) (lf 130304007577771) (lf 130304007577771)) (node (lf 12544308434414017740820) (lf 1103490771363348516) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227907) (lf 7305604284502109274124) (lf 3227907) (lf 3227907))) (node (node (lf 14295408773) (lf 136349911810076) (lf 7969885243834116915238) (lf 14295408773)) (node (lf 4228276263) (lf 1080983764853276758) (lf 4228276263) (lf 4228276263)) (node (lf 14832803997) (lf 1130517868430622782) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 8191264172823892541452) (lf 3195179) (lf 3195179))) (node (node (lf 720662262378037388) (lf 7527109346167288709164) (lf 8191246185913173721150) (lf 720662262378037388)) (node (lf 13356277955) (lf 1130491476527284232) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 1044912088490803208) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490139) (lf 1044923084546768918) (lf 3490139) (lf 3490139))) (node (node (lf 6912598055) (lf 123157382692916) (lf 6912598055) (lf 6912598055)) (node (lf 1495239061920104516) (lf 1130517865612050452) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507057660081) (lf 7231979435594699227144) (lf 132507057660081) (lf 132507057660081)) (node (lf 774711497837576203) (lf 7674611231267590848538) (lf 774711497837576203) (lf 774711497837576203))))) (node (node (node (node (lf 548899) (lf 981883680853491723) (lf 7674755346455666966554) (lf 548899)) (node (lf 92919941079177) (lf 918836584336949306) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707800064226900869260) (lf 1130514567211335702) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023635) (lf 8781541966586139164680) (lf 2023635) (lf 2023635))) (node (node (lf 385055) (lf 92369446043676) (lf 1044931881579446308) (lf 385055)) (node (lf 7449600047) (lf 13690912844) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 1103496269055787046) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 7969732107153134878732) (lf 3211535) (lf 3211535))) (node (node (lf 87970997764232) (lf 8043618178033072422952) (lf 7969849217236121141290) (lf 87970997764232)) (node (lf 1414164371814563866) (lf 9150593986731289870426) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1585320401457315920) (lf 1103500669249847366) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359035) (lf 7453205263087864905748) (lf 3359035) (lf 3359035))) (node (node (lf 10625756950164884652048) (lf 131952938975276) (lf 1044943978355015748) (lf 10625756950164884652048)) (node (lf 116561924366468) (lf 1103496267042521096) (lf 116561924366468) (lf 116561924366468)) (node (lf 1630363545428901930) (lf 7305604282303086018568) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3285391) (lf 7969786155846221561878) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 1008911876090232843) (lf 7305658338692754096160) (lf 4630618117)) (node (lf 32438613270563) (lf 8855419042361449857082) (lf 32438613270563) (lf 32438613270563)) (node (lf 6510223437) (lf 1103492969715548186) (lf 6510223437) (lf 6510223437)) (node (lf 16712130791) (lf 5682263784414951669772) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422773267) (lf 8633913981795782049820) (lf 7674755351953225105444) (lf 3422773267)) (node (lf 105564995944616) (lf 9150666036628746534988) (lf 105564995944616) (lf 105564995944616)) (node (lf 1794139) (lf 1130514568553513002) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 7674611223571009454092) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897410068490) (lf 8486457129393218813992) (lf 8781650071668893925418) (lf 85232590957989897410068490)) (node (lf 4228341791) (lf 9150639026026098540640) (lf 4228341791) (lf 4228341791)) (node (lf 1859683) (lf 1130522267685158992) (lf 1859683) (lf 1859683)) (node (lf 3408201) (lf 7453367392674450538516) (lf 3408201) (lf 3408201))) (node (node (lf 11208532131) (lf 8633941016587685855284) (lf 1044949476047454278) (lf 11208532131)) (node (lf 5973352457) (lf 1130493675819008012) (lf 5973352457) (lf 5973352457)) (node (lf 1080994218401956012) (lf 7453223270889304653832) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3424633) (lf 7674737329858134196246) (lf 3424633) (lf 3424633)))) (node (node (node (lf 319495) (lf 1053958868151468039) (lf 8191210140623480274976) (lf 319495)) (node (lf 128655344099490) (lf 9150503900445091135552) (lf 128655344099490) (lf 128655344099490)) (node (lf 6107619411) (lf 1130514567882424352) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 7231799293808627335180) (lf 2007277) (lf 2007277))) (node (node (lf 10182981046450943836164) (lf 1053928081825906716) (lf 7453340380972290916390) (lf 10182981046450943836164)) (node (lf 3557072917) (lf 126458065109076) (lf 3557072917) (lf 3557072917)) (node (lf 9224371956933029675162) (lf 1103500667773452336) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326241) (lf 7674728317161321299980) (lf 3326241) (lf 3326241))) (node (node (lf 1279039888305635340) (lf 128654135607336) (lf 7969930285327948841008) (lf 1279039888305635340)) (node (lf 12953567408) (lf 138001460928574) (lf 12953567408) (lf 12953567408)) (node (lf 128108608643271) (lf 138004683096174) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391829) (lf 7010456384819777716246) (lf 3391829) (lf 3391829))) (node (node (lf 99517413499043) (lf 981883680853770292) (lf 1071984268622544976) (lf 99517413499043)) (node (lf 129206375243971) (lf 1071933684980760588) (lf 129206375243971) (lf 129206375243971)) (node (lf 202317723713616) (lf 7231889363602151653384) (lf 202317723713616) (lf 202317723713616)) (node (lf 3441023) (lf 7453205266386399789082) (lf 3441023) (lf 3441023)))) (node (node (node (lf 81000834017453136196747268) (lf 1053965465221333003) (lf 8191291205416773091360) (lf 81000834017453136196747268)) (node (lf 130304007577741) (lf 123158187999296) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307415701) (lf 1103496268921569316) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 8781343810401557757964) (lf 3350935) (lf 3350935))) (node (node (lf 117110136283269) (lf 9150666010240467468316) (lf 8191264187117543702566) (lf 117110136283269)) (node (lf 434217) (lf 1053965465221333078) (lf 434217) (lf 434217)) (node (lf 53332690034775) (lf 1130525565012131902) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326251) (lf 8191291194421656813580) (lf 3326251) (lf 3326251))) (node (node (lf 990879889489035404) (lf 7822284272944942678060) (lf 7969903271426765963326) (lf 990879889489035404)) (node (lf 13624729795) (lf 1130494775062216712) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 5903633718300100444168) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342687) (lf 7674584207470803320854) (lf 3342687) (lf 3342687))) (node (node (lf 126455112851618) (lf 128654940913716) (lf 126455112851618) (lf 126455112851618)) (node (lf 121510062301387) (lf 134705744871444) (lf 121510062301387) (lf 121510062301387)) (node (lf 1085498367919390896) (lf 7969849198544423469064) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 1008898681950502923) (lf 7453277323980437848090) (lf 1008898681950502923) (lf 1008898681950502923))))) (node (node (node (node (lf 1597573) (lf 918836583665713163) (lf 8781559990880253329434) (lf 1597573)) (node (lf 128104447402121) (lf 8633995063081749282874) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712331) (lf 1130525562327777302) (lf 1712331) (lf 1712331)) (node (lf 2056371) (lf 1044946173351772168) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 94568469331996) (lf 7674701308757696561188) (lf 3288473613)) (node (lf 62126769446957) (lf 119860458373196) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288983) (lf 134705745018918) (lf 6510288983) (lf 6510288983)) (node (lf 3326223) (lf 7010510422517748121612) (lf 3326223) (lf 3326223))) (node (node (lf 118757994430600) (lf 864783493203755048) (lf 7453367404769078444074) (lf 118757994430600)) (node (lf 105015911211163) (lf 136354072559706) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025212121) (lf 1103512763877933126) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522875) (lf 7453232284685629177876) (lf 3522875) (lf 3522875))) (node (node (lf 10625756967207516209168) (lf 7084387492795500675124) (lf 8191291225207982391364) (lf 10625756967207516209168)) (node (lf 12027736550504384708614) (lf 1103503963624030216) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 129207851638955) (lf 8191047997842755108872) (lf 129207851638955) (lf 129207851638955)) (node (lf 3408241) (lf 7453340372176197894166) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9463472261) (lf 1080969471201902599) (lf 8781397864592202580000) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 126456320278586) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223377) (lf 1130525562596212762) (lf 6510223377) (lf 6510223377)) (node (lf 136905775456473) (lf 6272559594774731063308) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013707411) (lf 8633941003393546321948) (lf 8191291207615796346916) (lf 12013707411)) (node (lf 1080969475564863656) (lf 1035944469373567060) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1558297154224275530) (lf 1130525563669954602) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375389) (lf 7453277316283856453644) (lf 3375389) (lf 3375389))) (node (node (lf 120409073868947) (lf 11274993704) (lf 7969849220534656024624) (lf 120409073868947)) (node (lf 12886466746) (lf 136354877866086) (lf 12886466746) (lf 12886466746)) (node (lf 15504007363) (lf 134705745363024) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 7453376399873705295892) (lf 3162443) (lf 3162443))) (node (node (lf 11476983971) (lf 112162266251316) (lf 8781623065464292442182) (lf 11476983971)) (node (lf 1663051) (lf 1130500272888872972) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 1044925282630533128) (lf 7584211047) (lf 7584211047)) (node (lf 3187075) (lf 7969903249436533407766) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061023700435124228) (lf 123151745466379) (lf 7674728328156437577760) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 116561118134336) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 134705744969760) (lf 14295916691) (lf 14295916691)) (node (lf 7449862207) (lf 7969669056758351577100) (lf 7449862207) (lf 7449862207))) (node (node (lf 14295408787) (lf 9150566931048665137180) (lf 1044939578295173158) (lf 14295408787)) (node (lf 134152566751380) (lf 8634112170965712289876) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101305051) (lf 1103512762401538096) (lf 15101305051) (lf 15101305051)) (node (lf 3309861) (lf 7453376395475658784780) (lf 3309861) (lf 3309861))) (node (node (lf 88521223397517) (lf 9150638995239772962856) (lf 7453367415764194721854) (lf 88521223397517)) (node (lf 1597507) (lf 138004682154094) (lf 1597507) (lf 1597507)) (node (lf 135805324288199) (lf 6124949611188743929864) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408215) (lf 1044919786011836438) (lf 3408215) (lf 3408215))) (node (node (lf 6641602578041397330052) (lf 1053941275965440052) (lf 1071984269562069086) (lf 6641602578041397330052)) (node (lf 15772377291) (lf 1130491477332590612) (lf 15772377291) (lf 15772377291)) (node (lf 202317723467824) (lf 7969759126551875895304) (lf 202317723467824) (lf 202317723467824)) (node (lf 864776894657298443) (lf 7010510430214329516058) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 94568470126724) (lf 16107044871) (lf 8781650066171335786528) (lf 94568470126724)) (node (lf 1062946280693907596) (lf 126456722931776) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9002984002601856041108) (lf 134705745002532) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178761) (lf 7231844329804901122060) (lf 3178761) (lf 3178761))) (node (node (lf 10256777031044682629126) (lf 8633850937998068514856) (lf 8191291208715307974694) (lf 10256777031044682629126)) (node (lf 991273) (lf 15704342614) (lf 991273) (lf 991273)) (node (lf 6510338079) (lf 1130512371275055172) (lf 6510338079) (lf 6510338079)) (node (lf 3178801) (lf 1044957168736649228) (lf 3178801) (lf 3178801))) (node (node (lf 6375612447) (lf 954857684774584364) (lf 8191291221909447508030) (lf 6375612447)) (node (lf 15235375299) (lf 1130500272620437512) (lf 15235375299) (lf 15235375299)) (node (lf 136905372803241) (lf 7010438362724686807048) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473761) (lf 7231871356900223533078) (lf 3473761) (lf 3473761))) (node (node (lf 1384489) (lf 8855473082258443518004) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 1130491477466808342) (lf 112713566560397) (lf 112713566560397)) (node (lf 958547) (lf 7305793433487435923464) (lf 958547) (lf 958547)) (node (lf 1116985074618007563) (lf 7231979445490303877146) (lf 1116985074618007563) (lf 1116985074618007563)))))) (node (node (node (node (node (lf 286725) (lf 1008900880973791243) (lf 1044939577489866778) (lf 286725)) (node (lf 26940786663433) (lf 864793388808405050) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724033677) (lf 1130500273559961622) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 1044942874816839688) (lf 2023669) (lf 2023669))) (node (node (lf 139275) (lf 1117021358502264839) (lf 7674593222366639472676) (lf 139275)) (node (lf 4228259887) (lf 8855473088855513284672) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 1130507971215212582) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 8781370831999322030092) (lf 3178765) (lf 3178765))) (node (node (lf 10805764233) (lf 810740297675210792) (lf 1044957170481479718) (lf 10805764233)) (node (lf 1405189058732654632) (lf 1080992560946430038) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15101321435) (lf 134705745264708) (lf 15101321435) (lf 15101321435)) (node (lf 3424565) (lf 7453160227091591118868) (lf 3424565) (lf 3424565))) (node (node (lf 6375596055) (lf 11543429164) (lf 8781623061066245931070) (lf 6375596055)) (node (lf 117111747289283) (lf 1130511267736879112) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355549880488) (lf 7969669054559328321544) (lf 136355549880488) (lf 136355549880488)) (node (lf 3359083) (lf 8191102048734865047574) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1089541) (lf 1053944574500093959) (lf 8781623041275036631066) (lf 1089541)) (node (lf 792726454291169416) (lf 981886979388653626) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1827019) (lf 1130494776270176282) (lf 1827019) (lf 1827019)) (node (lf 2007157) (lf 8781587002582412951560) (lf 2007157) (lf 2007157))) (node (node (lf 3288604689) (lf 8486313007608072929308) (lf 7969876235535350530084) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 9150593979034708475980) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8120901717) (lf 855777395541000234) (lf 8120901717) (lf 8120901717)) (node (lf 3162391) (lf 8191102043237306908684) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 918826688732299304) (lf 7674755355251759988778) (lf 50031738724379)) (node (lf 1126002723126591642) (lf 9150666044325327929434) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709890896033) (lf 999910175803162698) (lf 123709890896033) (lf 123709890896033)) (node (lf 3547567) (lf 1044931880505704468) (lf 3547567) (lf 3547567))) (node (node (lf 123158188531868) (lf 7527136372163099492404) (lf 8781623064364780814404) (lf 123158188531868)) (node (lf 4765294601) (lf 1130534357481406472) (lf 4765294601) (lf 4765294601)) (node (lf 9224444022773874507946) (lf 7453205256490795139080) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3391859) (lf 8781505945485701529622) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074117765) (lf 1008918473160097803) (lf 7969786161343779700768) (lf 11074117765)) (node (lf 129204227498147) (lf 8855473085556978401338) (lf 129204227498147) (lf 129204227498147)) (node (lf 16174948557) (lf 1130496975696117792) (lf 16174948557) (lf 16174948557)) (node (lf 136905574121688) (lf 7453151215494289850380) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12013756563) (lf 8265096193911231774748) (lf 7231916401692590342182) (lf 12013756563)) (node (lf 12550840499) (lf 119860995244116) (lf 12550840499) (lf 12550840499)) (node (lf 122610379350171) (lf 1103489672657010736) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522845) (lf 7231979437793722482700) (lf 3522845) (lf 3522845))) (node (node (lf 119859250946194) (lf 8486484150990983086120) (lf 1044942877501194288) (lf 119859250946194)) (node (lf 1581121) (lf 9150639029324633423974) (lf 1581121) (lf 1581121)) (node (lf 61029808365607) (lf 134705745428568) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440973) (lf 8781559987581718446100) (lf 3440973) (lf 3440973))) (node (node (lf 8338730055520019054755) (lf 8043735278220454035508) (lf 1044949476315889738) (lf 8338730055520019054755)) (node (lf 12175328511995280900106) (lf 909804098395127820) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507192090855) (lf 7305658325498614562824) (lf 132507192090855) (lf 132507192090855)) (node (lf 3441021) (lf 8781587010278994346006) (lf 3441021) (lf 3441021)))) (node (node (node (lf 352267) (lf 1008926169741606923) (lf 7969885240535582031904) (lf 352267)) (node (lf 1351106279510409228) (lf 1053947873035206720) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933972254741) (lf 1103478676735262756) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 6272586616372495335436) (lf 3187075) (lf 3187075))) (node (node (lf 12147990677) (lf 126454307012636) (lf 1044942876830105638) (lf 12147990677)) (node (lf 516135) (lf 14630469718) (lf 516135) (lf 516135)) (node (lf 15101305037) (lf 1103492972131467326) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 8781541968785162420236) (lf 3309863) (lf 3309863))) (node (node (lf 88521223348365) (lf 8633886968994110799916) (lf 7453376422963449479230) (lf 88521223348365)) (node (lf 6644359235) (lf 1103464381204840456) (lf 6644359235) (lf 6644359235)) (node (lf 131407143297191) (lf 7674476113383164837896) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391835) (lf 7453205264187376533526) (lf 3391835) (lf 3391835))) (node (node (lf 810742502202318980) (lf 8486484157588052852788) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 44535388921869) (lf 1103492969312894996) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507191877809) (lf 7453277314084833198088) (lf 132507191877809) (lf 132507191877809)) (node (lf 1008892084880637963) (lf 7010528444612839030810) (lf 1008892084880637963) (lf 1008892084880637963))))) (node (node (node (node (lf 548875) (lf 918833285130780683) (lf 7453376403172240179226) (lf 548875)) (node (lf 2751766537) (lf 8633941019886220738618) (lf 2751766537) (lf 2751766537)) (node (lf 130305886822541) (lf 1103490770423824406) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 7969885227341442498568) (lf 2007219) (lf 2007219))) (node (node (lf 253963) (lf 7822176177757792567324) (lf 7969759141945038684196) (lf 253963)) (node (lf 7449468971) (lf 116561923440716) (lf 7449468971) (lf 7449468971)) (node (lf 12617996333166656897094) (lf 909818392046288934) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3293453) (lf 7305649320498383061004) (lf 3293453) (lf 3293453))) (node (node (lf 14563942549) (lf 8633886966795087544360) (lf 7231979454286396899370) (lf 14563942549)) (node (lf 32439015923739) (lf 8486511200076538052698) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018337) (lf 1130514570432561222) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211577) (lf 7453178241490100633620) (lf 3211577) (lf 3211577))) (node (node (lf 53328528793629) (lf 9150593961442522431532) (lf 7674737355146901635140) (lf 53328528793629)) (node (lf 112163408068740) (lf 1103492968507588616) (lf 112163408068740) (lf 112163408068740)) (node (lf 58830516477995) (lf 5903651732698609958920) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506539) (lf 7010555464011580047382) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630585349) (lf 954868679756480523) (lf 1044925284241145888) (lf 4630585349)) (node (lf 1044931881915941000) (lf 119859250413626) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1958111) (lf 1130507970409906202) (lf 1958111) (lf 1958111)) (node (lf 2040053) (lf 1044957168468213768) (lf 2040053) (lf 2040053))) (node (node (lf 1543675923) (lf 7527109337371195686940) (lf 7674737337554715590692) (lf 1543675923)) (node (lf 132503030833321) (lf 136353133035596) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711885013) (lf 1130512369530224682) (lf 16711885013) (lf 16711885013)) (node (lf 3326231) (lf 7231889365801174908940) (lf 3326231) (lf 3326231))) (node (node (lf 85232590831888008332066826) (lf 954855485751328808) (lf 8781559999676346351658) (lf 85232590831888008332066826)) (node (lf 4362592315) (lf 136354475212896) (lf 4362592315) (lf 4362592315)) (node (lf 1013431976714698912) (lf 1130534361910591562) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260743) (lf 7674701299961603538964) (lf 3260743) (lf 3260743))) (node (node (lf 2886000675) (lf 8265006135112823734324) (lf 1044946177512521798) (lf 2886000675)) (node (lf 5973352517) (lf 1130488178260787212) (lf 5973352517) (lf 5973352517)) (node (lf 16175177933) (lf 6493992579054663139336) (lf 16175177933) (lf 16175177933)) (node (lf 3252619) (lf 7969876227838769135638) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 116554004594699) (lf 7453340377673756033056) (lf 13221798021)) (node (lf 128654404575394) (lf 8265060184905422045248) (lf 128654404575394) (lf 128654404575394)) (node (lf 5839167571) (lf 1130512368859136032) (lf 5839167571) (lf 5839167571)) (node (lf 3113076) (lf 1044916486805815308) (lf 3113076) (lf 3113076))) (node (node (lf 29139004465157) (lf 1008892084881113116) (lf 1044931881713664038) (lf 29139004465157)) (node (lf 12550824083) (lf 8634085149367948017748) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 1130514568956166192) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 8191210129628363997196) (lf 3244321) (lf 3244321))) (node (node (lf 15944730714125) (lf 8634085125178692206632) (lf 8191264192615101841456) (lf 15944730714125)) (node (lf 4362477601) (lf 137998105485324) (lf 4362477601) (lf 4362477601)) (node (lf 1612345298024710182) (lf 138004280361054) (lf 1612345298024710182) (lf 1612345298024710182)) (node (lf 3178833) (lf 1044957169273520148) (lf 3178833) (lf 3178833))) (node (node (lf 10773096719422698307588) (lf 8634031088580233429044) (lf 8781623070961850581072) (lf 10773096719422698307588)) (node (lf 14698520779) (lf 1103500665357533196) (lf 14698520779) (lf 14698520779)) (node (lf 131957436268774) (lf 8191102041038283653128) (lf 131957436268774) (lf 131957436268774)) (node (lf 3359103) (lf 6051252716781923729434) (lf 3359103) (lf 3359103)))) (node (node (node (lf 80999653353768227677749252) (lf 1080983764853276683) (lf 8191264183819008819232) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 8486484164185122619456) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308436063486509076) (lf 1130512369127571492) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3260675) (lf 7453178237092054122508) (lf 3260675) (lf 3260675))) (node (node (lf 14295670933) (lf 8634112140179386712092) (lf 1044943976341749798) (lf 14295670933)) (node (lf 4228177943) (lf 1117012562409111638) (lf 4228177943) (lf 4228177943)) (node (lf 14832738461) (lf 972881980969123902) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 1044946173620207628) (lf 3244331) (lf 3244331))) (node (node (lf 990879889489084564) (lf 8043618180232095678508) (lf 1044943977952362558) (lf 990879889489084564)) (node (lf 13624713411) (lf 1103472077786349576) (lf 13624713411) (lf 13624713411)) (node (lf 8781695141208057757862) (lf 8781280757807751200776) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539291) (lf 7231862349700968775702) (lf 3539291) (lf 3539291))) (node (node (lf 88859811084653856798556166) (lf 8634085131775761973300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920104460) (lf 1103500665894404116) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132506789224625) (lf 7305766411889671651336) (lf 132506789224625) (lf 132506789224625)) (node (lf 810740295393411083) (lf 7969759136447480545306) (lf 810740295393411083) (lf 810740295393411083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080021515) (lf 7969903251635556663322) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 8043699252721969889338) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132620) (lf 1103496267982045206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023603) (lf 7674755336560062316552) (lf 2023603) (lf 2023603))) (node (node (lf 9961448981879765155846) (lf 8486258964412544385052) (lf 7231979450987862016036) (lf 9961448981879765155846)) (node (lf 1450033) (lf 1035940071327055948) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 1130517866820010022) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 8191093036038052151308) (lf 3244303) (lf 3244303))) (node (node (lf 118757994446996) (lf 102265856147496) (lf 8191210146121038413866) (lf 118757994446996)) (node (lf 1414162721943142426) (lf 126458467762266) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401457315872) (lf 1103503967784779846) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391803) (lf 7453223277486374420500) (lf 3391803) (lf 3391803))) (node (node (lf 10625756967207516225564) (lf 136350985551916) (lf 7969903274725300846660) (lf 10625756967207516225564)) (node (lf 1630279) (lf 1130517864806744072) (lf 1630279) (lf 1630279)) (node (lf 1630361895557480490) (lf 7453178234893030866952) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3309935) (lf 1044931880639922198) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483200005) (lf 12885426187) (lf 7453232291282698944544) (lf 2483200005)) (node (lf 58827831877675) (lf 9150566947541339553850) (lf 58827831877675) (lf 58827831877675)) (node (lf 7583965261) (lf 1130514567479771162) (lf 7583965261) (lf 7583965261)) (node (lf 16645021926) (lf 5903624713299868942348) (lf 16645021926) (lf 16645021926))) (node (node (lf 5570256915) (lf 864776896133988380) (lf 7969903257133114802212) (lf 5570256915)) (node (lf 131953275011240) (lf 981901273039814740) (lf 131953275011240) (lf 131953275011240)) (node (lf 52232909905947) (lf 1103496269324222506) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 7969759128750899150860) (lf 3277083) (lf 3277083))) (node (node (lf 102814874558611) (lf 8634031081983163662376) (lf 7231979457584931782704) (lf 102814874558611)) (node (lf 516155) (lf 9150666047623862812768) (lf 516155) (lf 516155)) (node (lf 7181492323) (lf 999913474338046032) (lf 7181492323) (lf 7181492323)) (node (lf 3424585) (lf 7969876226739257507860) (lf 3424585) (lf 3424585))) (node (node (lf 11476967587) (lf 8855301945472603127860) (lf 8781587036667273412678) (lf 11476967587)) (node (lf 1477229061658427460) (lf 1103473177566429196) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1957999) (lf 7674584199774221926408) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 7969885235038023893014) (lf 3449251) (lf 3449251)))) (node (node (node (lf 581639) (lf 1053958868151468043) (lf 1044939577892519968) (lf 581639)) (node (lf 1417261) (lf 954868679890862144) (lf 1417261) (lf 1417261)) (node (lf 6107586627) (lf 1130517866417356832) (lf 6107586627) (lf 6107586627)) (node (lf 2007261) (lf 7305586270103599759372) (lf 2007261) (lf 2007261))) (node (node (lf 10182981059645083369476) (lf 1116978477548617756) (lf 7674701309857208188966) (lf 10182981059645083369476)) (node (lf 11363716796102272647188) (lf 128657088397396) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956933029609626) (lf 999895882152001584) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178789) (lf 7969876222341210996748) (lf 3178789) (lf 3178789))) (node (node (lf 1279038238836817932) (lf 131952670539816) (lf 8191327243009885143088) (lf 1279038238836817932)) (node (lf 12953567392) (lf 138001997799494) (lf 12953567392) (lf 12953567392)) (node (lf 135805726957799) (lf 5460866824533992112136) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424597) (lf 7305604289999667413014) (lf 3424597) (lf 3424597))) (node (node (lf 99517413531813) (lf 1008905279020646452) (lf 1044957173836922968) (lf 99517413531813)) (node (lf 129207314784459) (lf 1130534357749841932) (lf 129207314784459) (lf 129207314784459)) (node (lf 202317723713584) (lf 7305676339897124077576) (lf 202317723713584) (lf 202317723713584)) (node (lf 3473791) (lf 7674566195271317061658) (lf 3473791) (lf 3473791)))) (node (node (node (lf 95118293049477) (lf 1080987063388209163) (lf 1044949473497317408) (lf 95118293049477)) (node (lf 130303739076749) (lf 8486511185782886891584) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330671253) (lf 1130517866685792292) (lf 121510330671253) (lf 121510330671253)) (node (lf 3416479) (lf 6051252709085342334988) (lf 3416479) (lf 3416479))) (node (node (lf 7822230220957683957892) (lf 7822194198753371848744) (lf 1044946175365038118) (lf 7822230220957683957892)) (node (lf 991285) (lf 1080987063388209238) (lf 991285) (lf 991285)) (node (lf 6510338139) (lf 138004280098878) (lf 6510338139) (lf 6510338139)) (node (lf 3375405) (lf 1044949472155140108) (lf 3375405) (lf 3375405))) (node (node (lf 2214846491) (lf 105564659515436) (lf 8191264200311683235902) (lf 2214846491)) (node (lf 14161600707) (lf 1103475376321282056) (lf 14161600707) (lf 14161600707)) (node (lf 136905372803303) (lf 6051207670890045292552) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375457) (lf 1044925283570057238) (lf 3375457) (lf 3375457))) (node (node (lf 126455112851618) (lf 131953475846196) (lf 126455112851618) (lf 126455112851618)) (node (lf 130306155323595) (lf 138004279754772) (lf 130306155323595) (lf 130306155323595)) (node (lf 1085498367650955440) (lf 8191210127429340741640) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 11274616839) (lf 7674638252865355120666) (lf 11274616839) (lf 11274616839))))) (node (node (node (node (lf 1335443) (lf 102260353220619) (lf 7969930273233320935450) (lf 1335443)) (node (lf 97318121808009) (lf 8265096210403906191418) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712327) (lf 134705744887830) (lf 1712327) (lf 1712327)) (node (lf 1859795) (lf 8781559980984648679432) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 8633850931400998748188) (lf 1044939578160955428) (lf 5435957261)) (node (lf 62125695672337) (lf 8634058123372137234508) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769431) (lf 138004279902246) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178773) (lf 7231871351402665394188) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 8265006128515753967656) (lf 1044942877098541098) (lf 1269787)) (node (lf 102816351084699) (lf 8634112174264247173210) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025179345) (lf 1130534361642156102) (lf 123710025179345) (lf 123710025179345)) (node (lf 3350935) (lf 1044926382947483668) (lf 3350935) (lf 3350935))) (node (node (lf 12953329821) (lf 8043618184630142189620) (lf 1044949475913236548) (lf 12953329821)) (node (lf 15503777987) (lf 1130525561388253192) (lf 15503777987) (lf 15503777987)) (node (lf 9224444023324234498250) (lf 1044919785072312328) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3457393) (lf 7674701301061115166742) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10000343173) (lf 1080969471201902603) (lf 7010528447911373914144) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 128655343566906) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7583965201) (lf 138004279803930) (lf 7583965201) (lf 7583965201)) (node (lf 1121531563521933528) (lf 6493920523659648335884) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14161191059) (lf 9150449837458353291292) (lf 1044949473765752868) (lf 14161191059)) (node (lf 1466419) (lf 1053958868151484500) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275482) (lf 134705745051690) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391773) (lf 7674638245168773726220) (lf 3391773) (lf 3391773))) (node (node (lf 102265051635858) (lf 1053934678895673384) (lf 1044939578966261808) (lf 102265051635858)) (node (lf 12886466746) (lf 131957099724906) (lf 12886466746) (lf 12886466746)) (node (lf 15504007331) (lf 138004280246352) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 7969885233938512265236) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 8486421107193269551156) (lf 1044957172628963398) (lf 12013854883)) (node (lf 50032947060803) (lf 1130507969470382092) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584210991) (lf 6272640657369000624136) (lf 7584210991) (lf 7584210991)) (node (lf 3219847) (lf 1044946174291296278) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11342520453) (lf 128649974693895) (lf 7969876233336327274528) (lf 11342520453)) (node (lf 26941055082509) (lf 8634031095177303195712) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 1130534359092019232) (lf 14698569923) (lf 14698569923)) (node (lf 25636487262) (lf 1044917586317459468) (lf 25636487262) (lf 25636487262))) (node (node (lf 99516339626131) (lf 123155772080156) (lf 7305793449980110340134) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 8855473099850629562452) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832853205) (lf 1130534360165761072) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 7674737324360576057356) (lf 3162407) (lf 3162407))) (node (node (lf 121506840682651) (lf 7084360466799689891884) (lf 7674728344649111994430) (lf 121506840682651)) (node (lf 4765294659) (lf 1103458883646619656) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 6272523563778688778248) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424599) (lf 6125039690877872898070) (lf 3424599) (lf 3424599))) (node (node (lf 810742502202319010) (lf 1080962874132316212) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 129207314768067) (lf 1130496974890811412) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192107241) (lf 1044928581165465608) (lf 132507192107241) (lf 132507192107241)) (node (lf 918820090991050763) (lf 7231871359099246788634) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 112160656171140) (lf 16107044875) (lf 1071984265401319456) (lf 112160656171140)) (node (lf 1062944631225090188) (lf 128655746220096) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002017000365523092) (lf 1130534359360454692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 7305631306099873546252) (lf 3211529) (lf 3211529))) (node (node (lf 1237138) (lf 9150359772062875484200) (lf 1044949473899970598) (lf 1237138)) (node (lf 4362510377) (lf 16107044950) (lf 4362510377) (lf 4362510377)) (node (lf 6376087639) (lf 1103492972534120516) (lf 6376087639) (lf 6376087639)) (node (lf 3211569) (lf 8781650055176219508748) (lf 3211569) (lf 3211569))) (node (node (lf 2080595991) (lf 8265096202707324796972) (lf 1044949475510583358) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 855758703843328008) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355549880550) (lf 7231799291609604079624) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490145) (lf 7305658333195195957270) (lf 3490145) (lf 3490145))) (node (node (lf 26940786663461) (lf 9150620987438333214772) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793849485) (lf 1103472078725873686) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 7453367386077380771848) (lf 811091) (lf 811091)) (node (lf 810742494416699403) (lf 7305766421785276301338) (lf 810742494416699403) (lf 810742494416699403)))))) (node (node (node (node (node (lf 548869) (lf 11543085067) (lf 7453367395972985421850) (lf 548869)) (node (lf 2751782921) (lf 8043645209526441345082) (lf 2751782921) (lf 2751782921)) (node (lf 121510062301325) (lf 855766400424722454) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056437) (lf 8781532959386884407304) (lf 2056437) (lf 2056437))) (node (node (lf 253969) (lf 1117021358502264843) (lf 8191102056431446442020) (lf 253969)) (node (lf 7449485359) (lf 9150620994035402981440) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 1103489671985922086) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 6272631652368769122316) (lf 3195149) (lf 3195149))) (node (node (lf 14563942551) (lf 8264952085320225423400) (lf 1071984265803972646) (lf 14563942551)) (node (lf 1531963) (lf 1117021358502264918) (lf 1531963) (lf 1531963)) (node (lf 15034212570) (lf 138004280148036) (lf 15034212570) (lf 15034212570)) (node (lf 3506485) (lf 1044917586854330388) (lf 3506485) (lf 3506485))) (node (node (lf 6375858207) (lf 1116987273641639980) (lf 1044957172092092478) (lf 6375858207)) (node (lf 117111747289221) (lf 1103490769484300296) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 8191029983444245594120) (lf 1925227) (lf 1925227)) (node (lf 3391851) (lf 1044926383081701398) (lf 3391851) (lf 3391851)))) (node (node (node (lf 872488965) (lf 1053944574500093963) (lf 1044957169676173338) (lf 872488965)) (node (lf 1044931881915957412) (lf 1008908577555529786) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1958091) (lf 765696606900404250) (lf 1958091) (lf 1958091)) (node (lf 991349) (lf 8191327221019652587528) (lf 991349) (lf 991349))) (node (node (lf 5436088337) (lf 8633886960198017777692) (lf 8191237164420267802660) (lf 5436088337)) (node (lf 91882494649641645491191824) (lf 126457528238156) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8120967257) (lf 1130507971483648042) (lf 8120967257) (lf 8120967257)) (node (lf 3211543) (lf 1044926382410612748) (lf 3211543) (lf 3211543))) (node (node (lf 32437673615379) (lf 8265060171711282511912) (lf 7969903260431649685546) (lf 32437673615379)) (node (lf 9224227823600260169882) (lf 126458870415456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622460577) (lf 1103503968053215306) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162439) (lf 7231979442191768993812) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 7822284277342989189172) (lf 1044957172494745668) (lf 1335331)) (node (lf 5973352519) (lf 1103463281961631756) (lf 5973352519) (lf 5973352519)) (node (lf 16175177963) (lf 7674566185375712411656) (lf 16175177963) (lf 16175177963)) (node (lf 3424627) (lf 7305793441184017317910) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221601413) (lf 13690830859) (lf 1044931881311010848) (lf 13221601413)) (node (lf 129205167038635) (lf 8855491099955487916090) (lf 129205167038635) (lf 129205167038635)) (node (lf 132506252353741) (lf 1103478676466827296) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056427) (lf 7674512144379207122956) (lf 2056427) (lf 2056427))) (node (node (lf 14161240211) (lf 116558702215196) (lf 7305703377987562766374) (lf 14161240211)) (node (lf 12148170915) (lf 8634058127770183745620) (lf 12148170915) (lf 12148170915)) (node (lf 121510733439179) (lf 1103490772168654896) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522847) (lf 7305766414088694906892) (lf 3522847) (lf 3522847))) (node (node (lf 1286173) (lf 8634058103580927934504) (lf 7453376415266868084784) (lf 1286173)) (node (lf 4362592305) (lf 9150666050922397696102) (lf 4362592305) (lf 4362592305)) (node (lf 61029808136231) (lf 138004280311896) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 8191291198819703324692) (lf 3457357) (lf 3457357))) (node (node (lf 1351717) (lf 8265096207105371308084) (lf 1044953874362466378) (lf 1351717)) (node (lf 12175328519691929477130) (lf 1130514566540247052) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16175194347) (lf 7453232278088559411208) (lf 16175194347) (lf 16175194347)) (node (lf 3473789) (lf 1044953870872805398) (lf 3473789) (lf 3473789)))) (node (node (node (lf 614411) (lf 14630469643) (lf 8191246169420499304480) (lf 614411)) (node (lf 97318390292645) (lf 1116998268757917760) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308436063486623812) (lf 1130507971080994852) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3195139) (lf 7010456379322219577356) (lf 3195139) (lf 3195139))) (node (node (lf 14295474325) (lf 128653330300956) (lf 7453376409769309945894) (lf 14295474325)) (node (lf 516119) (lf 1035947767908483158) (lf 516119) (lf 516119)) (node (lf 15101304989) (lf 1130514569895690302) (lf 15101304989) (lf 15101304989)) (node (lf 3326247) (lf 7674755338759085572108) (lf 3326247) (lf 3326247))) (node (node (lf 121506840682637) (lf 9150395803058917769260) (lf 7674737351848366751806) (lf 121506840682637)) (node (lf 5570650179) (lf 1130485978969063432) (lf 5570650179) (lf 5570650179)) (node (lf 135805189808295) (lf 7969624018563054534664) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440987) (lf 7674566193072293806102) (lf 3440987) (lf 3440987))) (node (node (lf 3154452519) (lf 8634058110177997701172) (lf 3154452519) (lf 3154452519)) (node (lf 42336231399437) (lf 1130514567077117972) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057856721) (lf 7969786148149640167432) (lf 132507057856721) (lf 132507057856721)) (node (lf 10469212171) (lf 7231889373497756303386) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 286739) (lf 954862082686615563) (lf 7674737332057157451802) (lf 286739)) (node (lf 3288670217) (lf 8855301948771138011194) (lf 3288670217) (lf 3288670217)) (node (lf 8707854109071898132676) (lf 1130512368188047382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056439) (lf 8191246156226359771144) (lf 2056439) (lf 2056439))) (node (node (lf 385035) (lf 756690505076899868) (lf 7453277329477995986980) (lf 385035)) (node (lf 4228243495) (lf 8486457149184428113996) (lf 4228243495) (lf 4228243495)) (node (lf 12617996333166656897046) (lf 1103492970520854566) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3326221) (lf 7453223273088327909388) (lf 3326221) (lf 3326221))) (node (node (lf 14563844233) (lf 9150395800859894513704) (lf 7453340383171314171946) (lf 14563844233)) (node (lf 1414164371814629418) (lf 8634085152666482901082) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332689952801) (lf 1103496271203270726) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227961) (lf 6051252713483388846100) (lf 3227961) (lf 3227961))) (node (node (lf 53330676293661) (lf 126455380754476) (lf 7969885260326791331908) (lf 53330676293661)) (node (lf 116561454579844) (lf 1130514566271811592) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630363545429098570) (lf 6125012661583527231496) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539307) (lf 7305703369191469744150) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1409392645) (lf 105558888153099) (lf 7010510433512864399392) (lf 1409392645)) (node (lf 1400875) (lf 8486484160886587736122) (lf 1400875) (lf 1400875)) (node (lf 1071978771065159878) (lf 1130512368456482842) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2007253) (lf 1071984263790706696) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 8043618171436002656284) (lf 7969885242734605287460) (lf 1812111379)) (node (lf 132504104607917) (lf 8855473095452583051340) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950553) (lf 909820591069544490) (lf 16711950553) (lf 16711950553)) (node (lf 3162395) (lf 7305676342096147333132) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897477251082) (lf 8265096200508301541416) (lf 8191291210914331230250) (lf 85232590957989897477251082)) (node (lf 532543) (lf 8855473106447699329120) (lf 532543) (lf 532543)) (node (lf 1013431976446263456) (lf 972891876573773904) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293511) (lf 8191210134026410508308) (lf 3293511) (lf 3293511))) (node (node (lf 3422904355) (lf 105565196386356) (lf 7969930297422576746566) (lf 3422904355)) (node (lf 5436383241) (lf 1130491476795719692) (lf 5436383241) (lf 5436383241)) (node (lf 16175177901) (lf 7231862342004387381256) (lf 16175177901) (lf 16175177901)) (node (lf 3375481) (lf 8191237156723686408214) (lf 3375481) (lf 3375481)))) (node (node (node (lf 73735) (lf 981901273039798283) (lf 7674701306558673305632) (lf 73735)) (node (lf 128655344107691) (lf 112163071557696) (lf 128655344107691) (lf 128655344107691)) (node (lf 6107603027) (lf 909815093511405600) (lf 6107603027) (lf 6107603027)) (node (lf 2056429) (lf 8781316788803793485836) (lf 2056429) (lf 2056429))) (node (node (lf 46732801187861) (lf 10469687324) (lf 7231979452087373643814) (lf 46732801187861)) (node (lf 1482805) (lf 8855446078252865290324) (lf 1482805) (lf 1482805)) (node (lf 120410684874907) (lf 1103496269726875696) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277089) (lf 1044939576550342668) (lf 3277089) (lf 3277089))) (node (node (lf 18143888187405) (lf 9150593959243499175976) (lf 1044946176036126768) (lf 18143888187405)) (node (lf 1441187619047604256) (lf 137999716098084) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1612349146650951718) (lf 1130534363252768862) (lf 1612349146650951718) (lf 1612349146650951718)) (node (lf 3342673) (lf 5903651740395191353366) (lf 3342673) (lf 3342673))) (node (node (lf 10773132748219717271556) (lf 8855392017465150701620) (lf 1044957173300052048) (lf 10773132748219717271556)) (node (lf 15772262603) (lf 1130525561656688652) (lf 15772262603) (lf 15772262603)) (node (lf 1974385) (lf 1044926382142177288) (lf 1974385) (lf 1974385)) (node (lf 3383707) (lf 6125039693076896153626) (lf 3383707) (lf 3383707)))) (node (node (node (lf 81000833945388945089052676) (lf 1117012562409111563) (lf 1044946174962384928) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 8634058116775067467840) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237843) (lf 909817292534661156) (lf 121510599237843) (lf 121510599237843)) (node (lf 3285391) (lf 7674539165976971395084) (lf 3285391) (lf 3285391))) (node (node (lf 99516339626117) (lf 8855473069064303984668) (lf 7674755353052736733222) (lf 99516339626117)) (node (lf 1396149972701069334) (lf 15033172054) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 8265136760400524181660) (lf 1130522266477199422) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260715) (lf 8781559983183671934988) (lf 3260715) (lf 3260715))) (node (node (lf 990879889489084556) (lf 102266124582956) (lf 8781541996272953114686) (lf 990879889489084556)) (node (lf 14161584323) (lf 1130493675550572552) (lf 14161584323) (lf 14161584323)) (node (lf 9076843046387410583718) (lf 7453151213295266594824) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277151) (lf 7305649325995941199894) (lf 3277151) (lf 3277151))) (node (node (lf 127004935774371) (lf 9150593965840568942644) (lf 127004935774371) (lf 127004935774371)) (node (lf 1495237412451287052) (lf 1103503964429336596) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1085498367919587536) (lf 7453340364479616499720) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 837761893560287243) (lf 8191120065332397817882) (lf 837761893560287243) (lf 837761893560287243))))) (node (node (node (node (lf 1204357) (lf 1116991671687872523) (lf 8191264180520473935898) (lf 1204357)) (node (lf 97318121824393) (lf 112162668904506) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707854107422429315212) (lf 1130517865746268182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056419) (lf 7969903241739952013320) (lf 2056419) (lf 2056419))) (node (node (lf 1140957193) (lf 8633832917002489233436) (lf 7305766427282834440228) (lf 1140957193)) (node (lf 26941055115281) (lf 1117004865827684428) (lf 26941055115281) (lf 26941055115281)) (node (lf 5973401685) (lf 1103500667102363686) (lf 5973401685) (lf 5973401685)) (node (lf 3260687) (lf 1044925282898968588) (lf 3260687) (lf 3260687))) (node (node (lf 118757323341960) (lf 8633913988392851816488) (lf 1044939578563608618) (lf 118757323341960)) (node (lf 105015911276715) (lf 128657491050586) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401457250336) (lf 1130525565549002822) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473723) (lf 1044925283435839508) (lf 3473723) (lf 3473723))) (node (node (lf 87046201075363972919820304) (lf 8855473077860397006892) (lf 1044946177378304068) (lf 87046201075363972919820304)) (node (lf 6912794691) (lf 1103500665089097736) (lf 6912794691) (lf 6912794691)) (node (lf 130307900137643) (lf 7674539163777948139528) (lf 130307900137643) (lf 130307900137643)) (node (lf 3342703) (lf 7231979443291280621590) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630683653) (lf 1053947873035026439) (lf 7674593220167616217120) (lf 4630683653)) (node (lf 58827831894059) (lf 123157785346106) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192781) (lf 1130517866014703642) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 6051198665889813790732) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 8043645193033766928412) (lf 8191264186018032074788) (lf 10134659219)) (node (lf 131954281685164) (lf 1008922871206690900) (lf 131954281685164) (lf 131954281685164)) (node (lf 52232909840411) (lf 1130517867088445482) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 8191120057635816423436) (lf 3293467) (lf 3293467))) (node (node (lf 120407060603027) (lf 9150539916047970631720) (lf 7305766433879904206896) (lf 120407060603027)) (node (lf 4228341807) (lf 128658296356966) (lf 4228341807) (lf 4228341807)) (node (lf 6913024067) (lf 1103503968455868496) (lf 6913024067) (lf 6913024067)) (node (lf 3457353) (lf 8191237155624174780436) (lf 3457353) (lf 3457353))) (node (node (lf 12013838499) (lf 9150449850652492824628) (lf 8191327255104513048646) (lf 12013838499)) (node (lf 1477229060987322376) (lf 1130494775330652172) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 62129856929895) (lf 7969732104954111623176) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473785) (lf 1044943975268007958) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122313) (lf 1117009263874179083) (lf 7305793446681575456800) (lf 1122313)) (node (lf 26941055131685) (lf 8043735284817523802176) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 1103500666699710496) (lf 14698586323) (lf 14698586323)) (node (lf 1941725) (lf 7453160222693544607756) (lf 1941725) (lf 1941725))) (node (node (lf 10537312403) (lf 119857237147676) (lf 7969849215037097885734) (lf 10537312403)) (node (lf 99517816152213) (lf 131955623329876) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224362949183415074970) (lf 1130525564072607792) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195173) (lf 1044942875085275148) (lf 3195173) (lf 3195173))) (node (node (lf 1279039888305586188) (lf 136350717116456) (lf 1044953872617635888) (lf 1279039888305586188)) (node (lf 106115624206496) (lf 138002668888144) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407277777095) (lf 5534653800828964536328) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490133) (lf 7453178242589612261398) (lf 3490133) (lf 3490133))) (node (node (lf 99517145063557) (lf 12080300084) (lf 8781650096957661364312) (lf 99517145063557)) (node (lf 14698504387) (lf 1130485979774369812) (lf 14698504387) (lf 14698504387)) (node (lf 1657386792661942320) (lf 7453250292487068925960) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3506559) (lf 7453223280784909303834) (lf 3506559) (lf 3506559)))) (node (node (node (lf 112710479093893) (lf 15435874315) (lf 8191327234213792120864) (lf 112710479093893)) (node (lf 792728653582860428) (lf 8634085138372831739968) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406084) (lf 1103500666968145956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3482023) (lf 6125039685380314759180) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 774711500656181288) (lf 8781559997477323096102) (lf 1237015)) (node (lf 532521) (lf 1117015860944044118) (lf 532521) (lf 532521)) (node (lf 6510338135) (lf 1130534361105285182) (lf 6510338135) (lf 6510338135)) (node (lf 3457325) (lf 8781587004781436207116) (lf 3457325) (lf 3457325))) (node (node (lf 2214846487) (lf 8633941012189639344172) (lf 1044946176975650878) (lf 2214846487)) (node (lf 15235342531) (lf 1130496974085505032) (lf 15235342531) (lf 15235342531)) (node (lf 132506789404841) (lf 6124994647185017716744) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408225) (lf 6494001593950499291158) (lf 3408225) (lf 3408225))) (node (node (lf 15436415143) (lf 136351522422836) (lf 15436415143) (lf 15436415143)) (node (lf 114912724082829) (lf 1130534358286712852) (lf 114912724082829) (lf 114912724082829)) (node (lf 1085497268139327664) (lf 1044939576281907208) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 11274616843) (lf 8191147086930162090010) (lf 11274616843) (lf 11274616843))))) (node (node (node (node (lf 1597587) (lf 981886979388424203) (lf 8191291202118238208026) (lf 1597587)) (node (lf 128104984289445) (lf 116560715481146) (lf 128104984289445) (lf 128104984289445)) (node (lf 1827025) (lf 1130534358420930582) (lf 1827025) (lf 1827025)) (node (lf 1859763) (lf 7969930263337716285448) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 7822230220953321111580) (lf 7305793448880598712356) (lf 2214731785)) (node (lf 62125695639569) (lf 8855419052257054507084) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120901719) (lf 1103512761730449446) (lf 8120901719) (lf 8120901719)) (node (lf 3195157) (lf 7453232280287582666764) (lf 3195157) (lf 3195157))) (node (node (lf 32437673631771) (lf 105564391079976) (lf 7453376411968333201450) (lf 32437673631771)) (node (lf 1126004372998078634) (lf 8855473103149164445786) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025179297) (lf 1103496271471706186) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408193) (lf 7453250299084138692628) (lf 3408193) (lf 3408193))) (node (node (lf 15100813469) (lf 102266661453876) (lf 8781587035567761784900) (lf 15100813469)) (node (lf 15436669122) (lf 134705744773128) (lf 15436669122) (lf 15436669122)) (node (lf 9224444023324234498218) (lf 6125039683181291503624) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3482023) (lf 7969849206241004863510) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 1116998268757737483) (lf 7453250305681208459296) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 131953878499386) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192721) (lf 1130534358689366042) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905708437736) (lf 7010429357724455305228) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10403111059) (lf 8486421093999130017820) (lf 1044953871812329508) (lf 10403111059)) (node (lf 434227) (lf 1080980466318360660) (lf 434227) (lf 434227)) (node (lf 1558297154224209946) (lf 138004279935018) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440925) (lf 7969786150348663422988) (lf 3440925) (lf 3440925))) (node (node (lf 119857237680274) (lf 1116985074618384424) (lf 7305793455477668479024) (lf 119857237680274)) (node (lf 12886466746) (lf 136355146301546) (lf 12886466746) (lf 12886466746)) (node (lf 15772442819) (lf 1103512764549021776) (lf 15772442819) (lf 15772442819)) (node (lf 3260747) (lf 7674755343157132083220) (lf 3260747) (lf 3260747))) (node (node (lf 15235080355) (lf 8855355988668131672116) (lf 8781650087062056714310) (lf 15235080355)) (node (lf 58829979623499) (lf 1103489670241091596) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960551) (lf 6494001586253917896712) (lf 7449960551) (lf 7449960551)) (node (lf 3375485) (lf 7969930271034297679894) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11275411588) (lf 128649974693899) (lf 8191237162221244547104) (lf 11275411588)) (node (lf 1351106279510458404) (lf 9150539929242110165056) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569875) (lf 1103473179177041956) (lf 14698569875) (lf 14698569875)) (node (lf 25636487230) (lf 8781325796003048243212) (lf 25636487230) (lf 25636487230))) (node (node (lf 117108525670547) (lf 8486511165991677591580) (lf 7453367402570055188518) (lf 117108525670547)) (node (lf 134152566636692) (lf 8855491114249139077204) (lf 134152566636692) (lf 134152566636692)) (node (lf 14832853197) (lf 882809988421550142) (lf 14832853197) (lf 14832853197)) (node (lf 3211559) (lf 7969885229540465754124) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 7527082324569524437036) (lf 7969876249829001691198) (lf 86322065875085)) (node (lf 5033730115) (lf 1130480481410842632) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 7231754255613330292744) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473751) (lf 7010483406417541988374) (lf 3473751) (lf 3473751))) (node (node (lf 774711505958748292) (lf 1116991671688151092) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1053962173263995074) (lf 1130507970007253012) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 132507192107185) (lf 8781415865796572561416) (lf 132507192107185) (lf 132507192107185)) (node (lf 954848888546885643) (lf 7453232287984164061210) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 112161729912964) (lf 16643981319) (lf 6494001601647080685604) (lf 112161729912964)) (node (lf 1062946280693858444) (lf 131954281152576) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834291348) (lf 1130496976098770982) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227913) (lf 7453205258689818394636) (lf 3227913) (lf 3227913))) (node (node (lf 10805764245) (lf 7084360464600666636328) (lf 8781587019075087368230) (lf 10805764245)) (node (lf 8120705077) (lf 16643981398) (lf 8120705077) (lf 8120705077)) (node (lf 6376087583) (lf 1103496271069052996) (lf 6376087583) (lf 6376087583)) (node (lf 3244337) (lf 1071984264059142156) (lf 3244337) (lf 3244337))) (node (node (lf 4228112411) (lf 116559775957036) (lf 8781587032269226901566) (lf 4228112411)) (node (lf 1613893) (lf 1103486371437723656) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465768) (lf 7305586267904576503816) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3514795) (lf 7453232285785140805654) (lf 3514795) (lf 3514795))) (node (node (lf 2751782949) (lf 9150639001836842729524) (lf 2751782949) (lf 2751782949)) (node (lf 130305886871693) (lf 1130493676490096662) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 7674728314962298044424) (lf 811059) (lf 811059)) (node (lf 918828887084204043) (lf 7453340374375221149722) (lf 918828887084204043) (lf 918828887084204043)))))))
set_option maxRecDepth 524288 in
private def p38951 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x186c30786470c9607949b38a0d065e302417882f905d226845248c8505b2085431f53678c9619249b353738b762cf29b8c4f70cc14d6e19a937103ca4a2c604937726e64d6a9bbd28b26eb07949afc2e918114d6e0f2928b1812014412a86070c1e191c3258c8526ea319c10981b3042a08445c082510c7e330c9ae8ca70142096402d8bbd0cfa4d6c3de8bdf0d3e02b49af82f105ea2a229bad2730c36181c0e382d92516095430786470c96007405c825117be329c16982571366330c17c82190c7e27fa9b9d28b04aa191c32582e906aa0d4c64282112582093c6338bbd04b6329a9b8c3350c964dbe1a18c2ca6db0b0c18a4bd984aa191c1698a7d17b24b541aa536b86520d4c108936985ca30929b3c35526cb06740a0536385860c429b0c25718454d7e324864b26b62f7c068814702814d6e324864b26b54d76324864b004e00a45de8bdf26b702e40af8142a6b306740b9535785860cd418853558e361c943b684bc8e270c4433cc6790e251f363e787cd0cc14d4e34f87bd0cf94d46614858b18694d3e9048b68a69b080c64c534b85a6072a9a4c0b924e52f6e5ed9349175205245d65349829e052c5ec4bdb97b630840a68bae8e07191c2e685cf0e054d1e11d9345812a19bc375533f8f761ba2998d33f26622ee29a1ccb3084632b29a0c7ad0dc14cfe12e825918c54cf6366933b8f5a19fa99ccb8f08462e2295fc053040a4afa99bc0a901294cd62dc82a8a6671f3c3894665835a192c11d86e90cca1bec96382a0a663095c5d9532f8f7a1a1a152d28105494cb620d85f2a657106c68851ff8c0619348ff87a2a653189c98953279a2210a469c47c58f8a1932992c04500f54c8e9529304a643019402981ad25ea08ec36f931f8f7a1baa98ec105171d4c6e029928925e94c660d08358a62f014c97a5315883a3482989c661262319e43e6530f8d221eec342530d880a4c2e023807ea61304141ac5307813609741525305807601ea981c64b0c8e16e452152a58ca2041495253018ca200ec01e8170997332dc1d3810919714bfe2dc89968ce70254339869aa5fb1a5404a52fb8f5a1caa97cc05300aa322a97bc26d03c54bd60d681eca5e70d84245839aa5e349cc977c01d04a54bb69608c48a5d7009c04b92d2a5d3108c68b52e7807e4832381c70301294b9601f805ea5c701b415092e18d0e1ef437e52df8f5a1aa296ec0a5069a4a0a96dc34d18b14b6635487ad0d291c0e34c82a70ce319c438152d780c6019461452d582ca49ea352c7bb0d494b4e02d9285812a4a1433d52d18f261ad2967c19d00f54b360ce8358a59706ec12952c98556017a963c34506794b160fd81f0a53f4a7c36e52c382022fda960c15b25414afe014805aa57b084c02f52bb8f761b7295cc7bd0d614ade327864b0c8e09ec39fc27f036a094a393c7bb0e4d19be3de86928cd310a468e4009825a1ac435a86690cde1a4c39f809500120f0a95ac64b25670d4419f52b180ca0a041a680a525554abe19f92ad868a4aae0c892a9812a4a9e94286c8a54b04040b652a38076017a950c64b0c92050294fc7bb0cf54a760c880d125371b2c94cc7bd0d3d4a5e10c8d52a52b192c323824ea527192c19e46e58ce21b92948c6790f094a3e3e887878f861e1a946c0a703214a2e3258342a5131b9404a86710d3107963258649250d07760ee801903c94a1e05f8144a50b1eec348528385424a0637d927f8cca1a4404a527d828e05240a58bf717aa49ee021807aa4f334742118d2c91f3192447c84fd11ed1e760d981f08cef19dc3ce52778cbe47be8f78638a4eb010402f52738c9649c63248144a4df1f4432f526d83460d62935c4a7087248aa0dfc1bd037e188a934c4ad2489499e3178658a4cb062c28a526386fe1062930c6390c4e497e33a87b08eb31d6433cc6790f7f1efc326525d8af60aca926d2590a251f061cc848c8a2f193428b924d0f81496e28a92598eee19d633a87c10c9918f6316863ca4af06dc0115255808a077a929c0e524a318b416282daa49f1d4c926c7c30eed492e17a8962a49318bc16280ed05b546d62dd83992369491e24d83992375491631686408f4f1e9c30152438d7e1d563da87548ec71d8c3e786baa48318b42ba86330c7d48fe3b5877f0e3148f63a8923b8f9e1d8a91cc7630f9e1eba31ec5750c7948de24692358ea248ce3e78758a463192c190832305960932382c7b50e0948be2d484df07aa103a916c65d0ba61f343e78798a45718e428992298f661ed43bc52278c52125c2268466a44b3b5412e9142a4470c94910c1b50499487e31882d8a43b1eec37d43258c960c9290dc3a71c211aae3c986aaa4330b1416c41b7836e06e43115217885a17ba230c0bd08c148562728414a42718cc32152118b621962322c62d0c89483e10e805ea41b088402f520b81b2074c01145258a4a1962904cb8f096e2e72903c4ed0cb148161df920389764806326876323ff1f3c3df51fd8376092a8fdc25f23f3193437b879f0f8d47de2d891f589ca19628f9c3bf098147c62b291e6a3df1ebc8f6c7cf0f9947ae063813e957f2afc567849915e92afe24e84a3157d47a622c845b00450cae161832b061d479e0dd81f8a3cb13cc8f1c4530975478624f84a714c1246e17c82fb1236127448e46398c4e18e28efc43508722a928eec3990769) (ReplayFast.packedGroup 6 0x19ec660938d19424f349e45435850a0a3c64153e9809e191c3258c8b195a33241298205034e07b2175d3e905d650762118d170752106c69c42eba83a4fa46a780631a520bac04f80a1012e028c62c8cd7179e34e495a8cf3274a32ec2c5830b286a3534323864b043217b448b82b5041a09bc63c54358c8e192c0508cd7012e2f3c9d28cbb014634e40448d4f193206b412086ed0f5a1b84a1a85bb148e50de2f68d4ca86b0224027805925e9508e64c8d4f0c2e183c323864b1a2e50562b993fd8a8e290a175d3e91a52192ca11941d27d2353c031804f02fe0a4c04a86930f7a1bac175938d27fa32ea5acc241001e04aa175d41d27d2353c031817f009e0a4c04a86930f7a1bac64c82eb1976162c18581ad04810bae9f48c99283a353c031817f009e0a4c04a84b9282a335c10282eb0ba22d6469c541f8b1247fa5acccd7040a013c323864b04a6069c20e92890a8e345a175c29316b2191c32582a504aa09440d392890a8a0baaa0ac6930f7a199c34887bb0d0a4fa4031804f0c8e192c9d2824f04a62f3c12a81a7004e0ef6a18806d077a048e0918014a7d35074a0f9415251650141d493e8a8670d0c67554158cb6108c68e83a9282933de9458cf6a7c34f8468e5431804e01c2a0fd41d096e192c9fa941ea85f15148ff542d85ca3242a0ec421283a34e421583a91a2d50ae0508097177550a61d48ceaa84f08149444bc7978e09eca12c25927cd508e1a18cf2a843108469c541f8686339aa0ec4b7283a109c2158d0ca83b108425b842728370ea469054198bda33d2a07d38d281d505e6a7848b183d505620d8d40a827503469653e999e633ac25b93e8a78b196c9e2541198ba33dc93e830b04aa04cc0078238a81f4fcc653469b8d360252a06c65b1a514ff6185858b096e12e41208b5927f9502e60d84b71825502668e865b1a2d501e3d6866aa8074f0ca0153bda77a300aa02cce119e6108c25b8ce6a807329c1468cf6a803122c07d53f3a7e633029ffcc4502922f729fec1b1035e47fa9fdc64126a230fa9fccbc717aa12dc9fbc58b07914fd632d8d2ca7e7196c65d53c385164f0a9f8c3a91a794fbe145830b0022004c09983c104814fb632d8cd6a7d70c348ff53e98836339a9f3c34b061625a29f2d3c7050a329a9f1d3e305220a4c64253e399420a3c67b53e1874a342a974d2e91a51122624491fea7bf196c65353dd875233829ecc30d27b10bae17591fea7b7162c5185289a51207b29ecc36706d247fa9ebc20703d91e963e187a50c054f560d6830b04aa08e29e9c5ed05714f46324864b066a281a9e7c4fd14094f3602782010056016a9e5d33b0dfd4f26660939b18f94d0e328806500ce311465993430836122c2968cb70a1e216a9e3c28b0502330a9e2c58b1a514f0e1498cc0a7830d2c15453bf85ce339a9dec2e7194d4eee1a282b8a773196c66053b784de4ed62f682b4a54f02549538198a7670d149d8c25505654ebe1978a0c8cdf005404a866f0ccd4eb63b886f0a757178c2e653a9a75230fa9cdc1b527354ea61858cc0a74f06d413d47318e3a1cc29d2c6470c9609a412753a3a61e02529d0c7bd273f1a4c04a5353a6a603429cecca30616330a9cdc6470c96099c1285399a67a06429cbd33b0d114e561858238a727114c27984bca723172430b860f0c9e15a49c7c41d0bdd4e36323864b25954e2e3e887158f861c5296fd2df0d994e263c986eea70f1d3c38e868ea70b08ec03693838de21dc4346538184de0aca9bfc4f524d54df61379324a6f713f44ed46738ce61d3a9bcc6070c360b6a486c18b06a9190648683350c814dde61b83a9185d4dbe00b803b02e6050a9b2c32906a92436320832f26b60ca49b2936f17f2243407f8354a6df4d24486c64b0c8e181c30d890d05b62682486c2f312194d9617386418c0e192430d864b251630b4320814501720b6a320c90d0c0e1924307864705f60bcc4f389ff0c8212bc4ed89ed08a613f49b88977897a25963e887658f861d92486c6070c92186c323864b12ca25dc4909365028a02e417882db12194d9632389650c96245c4bb8921065a0cf461649778c964ddc9b789770c92192c9b253778c8e192c4b28335122d1ece3da87b28d331a6404a52b7985a07946044bd9a56a4ada4bbc6470c96259448b897706520cb45ec497792ca25dc3e887c30eca19243238965128e24f422984fd09794dae3b0877f0fad1d4e3e1875292ef1924323894712ee19825ecc355124125de27e893c92cb2f644b8928b26ee07949b58c0912ca312c0bb8051198619243258145003a25dc653828100ca4b724bbc6470c96094a4b2d36b26f21924323864b028a4b0400e80b904a6181c30d864f0c8e09ec4bb82db05e225929bcccc30c92191c325834506ae05140a092c1003a02e40a38bbd17be018404d802f00da1a1c3de86fd05420a041298ca6a6d70cbc9b55377a51630b4197928b185a25c49b5c35326b54876374921d05414d6e323864b26b54d9e2e88a46a6b70cd4506497197b24a2c9ad8c2d066a25c29adc1e512e20cd460482e9190a4a4e10c8cf492e3181c30d86470c9625c41558a0d25264d6c0f2832f18120ba41788c851342084416c535b865e30b25ecd28b26b64d9c61686470c960954303861b065e28341278c2926d6308c16c825b13422f645d653678c0e)) (q (ReplayFast.packedGroup 6 0x506665b841d195933ee210842b1a2102ce325834301650ef604a83670d2502ce6858007271a018c02780b316ae500c04a86930f7a1cf46858b57000e4e340918063077a4fdc20f84250cd24f646904b57885a5082059cd0b000e4e340918063009e2d5ca0180950d261ef439e80b3194e2d6e6758cf708364f6467340b380c6013c04a86930f7a1ac468581230c92191c3259419061628c4099865b016a02cc5ad8d4108364fd42c691fe96af018c32486470c96109c2108d2119d62d5c67d8cb6a7b71924323864b1a2e32ec6a7842306164f6c69453f78246018c6a78cbb283a4f646944d0b8c960d0c68553d986c24fda9ebcb0f09ee2ba29eac6490c9628ac27b8a249a170ea4685817f14da10a46704d0b8752001c9c693d72806048c031804f0c92191c32580950d261ef439e8d0b16a6329c6708cf70846339c2c593d527b228c2685c007271a4f5ca018063009e02541d484310246192432786470c96342c32d941b061628c42c585b90b7e28cc51785ef0aba345c2128d0ca83750f465d43bda71a0ef465d54198cb650e29ebc007271a048c031804f0c92191c325842d084e10ac53683a919c22d546568d0d19f70c2c1458a31012a163434987bd17871ac467d813294db05fc0c08cf2846f10c4328818b0a1e14b411b433798960a2c62242378c92191c3258a2b161e08dc19b8ca6800f4a2c0038a6d19d6321409186490c2e183c323841d084233842b98cf70a8e2c742dc9419163d29b65e180070246192430b860f0c8e192c20f8429085a10943349449192a34842b98547163a28bc2c5832d0b7250fc5368b1f055e093a5e1c00717864f8c9eb9409083a503669c865b1a814f5e30b860f072a15cca2681230c92192c9eb8547066a28ba9ebc17f00c6013c04a86930f7a1ac409186490c8e192c6a78b5b1a8250e420d93f5061628c4699c1330b1a33ee05a80b323fd2f0e0bf80070246018c0278427084210ac6908d39192a344414780950d261a543de87ad0d621cac00992f3182e0eaca278d328027191c2a1941b0b99001e003801308524f721b4c72906cf1ef439e4007802610a421693e3000e0ea4645400780c605fc02780950d261ef439e86eb0d221eec34284250852048c323864b075231846868cfb078e0f0c2c580071785004e1d4812300c6013c0098cf316a633840c084230856339c9f18cf7012a1a4434987bb0f7a1a14358873d27aa001c008836706d204cc9eb93eb194d4f5e323864b274a093c5de825507ca01c29ead3f70786329c1f293a51779004e1d4812300c6013c0bf93d527c6025434987bd0e7a50242118d0b00264f5c9fb940ca7af196c6948cbb07864e941f28bce80270ea4027812327aa018c0bf93e3012a5024a2686950f5a1b841ad8013073e150c9eb544f820e4ffa685c6930f7a1bac358817f00c649e4a1c93ef1a15513664c865b1941342e34987bd0e7a1ac40bf812300c649e4a1c83c306160f841f183e5025e342c5ea81472897011c03e53d582fe018c323864b084e10ac6868c8b051e025434886930f761ef434286b10dd61cf467d83c3000e4fbc5e1ccad274a093c5e1825500e133ee147806307c20f8c1f28cfb17864e940238cad27aa01fa5dbcc7f274a2edaa1dcbbd274a329a9ffc0fd02fe018c323864b003a02ac05b8253026604b418593fea5b3025496c80faa867107c67553038c9605d41a18c4a85d7107c95a8cea8247192c09182eb08524c0c1a18ce0a607192c09182eb083e0ea4a194a47a60616ec52353038c964c0c5224a1b8ca2193c03483e5082a191c3258a1b0b7e2862091c2eb0246028ca1d9449883e10a4688543b85d61094a1d54159a4235042c59414a88f107ca22cbcb274a32daa21ccc1274a2f52a1dc1230146025c05082eb083e10b43348d2119a22f2c9d28cb70616162ca0a80a101463344323864b00b2245ca13c2191a792d3635886eb0e7a2d32a0ac3950c2e183c323864b282a3252091c123084a0baa5a7c34b1419048e091828b02fe0bac031804f012a1a4c3de86b10dd61cf45a7943b169a509aa1dcb4f18c20baaa0dc5e31a793186214842d1a392d3e091828b00c605fc02780950d261ef435886eb0e7a31845a682eb083e506a5a6c30b051605fc03184b927de162c1e28241047a0f8400781ab036206bc12a812b028e01ac8ff8b4d169e50be022808298c30bac1d48669883e10b46a0412385d610941758123271a50f41ded38d2875048e334829302fe0baca1f8123077a3184a13c4291a193186175817f00c631b425c8c6098db10a46454c618526013c04a86470c96093c1298255034e06d421486950f5a1b8434887bb0daa0a4c0278b55199231b4102802b039607b415f942e877b0a4c0bf8063009e02541de8c8317671a443dd867b009e191c3258253036a3184015820b00b50ef602786470c96151c1d4841f04a633440d394268247018c027809505d6191c325939b274a093c1298255034e048c2148d0d0d261ef433386910f761a14031804f18da2f0c01583bc8247018c02780950d261ef433386910f761a145d9802b288232445db836102455106027854704024a225d9c6930f7a199c34887bb0d0a018c0278c7117660d840138123824601b2a1fd43b287b10a4656543b8752107c65b466985d610b433483a9083e3502a1cc6910f76) (q (ReplayFast.packedGroup 6 0x322a5e5c28f18fd004e2108013078333ac21593dc802710840098123800e027c04b80a318aa2f2c9608c368027001c21680590856048c14580650842013c324864b012a1a4434a87bb0f5a19ec354801317aa0ea461b8b5703ca05141e08c1697ab001c02786490c9630bc0a2801d01722f8c5e1c02916b74b1402d43c181565002009c12300ca0a2c003842d00b2013c04a86930f7a199c215842708420f041d480131a410f0603280070c82013c324864b185e322c6868145035a0f0405580b9002a00a45f141238842048c9c68cb708560ea45aa4a2f800e1924323864b185a02cc653412396b6001c213842d085628bc5aa812300b20a3c0094b5b812e028ca22401380ce001c02780950d2a1eb439583a9186e2d5c00981e525e6305a5aac0070c92191c3258c2f016632b2517c0070c92191c3258c25016631fa091c0070c92191c3258c35196602ce977814480b3060c0c38c1b03ca30ea003d28b000e028c0508b5b16aa02cc09180070142025c0518b5b178619243238a2f08362f5467b8ce70b160164949894697ab048c00380a1012e028c5ad8bc3083602cc32486470c960c2c518841f278a048c5ad8a2f0c96192402c9297122528be0598123000e028404b80a316b62f0c5178cf70836339c2c5841d163b321467b86490c2e183c323857319c2151c58e4a2f800e048c059830b01462d6c05080971786192c32486471462185c307841d0ae628bc2df8bb785ca3282059c0070142028c5ad8b55000e025c0518b5b288e50eca078007012e2edc051944716b6510c09180070142025c0518b5b1786192430b860f0c8e10742b994090a8e2c742dc865b286e02ca5e1c6490c8e192c6688ceb1a825114185865b146234e42c584251a412d6e2108b5a97674ae43944b5b800e028c04b80a1024619243258cd119d651141858b5b00b2509c489405980b2001a5adcceb05ca3252590c34b140d28ce1a986e1865e4f42175c4230ae5001e9458a3302461b849c68cfb17862ecc519930300c6013c59080070dc24e349f280950d261ef439e812316b62f0c5d98a332606018c0278b21000e1b849c693e5012a1a4c3de873d0dd61ac4091830b026604bc008800f015e051c11c825504b2095c1758063083e106c9fb93f90cb601ec5fb804918f90bae32586490c8e28c432785f305d635025e1cbb314664c0c031804f1642001c370938d27ca025434887bb0df6048c6608ca727ca19243238353068e083c99a8a6e976728cc9818063009e2c8400386e1271a4f9404a86930f7a1bac3588bb3178610846754bc39466048c031830b026604bc00780af028e08e412a825904ae10845f58bcb18ea012403d4bb3a71a108465b46e18dc22ecc0918a33045e33ea5d9c6e1146650843708d0b17663284636944e976728cc9818d0b27c62ecc3708d0b02463304a1f943897672c84323864b17851b86519930300c6013c68593e3012a1a543d686e10d261ef437586b116420e545d98bd50616321467b82050a8e4bd25eac60f0c2e15cc09180630c92191c3258a31026604bc517800f015e051c2df823917ee4f8412a8259009601ec5ea4bb38c1e342c30b83950ae64f8c51993031642048c031804f0c92191c3258bb3190a329c67b82050a8e2c7494481a70b72094412a82a4976728cc685930300c6013c9f1809516424ea45d98c7ea753048c0038a331a164ea49818063009e4f8c04a86930f7a1cf459086470c96107c9f48bc39786093a9f4ccc127be4fda9d4c60f0c2e0e542b986490c9e191c64a85f31a82151ca248b1ea60705fca198a6c9a17342c21080071466048c324864b19d60c2c1a9832f140d342e2108b211466191c3258c95196e33ac147824f02fe2f0e12a943c96434a2c0038b2114662d56668841f26052c860038a3308423342519d28b178610c4003864f16aa17cc1d4812316424e34a018d0b02fe28ca685c6490c8e33dc6708ca70ba2108c6854a3380c6013c04a86930f7a1cf437586b1271a10c4003864f16aa17cc1d48123023a19243258a3308524ea2519c6490c96347465685d1061628ca590cbc30862001c3278b550be60ea409193e9085229b4323864902460ea45aa8431000e193c2f98bc327d2108c9f18063009e192c9f68cf7190a339c2e8820516420a942c58255289b093c65353ed82460ea45aa8431000e193c2f993e90852191c32593ed049e0954a1e944ca89f196c64c543d80c6013c10293ef865e4a0a9f6c063009e025434987bd0e7a1bac3588431000e193c5aa85f30752048c08e86490c964ea69ed865b24f233049d493ef146610d41e153e98c2e183c68e857328792f0e0038b550752330c6648cdd000e10a49f64b558c960d0c1d480070246018c02786490c8e192ca2793e9271a4f942168427085629b45aa8d0d19c232b404a830b0d2628c43de858d17854fa61d4944f000e018c0278647085a10ac5368c8b19c20a3c10280950d221a543dd87ad0df61b849f485430b9a173c19782a8a7d3322c02792f527d1513e003842b199151262dc8b1ca87b1744059530399864fb466e4d0b99ce162c59042eb8b7228ca059c6490c8e2c842df8b1e800f342c003817f26064ad41758a6c800f192c1a180b31a16001c9c6812319f7512467d941d284250e632d93daa84333ac20e8ce0a83b33ec6a0841d1a39) (ReplayFast.packedGroup 6 0x162c62e80a7012a1a4c3de86b10dd650440974bdda82a4c9a5eac30b0c1e185c2b992f90c8e192c5ea858b169a290c3de8693012a029c621854718992f566508c5d035a029c04a86930f7a1ac4375823904aa49f409580af25852f2e5e58395083a2f54328852d02462f746798c991a9e316469c93db00a6029c9d08b4c97bb192432384b719f62f746258cf70a1e162c5874bdd8c92192c185865b1456143c62e4bcb8c2e183c2b9842f175a2f2c5ead41319cd2f2e5e58cf31a9e0c2c2c59422979712dc5e58b1d0b1633da5e5c65b1aa52eb61118b4b8bda160234ac0070c92185c30786470c962dcc5c08b8f174a0c2c2c58a31269e10a42b993fd1711004e00980070d2a04145b44695885a004c0038b4b0d2a04145ce4b4b800e4c7234ac42b25f2004c354812325ae1a543de8693012a041425b842d0842001c32886490c962e045ca830b087628ac08385288d2b041437586b1096e001c5b98b81169606b41858d330481004e2108123002630dc34a8c20802710843548123085a004c5ad8bc3175a31640538b56978734840538c52975b0c2c328852d096e4f525adcceb014e312a517c00716d6029c5ca46a98d5233040038b7727be32eca0d841f19711aa60038b77020a108465b8123188a1a5605380128247048c14582891909048e5e58ca6802710ac97c842d25ae02540098355024619a69b48c2c824710b4003812307822e041118cf487831b84a1684b705ca3262091c42b25f2025434987bd0dd61ac421682b90566178c12a8123061633d2091c239001e06b40998c91096e3262009c6930f7a1ac46538cb3185232ec25b93fe800f4a2c003804f0c92191c3258013024630b495b81e5028a2f8c00e80ab0782339c2118ce1084e106c2128a2f04a6500c6798065030a1a5404a43c1800e048c95b8c2d0c92192c0a2801d00262f8c9ae864100ce0f04642938d194e306c2c58cf70cd20614343c42d19e519a60278b5a8783019c0038123256e30b4324864b028a02e45ef92a1028e004c5f1935d19864afc33e87bd0d0e0f040c2817719e6312ca1992c1177a0f9403743c18026048c6618007185a1924325814501722f7c5f192bf0cf61eec348828300ce013c04a41238026001c0918669271a306c2138bad07760f0493c842525250f06324804f0c962f0c1e0814517c602ac20d84250d2a02540328061180632ec5dc92c126851a5602786950f5a1aa41d48c17280234e25e1c1e507812eb621280588cd3048c21180070cd230bc64581e51a1519a609184270752106c212940c878310941e04123800e19040918beb271a2eb40f28bd502462fac9c68bad0c92192c0a280b9003a004c5f193c3009e19a45f38cb3005201945adc095009e1a443dd867b16b519a60918beb271a2eb4324864b028a02e400f801d00262f8c9e18669009e019c04a80070c824e3402786910f7619ec63a858b17862f7263acd1d1aa615741cf4c6185da2fe2334c1230026001c3208beb271a2eb40f28be317aa4f0c3348c6098db0d2c0c84c61975a19243258145015607940038641009e318403380950d2a1eb43548a2518da162ca0b80fa98db013ca008cba944b289460f4c61809e32cc6098d2900ca122c96c4c3b999a328c2c58cdc8cd30ea43344beb82462fac324864b028a00740f286470c9630ea5f5c00726d12f8e04f80a125da50aa5aac5591879048e0098007009e1924323864b084210b4215812300b22d540a2801d0172094c60d8beb199234345f180670052025434887bb0cf64afc02d92c519152fae325864916aa051400e842117d607e42ac93f098374f1c9f28ca297d7192c323864900262d540a2801d04a602e40f28007085a01642108123009e50d46368065012a1a443dd867b0752048c64a8beb257e33425aac007084210ac9bb4013800e19040098b5519ee306c2c58ce70846338420d942898372d545174bad800e4fea5aac0070c822d545d6938d18365074a0c858b252e4c546864c1b80264e3463086490c96051400e81f90c2e183c1ca8c1a98c3001c3208c37187e106c9a84bad800e2d5433480130c92191c3258bad18c207940a2801d04a631d494bc4232655318661b841d185d19a600386410c92191c325841f0cd2109461b8d21028a162c00e8253196d2eb60098b55175a106ca064bad800e016400993e30c92191c3258bad03ca051400e8c3b84a631d25d6c0070c82191c3258c3f184a30d49a8806727364e941298c23175a069c04b944096ab004c00386490c2e183c32583a916aa0164630938d278630ec0a2801d03f24a5c2118c1aa52f4e3400384310c8210bc2ae93f31aa6162c949c65b25d1318600383a916aa016400993e325252d56003864118c210a42128b550b163432949c6490c8e192c61d81e5028a00741298c750846322c685c2ed181d31d6003864118da31d42c58c7f99220bb46094c75983e0bb46504c6d98fe0bb46014c3b8146001c320804f0c8e192c6178c3f08464d4461a939b274a093c0338c23175a095404a802b07ca4c3c0384c1b8ad22fde10c81f097ab060c60f8c13144b162c60143c1800e30fc32d8c3a802710841e080130842001c324864b17aa0ea461b8b5703ca305c245833514492f56003842d00b210ac2108123009e2d5461780650516079404a8c0f0d221eec33d8bd505da)))) (q (q (ReplayFast.packedGroup 6 0xae412a85e30c7e1a1c33480a7188a316418584b7146a281c18189128d0f19243258c551a7232dc25b830b0692281a334c0950d261ef437586b11a9a12dc65f830b272a003c099433785160cdc65d8cb7096e08da1e0c6510a5a192c02a8cad1a2e3444626830b0a1e2082091c6490c96318c63c8c41061612dc0914239800e2ddc18583c0802719a411c8013190a001c5c0810526bd004e11c8c850026330c141805319ce018c6258175014a1a1c67b80950d221eec37d86a9069a080c15485d128651aa6625817500c6330c0528c8500a60a0c04a86910f761bec67b835719ce001c5c086490c8e33cc25b8cf525ce1aa463381a9069a4a2415485b714dd1a1e6618c4b014a05d41ab8c850506014c1a682030d0e018c32486470c9612dc9418a0714de095411a944c8d53001c5c081fb03fa017c01f8c66847308e4009864f0d52107c2f98353176e2dac1a38baf0c960cd45074baf8b724d6a5b5c2e51905286e323864b0616286a25cc4b923fd2d5e00386470c962ddc5ca830b0b164d9a5a7c4290ae51aa611c86a928252c760038b1c91571924323864b140e283425b858b1a9d1cfe32786470c961cfc1274309829622dc4558309117528ce00386470c962e945bb8b6b0b160c2c5a74a158c8e192c61d939d275d08e6009943502fe018c323864b0472093c1298255036a2854210842b192233346388d2125f207f45d74a158026191c11c864b049e0954a1a817f00c610b421592f9142a28cc25b8b57269a2ebe05493ee96e71944324864b1892335c25b84210a5a33442878a69065a28aa354c01305ca1aa25b7c57700bd08e611c942c96c719243258a07279e34a25afccb3199a193c3258bc68473108411c4b218d2e025250aca1519ad25b6328864f0c9609ec0b78b2106162d7c4b684b718b250945e7496d8c92192c503896d069609645d74b5f8c92192c6248bbb19ae052c25b88ae964319246518bb9188a32ec0a5834b096e22da4b5c0070c92192c5bb8b7b16d64d3c1858b208473004c11c842d0d53285464c423980262d7c354842d00a650d40bf896b16c60c2c0d68a151a72018c66b80a9012a1a4c3de86b10dd608e412a930525aa051c5f880af02552d8e50a8cba92d71944324864f0c9609ec20a8b6306162dbc4b58cd11a72096425b896c96df2f3c50ac4b7146525ae324864b07ca25ac50a8259096e335a5b1c6490c962ee465d8cb7096e3002354c01316be50d41ab86a9085a014c0bf8063149a0c2c0d68b630d261ef435886eb047209549829323028e04bc09580b128152d8e5b18cd118aa029404a4b63812a02a40538c48949b194429686491946311465d8cb7069612dc2878a688d53004c1ab86510c9e10540b7842d0c9e09ec32886490c9614b4526830b0d5212dc4578a151456281c4b6806b031e2eba526c6510a5a328c5dc8c45197632dc1f2834b0a1e29325afd43502fe018c0038b73172a2ddc5bd805301520c2c0d680950d261ef435886eb0472095412c825716be2dbc0228c3725aa2d8c03d80af028e04aa61bc30b085a0f0260bcceb19ce19443278647177a10540b783e51183052c4604a438032017a50dc58b275d1aa63258bcf18b234e40a583e511590f06328852d000e1924325934f173a2e545b581238a1e28aa02cc2e91909004e0098c25185a290c63040138c96004c3238253000e01645c08a1b19e9016603180590c96004c3238253049e09549d2939b02fe048c1ca8429083a1aa41e08a1b182e4a4c6964c17986e0bb464e4a1b80322f2a354c0070d522e3a1e0c123085204141aa83c08d53001c5b980530d51048e02c80131486048c20f8a1b18fd2f56229920494374e94323864b049e0954129860f0c2e15cc97c81a7045e310c5ea82ed182e2eac19a8a1a9887018c60f8d4128864f2468e80b11885048e02c94130c96004c323825327364e94127825500b2018c0bf8c75148600640918c8a98eb4be40038b8f0d52107c63a4a438c96004c3238a4304a531d60038ba5163b196c5ce40598c96004c323825300b230b46128a4318c10166009842b085a193c32893a508421054325864704a608bc324805919ce33aca1d8cf319c2290c1f284b71812122c548405980c6016421086470026192c127825504a64e949cd92f9163a290c63f842d25f2018c9d284210c96191c12981a70032093c12a939b186e02c463a84b719174b243704c759a72345c63c8bcf18870d8401883e5013a01c400a94070d1130de3278651082a1924325940b182e2eac600c3e5066a285258ec0070d522e3a521c01d01f91aa60038b73172a2dbc5af828f00620f9404e8129a74601c2009c6170c1e191c325801300b24fec0bf8a6d19ce32146538cf70852162c2b98ce1163a151c0948a4280b31aa4616842d00b11aa62168a6c8027004c5f186a897d7001c5c083950c92191ca02805f007a00ec9808bdb11b12f9e0fd805e97c70b945ea4bdd865e22aa5eac2e718012f2e111805e86130c2425c941e8d534d7c6424123896e502c1768c988027004c09193fa8d2b33cc62586510c92191c2968ceb0a1e2c3a091c0130d521a540828123285a339a091c60f0026185c96b86a90d2a2f2c2148573083e13c409186470c962f546428ce119ee151c2c58b1d1486049495288ec97ab4be432486470c960c2c5ee8bd51462) (q (ReplayFast.packedGroup 6 0x6440a48f1a8e8301b4001812a8e7b16c4207472b80ca1b34376819104761c0e0a3825526091a4e19c86928d23028402d802d22b6095403f83e1080a45c434883a922ea10a48b246e18042078a348d3370a1e1a443dd86c90e9a066414d84408d6b0194120823d0356095499290828d2f090434ad3890d690f0610183c08d27434c303c2e91f350f061038de486730b941738f7e86134a2c00942d98e3a1d02091c68500b31eec35740138026079444e8013023a190418486490c96019c16c92c1254205140a38159003a048c95b8cc3177a2f7c028809b005e01649c68ca70b16096467b806d08561a240fc8ce10f5a10b42a1872b25e633ca02cc01300b2048e00981e506120d4c16c92c12542056408e86410dc20efc091938d18360b9c327938d04f6019c3258c0517ae2eac6018347005e026c12c83c112d20ce409442d980ce004c08e83090d260b640fd8607256e312c661805102ee4dd4642938d0426306c6538c6704ae4b72303c2d903f6004c184869306a6048c9c6821318360b9c03381e517f63014303834b07810b66009869300260b6402f469383ca001c5c082e716cd181e0f28bfb180a2ffc0bc80a506964a0c12a8257252a300a1e0d38d0c8e015441b8c0f08562892184c013023a0c2430381fb12e2085c1e046078612004c08e864103e2290c1e0c309271a001c5c78b770782162c5d24489803e005c1c743098026048c02cc11d00b24ada16cc03d0ca21924325936e8247004c0f28be2812b00fc907401380264e3404a93fb02460b640038b69185a04141738bf885b330ac2158c2f00aa30b49c68c290516001c5b492d7184205e4052834b05b207ec109936125050b669c68c2d184205e4614828b185602941a5879d185610ac6178055271a30a496b8c2304ae2d543814123812a004c9c693fb024630f204ac013012a0c2404a801305b2330c9c68ca719ce193c323848919ee162c3038c6704f2095c10488fa8c0f001c9728b808913330c9c68ca70c9e07c40d98c6704f210b412b820911f233ca16cc00717021a4c10b864f271a1a5a04ac09500264e34303860f0c9e1a5439e830b10421dbc10d82130c7e0d4c13c848905b210b40828a1b10d112263258ccd115631c216cc61b0c0e0b6418588250912192c63c88ab868e095c4b4482599ae122625b848890431cf404a80130ede2084082882510d2286c44ed3bf182521a61738c1e904b1b840fb8559085a502c9df84b71a99208634a83528edf1cf4185869500264e3400386490c962dec3b7835310420d1c5034821800e10b49a7476f800e2dec5c7864f174a2c7420f85f316ad1a560098695271a1cf43b782170d26193c34bc697254609f234bc217056a209434b476f8616001c30b860f0c9e191c3258b8f174a2c742c5841f08521dbc10c85ef0ad2291a3b7c007174a162c323864b122e181c30d82f30f3a0b644d0473d812a004c9c6800716ee04149de4697842e07dc5b793908d2b004c35483c0872300841c84693842e1e72244c6490c96281c51a82ff13390f060038123174108de07293788247191c2ac93aa812b004c9c692d7000e193c323823702462e046738cc3194e025467b858b0612017c01e803f00764c0413c933117b62272184c0071702086c67a40958842312c0ba8cc3014a4e3460d842b19c2015404a86970f261dbc6538b530ca219243258ceb085a14b467984b70a1e1a5451585030b1a0c342444123846e0d5c009938d000e193c323864b02462e3c6668c5319662d7c1a5830b007628345b1842d1a5a16e42df8a0f14162dbc2f84123846e0d5c009938d0c9e192c349812306120c2c1e0805f042609e450a8a1b18ba31f412b93e68d0f06cc0ef430986ae4e346518cc1188a0d2c184803b00be086c65f4309988a2d4432886490c8e192c0b783091771048e210812287831944324864f0c8e192c01e803b260201045ed8417115e22cc1df88ac8247004c11b83570d264e3460d92d7085a25b45268b7300761944296938d08560f040bf805f03f6084c3708687024612dc054825725b64a0a349d38d000e2dec4b5842d146508de00980070c2e183c39e82371702085c410823719ce004c9c68ca70e7a33dc2c580071702085c62592a3182d08de39e8013000e185c3078237171e085c3498821883a20842f68a268d2708dc0038b8f00261cf4434423780264e3496b82370e7a1a4c455841d042e28bc2f68820945f185c3078a278ad2244e52181f29157004c9c692d7046e1cf434988698c9e20842f7821703ee2dbc412c01903e1208610b835505711a4e0bf938d2806001c32486470c962e945bb858b061628c44128b4d0f7a1a4c04a841f145d1cf621682368d53085c334ca4303e108e60038ba0846f004c9c692d7000e19243238a6d04722e046738ca7189633cc10b84b7046e33dca01858b10d22fac67093d90e7a1ef4349809501324a8c5de423799e6001c5c08c4b271a10842158ceb16b6338411b850f00aa025434b87930ede140c245848318120424677423980264e3411c8d2919660c2c9fa8d2918a61944324864b084214b4690850f145613f4513423980264e3411c83550cd2316465d830b069222aa334d3b90616196c455834918b90cde9a2823c847329b4009938d25ae181c324860f0c96108411c842b07820cdc10b83550566) (ReplayFast.packedGroup 6 0x3c6c0a6802f0f6a3a7c78d802f0136053403686890d4202bc33f41b19d3e026c12c8c8d0502042c6e3802701fe043402d8f7f21e219ec0be80b10d4a4cfc17180fb047612040d891fe96ef083c6e3476f80fa1dbc0d24b6b96ce19621b8c37106de188a5b3c04504ea103403f4b6384ea1962348c6911b8e083c3488dc701420d2c5af9083008a2d8c78d816500fa2d9c086805b21e200b41d990df080a43ba5b1d083008a02846488c8f015e00a402d867b0cfa4cfc94c8b67028e059c0ce80d316c63dfc08390f108ca437c5b5825500fe2dce206865896d70a045b4c97104792d9e3418671008a3244647828100f601f412a827505420d148fa81a496c700a4050805b0cf6013c140806502fa49fa5afc0a1050200ac12b81ab16b708ec3768b59a676016a348c69112d7082487a92e721051a461a58c9102163c6c0578691028e04147bf817d12d602a4877811121e206745ac80fb090a107c8794b598d4e4ae45abc97102552d56140825716a700d45a646919922323c0858f1b00764c1403e8255020a16c47bf8691015243bc5a8c4070cb12d360d582d30476072c36c86ec8f9f4c4432e47cb829a1eea3e4c77d0a251f1e3a487a88f87113c1c184668f7b09540ed47bb815e1a5a004c06700111b7614086dc8dc3006c37047b580c24b8a094c06102511eb602992888f5703a4905469785161a5a3d3c4f126851e7e14293c08f2f0184a18479585124c823c9c3b324351e46003920880b7013c02d412b80c604aa038c06100e101ce0308072847f019411f423b80ca08ea096c063025904ce031813280db018403643c580ce0f121cdc055073504be031812e83db014c0f640fb80a203ea1e1c06707850f1e03383c680df018403742d58c560b52236c62908d911ae314846a88d318a4234424180ca09021e4c0670791119e3148466847b019411e413180c604c23c0c7b50f4d1dfe3da87808ebb1ed43ae47358f6a1cd2384c7b50e111af63e186bc8cd71eb4335470f8f5a1c3a36cc7ad0db11a863d686a08cc71eec331473b8f761e42392c7bb0e75062639281888e471c94391471b8e4a1c6a37cc7250df11b1639286c48efb1dfc3be476b8efe1daa3b0c77f0ec11d5e3bf87568e931dfc3a447398efe1ce2361c77f0d851e2e3cf878a8f071e7c3c147478f3e1d1a39bc79f0e6d19b63e7866c8f0b1f3c3c2471d8e3a1e5a3b9c71d0ee51d3e38e874e8ee31dc43ca46db8ee21b6a388c7930e211b3e3c986ce8ccf1ef433346d78f7a1b5a326c7cb0c991ea63e4864c8f471f1c32646038f56180a363c7a90c0519b63d1860283131b1c0c440158cda0052335c66b0029199e33380148cc7198c00a48ad813e013c4564b1d809e05d4050820500520524456483782ea20da536c62d24252936026920c85bb18c416e459f8c8e167a190c64b064111e6317847889a7192426945a38c8e168a26ac64909a9135e32484d689a31924268447f8c5e11fa23dc62f08f511de317847688fb18bc23e45a18c8e16822d2c6470b491676323859c85b718c416d42df8c620b7a31fc62d0c7d190e3168642864f192c19343238c960c8a18fc64b063d136632484d8948f0eec1844a43800e4ce231ec6330c7928ce3189218945f001c5d24a2b800e2e72513c007173128960038b949437001c5c74a15800e2e22507c007170928360038b66940f001c5b4499d800e2e024b5c03b17ce0d2c7ef803b21924304348825712d91a7e20486588d2300ec864828100ca1a7c1a2896b028e1a4411e8971860e0cea348c6ed0f5a1a4401a896da106483487a496b8076323c982807d23ee069234fc17d00a24324140806525051a4605886a10cff0bc4068434b8d260d2c86991391ffe443c1418063035a1a7c82680a50cfe3b2412c8203069a1b7233fd1390d3e41340528fff02ea443c0d680630506014c671896b1bde08143578f2b00860d3436e82550d2201ec33f81470f5a1b340c846dda43a08ea357c205014a05d40d680630506014c057814900524afc33d87bb0cc61abc36e8015106e04b497a853708aa4faa4b5d1390d3e41340528fff02ea443c0d68063050600ec0808f2b069a05240c886cf0f261bbc11d896984aa245e98288fb80fe1ba6276816c8d3f443c0d68fff00c644e414180ff1e561a7c764809b04b200bc0a693848d3f3ffc07f8f2b015e443c0d6806322720a0c0298ce3020a37bc050820500524afc33d867d0f761ef433186dd0dd21a7c00a92f5047614dc170825504ae426402288f980f6051c459c0d3115f11448ff48ada732016a455d285257d227637687ad0cfe20823a0cd6f029a358a1a5c34b0e8120de03180af029204aa1a5c34b106d21a629f8022906f0b9486048258b52196237bc79f0ded0d2e1a582e51b8e3f7c1078285014205fc185804f00ca2094120800525a52096050804f00ca0a149a2482181424afa3b7c4090a490d2e1a5874185ca43221a5c69305ca0d2a378c5b104f11bae375814b02923912375ce7f029a3c4a34bc06502fe0c2c34b812a86970a148608fdf00ca05fc1858105206a02941a58e9f04b2052c11e86f10ee21a3435b874086970d2c052830b02fe0a143758255260a051c358c6b103211d3628790f28d63019436786cb0f261ef437786b116b11bae142830b014a0d2c0bf8065047a1bac3de86cb0202))) (q (ReplayFast.packedGroup 6 0x294032834d0dba09540298c0f26092d7e0d886af1fa630143578e6d1fa606c410188b31b2a2d7c7eb8045035a0a0c78688210cf64cfc11d82e904aa3d5c03d807f183e404c0838c218766405260fc167186630d434f4c0581fe0ba47ab48b385d204147ab46af836209d44598bc5175e30146b186af1c8a040c77483b31dce304e1d5841d1db530165d7817503163014604c1010dd522ce13a81b1116630241028175014a06b40328c13069a1b7412a8b94983719ec99f8c1784820c1c1a14b9580862e52609c20516be05d405281ad00ca014c1a68b1d0dba3c5412a804500f6303e0a392b098130294101834d090236cc02281ad00ca1b7412a8175172b2e5460248b384ea06c44598175180b014c95848b384ea06c40a3930504aa080c459496d84b625b2600c2c1061d2ffe1f4806e97f713a423c41b19fbe06c48604bf9851206b40298025005a4504202807f17e309549a34beb8a22064a5efc029170a0d145ef401581f61aac00a4be58bce19625efc0a305122f7c02d4be382d2101c03e4bdf971219ea5edc36b07152f5e010838c979f18b432c4bc78a1a12140c992df01f5180e38d8602977b119406948b3814a06b4032834d0db909d60d8820304e9227674792e71dd9199612a807e84eb06c40d6828104ea0284332889d116639fa5c4c1ad267e2d6e4b8824091f30284410805b004e391244ec66504ea02840d881ad0502227407f8baf116709640138b5a913b199413a80a1036206b4029828100ca0ba444e8259178a39140578029104219ec33e933b25764cfc3319299262e090429b82e125fa047c459489d835a0a0411d86ed26762f1a332c665036222741748f65115f02dc07e469582561a54120489d8cca09d45af902b008a313c0d881ad00a60a040328f13015e2084014867b0cfa4aec99f866325324c5c11d82410a6e095418688f88edf23ec03d466584ea06c405080070cca011444e92d502ca03fc086825517120d141748c111f761dbc1d98bba913b199402281ad050222bc36f86e5263e1a0c11d8821177a095403f82e9080a3c1479f8107113922be3328045035a014c1408065262e0ba41708bc70cf619f499f92990476095403d807f028e059c5e780af0052034433180d30c5622ba5e7c00717ca3c140838f4107661a7c79f4bc790422f1c0838f04978f20847a083b307563cfc20e8f3a8ccb2d7c0d68053050201941748f71020e03fc85a86651e2a09540578821005219ec33e866325764a6498b82e10a6e2f1c02383b121412f1e63788f8977b0284410805b005a3cca457c537115d22761d98f408ccb02840d6828116f608ec44e8f1484eb06c4332809b04ea39fc6b18bab820a2eba5a8c0ff1c8909d633281b104ea36945a88b55a0564b9c8374b5185d22d547b281011e2509d605481b11756286c5c68e15177a011413a825500f601fc0b3869e84eb0d2c0d88bab177a06b4140823b0dde4b441748d8101fe35bc05780a91c2a021c13a8147033a2d5a13ac045171a286c03d807d04ea2d425decbbd173235ba5decb551b652eae085803b015206c45d5810517762ef40b38b8f04ea1026204807e971f0ba45c74bbd820a2eec01d807d12d7101c174896a97770ba47dc4bab820a0ba47b88b551e0919960d881ad050219945d58e7f1b4a096411d93ad0d1a2e9473f86eb17423c4a5d5c1ad00a60a040328bab1ac6096411d93ad0d1a2eec07f8d8102fa1a625ddcd630e822e846b74bb78e4619325d5c10b020a2ebc12c8baa975f0ba472b4bab835a0a0411d93ad0d1a0ba47828e57005e05340364ba1805e01b2332c1b10cca2e846d28ba582022dda5d0c10b173303fc1748d808ccb06c43328da50076245c7898b55205606b4057803b00a60a04032825504ea08ec36e86ed275a1a845cc807d028e0bc4068906f006e293482c4b99815e31446298699030241b432c840b08524164831803706ba19aa5bbc2e91ec919960d8866514362e346b780af05d22d546c08db3008a2ddc12a807b00fe059c5cc81070cb2385c6b78b670b5216b46fe847f08ca2b7a5cccd6f16aa36cc02280af05d236045bb825500fe01ec0b3829b1732041c70b8ba11c2a10242028dfd08fe119452e84210b412e862e88e1d08562e761d38e08973301149674b7796aa36cc5c68a1b035a0a04032823b0dba1bb41a286a105e22ddc0a3816701a200dc5b58dfc96ef01145c68a1b034a01ec03e84e516c519960d8866504ae04141748b771ee12e3e6088c130cb12dde9738fbc92d7304c608869f1f711ed61748f048ccb0d2c0d881ad0502019411d86dd0dda1a8433282e905e21a440578b5501a200dc3da81051ee229347d447b5820a3ef2348c1051e0919960d6828100ca1b741a286650076051c98281a500fa041427285b105d2304432c41b1836225ac5bb41b1836240d405286911b8e1ed40528175069a12048418045171209545c78b95828e01ea5c7c04f25612e26140806505421b7437f800516b12e160ba8149005222b25c0c36b071d2dee0d5802b16b51a460d89035014a1a443dace9f02960d3412c828100ca1ed400286dc92db00c40d5806d270608ea348d035014a00ec1a6896d0903019412b81ab0db906c63488e9f04b2026c0d88b7702163c6c0a680af005e01b434482e38d420bcc06841b19d3e026c12c82810362) (q (ReplayFast.packedGroup 6 0x1ec02d82550cfa1b5c0e6423f836208f48608fdf0d6a08fc35348ab86a24df4022826f11551ef638182b6847f371c11f81651e3602bc01486970db2069c0d586b321061a84022826f01a20b3c0ed8773843e43d236cc30b02fe04aa35ac1b1047a43047ef8147047e1a9e869850386a20d0211fcdc726fa420c0158c91191e0a2c18586b50dda4cec02d80a321de08fc78d92d500862f8c1398658847f1ad437686d9005606ac16981ce847b06c4860823f0a063a7c7ef823d206a05d40a586a717f11ade344868b0d421b3c06882fd03211a9e04c81fb0062096c4b6806d21ea0a3434590f70d9e178c9dd819085c70a2c18583490d0508f674f81fb2182042c78d80af005e053411e90d306a204147bf817d05c61acc5ab42e3815e0b8a11ec14d005e02bc145830b02fe1f2c09581a703561acc35b90830d424eb401f80d1047a0b3c3de4503847e07ec95143c184e2168c30f81b906970b6c0f0423f9fbe43041e09035047e3a7c0d88bf90132052c0ba81ab0062096c03686890d161b6436781cb05e2064211fc1b11fbe43041e090350696434c0ba8c91191e00ec3959083035608fc04480a721de107c87985030202043c5f18f7f21e202c424280fb0d4e4c7c11d82550d3e01fa281cc8f19221cac841803b1e360d8e01a8969169908fe6478c910e56420c0ba823f06c60a3487b87731e3604040878f7f21e202c45e385028ee706ac057803505a6199434e86a300b21b6c41b823103951cae01d821d26fa1ab613782b500fe16b49034363847e06ac3568f1b02020d8c7bf46ad835605d405780350cca2d3435082550e560d14159822321e908fe0ba8063028e0524982937d1e3609548418101021e06ac7bf90f111f20a3487b823f0a0710b4879423f816205d4242850d01f61a9c356931f0ee608fc092850291f301449a3436382ea018c02880b124fe1a543648307181d0d2e145830b06920d2c74f814b01321a0a1a5cc2311f200ec18580af106e0d8c34b86b32106069c00286a1043a0d2a611c14911f33c6c358c10106711a0e0ba86b0878306c48608fdf0d060d441e08e9f020a042c7bf8f1b11f202245fc86af805e1aba47cc14d0162308c14690f711f2420c10e8c2b8572178c87a48f9805e096c47c4c2392da2fe604a908287830d446488c8f02163c6c1e0808917f2420c10e938097f300ec1a8803517bf2d3412a9305115701fc15b81670e0716b432c43c1822243c41e0828d21ee108421590ef074e439a1e0cfdf020a3dfc058817d00a2018c590869925a20cec9d6830707821ad2341d0d3020a0ce21e0c14702550d8e0d5828b015e00d434b870316990d2e068826f059e076a0d8c1b11fe6018c88490c90512014c1a588ab1bca0f041748f9106c6410c0ba809f0d063aec363c02725a51a0e04f817500c60a24029868322962fe4969468397be22bc7914363a2120ba47c881ad00c60a240298ccb0d06028c04b914b1d7610848a8841d228e151c3ca931704aa1b7c37392d5263e1c7479182410b8602bc014830d0cce0d941b185db0cee1b1a341c1ad00c60a2402986831d76009c02d867b0cfa4cfc99792990476096c07f908f1e4602bc0a6866301a601bc1ad846307c20e048a08c21809a0e2a341c1ad0512014c3418c21229a10b421491510a8e451a610c06303024e7c93f931f0cf608ec02d825500524b54791468385121e5498b82550dca4b543418f23183f00a402d48ab8362432445581fb03fe4b9484748ab836222ac82190c9221206b47f980630512014c1a582e91f22307c04c80a71d76452c01d81011e4602bc0a4841d228e308401a8b4d0cca095434e807f0cc610141ae91409843423c973914e983f43247f982e91f22410c0ba81ad00c60a240808f23015e052434a83070512014c9574c0fa58e0642602c19300de2d6699786ca915706c486482e9020a3e42357c25b1699199601a82d301a109d61b8838e836306c413a82031fd21abc81f8175069a22ac6eb86651d622c76013814b115919961418203014a05d41a682e91f162c7478f8b59224a2d7c3324b598766040c8934665814a2d640a38191115a1b44016867122360a84202866496b301ec03e8255080a0a8488d86ff005a2d62455d03f11563fa25cac679061d22ae141834d05d23e2c0ba80a500c6014c0808f1f02924aaa357c1b104ea1abc05084811bad1cee029927e8d5f09d40d88fe90d5e375c1748f8b11560604894842d225a03fc78f88210cf61cec1418b950b86174420f9124972b151c214911e96bf0094021804500b63c7c845867d03520b4c36b81ce91570a0c1748f8b00c6014c07f88ab1e3d23e6169876f80da034435086888dbb0ba47c546af836209d4240c2e9020a3e2a13ac1b1035a0a0c240825904761bb499d809b00d2019413a82030dba0d341748fd31eae03fc47c81051b2909d60d881ad0506120412c823b0dde1b3c04d827502ea052c1a68190890306c435782031cda06b40328b5f031602941a684810dba3f5c12a8045172a05dc7ab8c051b2a1dbc6198c3500f601fc0b48c0f0d3e404a607c10318411dbe10181ad014a01941a686dd04aa12047eb804503161dba602c10100ca1b7412a930509023f5c02288fa972b0294101834d035a019436e8255180a36546078b951e19303e052828300a622aa602c203035a) (ReplayFast.packedGroup 6 0x4a64120823b023e049c12d80ff00de198c84c8f2b07c20d6c0698463070230848ad41cd82fe338c0978289035a0194029829500d2073496a8f2b015e00a402d867b0cfa4aec99f866325324c5c120823b0a6e0c3408f80d308a219b437a866504c90ce60b386588463003c05a8289035a019402982310cfe090418583388cff0a240328053268908c60d8800f016a0a24032805304620734342904d0cfe3cac021807b02d21b1c9428ce5000e016c0168b6b22b51b1e00780b504620a24032805321324a149e6467f815e2e14014814900b619f494c867e8d6f16a42d146858512019402992d51e5600a49694231851206b4032805304610ce63638ec8800b0a240d682e91f360c2c0028241028e1bb499d93cd00b63dc4013937d1cad073612a826f16f6426205ac00f0362073405a8d950d0a0ba47ab833906820a241a88fd302f6405c3b9842d0852406c80685470f2a4c5c12a86e70d6e0ad23b9c22320310ce63b98289035a014c1a88fd302023c344b48147029e0ce4736468583fe02547eb40b58d0a140c6d28175016a358c0a58968816b05d414481ad00ca014c4b48bf101691ade38e85cf0b851a461a88289028e03fc0838d6f0e82385c057937d1b6607fc01a82d317122d3434e825501aa01ec23280471bf91a16144869100d21a145a98b5b12da2d9c08086b702ea025481546b7851225b404a81fb05120194029902b1e2a02bc01786b700da095495682b296cf2da4815817516cd2da610e803f020205ac44b83c1056a169c2e385a096cf25a48154b5b80d230225a9c68505122d4c4b6809516af0ba47b84b5382962dda342c10506a20a245c486850f9625b43a68f71043a042c1598f0504aa2e823e5c14d02161ed2348c6910f961a445a98e7f02ea30244b44b53851206b4032805316ae07ec5a9817506721a645908147275a1b3c0c893b304752d5e1448b5702ea0604836842d085241c483185470f2a4c5c12a86e70e3a170c2e782b5044641ba5abc03b051206b4032805306721a640a393ad12d208ec12a807f09da2e940b647cb8f962eba5a9cc5118a61cac4b8c1ff205523e60ff8f708f971f2c47c82e91eca25a6144806500a64ab43b948f98f960a240d68053028e0ce23e5c17502fa3d92348c1050d211dce14481ad00ca014c34c93ad16b51a461a892b505121a440a3874d1cae30440b288ab1e0a3dc4057866517121a723a6c351051206b40be80b112e21a52348c28902161a4472b8f0526fa4c147b8825503fe2d4a348c289035a014c0be8baf067301945f89304839b003c0e6823f85ca3ffa0e6c00f051206b403280530362073411f812f0d220ce4144896d0e9a025484c474d835a1f2c17687728d2301a40a586eb1b4a413417681011ec908fe0d6823f1bde1f2c176874c847f1a440d687cb047d1ab6034814d05c637bc3a082ed01fe3602171c23f02163caa11fc2ed020a042c78241cd801e0a240d6806500a608fc0e6812f06721ab476482e31cfd1ab600781b111f200ec356805e91f306b434b82ed015e1dce3b9810105c63c4a3b9c2e31ec91d366c080ff1add1a0e34186908d5b088c8bb4691820a181a341c1ad0d2e0bb40578690847f003c14481ad00ca014c0e6812f047e0ce66f78231861608c211fc2e5209a0524795823d8202181a0e6c00f051206b40328053039a37bc185817f04634d1412041cd801e041419c8606825f05fc0ba904c816b051c982807b1b4a010c0a48d6e81270b946f7400f83623f7c860823d1b8e073474f800f047e024c81a86830e9a0a3487b8175012e009c64686ad0cf619f43408059265e1b3c036819304aa08c415b812b025e1efc2f280b5247643bc28784ba8e9b43040d88fdf047a371c0e68e9f001e025c049903502ea013c03192850d0605d411f8097004e013c031805b03f60acc12a93a300d91a0e0ba823f012e009c0278063068a22b40c881fb0d961b3c99790f500da0954590828d21ee0a2e2f182b4812706c47ef90c1047a371c0e68e9f001e08fc04b802706a21a0c1458093051a43dc356867b0cfa0164997806d046204ac058874c851706c4860823d039a3a7c145800e8e9b03fc7bf468386a23f7c6e3823f012e009c78d80af0516024c14690f70d061ab602d81fb18550a2e7ef8dc706a208fc04b802712da420c14586ac8d6b01645ab46ad847e025c1a8802700b607ec159825500da1a1499f8b688d0719ec33e8059265e04ac118806c851719f4997806d04aa1ab211fc14b0a0640d2007c23d1b8e073474f8097004e43047ef81b121a60a2c18586b5001e001434281fb00da095411f90350d060d14159423f847a371c86090d30516073474f80970d6a25b484180271fbe003c00281fb0d0a01bc03682550e9a08fc78d474d801e1a7405787cb01a2034c0d382cf0706076c02690de8d6b07347ef8e9f029640d40a68f1b047e434a356c773056508fe07f8338839b08f46e38c91191e06c40e681fb041a420c9be80450d5907360d8823d1b8e3f7c64890c1191e08fc81a81cd0d6a00ac01680292106437c78d937d0db32d9c0b486588d6b027c0ba804f00c6016c340933b0d9e064c97e828d21ee1084216874d21dd1a9e2748658800b003c33d805b0006001434b400f86160a2c02c933f0db2003c12041cd813e051c0a4937d1e36420c02181ab0056))))) (q (q (q (ReplayFast.packedGroup 6 0x59407f807d12d62eea049c00500e6003c0d88093040e028c04f81ad010a022402985031e2641ac05780290842107483890630a8e4c5c3ca86df04aa199c1ae930d20b1024e00280730146027c00781ad010a021c04480530362024c8268f1320d60c2c057802904821a543768147268219ac9be902b04024c5c1cb841d20c5024e039800f040e001403980a3000e022400781b10126049c057802905ca33940e78231008a42645a6825505a20ce42f5819d057508c66728089025e0ce49be807b047e42620e7c029035a08c4022909905a62d3412a81cf05a333940038081080e1a7a118c029035a08c410f909905a62d3412a807b039f051c33286a30db6073a118c12f19ca001c02b822906724df2093c2e51e55024e172917080e7001400781b100e636540498e6d013222cc7e94093986630d401d809302163f4c053825f2025024e1728fff00760224786809317ce30d4619872b1fae3c3401a8089169a09541714093986a30cc3958fd7006a00ec1a881ff17bd01ce002800f0362024c03981270462358c04c8b991b4908c608581010461049e0398127171a286c02182e91b0203fc6d280a71c2a097e5f1823d825e1962093c101024e010c5bb80a717762f8c5c7812f84e61022093c165024d01ce0d68087011204bc0398d6f0e82358c05780990d2a369418392b280e706b404280870112014c03986eb04be02bc34a830d047a08c45b482d101322f147478035016a1a7402c92bb0cc604b498b84550a6e47fa168ce7f0d5e40aa11ec23d013207fc44e423d83fe2d52118cbaf01322dda039c10506a206b4042808900a608c40fd82b304aa08ec37693ad0d421a343da80af175e0534017874d01a619ac039838124ea3ea2118c089175e1f2c3a68f050d5e02547b8412f835a021c044812f171635bc057823d0462369434a80a7061a38541688421083e107470e8e191c12151c98b86df0dce4ae4398812d09fa12d41cd836523fd0b460fd81ff1b664edc70d423d971a286c1a888ab1b662e24174869d1b021a4405a41318f021d9c25d412f80762f9c044812f035a04c405382d108421074171825504761e5437792d106c60cec183883704790d8e01d92c885c700ec48b42d1807602245e18f3f1a3e1cac1b190b2847b3d142a38f3a826300ec6298c511e261cac1b1902a825f049c0a3874d06a22e2434e8105256a19b405a8f04824f0d4401d8105034a4c1403e84e504e62e3a049c00f024e024c358823c824f003c0d68005010a02240d88127025e04c416882e51e56413405780a722e2025484c81ff007606b40298035169a199412a869d00fe198c202915b083a0d748b242d184be02bc34b8ec90132413212fcf1301323912098c00f035a06c40028089024e1a0c097cdef0f7635ba093c147024e04bc375937d026205244b8413183fe3c52097c127028e1ab40978131020a358a098d37d020a07fc6d9412f825e4df430382ed11f104be76482ed1cad049e0a38093025e1ab4093937d175504be1728130824f024c0a386ad024e04145ab812f175e00d4982823f84aa2d32118cd6f02923692098cf2b02924132097cdef05da3602093c2e31add001600281b1001e049c09781311e3e3fa410382311d62009c02d82e91f1608fc07f825f207d08c611f81311e3e081c7f48cb3196208c40b28169207e097c9e6805b211600b45b5911a84bf05d403180530d024cec367819325fa0a448968421085a44942879128847f04c478f8fe9028e08c4758814b207e03fc36e423182623c7c1038cb319622d7c9be807b00fa422c12a8273035200ac9e6867d0dae0ba40e58f8b059e02dc35380f48263081c1948fe9052a02bc014805b0cf619f402c932f253208c405a80d101a60b4411f8eb100da097c37a933324760c3c09581310302113c25d423f9fd2081c014805b0cfa4a6411880b5211632cc65888ab207e2e141a283408463081c014805b0cfa1b5c0a3814d1d622d7c9be807b211609540d4934a839b0b948874127800a003c0d88dd7025e049c6eb8231039a08fc15982b90b5e09f422881010db9114601f8fe91d6211441e08897090205aa228c14d02963c7c085903e847f3fa4758834506a240fc0ba814b03221b3435082e91f1604045b48f1f016a422a118c2312546375a118cdd7039b088c895412783fe049a097c005221e0b940074127812a422a05ac0af0cc9001600781b1016a0014093812f1cda081c0138c3106520a240d6805b0cf64cfc12082c30e2504be10381271866001c09781cd0cf64f3402d8fd7005a00a49be90070db23c320e6c28925762e2498b83511fa605ec80b842d0852406c2a3900c825f30cc003812f0cf61b249e68fd711564df47e9814703220d149c0821f203104be14480650e75049e103812f02ea0a240d681cd024e39fc0138c1b00b5049e09381cd825e060400381cd04620d4433f841f085208fc1d48451270242aa33fd0b71a4e22aa336cb57182222aa228c00707521144455821f1a55114685b8429215508fe8598d1f115508c60c0817520da107c214906b0752418a0e6c289035a306c9e6412f835a0a2433f8c16824f0a241a88b890cf6016c013802916a22eba002c005047e003a002c0b5001e081c05a800f051206b4032805303620014118817f025e0734764802700b619ec33e933f265e) (q (ReplayFast.packedGroup 6 0x144c7c8d2330ee93e2e14187ac824702740c0814d096e2ffc0918f589f1313840b94f8383523dfe14881ec9ee313ac23b4f6582f20d249554f59815e053409641bf837e07c27abc4b702653d160ad807a8e3b09a4379c1bb04990a7606180fc852f01542a380670b1606b414b87ad03da1e54373829d053f1c742e14297852e08ec379931f0e3a4e7c14f85c2852f0a6414b8ce799ce170a7a0c63124213cee0b782e3017205123b4c78b0ed13cce29a8aa69e57192c32c4f2389ce14b278dc4f51e3617f42c7928f0cb93c6e27a8c371d793c5632b8f1382de05b4021807e9e1b01ac782c7a30e8e0fc275ec4f5097538762558b5a9bd3011c0414de586a60a542ea4db3894a49826d2c621243d35be16f8d5382160d626a6cfa505ca3e226a0c53523fd34e631482c319f534ce6998e5907c6394a699c3e507ce3eaa58ec175163934b6319863e9a533e8417490d89a4f10dc9264b6996d23042690c4330706466a68ec4af24893446158926c9a1b068c1aa4d0ba3da197a618c335186133ee19a8c8299eb13b420a4cf3833a05ba677c5b50cbd33ae25192609973049465c864c99cf1dc434c4ce59e1e052c71b4ce18c9a1b140aa4cdd877e12ea66bc44f08d1334691a8468999b009c02d4ccb8aa2188a664c7a30cee174a661c235062a16443c58716998301ac73745d78f4619dc2eb4cbf89ea481265cc71b26ad32de04b935300b532c604a8358995f13d425e4cad833a0d52653c19f02dd328e3c087d2994319dc3d14c9d889e325638987c499232da42334c8f837607ca646c1b3042207ca645c5bf190b19d49374c83846a2e5263fc1c10386188a63ed1e5093a13cc3b28c798eee145263ac1b3042a07ca1b4c36107360da41e44c7186c2151c1cd4c6f81623122633d04902963fea631cfdf07ce3f72630c0e905bd3176134807e98b30c6c09e4c5584ce06d412547cd8f9a37a410390cc8f9b080c1078dce8f5f1f343d74c53809a09d2628c4b70785313e9cb806c977b00dc5de4c4d8b52167a625c0c50289312602892d8988b17441544c43817e03f2620c31b067d30f618d824a98771644194822f063d30de3b587d7186716e432e4c31846a16e488c4c2d89da01e40b94c2ba3da1972611c4af0c892436194890c9843068c2718b8e9837107c2984c1789ee1f02609c2e71f053046226849508d12fc62268bf0981f125427b9371181314545fcc77d0fad2fc624a937108d22f9e3aa87d287d70e0c1f54bdf81ca0b6a35ac4eb0d692f1e30a8bc581da0b6a5e1c61505b52eee2718476975f02e409e4bab8b72197a5d2c78b11552e8622b84769733169c32c4b8f8a62107c2954b8b8c522da4236439380960e321c4c38900360e4a5c4cd470cb12e161fb844896f710e45bbc7a30cee176a5b5c3fb06da0e2a5b4c7570f512d9e3a383ec96bf13d428a4b5b89ba115c23c44c389fa130a5acc45708f92d5e196831296ab192432c4b538c8e19625a8c2c505b91b7603c86dc969b0b1416d4971827205c22c9c7bf0f0a164a4b6d1f904c525ae3d1878b0b2925a63188658922f091c19248f988d21d5c459c7b90c7122ae2dc8592913b183432c489783420d5241bc4df07aa13423b9c4e10ee51f2e3c287428f771d4c27b87b58eee144a3b9c13909a51d3627a84be8e8312d439dc44f0e571d9c389c75508d11c0e25186388ddf0ac41ac46ed8d8a1932375c4a308d2119c065837f0dbb05cc20c818b0862146236dc45709a11b6630586588d8f03c416e46b581ce11e2358c29b04c11abe37b87168d5b033c0aa46a38df2098a34fc43507d91a5e15783588d2b0abc1ab4691848e167a346c76b09811a163df82c126660c52341d25f0c7119fe123831e8cdb0b1418f4663855e17ca303c2c10629180e03380610a6d157e07882de8a6f10dc1f6452580c60184281c18f02a513364868514896b113c260448186360d0a22ac7470d811146033927e83b7005c0ed440989be135a1cbc19116b201b21c0c38106cb05f41b2438187023d4c0c290028703060c0bf81871eb10d960c0817f1f410d8e051809701423af2186c5390b390b8e273817285a30b448a483b1227d0b461d283ab22850aee01d807c84bf16c420b4241899a47aa11fc21f276908f638182b4846301b45ac819284030314162813c839f01045e541cd83ba077c16382da836304f40a080c709a104be2f48228824f10ac1be40b58a8221a2049c55f0ac6188a044c4e924cd01ce2758658801f0ddc1ba8622800f100c32c40058362003c0028087000e32c465980731bae027c0518097207e449475882011fd232cc65880890126422a044cf1f196632c40e68351225617b415b8273024e14940a381a480e7001c0028085010e022400781b100e640fc05a80a7224a02647588cb1007604bc65981ce816b40fc7f48caf00a63c7c04a80af0292422c0d48035016a1a7402c92bb0cc620dc096845503fe06a40f6853705860b94301830e824f02bc05a86b50d3901ce0078481000f00140d88073013e028c04b80071fa6404c0938e6c8403010c12f41cf97c61962093c41d201a0e941d59019200e40542f684050a4e1122049d37d008a059c11e4007800a01cc04b80a3013e003c0038e7f1dce2ebc0838c131dd1001e00280730146027c003800f0362024c021812718a2097c83541278086) (ReplayFast.packedGroup 6 0xc528dac93106022b62445c8bd0602222a894c91f06022a02490ca890602248285bce9514fd42863a9878708ce17f42ca5099819e422c921846ca117063c0a8508385ea2b6281fc49b1579406e0c7907a9fd30abc1a94f1f95b63c7c55e4f57817203d279dc18f151528064da82f914013c7e21c91b49e37316c6a5850f1a753bb62df92469d670cd49ab8eafa716197a74fc62b0d0a2882670c2ff11d517fe31480cf19c10c562ca85ff062a267a74cc3530349325e64b82e918313a5694888aa852f0a0414b4e8989ce3cea118c099046131160548c449d0f10c484140d3815e034a73cc031216d199e02986669abb42648504c3f8b723c6a61ac1811ead2ffe04e8bfe8987114c261479f814a1e7a617c05525e530a62708e9e984b137493c4be3809a47fa5b7c4ed20352d9e19786608f2f025c3cb480780c6019c61a8423185e0194614938d184a109c61f86170c1e4a5a351c04317c504be2d785a70b5a4aac040807f2512006c1ef40018002169c5b3887c80032d9c43e800100c60184033812f1cda019475886a31dd616bc127831b1d92201c03380610bba3bb2403c65b1ddd04be40a8b6724be0f8494285b3102a2d9c35192850002497c1f0865700c201940978b6f0836109c2118eb31d5e39e474388070752357273cc06100ca3acc0318e651d6e0b4c71d81591cf214b478f4b6f80c60184379842708460934127802103860f7c09c84d31cc639cc7358613252d04be40a925f0c56019c030812f16de10c49334b6f902a000403080651d662dbc2118eaf0752357401f803d1d0e0b4c71d4b6f800201840328eb3102a2d9c94280631cca497c1f08657084e108c75783a91aba201c74382d31c7602e4087813f01ea133c1eb838d08ed201e0ee8221043a17d2097cb67250a4a9420d881516ce4a1443c812f0de6109c2118b6f00ce01942f4856d100d2dbe03380650bea2dbc403c87724de2d62097cb67250a201c097824e900f2d9c942824c825f2d9c35192850de600040318061036a109c0978e991d2a398418d865b1d1104be40a88070fee04bc1124b598a6a1652000c81516ce1a8c5ac8000832717f42604001a50a497c1f0807f008a00ec04081470c560214000808d00c6019c0308065255a44a47f4908b1bae056c403903f00b61a0436781930a1e499a74fc13909a92d6640a8b6724be0f8432b92852616020403f801900362d641ef824d1d3d4a2632b8fe782723aee269862106493a7e92f8ebb1d3d3c7e28788709d770e0c42848078392201a74fc06300ce018403283ef1fce1d0c09c933310463a3e03180650c0d2d6600d804316b20f7a351c879102a2d9c315806100ca10947478e9f038e193435192889d3f0194033908b00c23ac492f928507c23aec04180431d3d3aee033806500c63fa40308eb102be3a7e1698f1e9d1f20545b392850de61094949806700c24abc74f8e8f03ba4ad47764e9f80c2019c2f48eec9d1f01840338e8f1d3e3aec0fe87f7256a10b420f85f4a56b018403385770bba21dc2df8eeea55f497c956c3e1255701fc952c01904994a6629a896aa52f151c2b98876a527497c94283e10b654a2640392858b5e21f25b3cb671029115630184550a492d9e92f862b00ce01843d18b67086a497a941c4ab0a514966033885f23ca21aa3e3c7c707dd1a7e033806124b21e343a4869ea4fb06847915279827247ba937c62b2521499e5b387a2a3f347e4130525f8c56211c2d685a910fa21e4948925980ce01944555235852a0d6290ec4a92489486e2bc8d2ca433007400b81e0a42706cc0fa52118c3e15ba907c2c506414836108879ca41722bc08d4cd1809203d2248c44d0922126466844918932113424850f189c611e2841c3a921e11e4e192826724451cb63968e230f2638a2396d0830e5948260678bf0989f009c62751ff843e099c8fbc1b503bd47be22b84d2a3b714f40115171a3de19728b2c3250685313e04b8c4f00b5454606384cf0289453e04f805aa29b16a429f83d30b39226e449889b0392228a8a5c2b30b5e0ae2831c4e720c5451e01480a100b545068a08a59093229e28a0c495093a297a89fc1b303f144e6023807a9eff151c7bf512d89da05ca895c4e908f9449e1d08e20a24b113c2334f8b83523e2a88fc6df03d9446e3a99226a21f496428c51098c5e12c287bc5230cb143ce0a7839781320e5a74fc06100ce3a7a07dc185091603ea878d193075e46ca877c4df0829199e03281ad0ccd034e017814d01a5439e35086b2824700dc09150d38b6201ea6d1cda11b4e0e846d150c99c2238141d08e22a1830e846c150b784ba01c2339c673088142ce11a832aa15716ec197865e8ae315c41da50a1a3260ec48dc5099874a0eac8d1508f9a1e0ebc67c508387560ea48e5507185124c5a37ec6d70df941be70883a31c0941b61d18de2a0c716bc32c4f8b83fa3e2a82cc1770331291e5238a1aa09b38541f38d648e5b46cc1d991b88d571cb497d86ab25fa002c07d47398c62481a2b8c7390f7115b62b886110ad9410e0bb8fcea0570f542ce501b8b6201e420c4c6f82fa31ba80cc44d0f81403626f8968a00f0ea47164fff875246da7f9c44d08cd3f7e8de854723b530ae61587749fbb19843e4c7c90fad3f5e270813902d93f4e13382b29f77138432c4fa5873243b27cdc44d0f82))) (q (ReplayFast.packedGroup 6 0x224c18088ea9d0714d494b4549877608bc0678ae9089e109c1dd85491482214c51b84470cc60bfc5044549845e0eec4ed8575147614d42df854916b1152e56288d7019e152c58d8cd185fe4be4535454b945a0b0411783bb13b615ec2ba8943162a14d42df8b590f121c143bf82d503fe152a5bdc22f07762c5c5bd8a211192049430387190ed6130c55e4b7b962e08bc1dd88e7147a2ba609284b5247e181a4edc427083617ba3b4c2ff25f229ba18ac331079a0c520c9c1930bf217ec2ca87690981064e3df896b2476064a39dd20109690c5611783bb139218a43df923b0e760c544cf89e3024a228a39dc9a113ce229c09284b4887f271466889cc87970bfc537433186620f2c1e683bb045e10fc272864b0cb2189439d89db15d2189474a471392d61c4c3e24ae9845e4b3c964822f11d2033c5748b19089e23e2574c499258d276e27289db15c21a0c24982ff0a56068c52d49db93b6239c27280cf15d2113c3e2875508d2124c221852895d31a0c24c8ae893b72c8c22787bf247612ec27e8b068e774ab44ff89cd0d0612644ed443f8e7618ac5bd92c90c562e9421f8e83187e235a741c62b019e4b3c4b587c509461c4e2fe8712887f23a431580cf259e128c21f8b1896f718ac5bd8acd15c21a0c24e8abc96f718ac5bd8b330d0612645794b7b8c562484580c4a30d0524868a08b2290a72fbc22784a30e551cee58089ff13ce27b449089cc8e43338445c43f9823a0c82198c42708360f3431683cb0c960eec1f0865909ca0ff41fc8721066116f6250843f8e762fba198c22f16f6069412a91bf0c56475c56f8acd158e232452e885309ea063c839907b20be3a0c21f85bd0ba200cc0948331176d475e8df8b290c562cf4473914114de063c250910f8872443a8dfc9eb1392279c3149141a4022fba390c42708360f341e58720a1f70af419045498f121d543bf846b08d20e8c2a4501b89fa406a7efc5bb0cb91c86325862d0cb2139411783bb16f61c8278fc11106b133464e78c3f138d2dee580862b259218ac5d2862b1d2a2c644748bef089e12849874b0193d627d461f89e28e43192c316865909ca090c2118b011a5a27cc0fc8b290e422b7c5638adb09ea10e47ef90fa8e431c8406591410c891c8631591bf0f8a1d543904b018c9618b432c84e507fa27cc58086330af22ca45bd82672432334459e8f1f0c560d64922818b092646fc55a925aa37f033c4734b7b84fe0a545bd5141821a0d541948bf115f53c7e58b843909ea3d1a580c64b0c5a19642728b290846192c316865909ca27cc2c082ab06a60d64194818b1602032c8a08f1f15bd450631584a117e22ba427a925a96032cf478f8c0f160144a6115826704514266319856896f718ac5bd8b3ca0370e648df4ab589ea13dc55a472198222c021e5c3cd07764be42228427079613942f985ef055a1c8480d912905fe419e17e8956a03727244f589e3124227da5f7c44f1d7924862278ebd094648e2390c2ad034a108c2ba93270e4122f6233848d0742144a3a0c74115de2c2c8eb8b268e8312843a084f7236e47241d091a08e832b944678af909ea16fc80d4721935e278c45189eb13ae27c427a818f0732419a1e5c4270796111497c864b045e0eec5e785f3052a09a4156841906fe1d04294852d0cb2124c0c5860d021a0e3c00b813f06420ca484c88bd069e1c7c39087530f66248431c8ad8924311b423380cf263922f64908a5b17de22f496f863897df033c5f78a6b09fa298a84cd317135d1d062f9826908320ab43258bcf25f20eec99c930106fe1d048ff9279059a426419083292661426608e9099092a128c57f5099a132235c445c44f268612d23a0ca5b248e0b3444583210e8245042518a6691170ca44454741823a1d02980c2ad0c962f3c98089aea68b279c4f689ff089e128c75e9343a47a119a99cd2f9027e192c32c860d266f0d04190533589fa2bc28ebc49709fa16fc8eb5315873246da776c4a1262a277c77689fca62b18e493b87b10b7e1d944ec91e513c9222e923888b262a296a998c2ff14c94c560678bf114c54c06980931487f70fec13f932b809a0e3a991d32316654c9e17882f3123d4c963b587d716cd4c8e27a8b22a64347b45b34c7d93ce27b44ff8c7d13b54c7622788d6a62f27dc1818908a62b22a418188888e831d04445531185fe297291cd2390c714c3e067872a8e83033c3a08a6aa60748ec3ba530193c627ac4fb930113ad227e44f89c713a2270c980c18f18f91d8e53988b914b629ac3a687630d594be615792f5888a4bce21385f2a5db18ac34252e985fa254a971d20b02312ede5db834ea5bf42843d85297a52e2d6296ed2c515b14b6e1cc8548a55b4ab42c952d9819e30427a4c4a113a92c064698b0515e62c0406785bb08723d2296bc49324892e561608b94a4c718a43d4910f0eae10c49318466a59f3a545a052c99d2a2b5a963ce9515f94b1617f8a5aa58718ac95fc0cf19294ade1788a8094cb23ac9048afe917722ec52e82f915c122ee93792b714ca0be445d4a65819e2fc417f8a64a56f23c49048b06a56b276c957c4990c714ab62dc89f4a52f1e043c45293834614b2948c6270c522742942c5bb0cbd2e963d18ba5165549e617f8b2ca4df2ccc92fc2ff14ed491e59682ff14e547fe17f8ad8862b19343d1871b0f16) (q (ReplayFast.packedGroup 6 0xe848af473b95b22994596471f8c5619d235ec4e10272134c3058f2a862b137c18a8fe707f5152e17e894e8a930bdc48743fb862a0f3497c83fb07fa09ec13e82ad06820c7c19182cb0a9207821fdc315079a4be432583bb179e0fec223852d0a523cac0c584930c4a1834192831f023a0ca421385f3052a152c5db868314bd152e5db873b14d5140e2268ae487f70c541fd83250c1a3caa1fdc64b179e0c541e692f9077604742a4813f034a0b3418f832907f6140c2a58ac315a22adc27e93288a9718ac2a582ff128e2b222a5c94714ad140e4e2889f134d0fee2138445003a108c18a83bb0c52152c281926f0d7a0fec15681e104fa01a417f85ff11c51af653486dd14c1140e1dd831508461114213854b003a22ec35e83fb052a0ab40f0827d00d2140c17f82fd11310fee00f82790bea0fec90c857709621d0235ec6290d7a0ab40f0827d00d21ea42ff876b096a22da35ec27b00d21d8a2a5c6290a96278436e89d48a97152c314801d0e3e0a5415681e104fa01a44d08503128e2282281c18f0a061af41a749a18c5226ac4a3c4f526251c7e13c85f5243215dc2588eec8d7b1af438f49219cce39cc32d8e70919339ac73783a11cd1229e31985728e7f106c29447038c5e3caa375c5bf2035152e2a589b28dbb13f498946858a2a48a431c460789ee2b922a5c9ed114e063c63e4549802e04fa21fc62713ed0f2e253849f15e50c561e6822f07760c5427680790c0e1524977814502de06740cf83cb0a961c0c1dd843e8a9708bc1dd89cd144229745668ac7157a47943b6871b065a30021e5c07909da4bbc0a2816f033e06742a583cb00f213b4977814502e2032c11783bb0c523a5431490b7174a4b1c51f832d17e10f2e03c873f0d0a1b741dd86eb07951a1603c88c9045e0eec490862900f213b491c8685147124863148b01161d1cfe213873f0c5208bc4a38a4912422a224a3c07909da2f3c4a3811d0c81251e0b8816f02162f645158a2f0cb62672490c32d17291cfe03c873f11930684744473f845e0eec39f47b58eca1ed239fc62900f21cfc3148b29124213b45e7860f089e01e496b8c2d0316498a39fc4ed14621a16342811d19e51b760cf8e888a9718a411783bb255a27ca2a4c607062a4be42a489c9258a1cfc56c4549879a0c5430392f90dba152403c83bb23ae33422a4c3bb0a96152427692f911921cfc83d8b2c8e7f13b439f48c994d6109c58d8a2d179e0cb44ed8cf70aea1da62df8b148dbb01e42a583bb0dba23244f146dd89da1cfc4fb454b89da152a2a4c54925f201e41dd86dd0ed21bae17f86eb14ed1b7697c84ed128e1b7497c894709da08bc1dd89a10e7f2f3c39f89da93cf006c0f0473f80f2094c39f8019004217b41c78b6e93432924599832d17de48fc60046dd884e4b2c2118a8914ee2f3c27a89db1a9e1b742ba8a82928f2c8c53789db0af60bf44a34549a5f201e427683bb134226cc19689e70a9202cc65349e793ce109c96584ed08462f3c4ed8cf70aea27e49bd86dd9a2e151c64c4607862a0f3411783bb0dba46d45bd86070e0718ac96446078e0642845bd86dd045e0eec303905f11560bfc53f4703a1422dec11783bb1d061c0c5628ad7187e2b2a381ce8300f20eec381905f115646fa91cc4a3033a30b28dfc6eb16551c0e58c88ab0f121ecc3818b0aa1432dec36e862b045e0eec85092c88c0f18ac30350a196f608bc8504c2d889e01e42768c2d02de032c08e8469247a12d2850c64b09da2f3c1dd90a120be22ac5a04b7b8dba46fc91c93110dba46fc91c80790776491c375925f033e2dea923d1bf0dba0f2c91cce8324722b7c563937f159948e658b807909da0eec0ce816f023a12d43b387b3094a18e28dfc6dd0c9613b48df9239179e2b8291cc62b00f213b41dd907b24721efc91d84b5023a329a91cc44f0c560eec3df923b097613f457951bf89da2f3c59151b5879a0c5436e92f9236a46fc96292f900f20eec8ebc6eb05fe13b42a58a72a37f13b43258bcf15b2192c2768bcf077641ec2a58b2ca0f7113c27a8bef0ece1d943aa8777094241ea8daccd1214313b43258bcf163541ee28a84690316032c6164e9f85f226c236ec22f07761b7474f89e320f6417c4e4507b915627d282fc44f00f213b41dd87890f1a1d543b584b5023a05c4065846b06fe106c5b74e9f8c9601e427683bb13ce27345e789ff0a92329c08e84b50ece1ecc95a4e8383422dee20d8f2295d30be44d348d385f226ba36ec22f0dba2724276864b179e0eec469844716de14a41bf849321421ec431c89f691a713b43258bcf00f20eec4f189f711931bac4f5485389fa275236ec9e70dba27322a4c9e70a922732375c44f09da2fbc3b387650eaa1ddc37546dd8c9613b41dd8bcf0a92152e223819f0a5915264ff84ed13da4d142518bef10a60dfc3b280cb0eee1b72198c4e5179d0c561e68331045e0eec18a85490a9623243158e9515ae23a45748a3e919318ac11783bb0c0f3a5458c454b86620c541dd854b0c0e2324227862b0f7e48ec25d84fd11a5181e11783bb147a049430387190ed612d474f454b879a2c5a2a4c4272596108c11783bb16f6152c2a48a1f118e049430387170f162d64569856d0aee15d48da454996f60eec117862b0a96109c9658423089e152445882c11d0623942b685770aea) (ReplayFast.packedGroup 6 0x33c32587b3179e0fcc15f82d505e6276c2da85930cbe08bc12d83290bfe047419149db8be617bc1588b0e9313033c1dd8988932313942238f2b0a5a4bd4306835124620c7c4ed813e866336cc0a3871307f6055c067812f0c96264427284470a52124c1988629193a2c6a4c8c3bb14421eca4c4c9890b7a262a3d9c629165a450458d471382ae033c0a38629025e0f7c20d84270042007c09f8713049a1f1438287b30eaa26442f99231064a0ac41a882bd0c1a0b5479584ef0a5e124c234844f0c72295c0e489429323051c0a84713825e0f7c1bd801f084e106c0ab80cf028e18a421183bb0cc6054411789910e0e0ab451c872125321c4c24b8af89473419c54049918836109c3318707055a0c0417f891e8eaf1814304856887d713945804261823a0af41924151827e05420abc629025e0eec3df923b13c6113c25d84fd13ad05461a08322825f04bc56a815702a204bc1dd8ac882af0bd40a8c9c9025f05442d685af0776300409788e70b5a16bc32b8629155227cc4c8806b019e1e8c3d487470d861d5c1f6815715f610c40c58c110a5a2ca2097c1510b5e16b4600812f158e28e2097ca61147231e40a885af0b5a300409780010cae01ac067862907d60eec3d187a90bfe1bdc3a386c3023a0fb40ab8ebb02ea029c11786f3254a4a64130826301ea3e2c71c4a61947205442d6862907761e8c3c5858f05ea298263cc1510b5e28e463c82f52482265263cc3bb0c5216bc487898e947305442d785ad18020eec63c89bb114601ac3148a3898f305442d78962985b13dc32e4c018cae227c9444bef83d242225ecc5350b7e4b6a55ec49f15792e962538aca972b0ac41a948bd8efa1d843ab844d09ee22f2267c4cf0c452dee3148c9096d30ac42f94151879a0542587c57512a12c0622385288d07124c3414ae9886216d42f7415182a22b540a883bb08d62724564c62b0f461e2c2c78ad924822b4a235c2f51391054623588a102a2239c23588a102a2228c563c2f50c520eec3d1878b11d6163c92088e495070bfc45c4a778c2a18fa450c4e11fcd05460a888a114cb18a41dd899114ca2aa2537c44d08d129960358a38921f1e8c3c5858e914322840a8862907761ea43a482f514ae2994035890e94d315ec31f4a658c521e8c3c583bb0b1e29865569241154d295e31487a30f160eec4ca858f2482263a2c7c5350b7e163a450c46b0846228452b84cb06460c94194861f0c5227dc645867513e21f44677872094af22843258bcf13ed28e63d48749121f0e0c1f7489fa55604e40b79231033a0d0235ec62d1e5511ae235889f0d7a231a44fc46b02a2243c56a862b0de608bc21183bb113d243e23589c8913f2a344bf806b2532164c3268ad30b6a1be42b682630aee0724498446b845e108c1dd846b0d7a227c47386bd11d618a44b58593253214cc2da872111c9227e23582f5113e1384451489f9e56182c2698139114511ae0a889db254a4aac1178423028e03d452b890f08d6033c31483bb147111ae11783bb019e18a43d4896b0b261d5c2fe85b508d611a453084db070614cc44f87211e6529863258bcf1e562654556806b174d243e4f9862908460eec2c9896b0b6a14cc487872113ed295e17a88a094732644554806b0c9a1ea47258ba70d8a1d24795815707da136c2878b28945f136c5e74a218836109c38389f9a4ba17ba4b6c06b12d9276e00e824c8f8f01ac3e34315808a01f20a8c64b062a05445e784cb0646276c1a049ed85ea2ba20a8c15113b622de96e89c882a31af44ed815111723384451434f860224720a8c3150c520d3c26d8ebb023a22dc067864d0d8a05440c5841b0a590d3e4ed834e8a970bfc2a549db855e1c1a391c5bf13610d3e1a78b2d14e60bfc4f5434f862a1af467588eb150218a40c789f70c9a033c39186c52116055c08e8069064609ec194834e939b18a4341434f852a0d3a4e2c2fb11fd1c7e11682bb04fd1c1e20d92f287d7117c09d84d2862b1c7c4e282af062a1af432583eb15aa239c06782f5167e2f3c92084db23ce2ca44e687070eae304457d49cd857e0b540e382f304fe254c15d857b22510fae4e2862b045e108c1dd83eb12d6164c94c85330b6a2b4c390908287d71c7c4e282af045e0c541dd89db24820fac4e68aa693b71c7c4e2822f062a276c1f5c62b07760faa4edc2f51559273611785bf16b21e2c3ea89cc938b1c7c1178315077627124e6c65f06520d4a4e2c9c90c5226ec4f983eb8b261ea42da87490cc610c41f5490f93e64a644f8489f955a128c551471f913e08bc21183bb0e3e296c3158ad525322b4c4b585930a6616d48ff87218aea426238fc89f0c5608bc35e864b07761c845e784db0e3e124c31e890f2532268657d84951651243e593849515f11c7e4878a7d15f62ca4473818f09ee1c7c63c490f8c56243c53188b914e6033c5b4490f8c5608bc48788dd0cea233c27b87d116cd243e31580cf0e251c8644f86bd0e42136c48784930e7d243e315890f14c622e422692be921f243c0678ce0921f18ac17f8aff1177113464a473b965a125457f47218c561c84067873b14c62da4539473b85fe0cbc39d489f8d7a192c4e488bb179e136c31489af13d6275c24a889e9177272445bc9f7114318a433a89d70f624aba44fc8a313d6275c0c7876389ee496a3a0d17922d2)))) (q (q (ReplayFast.packedGroup 6 0x4e46a747a18f42144a735c2c517bd175e14d85d685ab1ddc3e882d49cd31e8428c4d178532175264cc4f5089e0b142518d170ece1f4c64c8661023a0ca49074d178eaa345c2344d4f858a34869118a32995f480465747bb89421eec9134d1781960b6a16ac4f705a933de27b8fde8f431df43d04cf385361752675c329195933862dc87ce99a30e0c9134cbf833a1bba657c44f0979329e03f8170993b00641c84c99889e32ba4e2c2f9138929662538a58938f271c4f784a113a1271e25384a5138d324620f83cd081d2dee2268b7a95a32b4425084a719212bde8e590790a1e4752568cad1094a2bda568cab7093e2b4257bc49715ed324624d8ac08f6713ac07384ad0f6611e23dad39309e61ed2645c513260612fa63ec2c518f303c416d4ac7877e2b1a4e9c4f709ea274a2a4c549136d30ee1df85fc984b310c0894c01976e0c82288cc0122f614448294c018a1a142c8274bd5a0a245e42879180976f0b2c1668022961f0bcc48e4b018f7e48ec8f94ae9877e30fa1f7c4eb07dd2b2629a85bf1876197a563c43323852a6e073935891af15bc215856a8bfb1efc91d87a30f1613d43a68ebd023a17f42ca9313045e235a541c4fd0cb929961978baa87df12b41f74a618af229b252bc0cb031605b2510d09f09163db2470c10d06a91ece30992688b1f0db41ef4393891a1d743b340d181a2163c1c9815113e51c0e8cd91b1074a38821c9c62b072605441dd8b29162e2bec90091e487df039c23f439381a20e4c1f746eb8b5a2f3a27fc5af1e550546068815109fe138c254873e89ff0544068870308461e1c1ef842706f61c8420d8427077613fc375878902ae18ac58a8aa717aa2be2375caef164e1bac585478989ea181a381c0d102a20e4e38184ad07251c0e06884dd0e050fee197937082a303442c788e113ee03441fd81510b5e18bc2758f2a82a30fbc3c4842708360fec130862b07be007c47083bb16362ab4596815109ea1eca1fdc3ef0f1203441fd83df06f20db446c43fb87de1e2447083df003e04fc010837b084e108c1dd812b07f5276e1978a7087f72c6c59683fb1675273627e84f515ed26461788a7091c303442c783ef05ea0eec4704989860624124b5c32f262504ae4b386150255259e126832491c3189c3df923b13c627ac8f289d691b313ac073847c82a30544117896a8e0716b438148d786520c8a2c7c4e30b1d1ece2fe92048f1303443c3c62f0b5a13a4795471389fa2bba341c61f063d0fbe068862f0776115c26e8c2509a6047479585af0b5a1a0c389843f115227041f789668e271a0c0688c2511d61a0c068862b09ba18bc79585ad0b5e2654556806b155a0eec1c984ab165a10cc933468381a213743178f2b0b5a1a0a1c9c4dd08ae0e4a361c4ab184107160f7853d03891a0e22b84dd0cc60e4e23b8b5b06da0e4a331c6270d050fbe3d4806b0d861d241f7458f88364a0a1f7c3ef02aa0dfc065847c81a3034456a87130b1e034492086628e2703444e44663877618ac4878ad28bff27242c9c2f114b5163e068846b15b10fee27a815684c316bc33141578b1e4a3c382412f82c609f2068c12f01a216bc2d683df0042093420d865702ae14b40d1801f033e05420abc12f0776055c3148b1722822ca20abc12f01a216b41ef837b084e108c2c987210b5e0084126836d08360eec38985ff089e0984593838309422dea095c5690ae615dc0f840d187f60344316812b02ae3cac27388e687f704bc09580d10c5a055c1dd87870f0a0fea3c3c62911c2450446c43fb87be106c1b68b1716522aa427a8d2085ab19745748512825703440ab812f08460eec1fd82d508362884095927d07be109c010837b0e42093446b826111c90b5631682d50f0a0eec31488dd2282235a3c2c64b240d0b5621183bb07be106c2138a210042006c1bd836d0e42078c12684ff0e2617fc13089db131e2c9c0e4843309ea42ea130c44f0c5214d42df858f04c21e243e8878105aa197a1fdc0d10c5a055c314812f08460eec79583fb07be106c213801f06f6198c390878509ce0544117929911c90fee27683fa8f0b108c1dd83df0836109c1bd836d0e4218a438985ff0f0a243c5934785889e18a465f45ff961617fc58a471395362a8c55384f504c21f4438244ff93d626ec4f189f109ea10cc2df91d08257106c93e899081a304bc2c9841b02ae04ac06884ff09ca14b4389819f11d51c4e17f819f132222e227fc3df0e0e008400f824d052a13fc389927d11d51c4e314864b11d6139c79186590316183418f8329176e2a0227fc62909fe49f409f832306a21a0c29744ff939a124c29484e702a1119e0cf8f228257164c0ab80d10836109c38382ad0cc628e44e684930a52139c54140d18b26055c09783bb0836228c2738529092627dc4f1844f060e18e43d887530eca11a423384bb096a02bc01b84ff02561acc35080d084c314d422786290eca1e1c3d284b504c22d62382c5bf0cb917fe2df83830866467a2dec44f16f5164e09783bb1b661eca198c2fb12110b5619482bd063d055e16a8157025e0cc40a389f3019e29944c88b29162e0eec2de433182ae0b545108db3167d0b5620d84270cc6055c4f98707055a4ba453e4261845e09820abc157028e04bc38983fb066226446d983bb131218a43df87850b1e19d43e887c50e0a) (q (ReplayFast.packedGroup 6 0x489625284a715991ebe3d78638a43313d4330513b9aba38a2848c6130c2a0322828c11102e5297e8488a5ea08b411489d834d20a1483e0cf8c25984a05aa589c1a105c527362e28252936727344d98b12a403008c09a8c00a3ff094c13e51a58866442e27b924ca123125c5334d7d894a35f2846c4a7120d3ad68d2915e9d273a4c8858ebf04b64242749ce9304ae097475a4e939d26096484651f3865a0c428edc41f09a9475e17a899aa34b468432d91a497ff00cc5ff51bf836a09420edc01d03b546d61b68022a33f129c2528a1ca32b0abc13f423b8b1608ea8a0c01d24e143ee31082daa177058c32c50b78c564a42637c48b18dd42861729100a13f138422f81371d121384269813700453eee3248fba929f17dc21085f0926f24dc250894e94230cbc50850999d2a2f7a845c36b1d29420e07e811285fb24fc17e8a66a0f7030c3115007a37a401c8e750678496168a06ec0dd00453a5616382c900452bb64c684a113012ad689891830616408a4c4c2ff1311284619a8a10936713dc5764723956a3a52189c32d0cc24e2c189434f8e4626ca181c34f0605037e27591e90046037c23c4171828a05c282fc10f02d5413e03c8cf49d5f039416f4a79865a3abc1894a5994b2297c2508a7894b3129452c5045868e0d24822501b81fa045a74acab709fa2b0a384c6470b563eea05ec7090fa502ee05d80bd0c4527be0b7810d02e1097e276825e8a971384268434f8a960d3c53c430393de241c18189ac96a70cb494249c588662d4a2a4c9c50a912d4e1c184a1233128e62d58b528a9328e42a449c585ea2712738c5b924592af62528abc9afb127c52a4d4f9f5635f41d48fa698fb139c073819f18fa3486621816c994704e426b4c9989ce196263ec0e7022931e62c285689877067c2984c338c2a49124ffc36b073d25de25c921e8f7b16cc32c45fda44a4292235ce830cb90fe691a85d482af13f422989770cb905462758478825704ac0a88b2d07f20b140ab43f982562bbc09583f916160544596862720350fe60a8812b165a39c40abc2f513d504ae0a8812b167e055c63e815102562cfc56a83f9162e32640ab43f98256054459f8e950c4234840abc2f513e504ae61d8157058a18840958e9507f213ac3138d4f13fe039c0ce816d023a1ef21fcc1570c423a5409582c51a9e0af4313846b13fe11342fe41579866055c651812b0c4e353c4ff84f307f130ce63c8156913f06d492a415782ae04ac5ef87891876353c17a819d05f6242437789f518661f443a98765113d353e17a89e282af04ac09c84e106420ca473882f51392055c4eb4c3b825630ec09588d318f204ac469812b1a420be452d8c9914d530ee16288d385ea234a095c1511a9e27dc315812b19462c6c27a8c3b0cea2ab43e8878718662d026a7c2c51a9d406e27e83f89fcf14ec8ed43f988a61ea436e876b06520fe425e4f8b893e2752799c38508f93c5601081de9d074dac2474d4f98f204aa6a0c6010979349648685149a171274251897a99d713c492d4ca388ae3a5225cc1d103ae008a095c151165a2b6459f86290972188415e861f059619d43e8812b1636113c2fec5fd283e3cca095cb3f027213843b984d709e21c14619865d16762d042da8423025512e60a88b2d15b218a459f86750fa2328c58d85fd1e66162425c8afe994704e4190832926e22bfa604cca30cc126464c88a5293ff0bd44eb49ab85f20bd44d549e985e227fa4c8c2f113811ece4c889e88cbf075c16e42a58152174414382a4853716b43c2415182a20a6c3d98aca85373024675865f053533ae314815116522c2c2278ceb13d60afc6a08b2724360bcc4a44ceb82a22c2c60482c51a9e2bbc16d811d02b24d944b5465f82a2192c27686eb16562ca409c8d4f13d616e415f81390c522ca45778e83089a184c30e862106420c9419486f30cbe0f343e88c290f4a10a421685350ae62c9a607cd0b0f3130260a88a7324a6295e17889ea853718b42708f2b053616ca4b5c45309fa25dc33043ff89fa4c94261415182a2494c1ff8a570f1218ac4b54a578f1206743d9835513920ca43149312853704e431684e11e56192c1bd829a8f030afc3c0496b99d64c4a44fc9d713e64e4c8f2811d077e26ec276816d0196039c60889c887ff0544316813909c23a54795844b0c26188422b8321064a259c1948019033a491431f835902de05b424985e918ba0ffc0658c2909e219843e887d70ea61df4234851308722b5a390cc090cc10dee27686ea8537067478a4157981e295c5f84151913e0a6c28381570e42494c3c4837b12d618ac4f983bf15d234940a889f486f70dec4dd47218f12494c4f1837b8c5625aa0abca7d149e29ac1df87891876349461f815708460f7c213837b14fe1c8453d44b98f7e48ec33a87d126e24e4c25c8329023a43ea7b6c0490d0d3cce27a86290f9d3c8e2dc89f2985730ac28a4cd589ea13dc57547bda4024e4a14dc89f0c9613b4375862d0a0e494c3c4829b0c5625ac3c48a7d19c229fa14dc4ed135e258c4fa89f3053616e432e87d10cea1ef466a4eed81ce12b423c4ebb8b7e4bfa44fcebb02723a54310889f06493aee09c8e830c424cda44fc4e1113d3a5627081390ee63a2621284d69d0704e41e684089a4304e46904e73870646648ca83e51da92476178891c9ce3) (ReplayFast.packedGroup 6 0x102600f845d027a10227a4c07d04f93c6e0ea8278988f28cc5a68049269d2ff662382f517f9315e96e819a97fb4d7c62b8bfd06b218b45404bfda6be032c78d8bfd043a044c9ae8c4325fd2ff662382d31e364d7c065865517fa05b49ae4bfd9886044c5fe82171e913c6e623862d05e624fa62bc34526c1311e316863113be4d7c01b8f1b0c620d644d48c470c5e19543169375069a497c62b53758c5e18c41ac89a9188e19543168cd324bf12c492f852c9e370be49af9381271a1954296863113aa3c6c1119374a71b19549af93810a5a032c316862f0962046a9c4c6090c0a18b42c2857d043215ca9bbcb9f26ee34ea9c0d35f006e18c44d4938106a9311e1a48347188d4e16287817b03314e0e9cb8796a6bf18b49c1863126be277a9c1c03724c14e06194925ea6ff15cc2be537b887227729bcc1a309611cbe1d483af0e5e34629bbc3a91a314dd617d8904a6bf4d7c533c2f114cd44263169108a6bf06749ae4f4985d2317a55bc2f9135122d62f1858486070ea468943018ae6160a17ec2fb120500de45a935f006e18b431883011e922adc0ce830309460bf255bc037060222d455b4f498c5e18c47a489c2956f2adc251935c9313028c0508cce925f129c49748b5a6be067c0d180370c624d744c488b4a6df18b431885489583262c0e48948860318b43178631125a2b0418089c2a6bf124c32a862d0c5e2e3c568489b829e226a97bc5ed0b0927b60d0852a8e5f34140269352806f00dc24986550c5a18bc318872f13da0d6404a8223171e4dbc63d472f806e124c065862d0c5e1cbc08d4a5f98d60ea463949ed8c5a18bc397c1a315a100de01b872f13da297c082862f0712124c06586550c5a2b449ae8531080a0b8a52fc493019618b4317811526be2b42397c72f14be3412397c03725ce1cbc52f8c6899b70ec41d98cfe83db0a441418cda806f07b424986550c5a18bc3188a5f006e0ecc97b93530852013420e852918e64dbe16989c6a5ef107467f403783f600dc0f68a5f26de18bc02d83b30756025c6878cf925ee2f029b7ca5f03da4dbc1d58cf8a6df19f4997803703da4dbc317838907c212941d983ab1a1e10145e0809700de051c9ae4a5f88ca4dba0f6c1ed16da1cbe169862d0c6227b44ef41ed94be18b45cf857d0a8607ec32a86090c0a18bc3298215043e2dc45bc828326de11945c18389009a2e041c78b870ae60d6c1b6839b0e5e1b940f6842108294dbe316862f13da2b0297bc405071107b6022863103da41c40d392f716e900de3178025005200bc01b8b8316ba0e245c08405170e0e9c5c95369880a512a9b3c1f904494d863168631256f4adc4fb535d8c5a18c49ae4a5fa6b63444316862f0c6227b452f82f113bd27b6252862f0c6227b29afc62d0c62067c9aec9df0c5a18bc56080cf11a94d6e316862f15a11cee39d8ad8974b12945d253538c5e2e029a8c19d02352ade3178631119a27540678ab6916b18bc3188a551352033c45a528181524a021e5c3cb16654d3e123824903bd4d3621188a680e718bc039534b837e15ca9a2c1f1037a487a9a1c0bb004542b66da83ab21592f5e00c8bd698530f54614533d809e014402a8d7e8dfb05f40ba8d7284af028414081ab0056095c10582a10dfa072a0cbc50f032d4ce632b816ea5bf4b5c10592dea4c718bc3249262a66313cc9154e839d061982994c44d26e213dc24a8e82a64f136c273813ea63b195c13d5317807601fa988c04b08ed48de7f9844d246d0c3e19a82c3061d33762298cdc899f192c2678324a61f13ac23e53038b7648b2980c5c506194bfe32a816c9cc7053c0a48e6294170cd450552f98b320932866c179014e1a6a849d09303fe08248665093a126080c8444f118af61912785ce391e16052c78852f5839227da96bc02b25ad3e3e7c98d7907563e3a979cc7f049506c618d81b0a5df15640f952e9896604fa12cc25905020a8296fd3cb05414b7699e805aa5b705e47a952d78416016a967c4e3095614c2963c017258d4b2603280631cc94a0614392811889199e1448666a58f007c1c652c58a8606a40f650d1806201ba5f5c2e921a12896023930d00fe28945b949ad85ee0bcc4d64bd5814e2faa288c51117a9447e0dd81f08ccf199c88f52bf8b5e09e295ac3d508111cfe282873f09a1269617c82f513494abe2798514872301341c881e2a55b01340f14a7794ee487a955ce950046036416d52a58c9213845e74de586521e6c6f2529981da0b7a94bc34306a54a4638385c70b394a3e3c187d4a5130ca492a45718ae218e2941c3dd09a149f68f3822687f316e41aa832917561f5433b83f8a01b19248065279809a46d2543cc01017e008a4feca8705e227f2096c0af02ea04b20e1c24f0496070c2ce51ef89ba47ba2a7c1e90a9d1cce3a987328d4f16b4353444b88963252938c44d091949be19487aea1a30b9c868526786a208aa931c4dd0cb13e1617382e51f09497e27887ae91f3113447c525d8b5e0abc2f8525b80fa09fa92ac29506a5450634882470d051a462d58690988b0a1c622425f80f2097a651c4e119453bb62758eec9cf3026c73c4ba189ba2e8221fc62b087d1aae32591408783099c1e0441380a21aaa208c4130cae1042923c1d5243d0e2e025838aa47b03f416482daa47312ac878523583aa28ca914c18f0a29))) (q (ReplayFast.packedGroup 6 0x390c335848b003201042098e4119960d7471c839b0436150c0fa4699a7ee4f3a335c4211c9e4b9c71b805f03f6086c00645c3a77649d49da43c7a766390a1afce4d04321b949f741bd837a07e2153c5570af907f604880fc8193120c9e1409183fa38c49ed80911aaa00749dd81f081230d7c72183a901224e847254091803a0f1c71c81f101224fdc9f34091819238cc15384811c7601940fe8e31030a0d7c721848b012202ac62440c983fa38c49ed80c9003a07e2064c01d03e219ac71e811d0b8607f4718817d00c60d7c028809127ba03249dd82151aaa49fc71b867b25ad170e1af81fd003a4fdc5d38e3d17ee0322153c2a71c7d03268488ce50ad2187406440c7818a031c97743c783fa4eaa1afc1fd1c624f6c9df81fd1c6200740fc93da854f4ee40fec6b31c7207f43598e39054e0f1c71d8053017e38cc03180910b86390c21484230856392c7228e4f030212dc2c5869b05b20d7a2e1c5c3054e0f1c71d86b31c7202fc7198091083a108420f8e431c9e392c2a3818126350a9e3598e39017e030c9fa8ba71c8e107420f841b1c8613640fe86991aaa027c1538e348d3338cc9fa8e470836391420f8e4b096e107472793ad1c6a029471e8699233215b234cd3ad1c6a029471e8e3927ea391c20e8e430a8e251410e800d1c6d07f60fe8e3d040e4e746aa43c7817e38cc1e3818102ea392c71a8429083e4ef472143c7878e108c20d8e430b87391c1d483a7278e35521e3c0bf1c66018c04886b31c72014c59092d10d360b6435c80ab003a39141e38253060e30d47258429274a390a1e3ce451c9e018c04880530d360b6434c87710b0e0d7c25b8e4b0852107c7218e470a8e0d842e1843507890d7e00f801707920f1c1af83e1071a390235cc0ab003a10ac21684271c86392c72284b7186a0d8435c4ba7a7ea108472346b38186030400e8ba9174e07e43598e4325df15842b386228d6700740f880bf1c6602449dd8d5525de1acc0c093a31c954bbe05093e68d730f2418393d88d674eec6aa805503f6018c969802b1c9a085471b40918d66393c00e809127ba07e2359c2871c7a0244335c01d27e207c2048ce39051e38fc1a182911c9e109c722842b1c860d842168e4b2682391c1448e3b050638f41478e3f0122023c055801f002e0c1c5db831b1c6612dc61a86b30d720b641e485870f2638dc0d4866b00564bbc6aa53418522108472746e580420e7a006ce390352390c7bf86e726821b94398800d276e38e420f8e47275e0e9c721400d8522151c02993ad1c6a332c1cd8e41001a0104a028e4b083e391c9fa83a70d324f247245405a75a38d40bd92fd014a017c71e82231c9946662108e4f039e39049738e370d5238e40d49199083a390a8ccc41f1c9646641d18f7f1c921b9c08487311c62122c66554038446085c2b652a9868a4fd41a88e3502f64aa49c241a79c76069c11dc28d047550069ed8e30a7ff03f408a53f58146029c9fa53fd836a099c12653fb84ce08fa9fccc7f04a54fde05280a127eb38d49d68d54a7e7028496b53f1843239329f7c55d03e54fb613382b4a7d7062c07b8112a7d3083471b538581464e129f3ce4d043238f29f2c1ff041238e43548e3c8e031c4438053b985ce38c29d6ce4d27724eb471c93e38436244a9dcd3b91c854eb617493aca7674ecc71c507b81fa030483d53e18752391a9efc3a91aa94f0624593c0a7bb156472653db85d238e29ecc58704a546660fd92e52331244e2ae8912a7ab05e4142927ea7a30ebc72042a7820e0eac724421380aa019c05383a1074e39047248041039e38f40dd93c924fe1b2437d93cf08720d3415482a70406082412a8e39042638da9e4c177021238c29dbd3c91c954bbe0338e4d074239040e78e3d03764edc71a80a700aa05ec93f93d083770a0414182871c7638e472781bb04364bba9e8d3b71c6a143c0bd83a11c8239340e78e3d014e1b249e7c34d03314f2624584831c624f1e0848e48a78b120c71893c3820e39221b4c48b06d14f0607e8e30a77f157472653bda76e391a9ddc21b1c994ee60828e3105d238e410d81111c9249d41d18e40a76f0ea41d38d55022239229dac3a11c814c6e032931a83fb07f41028e4d1c6e4b9c6aa53b3875235541d393af9c9204249d553ad820a38c29d5c2e91c614ea65d48ba70cb1084e1098686a74b4e8c6aa81091c920e9c9d053a387524e8620f8e46a73b02548ccc1ff1c6d332e2a3835d073515562aa8cca9c034e7470083a923314e761d083a51c3d3c6e2d782ad1e354e6e19783351411282e1978a0a976331cc63483e917614e66276840e9e7f4e6479f83e71c8d4e661f483e31c894e5e2c185eea72b149c8844303860634c29c8d3cd253e3e0a9c6c04301e92dae023862f16d54e0602580f4a6df0ab4157936ea6eb03d45b05361808e4d4a9afc36d071d3e16844820d1b9d1cae7c28d288977113c39584baa6bb031409e4231829608c25f3cbe722494d3e1d483a11c09481e8be82e71f853f3625785069e1f0064010838e998714d40928cc29e130ac41164e758b62481a260d23f0981339630a861f0ad119be6728f08897b39d47e6814d1e1d048622984bc823f047c090866ea5ff053473b52118c2a48425e1c645021e2f0c31f4dbd9b7a162c6e84bb3985e2ecc61a52dd83aa3aba92fc5af179d) (q (ReplayFast.packedGroup 6 0x3cb423884e9047e0ebc1d48ec522b2108c8ad83e508df2a4427b8a98847f118c27484eb08e211bc3178fa91c9208fc8ae8ffb212a112409f81a51fd22e540ed423f874a3d6409f801f018a08fc7ce9167073e4bbc17490d4847f0e94224841d034a393c8b68fe9047e0d4a7d4cec51d960e9420e8ec69e5b13c45a682db059204f41c08f2d074a0ebc7ac80d31d8e10747654f599ffa10748004f2d9ff6034c7624e4d838e0b7c7264f29862a0b7c7ac8e4d1e4f3c9c1d283af1e5210747964f59a12a393e1d283af212e107484d4e4d85a6274c4f04e4b8846107420a4e498302034a723c42b0b391ece4d587b281a73d6487380d29c17012492b4e0189ca14c2064c0b902c2032235cc6b91c020eac1d383a31bfd1ae635c8e4707620eb47054e47a31a0ecc6fd46b98d72463a722c4e3095214a25ccc6110c3e185c5cc4e4389ee3f72039c5af00e538fe71f812a9c832fe49144e3f8b621e1271ec39909ee48da71dc4f7066a4c4a71cc19d0d2d32be2d782af195e465271bc5bb181d0a7e25386390f721df43d79171052648ac28a829f2199153e1cc854e992b18a464a4e35895211e2719c4e30952306e14e88af08f12d1e2738c1a93db139c4f64b458b623caa545c63324891ae635c91ae94030e241c7804724291c9e50082f105ea2a2a1cdc39b168e16fc5a4439b8b7216ec5a241eb80c2013c9754011812e009c02d867b0d4a1c9c030804f030a03ec24592d3002207ac1cd4e3183f617c43e68c8f0b8a4b2a29ec5390a7a094a607cc0f0ba536be27484769aab01949a346678272259a0d6c1ad0ccd30ce619921e9a834c5c0894d218b521e124bdc4a1093625ea665c32d26e132be0ee81e10b5e4e9a63ac177115931c62ef86588e2b126c279924c86231f4438a87651a820c42624cdff07ca37f261bcd331f5130d661a89288067009c01880331b5d30d61c1893097ab012c13a41f3842e07ca5decbd525362ef2617c16f008605b2615d1cb23460ebc7144bf789c603b423c862108b2116c25c82dc97c741ac809814b1dcd2ea605c813e974f010c03e4b99801e0e7a5a5c4f518552a7e21c8433153d2c5e9bd89d4961b3e1410381ff1b752b9e2d4902a928b00841254913803a005c0ef48fb8b5a47d23b4c769162d1e563238b988ee316bc15785f68e630e1c8954729809200fc08b471d8b6209fa373cae709ee2c32372ccd516211b467138e2b0cb637ca35cce01075e383225fc3bf186e12fa187c235061d1ace15583588d3723ec0b546999a42044a338c61517bd19ae2d582470b45170e01185410492104e1ea86b6878f16a42d8812a86bf18a4657423b8b62413a109c5cd03fb109c2d141f5801a09a438e91e703ea0c342d385a9056e32b404041f583ea003488f821923ce09a48fe842319ca0c820fac00d23ce447c10b81f5022501de03b920083eb09a438e815b010206ee1e780918b520c32006c09101fa0034a0040c9898a04fa006c1bb1c8e106c72280c9001a390a064c1bb082500360dd8e47001a107c725400d8376391c064800d1aaa0eac72684211c92393c109828706c2019c9fb800d1aaa013c04892fd25f607d49e0839a83eb0a1c9fb800d1aaa013c228867b0a8631d496b8e36837739340fa855d034f1b940fc40c99c7a393406481a71c7215741af41a7801a35541038e3d03fa06ec71b85c31c7641c436f931f035a0a2403283c7034e391c71e80c9001a35540278429084610ac1728e4b1c8a393c71f823b25524ec22e1c1a71c8e38f4726800d1aaa2f8c9e841bb834e391c71e80c903fa06ea1e3c1a71c8e38f406481fd1c9a07ec10f82191c6e38e40ddc1bb0cf64aec7c1842b1c9d06ee0068d5527ea4f320d3ce3d083a032672181fd1c9a00346aa83c70192069c9e993e0834f069c15781bb1c8e00346aa83a51c821004224826b89c60e220d3c1fd078e39340068d55056a17b49f040c983fa390c1e38e4d001a35545d480c9034e0ad42f48969041a077471b41a7801a35549d4827127d10326721800d1aaa4f840fe83c71c9a00346aa8ba9084217b420f841b1c9e0ad47258e45019200ac71b8271179e1612064c2550bda032471c826b1c6e4fec71d858b0f290326064867b267e069a064c36101920e6c394931f034f07c488f81a6819300346aa848b1c6203248a78e3484d709545d48f8303521b7c98f858504762f3c1358e3a878f39340068d5503f6087c10c8e371c7200ac1e38e4f1f061b9c95d87310cf6453c71a83a91c8e107c20d8e4b1c8a30bc9e28c70878f00342e18d5483fb00346aa81fd1c720f1c72185471c9e170e21093e0878f0f1c209c41d1c8d0f1e0068d550a860ebc4ff8e40842705ec0c28e35020e38c20fec5431c9a08640fe8b4b1c8d07f62a1835f03eb390c0ddd3df001b39340fe8e310826003472781bb0856390a0ddc00d1c9e07d472393ad1c6a084c2138e44801b003472181f51c8e170c1e3400d83ea391c0068e3d03764fd49d68e3503fa38c40bb8051069a10a4725850f0d321b44364867124fe311403282031c76447c71c400d83fa38c43358e4f012a38dc0068e4312264f6a006c1f51c8e0e542e193e5001919ae0fa8e47275a38d421584271c86084c72241f583ea466471e41f5883a07d2209c21b27b507d60dd93f70842393c0fe8e31275a38d420f8e4b02ee) (ReplayFast.packedGroup 6 0x14a24b0c62f15a235124afc65b22f10a4e74989611ce6257a06fc04106d6037c4ff838f26a6040408480fd01820a7423c865125dd037e4ff86a900824d4c1b5838f0846017c0f791e901be0c2497740dfa3d2036c02c829301be43c408a83431d31339e01f92bc99bb468c8dc83a1239501c60388440999b0a04143912298df01840338e6c986f46bc2e8914897bb18a456c4071a70e01c25dbc06500c2019c7584b67a3d211f2592c06318dd2c26584848b090a45a2584d16b090e460257bc0db08f52bce1a4834d1f192a96324862308bf117c5524ac7833e139c0b64aa588ba008a54eca9d12ae0bdc5404a9d85f60be448f4a97813602be01780ae95273ec47e18e5d1eb63c1c7e481231f79128e6998c371cae0fa47dc42ef8932128c49c40bd817a0bba51ac20d229d28c633584270d2127be8f3822493b72cac27b8afc8dfb1bf40ba817d1eb91bf68218f5083071bf46c681771ae105fe0bf817d02ee060c7e8417f93b605d40bf8f5e93b74b6c7a742a580c60a924eac51d089126ae0ea82de86330c649ae450da35244742c591968a1714342859074934b01440298f868a17142c57b499185d23e8a4c6c03d268514362868af6930f035c0b548f3969a0cf2471c03f039923667e388b385d2440a3b7c4db0a0a1352057c0af029a1dba443c88702d505160b5817309c20512443cf89250d2216032828125f9217624184851f311e9620a9139081d0ed624b92270e660ed23bdc7750a251d6691f874c8e6f39e4970930681eb007c00d80f48e630494227935526c51b6e0268b808d4f284434e8125065e475a34ec33517b9197604b8ccc8c0f39045b3458d934a26422c4cb351e7623ca2b8c9f505ea2d021c0c6150c1a0e02246c2f513e9118e06080fc876f18541c0c61b0c424fe2149c2cb00b2188406d8bb7052611ea18ec13d09ad0a7e32b859c85270b3402c804b0082406a062c0c50285016633180588267114c099412d866a4dc2069c3350cc10166211841d085610a401282c70382187c2d28059072a124c25680d3087e0af41498b3f053e04b454b429f853e2b1a149c423083a10ac2148025058e070430f85a500b20e5424984ad01a610fc31084e91eb211f418e838105262d221c0c42b08520af41ca812d15fd0c761bf8439076a1cdc3bd8513053f13cc57f40d3895a1b6c58d4059895a12ac596402588460e7c21584ad0956124c30f86150c361884317839501b6009402c859d1c9216ac04885a50cae2364979831d08fa27bc162837f087e034c14f8b35131a2a9447191df1e190a7e14f845309e61d64246429f9612261c54b88d508723c32069c0d3053e15c457e429f85ea2752099c4fd0919016601284ab095a036c02c829f092604cc15e839508a6189c27e848d0eb61d843b287a50fae19742c491e2853f124c0998aef0852107421184f524d62b1c57e8a930527186c31786a682670e7c2a1813315e6217442f84f524d60a7a099c39501a7114c27e80d280b30e7c2a18493072a01644438b07110a2ccc22984f3091a1d6c3b0875d0eca1f5c3bc939326e230b45af8513052605fc053843919cd0166596842915fe10ac249839509e601643108133087e2ab41b2c7311d2904ce27982bd0c420e5402c812d04a62edc3988aac825b114c279848d0eb61d943d291e50b12163489940d588a613cc069c48d0ec222ca02cc45307263372012c423085212ac01286db161500962568423083a10ac1cf842901b6181c2498b251c92276c8b8842308521b6c24984ad083a10ac06d8607073e2c9472489db0c420e54012912b0e620dfc5db80231f3a094c62580ab01820e043d7863905261edc39b83b5076e10ec02c8fef202e162c19a8a3080b3013c031939f257204cc096830b1e41009636d8e4901b612ac2498a3504a61b6c7248a9d092612ac51a8c4b1f5202bc310846306860d940698ffb11b209844d582cf1d2a009406a869d00b204b6096868486cb05fc0ba8365020e414a46cd30b11b2020254ecf471e422a747a14ffb9dd63bcc54e8eb69f533fbc80b901f153b162c2198a9c946b0b1416689ab04c204ac09f926f2461276e36d862116463ea451a8731154210cc7ee91c30b1644bc126826113b528d65918bb71f3a094c51a833522ea162c88a4fa98c4247442198aa10e622edc7ce8a35066a4622592c42308521b6c1cf842b083a3ea47fd8b23164a10e42dc91d09ff7108c21486db0c420e547fd912b06fe2c642b8c4390ae13fee36d8a9f24553ea636d861f0c2a186c310862f08c616742d580910b4a195c54f92f308fa3d1c18b831d261645ec80f8ef302fe034a303c4230852181a7cecbb70685036e06d80eb0045181e36d84ab0c0e2c2a7acc4e908e603ac073841121a6103a71fcd211c7d22f624b88bc88130f4420442598136096239fc4db0e7d3cce2d39290952300745484e3589c638d25ccc60917313cb62d8900c9e5309a415a489f84da227a793c4e91e65393e15792be825b05240964e4d8b5e465236dc4dd0db505660ac8ba89c93169c9804def80c24b22648c5a720cd2a662d791fe9523005c84f47818c561e02238c4df192111be1b5837508f908fe4ce84e909d611c411f8deb08de37b41d08df11bee11240d285ed06a511be2118def083a37c41f1846e847f11c479384e909d611c479484631c9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7bc0768bc50c4248e406a82c902fa0b7c924835303e2025402c927908fa4c3c26e814306aa041c19a84dd0a0e1374694830b047e13f427a8125119901660be8bc50c2a49a41a981f1054a187c02c85850b06178c2b9405983de03b45e2862124720354164817d05be492402c801b1e4e11bc14984dd06a60d540a1850703e202540838693066a0c2c69484b7047d0c2e7ed82e91ea50a965e2861524d20b24310817d01da0b7c92481d91356008c79382a508de0dcc27585611fd2161418545618cae187c16f846307820c54723838126390f0604a92b302250c2e92480ed178a0b240be82df03b2008c152846f09d613740a183732116188479389ab03de124c91c80d50c2a49a47f4835306aa11242838c5503e209bc1e08107152610ac1ce856106160ba486145619fc60bb480242a5978a188407682c905be26ac0f7849301aa1854934861f0c36492431782a50796484c334925d0cde31541378271012a167c34285610d1204f41a886a7061636741038fe286170c2c93086b58736462a353d0c3040e3772344c0ed05be19bc5e282c9012a420a342c0ed09d64d622b0c0ed05be18bc5e286210c36185430f926903de26ac152866924ba0b240be81d900463c9c3378271012a48e484184930316498c2b089568cdf18bc5e286210c36185430f926903de03b416f89ab054a19a41e59213059205f40ec8493247249241ac819d25ca1f3431080231e4e0c5430f866f0b560f642ce466f8c42008c7938381263a2d9c93c831d0cde255a334c0ed05be26ac3178bc50c42186c30a861f24d20a940ec9249068619a2337c9491252250c49d8433266119a631783cb1fd2173421383c106a5158631c87b90efa2524342851909ea2a7a1e5c61f0c2a186c31081bf0add0a962c285830b924d2a0f7c0ed05be2f14310847b009a422c23c84e90cae492435a82c916b648e406a861524d205f4317927903de0a942248669079626ac2b043cb8892013430f86150c3618840e685670d1201340e68627057a0ca4231811719ce088446c83cb1906127c4c1466985be188430a82c90cae013484582a5089249e430f861b0ac226ac2b3866f0d1219a4350c21526fd19a62b481f90d4202541ac81050cd11a86933811a8d130d4c10f821d0e5919be30f8615252e087c906856f0b9919a625388d88acf4bcc2d145618cae01340ef85850ac20f0494b45618ac20d4c04a872c8ac30e042b0809506a2046a2b0d44b04f50a9602682a503be0d0c7f442a58562253c526901a83df0b7c1649279009a422c0a1861f0c2a186c3108b2d03de0a9422484bd86862e52152c9ab1bd20b240a18b2d155a23ac58d89950866049466041ef809a077c0f78aa11256230c09282a5097a16145598439204112f6a25856683df10cc4758b1b12ae04940f782a5a6d215820f7d01320420efc2c285831c922cfa06ac6c3178a18549349249148203b416f84bd178a0a940f792490c4203b4895847b092611f426e8a2d059219a450980d5097119a6219866881ab18e43d887650c3e188406a91e5072a0eec1be4669945a4cc451444bda4922f1430a92691482492425e45fd8bfa1996743934f1c2117f6711919d074a46ca152d249178a185493482a51481159e15785af0ee2098413d89cd0b0515862249275055e16bc13d84211c624d2c2c142a5a49203b415289ab097b0bec48a42a581da0b7c02681ef178a0b240be802301da0b7c026837f178a1854934862124923c9c50b829312de290421988b10c4e3c32149c0ed09d6329c0ce8173188635020f7d249146d05f61638bc48247044493a847e81bf462c8bb858b222d031e6858983093225f2055cac113d502a625e866e80a3195c9ac914a801315842b280df27c6339c334805d042e07bc09180230846107421480510ca618bc31686550b3a103c15d9317028e119c13c84b1259604d4004405188521594334821708460c2420e805d03de048c01181fb0ac2159c06f93e3131a031c1498051028e00244e9863f0961002601180ab14da199456891a322ae408c8e591d923aa471c0548287096e06041f1800880a3008c2b284230612031c2b08567083a037c9f182bb260a09542d8840f20f613a431f8ad10962455c7e3902323964764028817d05490a4e56382bb260a139439e41238cd207bc10b805d0ac2159406f93e319ce1074211842900460c2420880ab0f86042c0888a6d0cca048c06386310ca634cc2ce827f15a21bcc5f68c7705a60a4a091c111021610a4211841d0bfa048a332d1e915ed17f60888a6d02161074211841115a2068c0cf876f06820b7c60085fd116e119479f858c8bfb402c79c85fd1d8a1a9c3d945fd829a1a748b04123824640242fe91431e6a3b5485282d3152d048e77c902323963d2c0a68bff0d121a8409186652169048e09191d48f8719a4211830903de01740118429083a037c9f187c30202042414e8c43018229b4297847b25de2b445f68d231a8634045e68d31024630e23e1c41d01be108c3348217061207bc02e84290ac2159c9f18ce70f86043c4c68a6d0a5e25823e1c1ef083a108c1848429022a274c3e149e193920e0c4dd44bd897a053c0a48e608f87045424985670c7e12c429684db05be0d6421f87c50eaa10443d9858d0f8622da4e9c62f00b247a4977485393a6214c4f04d338caa) (ReplayFast.packedGroup 6 0x115c74491ee9e0710cc4df4a8d951a10dc5654b6f96de46d411d4efb967a42ac59b4e6181820b6a637c985216628a262bc39f06ea11da1b2c62106c912ae25589cc8ee70b143b941958c9606523a2c6490e89065e05381968d0b191c342488589ce22124b8c4e112e119a62758668946b00ac51a4a91803e2a425eec06318dd189e3138bdc862f0c5c1c04bab88b23c9a576c09f18ad2afe05293d493fb028496f419782f6065a4c1ce6113f9031e0638aec8de30e0c668912515c90fe6923923503aa0aac1c086f0876f0fe41db83f9246a075494c898313da2eac55f498387f2075494c89829d330df4309856e9d0f469c8de83a51c592e968b68df7074a458243fc25310fd2a4e2ae821b12cf0df420d86b88cbf187c30a862106fa109c2b945f58c36491a1fcc3f90aee197c3c482b10dde25dc01084bd058a2d344b385c902b217c42fa897388be0f5c20f84d08cbf197c92489828cbf197c549897287d7111c2d683ea92e7498425286270f7e4ccc4b9465f9d0e498224ec63117aa197c13a43f9893a1e244bb801f07f249b40d18d0d01fa198c08c821d14660d0a1fcc49d004a0fe455f449d87f2127454989839306498255fcabf24c1127624e926087f33a640129261174a0fe455e4e99a4c23a647434bab8c4e19d43e89261233e2eac9124e9f81da43ec91c4e999526260a743c2f923c13a0e20682e281c3038425c82de96a30b14318827517aa075c5a84365858e03841b2497385f225ca4bbce9512ed1cf60ce873c9ce71a642768e728d33067434c4bab866a2eaa739c19d00fe30924bbd2ab003a25da630c26f00fd1dce3b98b4c9767068c971478983ae318208dc1a302351276595849d15f91c4e3c48712816302c45d94c018b5e30047274a9f858a2a7c5a64cc391ba262c5948b0b19862c9a731cf0b1cc64bfc7e74e6d943e2b544bf90b314b51b9e37384f526690c3e4c78a3b061e2cda730c2f51d3d016651982c500b139061588e31845a44fc1154baf863203be5d782da81bb03bc0eb81d101b937a6053867281df487c16f80ef1d2936b62fa920d0ad9037674a80dd05b525ce6d689729b1b0d046c64dad94060c3c52e4d8d858a28cc910831e9afb3c6c0ea82ad24f935c600f92aa9a83300413c4d3392ea29f41878a089a470d043364d0b89b60c72660c49f094a2ae2516c63117be039430d8a2c876f18c40ea92351e360edc90f4c7f87062aaa624c99315ae28fe69c8a3e98770114024817298730aac98c4c298a5a0434294492f83462e3a177c2ef125d300618a827a97ef4b9408b4ac9a4ba10843b84591954e25e455485bf0a6a2b242c88235142d243e1df890e97d7113427b8e8317e21c8406593ea978b136c32c4b678bde195c2684b4795f22c9c6088ad28e271c4c58541c383861682584c03d00bd02e618e80b909ad17de0c7888e88ff2b1c011438789a2195431140f38ca617da070c0f301c1036e274838708f211dc1c280da870f13a422c91e901b60e1c23f41e184f2078413d4145802e01d40a24af78cae148c2f74ac7a62211e21f5d21707d517c632b85f09583041c2964aa18172050a070c0e100452a7e3d5921e87f3068c1fc4a9782720b1499b4311866a486427a8125062128b61648a2c952712ac5fb46958652062c34a4a4d888e3802516c19f05c6418c47d93172105284e03c84ed02dd27b6155926c93a70be452c49cd83422d1c4f6499189ce067c0b692870229260e17c8d7c92fb0e241be496f89ca3d020f0c04503c1245663f8250832b01cc0ca48e3809a47a20cac62f09d6065202cc8bb24450096076805900491b1e32b827e87d302d42d243e38d8e41341f183e91ac523361108698917704fc5d4891316a122c67988f3709163c0a450c21f0be522762998ae6913316c45e74885895e30ea43fc5b100f209f23e1c1d505560b7c6a9822c8f73469c8cb84b7201504ee1c2838702751a0e12386830cd51ed63da831b25691ed62d483d5085a16820d8c8371852187426f83d5082606c426a45c388be4a0c011413b871a4ad409d85c28ee703644bb476f83a212e429f8aa48e970694971474589be209239ec135130d1cd645087730486117a37cc3851b5d050618d814081bb03bc06e46c79892357a349c3a521c11a260158c748d0b16a4337c4e512d119a607886c70c4211e22b0c34306a913e61068207210d066e19a8720832b1e5409540878336021c0ca447d89de1962237cb091f410fc607890fb261d0f2e31488ba87732fac7cc4333840636b2152c58505272a2c2c042818b5e25a2132c2e705ca3e1a119c4e30a5107be4c890da83132fac7cc82e51ef9047e5848f9e81f3092419240d58c9616ac44e891680b32f1416f82c9097226ac16f81d7178a1884793829301060d6c0f784ad0956124c0e380d503f6016443f8881165a2ab457f899511d610cc035800d01f20dfc23e84dd163604943da40f980d610cc1f887450e961cd437c83b904ca098c014914705020284119933b110a047c27c8333031a03e40c4417d8cae159a02cc66303dd00961528bc50c4203b416f8025047e11f2012c059054a07bc24980ed178a188491c861524d20b240be82df249218bc27584dd0286077c471801b008a00941e592130a0e49844d990271df638b48828f4d029a081c44c423f809a073202cd2490686)) (q (ReplayFast.packedGroup 6 0x87c0fd83450c620b3c936830515a212c43878711144e1bfc340800700f63e345c0838f003e0dbc07e811705ae15546244f8d9bba155c35c400785d63d6c10f926d096208845688a270afa075c31884490842107420d89770a761a84309837d0802001a584cb0905bd3d6e17585848d4f156c2dbc00f00450dc6353843c85d70d141b88da505d618fc30a921f05b6012469692130b9a19147a1810d11c20d649be8e7d0b6e3d6c9af93fd08793d6e2fe842327da10f22dbc0490b9a0b3c7ad92210b6d3df610390ed075243f27adc2cf04ce16de50389ff071e0db42db86a7004e2f8a503c5fd08461a9c5038e5a8d4f081c35391070b1643d27a8c207220d39f62248343056a1e4c734cf2d175136969728e7c8bb3083c106820720fd175615a852706b115462a88dc885d70bac26cc2df18660434519856085d73d44319924506e218c47a18f5b05d60d54470810724a20b6c07786210c36187c16482c7241a2bec30b8557051607640c582950c66491424985b50c42109c216802309b2197c1bf8da50bb210e42ea4da58dca1caa2ecc5d91cd2175230bd37d0c6615cc21186db0852104426c84ef0cb209c42d945519b860e846e242eb9ea218cc7ad83511eba0b5c1b893ed056a074c0ec82eb0aa24a2c3188623154a47ac8b242eb9eb60dc41a88f5d01b23d4416b82b503b2074c319879d1b4a185c1758a469b4b18cc31880231fce003c6d24f5d85b6118c0894f5b9ea218cc5a892449eb30e247a0840b26393d461b885809ba337e46c582ed1ba1371e6e38ea31d233a4410386938d260ebc1d490dc8d271a4c8744e9d9d420ebc74e4ea38052009c0064dc79b8e3d4475182e505d20e847cc4f519b060b9c6f84d619abe35941d08d609b8f356c6e4809d1b8d3cfe6ed8e2b0b16385a6e3cd771b1e37145928dcc9b7b36f46e34f1f83f208aa6b4c41d1e861e246b48449248a106c309860f0c2225dc79f837c86e33d0c1b84199813e06626e9cdd31c0e162c6fe4edf9d1a353a751cd4f05ce37aa748c3050e221a0402d865d01463b741d28ed29d1b0ebc1d28fb297c70c143888681229e19745f14de383062e4432880990331281e340871106091f0e025804d05bd0dc61b8921b03f60d141678789060a1c34387871106ce1bfc3408a070c8a18fc3e185cd0c261854308807b12ee487c16d810f2442378c72d843d0846432272dc65d1dea0ebc76b4a078f12486c0fd8e811ad2396c9228c330c261854308821f03aa17344bb82db06a601ec1ad92211bc61ae42119165175212cc50383b1076619747694a0787c6281c1e183ad1bf93a061108e7d9866043c16f4e5b8f12486c0fd83451ad2491461986130c22087c0ea85cd12ee01ec6ee8de3883a106c1be4ddd988a0d8c32e805b1b3700b476a4a3b947613626b4cb51043e330e51982df18a30d0c4704b5186b20d4c0868a1ba4a20d0a328cd5705d2356a1b8d21b13fe0e240fd8345059e1e241fc830500f60e3c386870f0e2200841b683670d9a1bfc340865106e2124c9228c330c1e087c11085cd24423cfc50d83ab0766197476e4a1b940e0e9c6b08de304b23752503ce251c2a162c6ec465187f2486c0fd86450c7e1734307861505b6043c1268f3f087a19742dbccd507523bd221ece1b1bba162c717437186e208841118f1f18650dc63c4838907f201ec90d81fb068a16dc32884df08020dc49228c330c2a087c10a85cd05b60d6462280ff0cba396c1748ea286e31e241c7836d06b600841c483f900f6486c4ff81fb0c6218ec1b88b5126ba10f22dbc789071e0db41ad838907c216dc201841f179e28ac9508a0718a2286a2dbc38907f21e2403d921b13fe07ec1a285b71866087c2e68c49988a197477883a91dbd311670f8de7188a38aa2dbc789071e0db41c483f900f61054327836f06b6007c010921b13fe07ec318863b06e22d449ae831d087b16dc16f810d02060d640fc8295087a19745f18a351d220ea47464be39d020ea473e443d87120f841a28183172210f447486e50a0e366c0a58d68887b10f40cc819108721e845f18c511b2d10f621e80991ac92e466b982e91b3d1e8621c87a08b6f1e241c7838926ba0db41fc807b243607ec10f82d706b2062c7a8850718923d642db8b9119853d665938b9188722e448874f5186c63d3e32e8c1f00193d366ae906e9e8f16cc03d841099ab47048d6858b2241303e57f84fd16350e162dc8c0e86cb0e141b246e599aa1b924bfc61f06f908d650f823512fd3d0e93684af186602545d94f3f880610045e7479b819649422eac5d50f362b2c88d8aee8dcb2bd427e86e49b4b18c42b9934b241a36923d0c7a10bb5330e16d8621057a13646618a369e77009464a8ae095b724d40f48ada9663125c5834acd892600949228c330c2a0b6c5828bb31343268481f8acc960b042c65847998f322ca256fcb31160a2fc456f4f3988722ca257dc421083a4d2a3ccc4390bb61e648f6937115f50fce224841d07e60df251dc42906f90ed61c183b4945328a45ec8a3a99972be46658a3a953301f454c4201866a4a12077c20101dd3cde17c84988beb17d479b4f0ba546073c13f44999e16298c52d849924c13cde31885af1356075415688fb01d2496a785c8d31d3e3c2a798cba906493c9e52d8a6319a2293a785d1e124c10d961b282da9e0f) (q (ReplayFast.packedGroup 6 0xdbe0028b0925ca001213acae107062ac212ccda51d022f0a002c0051e86068c7ae80cb000e0b6413a4005800e001431389a124c21ea45838ae1117a2cca002c259000a001c322863f1a5a185490f82db03a2032c470866f1e3d0bae349855084b3001417582591e8649b40d18f9884b30bac16f800706de30cc12c440b86a24b8a12cc259167d0dbe003879285d709640038b3f05d600140fd8345059e001c12c83050e221a0438786ff043e49b44d081d503ae35a49228a8b06a618542e6807b06520b6c62280cb0cba2b7c79c8ef085d7001410f926d16a212c213ad261160e2b842268f3a847348f408b4005800a0b3c11c8275243e0b7c5d982c70b0a095c2aa42d9957a2cc45704275800a08e42c282a125c508e61498644836f23c45708a490e622c8a002c00505be06dc002921f058e185424980070c7e07c4586926112b506de2c2810d06b20a541aa8329000e12bc06582ea800b06dc3e1800502873c541c74005800a06dc1c48143096208e44b741438f3200160db87c3000e18c45c085810b0a0e241c786330a7612bc1f08021003e0d6c1b7836d03be095430b8f2d028609d430d82d711321e7457d840b114e094c7ac8005078210b41aa8107078a0b64347872b0dca4f5c25b8f391cde1e5c32f4275871e0db4257863304ea19047e6879127ae28aa0dbc663000e2cfc0db8799800e12bc31f861505b61e4e065810d11c20d64337c329052a0bae3cc8ade836f0bac2c285810c6612bc48986310cde192c92882c52446012408688e100b231640ef8fe706b2133c0db8e7d1e8e1324795466f86860ad41a942eb8b02161417586178c660764318864b24a20b1406c810d153e3f9c311835908ba47ac3c942eb85d6186c2a9cc5105b50bae2c285810f3a18cc0ec81d30c620bac2a98557076e0b6c3108afb0c2e4a5a32fce211b2e12dc9eb461785b60b2431084af0c6204f430b43c181fa0f021dbc63105ae036435342eb98a20b6c164865f004508f61688205044f438c1d290ea800f001c11e866f007e487c16f82c701d2017c1db82eb03f2089a175c03f05be03a4519805f021e040431b821711b23124568403f8c6e00fc04a8ce724da2b4425892e512ee007c88180fd05d23f1a11ec00705d6487c163866f047a0edc394c1f9045108f616780070c6e0bac16f921f058e19bc11e8257868a068c08680ff15a23f1c71490bf0e52455c12b82e92262447c881472986a207c48c182ed220508f616f80e9243e0b1c31b83450e5207c411e8b0d0aaa0e2403e8c351a1a418476b8e0506322c748054729a4da155211ed21f0c3618dc318855512de139411e466f84b2001a1facead1da2162c76c42eb800e18dc12c82eb03462b4425882a1076e075c0e88977003e03f47e382e903f2440a150c1a309622b4471483f50542244c07e87290ac73f1c34388b28543455c050820f068a09540e981f122060a0c15086ff2676307c7a582e901fe3f1a1fac1a3056a12c411c863103b209c45c58659071e0e24200836b0e590bae003825905d60edc0e883f502323c7c6608e2920f207ec1a2937d1df22c74621902287eb0bac0ea81d103ae001c1db8259047218dc3188f5d24420b5c1fa863504e90fd631b84b11eba03641db82590c6208e431a85cd0b6e17f487b85b307ea10f428683a519a90bae97180070c6e12c49368f5d05ae012406c82b50c6e12c49368259047218c40e9896f04e243dc93693fd04b2158c64683890b9a17f421182ea8ac70e2493682390c6248342fe84230b6e158c175c371186a143212cc6370afa0edc2c2400784b228cc624825905be03a4337810b00be043c08082eb000e2b44503c359042e2362337c25905d60b7c074921f058e001c33781a3021a2b445038229255607e41ce8d5d19c9281e85f8e29041a255a337c25905d63e3212cca0703ae07440ea825924da068c04a82111eba488416b8bb3068a068c7ae8509059e07ec182870f0d9a001c17581030cde0e6c2e6907d1f9638bc04f90588cdf068c7ae80d900f6008c0038239068a18c4167853b1f3a2ad41c4836b0cde13942b68403085a14b255ac6131eb610747d44259868a0b3c50381fb060a1c44340870f0dfe0bac0ea81d7000e2b442588cb100f62ad40858095169a46fc12c4ab589622b440fd8ab49f7b08441ce856d1abb10843964cb1996235727d4c53b0ada109c1be4f9d8b6e15ba12ccef9226209648ab4d5d85d6155255ace290cba3be2503c00705d6281c97281a315a212c47148f9d06a24fb433680ef156a2902503d2e51aba3ea49368bb327fa4df400382b5191a08e41a28631059e09c44b790f7071217f4211842b140d3ea617592e50aa9357617580071aba49b456884b11c523e768ab820f12ad357600382eb04724df4906855517663d749fe82d70092036415a896f071208e41a28631059e074c13890f71aba3d6e2fe84230ac6281e503843c9abb16dc2fe4b8b95a212c4549d1a31c520ebc8e5841d1ab90fe620e8572800f3d6c003878912ee0b7c90f861f0c4228cc175857d171649b456884b106b2042c11292cb07f2265496a8e9287f30fe41c48a929717001c175857d1eb61e244bb82df0196487c10c8f9903462b441ce865f06fe2e2c56c4f9984463e36519855518930d0c686455589624b8a003c2eb1eb615f40ea822103ae) (ReplayFast.packedGroup 6 0x68c07f804915922b442b140fba5c600141ac937d06aa1a5c07d8103037e177c21585b50c62001c7b681cd09260ca40248345059e17f49af8a4712d2146c1029277000506fe318800506b203ec0038697039a012457b852d085206fa0e6c5eb21ee106c52340fb820612c40028359000e34b4646863f0c2618dc9be8697244201241a282cf039a2ea40e981bf084610ac2148b6680073df45f183050006009c38586a5200e397407d8ee283a72ea425985e5083e1074222841b267a074c1c5835b03b208166e782e91b1107660ec8207060a1c44340865d05d239720eccbb71d4e441481c90f52186441c04b817b0b160f2414683bc83a7074c21e8dcf15b638147088e2f07060aa20e9c1d3040e30d428691932352151c4ac41d3a1ca0e9487641cd800a0d5434b922105ae45920dfc1430bf9001e002800725ce061616f803d02161bbc02f4007800a001c68882b10aee15ec2588239030a487c1639366830b001400386ef01fe0b5c06c878903aa01ec910821503a215ec68884b115a2289c2bb82b10b9e0d1431881bf02b212e41eb8635093a16dc11386b9039a178420f8de71b0a383470b8e2b1bb6389c0c28296837f001400382d703aa2e549109164807f10041c44007800a18c4003803f243e0b7c310861b0c2a032c07481d324da0d4c56884b1037e0c5c16c8e4f00f63a4c47e88f711f223d20e9c03f000a0b7c074921f058e4aac30f8615000e178c0f88301073a160a0dcc28d00b100fe003803f24da12c411c8049000a001c01f926d09622b4451383590f3a06e40a192d501fe0b641a281d30d72108c2088c351f5a0ba487141d38b9e107411381cd05d236120e6c2d1050608140138d9a83730b5c06c80490c62074c2d787ab0b061724383853b0d4e09841fa8572807f001c01f8b4d05b60b241e08d0d033312c411c403f800a0abc06c92210bd2001c07e803f03320d44336813c833304640e684b0807f001c00285e30bda48341578049028606e42f48423148e25a49be8395019648842e78345007e068c1a8810d15a210a436881d9047d00fe5db81190962142426d819900a607640c1803f07c608f46ac8da7013a19ca11ec03f0306014c5db82e91bd2360a0ecc411040e0ba4251892b12461244492419988221bf40cc8dbd1b3e356c6c783e3118106662088e9d047a025c0cc86cd0da64cec3a7865d03b20bec0a588f11196230c46d8383077e437a11fd0e3075e43e211ed031075e40da0eccfe118c611020dcc005055e01240a180d9241a4df42f685e30bd2001c35c84b111c2040c0dc81cda5424c9c4b441b985d6142499e8351055e48841a28def0372060c6b0803f00b2368a0dcc2eb05d23b7a02cc099254d00fe14482911bbd001e26c80071e8600fc56681b906b20d4c1948a1b01960124086868705b224d449e8bf11299001e01f8acd000a001c02c41b9800a15d41a282cf055e17a42f185ed26fa32344899221047a494416d81cd0782185411f801b06aa49141cf8107027a18dc17581b91b8e3f3423881d8847b0014157803f159a15d402481df028600841cf82af0092077c01089130aea32342f685e90d720bac31d88e115b608f4945863112d2382c2638460847b18a4157804903be008406589130c62291c2258e0a807f00142ba8637007e124c922879d0c2a0b6c024823d06b203fc14781df028647dc96a8021073e09ea154c547154d09ee24985cf068a0b3c35c85e1083609ec264828304060c1438786ff05520ba4050809b1aad132624982d120da374a13dc4931b7a09ec1d58ccd05a10a3e24992450c2a0b6c1ac80ff0c6e173c1a282cf04aa16bc3d5870707ea09842158407051e124c1748f8e880f101c6e483a71b89101e1d583b321d108f624992450c2a0b6c0248575055e17b40ef814300420e7c35c403f800a00fc922879d0c2a0b6c024805925c6077c0a191f7004208f216cc2d90406081c6f342d99b96083c865423da48a185416d80ff0aea0e7c264835325aa289c31b85cf068a18c416786b90bc22f9411383432446106c0648f3f080e08f4050828305b1089e1138dca899317b435c42a385460ba41728f9e8547304c86b4059a48a185416d879d0c6e173c1a282cf04aa0abc34b85af1fd21eac07f870700b2227c1fa8261085610b41fe8407051f0a0c101828f0545101e6f38f932292455475f820700210ff66e590eb075243e21fac6110c26111420e897c80b335047349164807f0164928803f252d0816050820506df0aa49e5805a84f736f413d80a1041e0b66154828f8e020c1213dd0c5074a431a01fc0050aea001c02c81cd00360e7c022823f24a246fc3ce8913068a0b3c2f485e30bda0f041aa8107027a00fa0ecc2e905ca3e5c6bd8207186900fe31b82eb0372371c7e6842508e200fc1f18dd10b7e2a9a0dcc28905220a3c88c4059800a18ec00386310092043416b88e103be0d640dc85e90686192c795922300b21324311403f9d22009c01683f4800f0014157869703a607642d78fe9021a4aac16d86210c36187c18b925f18023d6413d840707fa049c1304005800a001c12c803f05b249b404a921f05be1aa4231803d021e017c11188d8807f001412c8007134212c41b78551007e0b7c080810b140d00fe003800504b20dbc01f8b3e8aa34b94584436f800a0dbc11082231add)))) (q (q (ReplayFast.packedGroup 6 0x18c4002864700b2000c07d921f14660b7c31086150c3e0b1c080810b131a1bbc12c810f02b206440c083d90acd060632b8359171e15f410b81808323000c02c80fb05be487c085819108460d64111821724210646001815900b203ec16f8631243e187c00286470c2a043c12c8a330216040431085670cae0d641118217171e060656888d882b3016407d82df0006042c35940fb81f6000a05ac3d312ed02c6210914d12ed000e02c8003146612f40018a33252e01643c48003243e3a541638005016a02c411440b5800a01643c48003243e187c16482c714660aac12580b51d2a06442be81811766056435c84230aae16920c8c003186606060018cc2816b0e248da86b680230ba46c1400380b2001400185a70562253c68882b10f1215ec258823901b202d4799400380b207443c480050022000c1158977016314fc0fc85cb073a0f642b4914d0c2625f2001c01100b21e240028003016206040d18ad112ee05643968fbd13fe2a4a0c0c0b125c50506210841b07d102c602c8003042200440e8878903f6001425893790d0a3d741c480d9020625dc05a8345016217f4211842908560a7c29640b1816a4df420e89d50a4610841ec8e870b862ea42d281bf18aa0c1c0a08dcf1c22362470d8e2f1b3a151c0584141874a41a48088b1d1dc5000e0028f4300b21e24008897702b2191431f861505b6040c470810d06b6184490d863704224df40ea81d103f6161c1a282cf03020e249af89ff07c216a48a6900d0d6e10b40a08003060a1c3438783670d9a0f145c88de31c32143c70a41818b0e17f4211842b060a1694386870f0e2230f41b386cd0d02396c5c883e30ca2060c04c83c50322052c6ca4159889210848a6401180b207443c480050c8e087c93680110afa12c40ac8239076e25dc2e5914d07121ae20acc059043e49b4008857d0f12001422489770b964532008c059043e49b410a81d503a21e240fd80050b0e0d1416786371ad20d641a9807b12ee007c1ad80fd03b208e40c086db07124d7c1f085a9201a141c0ac81cd080e0c143868367078a00441d98b9c8023470c70a8ee71f7200448d541cd87fa07c40e68d991c1a359c6f38d851c4e026c1418b24839b0ea40e641f1a2a6387c7df91af203a472414183631649060629f835b00f618dc2c3834503e21ae421184290856169461e8bdd040a014c11e83b3075a36447038e031bc20604940423d860a1c3438883670d0208f41f183c51c2908f632e83b11da508161028dc907624382102c3b3075a370a0f8c6370d7210ac182870f0e221bfc3408ddc83b3016410f8b5083a70f641be40598aa201620e6c2e91f6906668ef8ab315c6271459a405980b200142d38647068a18c411e819901d208140ec921f146629dc0e992e306aa188430a861f058e2ebc25881f10ace4aac342807b161a0db40e6420580b208f40cc80d901d200142d38ac90b8e081213dc5a70bde090620d859c847b001431880590f2a169c11e921f05be28cc30f82c9058e03a495582410346171c2ce914d04af0f7427742418b4e1a5c1ac85e3049608fa11ec241047a4de411c804901b2095c2c185a70b8a4cb472442578b4e0abc2f182048483169c120921f05be28cc619861f058e04341ac86970bc6092c2cf42418b4e08f412b810d248a18442e3859f0b3a311c12042578b4e0b6c928861f0b8e16742cf8241883631542f9423d8b4e0d647ae86970bc6012406c8205a3ee08fa02cc059000a0d14167921f05be28cc16380e9040a08f412b81f1161a15543428d0d071201f461a8baf037d08f62c2820580b2487c30a863f0b02016490f86150c7e0b1c30f8a33000a081421185570b3a1694113c5ab0495081602c921f058e07c430a861f000a172c2b940bb83fe373202cc0590176089c5a6810d0c8a0a8205dc227000a2d3402480d9016a02ec2118c4703bf10ac2d240bb8176089c0028b4d0092036405a8059058a191c3188c47064a4b8c5d484b10826136c1c486590b5617542fe40bb844e00145a6804901b202d402c8d2d188e08142d581df00420e7c02c8227000a3d0c05d42058426167a05dcb4d058a18c4623832517521d141c484490bf9016611382c5000a191c2c383450c620b3c2c285810c6e150c29c8633169a311c9228623009202ec5ea866d064a0a74120813f0f3a06c47a1810d040a12cc2678083089216942158bb705d608f46b08da303ce09ec02c8c3483cf380c8938e0e80b34cf40bd81e705d201642878d8284f7353c6fd83691bf908f61758e91004e00b41748e52844f1584113823d0541098611f8869042508fe05a859e847b191431f86150aa5089e2b09297000a31542c28227021a0a4a113c2db241a187c113828b0b4a4d342c042278b56167c2e58580840b14e42d587ab06f2168a0e9c7711c9a1a8c14041859b6e42e41d490ae800f012c1c74005800a001c0c280fb812a2c141a98b4d0685001e00380050c62066407d80e9243e1854163863f03a63c240ecd21f058e066430a863f059e095a0e9c61b068a1a5c377835525c607c418c84b100f62c3447d8389039b30d40dfd06120163b5c58e8e0481f70014003819901f60ac40e88f1f05621bbc0e882d7248e012406c84bd0972488c1ce85c902b236b42f8897283330b6c30a863f1eba068c0cc40fb800a001c07d810d0c8a) (q (ReplayFast.packedGroup 6 0x49140e882210712074c6768b7d0762337a0e9c28b0712000c3e281d30eaa3c9a145c63106d203142d941d38f7e47b43d1878b0c9a1c6c30a8003273632140e987691df60c3c487859083a71844309836303a625da12bc0b900064e6c0418e9f0c4e1efc8f6825714822d045408b531675095e17c8a7f250a29ea05cc0830172075e2578a608173000c9cd80831d3e189c05c8f3701d902e63c480831d3e02e40e880c502fb189c12b81d724c20a2a05cc53901063a7c313878905be487c06580b902fa095e50f88c719722b120bec6270f8a1d540be81d7892e129457f417da4c2335c58d40c78736284464240c592ee117c00f83088173191c3108615059205f2041c003067a03140638257010602e47888a690b5a124c3078615179e0b6c90f84df019646fc9cd82350f8a19343aa871b1cda325466b8502817303140638257052e000c9cd8789010602e453085cd067a075c0e891bf057a08d4154864d08721c6c73684a1230a493427a876883af4e6c19e863105be487c06580d90c42186c30a82c70616245411a82a90f8a19343d184390eaa1c6c33b85d31cda1da42508cd6817303140638257052e000c9cd808324361734249833d055e07440eb91bf057a02e2157c0c5018e095c14b80032736020c90d85cd09260cf431882df243e036407486210c361854163830b122a02e61548439017208d63148ca5046a2b5205cc7132499020e0638257018a000c19e8389010646fc05c8f1114c211242e6939b052e0c64154864d0e3639b44e282ae8173000c063939b05b229a430a82db021e184c2bd8493010603141c48257067a02e420e8ba481734e6c1c4833d017203bc66f8ce9075e2df205cc159084610ac05c865707f90b6612b8083237e0314001833d08924e6c16c85cd052e0aa418c87c50f7e1d548f68f27250a332a18cc629151a33a2077c7c50c9a1d5438d8e6d0de20aba041c0c7018a095c001833d0c620b7c90f80e90c42186c30a8083122a29a422480ef14c217349cd8297055210e484d91791d96444412d897a81df031c90f861514d21124001861b05be03141c48257067a18c408782d901de4e6c18c81590c3e18842118a3b073d0b6690d80c684af095c14fc38b01c3191c16f921f01d2188430a861f01c1095e16c825704ea03141c480210a7e0d8c1dc83c1018e3c4422480c50712000c19e85070d720884321861505b6461c8b0810b0a160a7a1dcc0c71866095e12b82d987a607440eb92aa84af09d40628389000618c4010853f04ae0b641b183b887830f7422e837c8773112419e81590212088467383c107710b66001833d04ea006c0638631018a095c29f801f0926191c16f921f0196188430a817d0a0e486c16c86290e4633c216cc7c50f7e1d548f68b47250a0b621e9c2df243e036407482c70045095e29f80211922095c3ca427580064e6a076ca41167e0b0c1e940c7818e075c0e880c507d203b413a82bd88124aaa13ac627051503b606381d1057a09441f480031422031419e838901da2b448af827522250af606381d703a20af406383f503ae074464883d912ed0fd600180c7018a189c0eb81d1067a0fa450883f505ae0944203843d05b60364208443d8c4e0b242084407871211248ef915d222209d613a841304690fd600183e91422031c062833d07160e2422480ed03321cec8bc43e9800603141f4438b83ae074405a81b7057b14fc95541b784961ada063c0ed243e0b1c30f8615057a186c31082df01d2036400180c5067a189c1fa8a11080e09441c580c706160f4c0db40c78712020c20990951d8a457c063910c88270e0c55644078c4e03a406c840688230c2c14540c784b6031a203c17d05150fd600183e993a6498218ecd39167d05f6318817d07ba25da0bec17d06390f4e5208c8313290e2e1c5898081db031425840e18c6202d42d48566818b000c19e80ed25320b6c0e886210c2a0b241e99269142203845d583e9285e03141fa43fd914217ba1fac9b30a0e33c48018f2f1d9a053446a86dd11b50fa626e83d706390f4e0018f368793339c90843c1a40e0ef61d09160876f45cc889858b23090e2e5708c8314450de6323882486d319245e24367a2f237cc1d4916884b309646f940898c8e022209fc13f266d0d966f983a522d10d8e12580fa863316cc23e4317959e12ec588430b8812008a184c3dd1a150c161e986b6860314fc2d242ef9d12134a16ccad719ae2c6216bc9991692292c69c8ae284ef09dc13f85ab27f10b461d091a8855f285c5548d3912f10aa651b8b291862262a14bc29713250a8663f8ad6853f2b2c1c18aa2853b2b541c18aa8852f2b5c51f8b3c851f2b0c462812506150a2e4758b1b19722902144c2ef126d06de99181b6850708b42ae822485030e242fe4259a2f20ebc8af4143809a050a11ec4b71c3508e683a83a920d108a63968bdb03e108167a6913a82b308140ac83a5075e459a102d15d1bd60ea48ac4181830236220f8cc2b03e20ec41d68e2283e338141d9919c83bf179c87b4191886a249a001c1df0322000c16f80952599077e072800283b303c41b241cd837e0e245eb80f10cd2238c23c41bf89d613b41c44191800606740728f5c83033f0c1d78fb082b337b41d08df08007009400140fb8846077a02cc2e91a9e3a348608d7e800b108c18486a68007) (ReplayFast.packedGroup 6 0x2d2049c003000a109c03e8f3714220cf40018bdf25ba0b1c79b8eaf01ca004c3188093016a06fc638813f045617240fc40b587e203b48b040938bba02c40df865880fb001475780930892073403e40938126000c00280e525ba2f7c19e8427002618c406281bf0cb216cc05a813fa62e414205ac5cb0169031630f862106fa0372049c0051d5e000c96e8bdf067a109c00986310afa024c0df86590b9616ca049c00307e2024a05cc53f192102d615b8e308163178411081588127112404983c90501024e19e822101074e6c0ac407d8d720884093400f866a0cbc5024005801e001403e8773246a000c00f82c5027e137c22e84d1085a45346c6400f800a01f491a8789000602d46c6400580fa020c00280b901261914162864b0c621dcc007839d0c69024e0418005017201f4162864b0c621dcc007837506e62d349249235000612bc08781030162024c97780c51c923632062c4930712007c99b813f264e13444ea83690b660c04620926101da060487282ed22c102e603e82c50c9618c43b9800f06ea007c001855b01621cfc09f40b1895e18d2002c083000a01f43b9801f058a000c09f845d0e7d00160588083000a01f45a687730042492491a80030c62043c14085230f2a093469140b18106001403e9249071228cc3b9801f169a0b1432580030c62088410a80b10d72192c5f284db027d02c608181df0171001603e92490712020c5a68789000a1dcc00f8021246a0b14001863101620314093ccdd02fe46741d391928163192c08785fd0a4643dc28e85b30b8604fa002c07d24920e240418a330ee6088400284af248a184c3088966800b01f45198215044249241c48083246a1e243b9801f00422d3416280030c6215f429d80b1000a031699b813f264e117420f841b09a102c61c4801f0042192c08180b106fa02e487b85b307ba04fa058c45f027d020e03e8773249248d40018631010602c4534857b0c2618441c48d8d0f2a13bc13d83dd024d02c603e808301621dcc00f8a33246a0b143c480030c6204fc31a876f1b1902c65198773249248d40018577096202c41ce856d19ce1d2a058c5c51b19020e03e92350f121dcc00f8021169a49241628003010607e405880c503320ddc21184291b1a04fc72386570b8506662248281021e0404224838919ba05fc87282e91f6105fe1d683a3236503160018a330ee60b14325863104420314007863b0e950316224924907121ae49248b4d0206112405cc38900b3016417540b1889201f43b98021010607e49248789169a000c05884b10452040446c8a5905f21cea058c57d010701f49248b4d0ee60b143258631010615e43198a6107121124007810f0bf9020e03e87730f12007c0108a3324920b143188389089212c456880051856339c1ce853b1d32109c2b640058442001435c407d8106075403e8c330106491c30a807d14d202c40628789017225dc4d582c703aa05fc15e861b0006043c0818fcd1e824e6c2e682c70c3e188419e81ab211610740cc81f9036e16e43b48b29147a0c4447341b78dca34a20d5c1ab06da100421741ab87e60562062c789010625dc4d5924700fa000c2bc8a61021e0e74672842127360cf46fb917d075245b2058c789010602e44bb89ab248e0b1c0ea807d02fe0af455092990006187c19e83050162453490d80c523ce2e040d2842d115e06ac9cd8511054606dc24b8aee836f0a3c50e41ab821e4e6c19e87131bea45ac1d4917a8173020c0ea807d1866000c04181d5253226ac923861500fa29a40bf80b924360b24087810d04aa07ec5d3939b07120cf409e81b7273617342248389067a06ac0cc41b79bd63b146338c4e83570a742dc82a0833337e48b183af22fd05fe2578c3281731e2404181d5253225dc1c480b8818b187c3108599024d02e62d592470c3e186c310896909de0f74093859c80fb020c05c92470c3625bc05c80830bea020c0ea929900060cf41c4939b018a3cdc076807d0afa0e6c2e691a880fb491c16386150c3618844d581d50f1218c4167854302fe01f484a417f974e09da03ec25503f601f41298ec5221a00c40d581cb0daa1b5c95d867d20e2197486786a91bd50316001808303aa4a644d5939b071202e42849247058e0cf43c48977018a2a840bf85ab0b960f64186417f84aa15f4394909d200a45845d3810b020200e4767905502fe08c205cc083248e02e40018789058e0af40ea9299067a4e6c79b80c682fb15f435a40c789622b4428389b3230102e604181d52532491c16389ab00060cf43c480b91e6e2a6450883890892031c076c41315b1031e8ae819923be04342c490488173020c0ea85ab01720ab478d871f04fe15dc15d89ee81731e24041897703aa4a64923861f0b56186c001896909de0f742d1859d135618841c4837d054e47c4894810f15a20cf48c192611421020e04180b9018e03862578f10818f000c0418e9f0c4e031c04180b90c621e5474f84db02f9031e79b80ec8173020c05c829f1d3e000c07080c7095e30cc8df833d273608d43e286750c9a1dfc3e8871b1cda4e6c2e6833d1a663bec5148c6f2166125c75d9184818f000c79b8627018d038604181d7000602e40708f3701063a7c31380ed942203b2070c789016a14e407081d1036d02e60418e9f00060cf43c4939b0172095c2578c330c8a))) (q (ReplayFast.packedGroup 6 0x493c66b43f589ee126c39043f189ee0fc21f9c4f7079310e41e443758852108c1cf837509a10da624b836887e31c149478bd887d3126c8d2436389360d8a1eec4a109ee22f41878f9b0fae1d6c3ae843b185a4dc43a987790b82304428a80cf1ec90f666508d1687a713dc1e443d18c5218ac4e743c98a262fe47ef40a9815207fc73143c18c5624221dec43315550cce21a8b2a81770ccc27c80ba877318a431589c8876f46d420a439d889a125c64a438b8c5a39d21c3c4f71c864a243d043819f22123a1bec4f70ec60dde4869312817302e4224433389f236e2104c2090bb20ccc6d5420d9442429a104c20903fe08346df43738b520f3c22187a486d3113496143658872390a1b1c43922150cc621c831f8b76332218ec4a11c790c6621987ba861f12842268c16861b10e4185c4f726050c263df91ed0e090c162568a60855b16a441b83d5055905660ac89f28603139449742ff82924e4a11fc1fd047d0bf6951805f0082106216cc20d036d0b5e93a8116826f005c09b80d7194d0af6020838e855f026460242ad885a167214ec5a909da191c36c829c855306842b041c38b520f3c0e182a78b520f3c2109398853f0aac966429d87aa328a14bc02113cd0a3e16683208277115c41b841f08ae04ec917428b96d24e5a0d8c3d50cd61a0c30e81b0850316d41178c4c84ef2d340bf82c51e6109461dd8ebc813b18dc1288005013a2a72128c27705fe09444eb4277813a126212cc3bb045e168a128c49f24c1073617a8ab6813b02741288003039a498204ec2f524c20944002809c84a31b0c001825084af0bd4198425185ea09446d982fc84a31b0c17a80051b66272205ac4e1016908d626e8f068463116437c42298d421612113c649070d06c63da81b0843b18b44b041238216048a0efc5b5228107664868b5e83af4c5c0b541d589d62a6a0e9c1a109ce3c4a0e8c41f085a17ca09fc10f027d073617a82fb2119046e08d81cb844649b20dfc2f5013b129c7c54071813a01c20dbd3830cb9003e0078399141506ae15985f2833349d408c4181840a178435c417f800a311a0bec2c5000a22ec192417194a62a241df8a70808b0114630416d89fa1f3a0acc431245d02262d480888193032499b406b80d647e207dc341063d03c65cc80fa81df10ac9c740df895a3c4206ec0df01ba0d9206fd1591bd60eac8af40dd87620e8c6f640c7a0960d3489b40b98836105a049c741012645741d3915881270e8c1d6916680fb01741124005800a01f45168092816b117c269409381260b145ef800481633d7c174902e8127001406e80b100fa00143188093017211741b480b5018e26ac16d85b30c2a0f44922854b02e2147c74140c781ca001205ac0b50852152a05cc09300fa001407284af1321024e04980b10b9a000c79b833d142205f2058c07d000a037400d92dd01ca067c14f807f05c5024e0028e6b00060cf403e921b000a139c0a3809325ba0394757819f01ba05b4621811319ce08744a28f371422269482a91171f4644f40bb92b08127001403e84e701ca3abc0cf88cc80fb0014735807c810704e4270845d07ba135a03ec00501ba031c041807d0172024c92383811e35024e0018005010602c403e80c701723cdc508833d01260dac07781592315024e0018f3707e202c404940b98b4e14fc05c859d248e35f41b98ce4818f020c00180050af64b7405c8f37018e037c0ec809281bf020c00292dd000602e479b857b01bd031e002808325ba000c03e80b91e6e09d42bd8577067a18c4063836d06d60e240df80130abe2f9411080f102b32cec2df8b3e81e345bc8bf83a91bf1031e79b80de817300841ec80b88107020c002802100fa45340788945018e000c19e827502fe07640ac417f800a0fc413a8083004201f48a680f1128a031c001833d02b308d414b82a90f4619d433b87d10872174c2dc8efb14f903c60ea887e818f01f4063800500063cdc19e921b142203bc1b583f115a212c48c140ef99ca2f7a063c083000a000c03e914d1e6e15e406380b506d6097c06fc3f10125031e001800500fa020c8a68f370af2284419e8631018e07641b680130e7239d4201894505ae2b4425883b722f210e459940c78af214ec00d802107e2037c1be845f018d037e2bc83d1018d020e041836b01de00141f88003016a008403e80f104ea4b7419e825122c2037c14e40f181060ddc00280b5004201f407840ef800a4b74002807d010602d41b5839d02b2008412880ef00060cf4002807d0afa0fc49cd8235089230cc110864d0e360a5c1548e6d09420962077c00500fa020c05a836b07e2000c0ac85b30042094419e863109263eec9cd823501dd05661bb802101e316742d58362810700140ac8003067a020c009817f0c6203c20bfc083000a05c45ef40f1837e0e2407889ab0f7905c6310897e82b3008403e853f010616741138300818b19c4321408381060db42248003067a4e6c8b683bd22f9020e041800504423aba041c36d0892000c19e808280fb10ac03e40b586e60372049ca41132a0c7456c407d80060cf42138013000a01f42768739016a10345ef80e50c420b240498170816b00140628bde816319c45344093885a152a03ec07d084e00143c48bdf0c42187c776838906fa426203ec003067a0014757807d1e6e284404981cd0162) (q (ReplayFast.packedGroup 6 0x3dc3be9265022914562e780cb019e0a2418688dc84b30b4c12c44a78c8a49143098bfb08f64b1c2bd84a7203604149ff4289a48a18543228cad033a4b8c1ac811527fe088c6218017130e0ad45098c5d22c906fe66081bf0d863cda0dfc1bf000a0a24012891a851318dc00282fb05111436155898e841f083c10182071af1083e6bb820f1eed142e62a817f27f9140e07e801d002e35c227cc49b02e913be21c849b09390d9624d836489d710e424d83351c85136624d910a825f195c09740db803a036c24442ff85fe4aba18bc179062d0dce27283728377172c0dd44cf895e114622892e2846f08dc1bd44c99bee081c86d44c1824a13045ab425992da09643e344c7935a247448341af8c9a1c6c8f98b570c0206bc5808d54897b18ac3d444bba5ca28ca25cc0cf1595129e93484ad05ae184c23d44a5973e128e68c83a51a09127e8349061074a36a224ec5b902e9126621486b8877f13945a241719e6e05c43d9858d077e27a221dc43b125512461598f3288ff08c423f4445879a16b426f86490cb2182c26f84d1083e182c651844509be16b43d244458b5a137c324865909224dbc2d6842d088a17ca248c49109be134430585ad16a912460d88f2d01a111f604c809b208d10364578341081a0a8a238c10101fe482a237cfd31a45114602f8017007a4ffa21ec01720351036206879d268a1522206ca8b03ed102690d843c81ab138406a4407856a0d621f2c31b04a50d9e3cf8abf0df5093e2cc824e862f029463642eb84ba06da168cbf517e6196214ec62d1c7d035609c80d484cb0a74095423985e2240a10ec497203107be24b80a683af00d4221846683ab2f9c90c41cd8342139c7268c3b195d06e627b849b245106b61b38499080d047e204811e82eb13dc3e48c2c82df0bcc17d89de826b24fc17a8904814f073453389de806b067421480a70446086401a82ab08de04d481982e91ec504d60538223033a0aac237841f006a086409a83a91ece0ba481b4135814e088c0ce82ab08de00d4093c2191721029e0ce841f006a10a4834907504720e9c6d49079042e042481c82e91ed500d6216841f014e088c21482ab006a049c09a931703aa0e2209ac0a70446107c2148035139a085c09a82e502de13b469d8d3d22fa19641e3834282df0ac41118429139a05d41d3816e82eb45b41758e3f068505be0ce841f0446085c214813509da049c6a38d450cb21034174912d02023f1a09ad0ed21fa0e9c8814035833a029c1aa82b1033a107c02e82230852025415584252806085c0b78175026a49cc087912d09da042427881fb06520d0c7eb831b1f9a06e432c8d1917e634ac60e8c7b193632f46a883610a8e02b401a81ac8373124c20685a90372470416891d283731ebc1cd4135833a0aac02e82230852107c0b781350ac1060e13281ee82eb04fc27384c50a0d05be0ce81d702de043c34d416f833a045409380e70712273432284ed02de1034568821d1711029e21482ab08de10b40ce841f084a051c15581fb068a044c0ba8177014e31d40158027005a0ba40c181b9062e11c490690ec862f087c10c908085d74e2468c41b99dba343c8c681691449060e1d48183241a087c87e4183875207ec23e82192109029e1a2819d084a107c656842d022605d40bb80e7267a046494582ab014e389470a8b9300ce060c1748dc9043217f47878729243612c428484e719320d0c5129339063635940dc8dd88307087c71140a7868a0674212841f085a044c0ba80a705d2060c10882191b75060e6d5821f1b9d029e1a28147033a109420f842d022605d40bb928d0d92029c073933d0556060c7098e0908a20a441468dc51baa08648f386f30bfa06ec1c44183868a051c0ce8425083e32b4216811302ea05dc94686cb265e1b2405381190926039c07180cb267a4a2c15582eb07ca060c18b43e580621242175c2b1093a0e84155807f02d20f94033927f0cb210343328e0704320a44175449da7122e7a1f2cb8d16e637f218bc4f1033a051c158816f09ce1384248806f086a10cc1f28316892335ac1f1c2e90432356a0c1c147251a1b24053815f0306358c6b58d6d043211441488d5a83074a34365932f014e01bc1cb83e107ca0f8c12d8c9d187a375a0bac14703f605d46c58d811b0635fc03380a71b12087c10c8d751aee06a41488f7f0a8e1eb436f86e303064cbc367815f010e355c21990d082eb051c0fd809f093a0ea4248802b146a22b4576867d02ea10cc9978f5500de057c72a449d83f63f147d98fc3043e08647b98f81146a06a494f8f7e89330ecc1d5916689230ea47b7821f1f6d11f6456802b217911c694686cd267628d4858446f81fa22bc00b8e7288c312cc28341d782021ba408081d688bf077463d845d92ae4bd44ca4459891e0b9c9b8444b895e347432286330b01110625789cc8263114c27e8130887b3c442bd86ef022239020c2c185215a0ecc1d38db088770bcc4e041c9923e26bc0e4897487b304ac127420583e2107410241e3836a078c00291f685030f6414091fa882f245c30f866a8827108c20e89ff081d10461978a4e8813217423744079bda0e9c6f840fb800a447c07d40138c960cf400983bb133a003c5214403885a2d3a0d5c41d085606aa18cc3830631079e38181e707520ebc8c844018c92137c44c43fd96be) (ReplayFast.packedGroup 6 0xd5447087e3020e1cac06781f51e41076605584ad0002124c316806300ce018410e876d0d8a1c6c40a8e8f10460764426888b0d5a0a843c287e083b302ac256821d0eca1ddc249806303b225aa10ec06300ce12d48f2884c8413018c03088810c5a02ac1048003043a27ac256885b1596000435e8fbb09be1f9442286ad2486334210ec209000618b412c821d0d7a3eec26f82ed0fba0c643f042ed89c213743ef42598156124c00086bd24c6137c12c862b05da0df442642ed8156124c0318061019e1ab435f875508da3044150c38310810966407880d06322042104c0031046082440a421d80060002104c06300ca4bb20e5c06700c2019429b87cb115503ee16280fa811302244f9418d91a64ada0c2ca27141a121c50a415187120e3c023871c823707a488340eba06239dc1f39034819b1cb44ff81f08157000c05589d70c8a0334001857b0156242432280cd000615ec0558151151609644f584f703ee07a41cc849b21d610a488040cd8006033405589d6819b03340a885bb01560c344f58bb3023630842788fdf0fa61d743bf818d043a153c48140cd800627d4055c0cd03962bf406681cb05da03340e580eb15ae05440e580cd073203ac05582a1060221ec43e83dd165502ae06680ab0396463c214811b13b64682075c0cd0156072c32292450c262eec5d085070dca36bc0758449030a389c8e483af234106160c283b1075a38820c2d19b0766380a066c645248a184c05582590af618ac0a882f30fee1fd449d894907d224a46d783dd126102ae16781510c8a49143078a8b019a15ec93a89ff04b2114406d901b270211d492f81dd0662179c2f485a703ee061410480ab12760fc44a94331a48a183c06686450af649d406d901b08a20b3c9c08475179d03360e582cf02a2033492286110c262a2c4ff8afd0732036c1768f3d06622cac4ed83f1236e2cf4283841f055a0ef48d74331939a30849c042ed95fa126c24b8b2b18422b5a0e5c1510b7618ac0e540db81b64b1a0e5cc850cea3792075c47b039603ac5e54289892e29ba0e5cd5308f506360e5864482a319140c6857b151625441798150831b06340a8862b248a18443098a8b164e2be459c849b09ee10e46938e710e2a2a9c59b82ad16290636610818c84b319142bd8514831b2a2c56989cd02a22a2c57c836911c905b624b92c282a32a2c00189f08237068c54586450a5e0d645d692e2819b046c922861501960b6c54589f102da18ac0a880cd02362a2c28d825915962a3c27b818d15ba10dc1bb8516831b054412c8a8b023619142bd818c84b3146c0b68151019a046c5458645019e09642bd845105da0c6445f4259819e054428d816d0c56033408d80cb15160a2447782ed117e10dc27b8495249905b60a8811b01962a2c0b6825906020bb212cc50904b10bb625c88de84b30544065816d019a046c92286110c262a2c32284f704b20cc4067844d092a23bc23585b50b7223b41568c4d05da141c8f390a126510cc63228a8b023603340a880cb02da0964315836315b909662bd818d019e0bcc44a418d85e624ca0b6d2450c1e0dec14441518196129c08d8a8b019649143098e3516b61b9c28384790cae2fec30a82db0c2205444f589e5137a27ec574843713e648b42da859d02da106c69a41518c56491430980cb02a2046c545818d02da23ba0c6c62b01964914309847b06fe046c5458e3516b61b9c23c865717f60334308816d155e2cbc58f831108a629149028b43146209644cb416d82362a2c06592450c2638d45ad86e708f62fec322931306520cd41a98295039e2ddc80d8117003a005c00f8a87143210dc51b40cd8236491430a80cb05b6184c545834513b218ac0b68abb02a238d45fd8b5b08f623445788a950dce0dfc06684a7160610dc0c6851682db491430a80cb05b62a2c08d89d90c8a033c29188d08237491430a80cb05b61914266811b02da15ec198892d05e6270a198c16d0196129a0b6c11b099a491430a80cb05b619143098a8b157238d45fd8b5b08f6160496389d70c5605b41118353065214ec1988aee8a772bd44a38aea82db032c80d411b899a032c08d92450c2a0b6c3098a8b0732272471a8b5b08f627ac283885313fe126c8db411b82da3c4426680cb248a184c08d853f17f614ea29fc11b02da3c44266853f0a7714ec565453f819605b454592450c26191423d89ff258e4ffc80d8105043608841cc82d321020ba47b7453b861a2b5a08dc16d0196046a0b6c4cd02da24c4922861501960b6c266816d05e627220b6c0cb0a7605b20c6cf0d1e0a0634879453b9516491430980cb03ee38d45ad85070c2a0b6c0f482f313d6214c24d910082db49143098b5b1c6a185416d84a712aa16ec18689eb128218ac0b64523851215ec22844cd899a146e06585150237046c32245158346133a266c4cd0a2a491430a80cb05b6275a28ac4cd0196033c28a8f110512233a28ac0cf099a1144179888e899b032c28a84cd019e146c29188dd08a306742284523892e13dc45e830f0fae1d749b887791a49146e788828911d11336922861501960b6c4f584f7092a11340658a8b0c8a0bb4994848f06521d743bc84cc85db03dc08a811703161c841768c13043607da235c4f708d630b228ac44d248a185406582db0b7614544f5849509ee33dc235c46b0fae))))) (q (q (q (ReplayFast.packedGroup 6 0x21400283130541021600584f100c60194178831310110036920887680170194005800d010a206419e832f22290216006800b00ca0cf419a911480e716542fc864c801b01cc006806300ca13dc40e8a79105d01ce0058073010a056c19e865b00ca40f4652841b2222143c045408580c2019432d833f1d55002e00583d900e6002c06a800b049e165c047841b016a023419f80611d9a3bcc21c8084811f106c2cd85970016093c04785ef0af61242047c08f0b36002c03992950c5a023412581c122a2188c31980b30b7621da047c07300c2002c006808f0b2e093c0af8bd3032a10c40ae8e85035e02cc77f85ed0af63b0c1a682030fe106be27b88010bae20ba0aec00b0b2e4a540ae8bce832b093c94a862d00c23bdc2878e8502ba19620afc00b01ab165c94a862d2175023e12791fd1d52056c20d903b0a1e43fa039c00b00e6093c005807307b201cc005806300ca165c04790290836407c05a82b71fee174441e83131051023e20d808e81a30fdc03f408f80e6165c403800b0c5a018c030808f1cde02d415b8ff501a20ce47ea40d180c60d3419e8819066a4002047c0730b36165c0058871011e02cc05ac9f90be502ce27b8860811f10dc059808f105613d4573883081671ffc57384f51005023e03080650d621bd41ed83e6811b018c0308065011901ce03180651fde109c039408d906628dc402887516ae1abc358408b80c601944198a3700eb19e45ab407380ca018c7f8865b067a3f92006c06300ca20cc53c8a36801701d40058073011a0034030806717ba4a1c72b8eeb067e3b24047842b01163b6a047c06700c2023a046c00d001601d4039862d00c2109c211833f01aa034494380b318964544323859b0c4618cc046887723ce02d4176408b8916022a06ac00b067a01cc006815e81a30034039806300c2248205ac08b00c2196c772848b1cbd02360308ecd1d8e3944245885b09ea2162006c0750a0d002e14e807300c2019c06880651d62090c1238bdd07ca3b2403a80b509e2002c1ee841f03ca3b9c21b832f1079002e030806717ba192c0a3925f032a05840ae800d1cfe002c046806700c23f3420f8ee91dce0e245de8ed0816b0344033806100e63bac0328eb10486091c5ee83e51d92192c05a925f01a902d6068806700c201cc77580651d62090c1238bdd07ca3b2403a815d016a39fa06ac0750dca0cec197883281a3494c03a807300c6018421180d5048e109420d858f01a2232403a81ae81ab494c03a80731bde0d0406a842501a206be1b483bd03c9057e03080651d723adc32d8eaa81ab109c8a040b580c6019c03080650cb63bbc2108ee70a1e21940c98872811f3bbc32d8eea80eb01cc031806100ca01d409c897117ba39941218a9101c60f5c01140758c920e2c03a408581aa20f203ac0750c92138492f807300c6018404780b5010a0cfc73380d508da2f741ed830c810b1924270925f00ea023c04280b481ab0cb441440b580c6019451b8acb16ae18a433c40858c92138492f80850661023e41e82451065022e417832d103901d632484e124be08d403a80858c5a1c2203ac33106d101ce0af880700ea16bc03992a500c621c4433885109ea0d7a03ac07904aa0214045808d011e018c0338065016a035403a82cd106621144328a3716ae06bc38c85fb0d190b36031806700c201941f387430a6e0fb4415407582be02d406a807500f20b34419886506ee0f7427e885a86ef245c1628a56859b0cec48b85ab048e187c166823e8677019c1bb8843187e212206ac06300ce21d441e886d0e9a13d499240b582be01e427080b508a2035441e884b08660cbc270845100ea018c033901320020cec212873481ab01d403c806301aa09142358439067e4002235c07908d610dc236c32d103511ae03180651fd609a41a38ff488a32e148ed424580c6019441588190c061d0c999936c81ab035439a84f1048a20ac0e58838848b019c032824506c62122122c60326421d0a05ac15f00ea019c032883310ea02d406a836310e502d6419806300ce019451b8b570e2e1c6c3c587d9115621cc12280b509e2034a122c06300ca0914613864c87db206c421875916ad0f9e031806526660f9c4188b57103d0f9e91d806300ce1d321eec063108a21cc43a84bf10c90ef6031806700ca0ddc441819310d90dde03380610a6e072c3a1923b24b10cc609c833086d3019c032883310e621d41b1c8ab0f161f54532433183ca10cc031806700c20194186883d10522d5c1f687490e310c36031806700c2019429b87432666072c4138b5710710796031806700ca20ac4258849115630fc3c788430e3604e45ab881a82bf057c0b1862d1472079432c8b6305be0002180c4af09ce067c5c742ed9d4a3bf42a38ee083cb0184032864b100e07949788bb883cb201c355864b2582094c40381e500ce01946018cb30f4e109465d42a190320bdc3f741338266220412cc4af01550826950880683b307ec15a4133841221c40ec886310e208240ec82a100ce018c437825910ae12d43b3875d0eaa12547f98c8b074204ca150c20910e2076427a886e84b3082443881d9004a205c437806300ce08763a681f58ed612f20ecc0030002076440980ab095a213c42c862d00c20194283831909ee22f442187190fae3a3c6169371103e16d4194878506a6) (q (ReplayFast.packedGroup 6 0x3622027c04f26121f32027c04f013e18fc1a1861518860c9204fc04f06a209bc13882f3005e081c17d8095173e35ac6d4809f1f76002a04fc8a90296310c6ce404f805e0b940c184c9020a0d52017c2f3005e015c7c287cd009e060c04f903901fe3c74062825504de3a9c04b80af18863f8a062c02f00ae07ec7c281dd0006031204fc04f03160d54062404f800200bc03c80570f9a031406a81fb1f0a18fc179812d026643f42108f5127da430c14682b504aa0d4481c809f009e158420f841b060e44141b8817b066d04ce284861506a240e42878343056a44149f68271064a141c26286bc825b308c00189ea81ab03140018084818b00bc02b81fb0f9a01e415c402f85ee0bcc0fd8dcf005e03142a48c23135227ac27b91050a0e0d040c181010212440c5ad8495134d03160178dcf03f60354621802f1b9e0bec7f1812d020a040481c8b4d1e3a0cf40a490db14221a7408480c4825b00bc6e781fb01ab060c25d833c805f000c6e782f705e607ec9518ea701aa02ac0848111021e3e1c81c8f1d02ee02b404c814f005e4a7206ac1fb1b9e4a8c75382f300160bec972805f026600f481c8f891e3a053c454408b83f6019417d82f313d613dc4e889c7089a022a03cc0d5000601e2069c0d306a501e617d82f700f22a02059c46f067901e617b924114f601e453180d5011e296c30a8bdf0c22184c0fd8497025a12bc059412d81aa0bdc5318a7307e213dc45e831914fa1f5c5278661055a09dc9cd407981aa023c92082f71a3a49142498a5b14c629cc53d8319063a0c3c1f884f7149e0dfc3ad875d14fa3e6c11b87530eca1de421888b9182248bc17f8078823705fc33640d585e60bdc4d780d505e607ec005811b0b0602ac0468493095e27ac4f889c913ae13dc18e831907e23e6c1bf81591375046e17982fb0235035617982fb01aa046e92089f681ab07ec0fb82f705e607ec06a85a70b5e077484985df025a26c41a7811a825b07ec06a85af03ba2c34849805f007a4a8c1798051025a04ce586909306a204140c140d585e60bec17b81fb01aa2b2400581dd026611745f78b3a826707ec56481dd161a017c01e92a30c5a02ac7dd8111025b27c40fd81e903ba42247538f1d113640e206ac9b103d226a40778fa481a728cc285866c816b12bc9728c328167103416d408f978e49a2046c4ad0155002e00580ab0109002e04284af095a124c03c82f3011a275c92082f313d613cc22982f3139227c40f4839900161f0491b83bb0ebe0e0c3c189bb0a9e15342d685b50a6614d42ce89f2811b021417984af13d6275c03c849313ea13cc22984390a261de43ae848f05ce0d92045c9eb1fba144c1738380810b07ec12b82f313ed01e617989e300060bdc53540759a1a1522039c2f312ad019e4d182f3123101960b7813480c700142bb857b0562260a030c0791625003614c82808003000417c800d0006000417a8814801b0004006880b05f600143f8400d85ea00060998835001a000417887fd000a0bdc3f5400d801a00141788814801b01d417b800d0316063c3f984cf1101003603a806300c2054c03080650d821bdc00681c704c5003617b80650d764ccc19587ef05e228cc3f6400b89e64794229839909360e4a000c00b0002018c033800d10ca01cc35d923b010901ce005800d00022194099883300c601cc51b832d12d6216a039c00b001a0004031886500ce01cc042c4c310b501ce440800b001a01d4031806102aa032c92881f513d500360008867001a220403a862d00c6019c030806500e6022c51c84e310a212d4227876d09821b1441186ad02aa1e6c40a4073826620d4031806707fd0036000806300ce0194006878d0ed601cc0c98084811704cc41740858002219a039c06300ce21ac261885e801b2204033806510f222ac5ac800d10f9002e000800b026601cc3ed80850fc501ce000807300c6019c04685250d7648ec3a6808a811b0004099806300ce202c10e883080e70004440813300c6019c030807310621d343b686c502aa032c9288311103101ce000806300ce149435d923b0e9a219a000c133106a01cc000888100c6019403a85250d761b148f6933316ae023443e88230b5618b427f9263011e0b141dc864c811f091c2d589170cfe132c1948cef0b410236031806500e601d429286bb26662d5c36087470002019c0308537108e06c4411407580161f9a039c0010b5622040058209145e21c2000c8810016082403a808d011e01cc059887309b62f3c000800505ee1fe2059c06700ca0d8a039c0b3039601cc3ee40b38fd21154424408f811a22040058209011e1fa4441925f09b6137443988550a4a18a4376408f811e2204005820910fa497c26d8870811f002c3f3807380ce019429286c10d8a1e2c039408d80ea22040058209026620e4415869f107a497c2d7926309b620b44198319105d01d626f88810016082444c400b8266002c41f8075102e001417b87fa80eb04cc00582f1107d002e0998301001601d441a808b106a0234042c32f01090236031806707fe216a045c2f11025021603180670e9a259490c400ba4a6002a03ac00b152e0004952400b9046002c042833d00ce0cb4671806300ca01d2042c063103220cc9ab871b0fb204b4417400b80c6002c278808510324d5c9c580d2810b002c278806300ca) (ReplayFast.packedGroup 6 0x3042c180f904aa018c32a862d0c5e18c40a8845d18ee15244978ad081f312c432a86090c0a18b43188549223e100c94940c184aa018c04bc63100d3095c07c406382a609540318069083a346431682190bda04b42be406980c601a432a862d0c5e194c04b8d191c960e240ae8d04812f018c03486550c5a18bc3298223012e1064060815d1705030632a86090c0a1834316862f0ca6182c66d908f084610ac2ce824d00420e7c2148577044e0adc94984b10e26350a04bc0690caa18b431786530712392c20a8b871a1e0db41d98007071e344c00c84b1049a483c1b9406383f601a432a862f0ca60e540318057012e0e941d4814b26ee33fc63982190712324c20a93cd06da19ec1c792bb00324be4060414b82b2052c682406380aa0e5403486550c5a18bc329806302f200c40ac8b9f0296085c6828c9b07460d740d480159a8a12c4087851d0a4e04241688d4b18b630740bd80ad091600520acc5ed08424e22031c3950caa18bc329815504462e4c1d08b83071210541b68007071e2d8400c8bfd049a0e642cc80632711055632a862f0ca634ec5cf83a11a0a0e242448f0f00820eda0a5c62f1e1e052c12641538caa194c034862f02aa0e24725815902a649d40bf83a90326096c63d814918e5064e65e8149196905fe5ba825b16d9054e32a865300d218bc0aa83891c960564316863102a6124c568892f02df07bc45b415382a618b412a816f06fe183431786250c622b644fb8aff167e11341cc82bf167633ec0e285bd2586290458d866711d505be329860903fa167a0a9c62f07120dfc14a86550ca618c40df8f370562123431c87b10f6e1d4c33b85db086210e420a8153084a4a4a0aac0690caa194c0aa815f1c9605640aa80690caa194c1d2815f083205e412d8cbd02de2dd20bccc7b16da05be111814882bf18b4317815d813a03b20accc6b04b632aa0aacc6904b632a2060cc9301823e0c69f41538c5e2b2c7f98aee82a318c412b414b8c12194c2108240829318b497b413584ae117463941338caa194c17e412d8c12181421083f881f318b4318845e81ef18b42e6839b1aa103562df9372818f2cdc2dc8b38818b095c22e40c3875e3412060cc931a7e151c68740bf96e22e1c2a38ba2817b139c35e40a9815e27aa045c4231c8e14e45cc4085859603e203cc00b12ad01d69958150806b00d49664067818e0d1c1a4904080cb126c721402f82f20a1418b86cf005d0146304937e800300041b3401580020052017c0011641002e017800b03f6013e3ce9344805f0bcc03c89f500a20bcc0fd82fb005e068c26789f6805f014417989eb087202140558493070e275a005c07903f600bc03a800b011a1612005c0750016068c017807903f6133c2c2400b85e602a4027832900f2002c4f989eb00ca277458b838480cb4dc41b287d107a219d2005c00b00ce137c054804f03f616a41ea80bd0116019421892a321dd02f62d480b78d7a0d0a033c0a905e627ac03380b705e602a403a80ab092627ac02783290175019e17989eb00f20bec0fd89f500ce022a05dce4313ad019617980a913d6013c19482fb03f601944e38beb13a1002e03a80a9001502de03c82f3015f10e478140a9800601d61a0804f805e01e40fd858500f207ec017804f095a0a4a027c079009e0bdc53f804f00f207ec2258051005e160417b8075159610e4545849314aa13ac24e8a030236297203ac04f00f207ec22582f714e6013c02882f70872128453184eb093a282408d8a7c80a30bdc17989ae809f013c0284067886e10ea027c35505e6000c05584af13d601e4046800b0926013c0fd811100ce273c4ee8beb06320b9c4df820f08020ad2033c2f3000602ac25789eb009e10e44eb836509ee0b94173872b083e3e02028c02f00f207ec2c2404f81fa03dc17d82f705e6005c06080bf016e014416e8075015e013c03389b7133626a468e9269066a03144f54067816e014406082dd05e607ec1aa81a3020e27ac0058b5b015642dc4e3837d00c9013e17981fb005e01e417d82f7009e019c2a489eb112e068c454807b015102be05f828e80cf0bcc03c82fb05ee07ec027806513ea13ac033407585e602dc060805105ba02fc07b81fb005e01e417d82f7064201d402780650a9227d40338d0d09d627aa03ac0bf01820c8417980b700a20b740618017003a07ec017807900ea02bc283885300be02ea057c2ef09be02ba03acd1d00e902be32b865509c22a947a4853d0b01014605b80c1002e00740fd834a809f18ec31980ab136a26c44cd81e904020b0c19a80bc805f01e4017804f00a20ba410181fb015e1f347ca810101aa39840ed40d5815e00bc10182e901fa3e52057c079009e0762028c1fb056a424a027c02f05d20b940ff807905f60bcc0fd8255009e424c586909d1eea041408082b9205a0b7c08480ab015e4a8c78b8e9704fa053c02888a8815f3c5c8168f291d2e02640a780af11523f6404fc31b110d013e12a802f05d20b9410182f3009e099c13687cd227a3e547608105020211f479280af1ff20d64620404f805e0ba417281e905ee0bcc0fd804f013e15244d88c2314da26a44f584ad018b4ca44d3409f809e00bc174820303f6027c05988f30f9a04047ca409f809e00bc172820300f207ec15c913c809f000c01782e9040e080c0278f95012a))) (q (ReplayFast.packedGroup 6 0x15742ac8215170e2e8c13f8b6d074217445c189f50e4e122402382d3259a4dd203ac09b04aa018c02c8015001218b431786530c6202fc2ae8559042a09fc52f80c11a7e343c14383a5075627f467f93f3068a0e2403a8b6b0cf622dc1f0835b1a3e1c942de83c2818318b431883a91a360a1c2e889fd068a1c9a05fc01500c6016469d80bf1aa215949bb40bf83f6182430285b5018215a204dc06303f6016400a809b017e15742b28d3b1aa20306060872f18f503062e882870c5e0ebc682838926c20f8439b8bd0817f005404d806300b24ddc2ac821514be02fc68d83a91a7d02fe304862f0ca602fc68783a519fe4fcc1c4867b0cfa0f84392932f1cf22f245b5859d1a3e1bcc1b083c50b1632d205fc62d0c6201ea04dc059002a18b43188b9f17261564040cba300f717442b84069802a18b42c2937680c701a402c80150aba159469d80631aa101a600a80690ab24dda034c6090c0a18b463c40638ba2002c4aa4059802a002466c8ccf16f215741d48cc680af31ec004862d0ca618c413f80c4802b0054004862d00c601ec2be858500ae2e5c02c8b8307460a0c5c34059972e18bc1c4844326b5015e316801500c601ec2c280090afa0a0c0fd80090c5e015c02c8cd300d2344a03dcb9f18f6351420e805880c7018c884800924da0d02038c0090449018e031939500120d5c0294063883a0054004862f00ae018c5cb8cd31a26082c034c3a51a020e2420283e105d62f32031c0090c5e01645bc8b7f170e0a1402a83a317060e2420283e116ba00c404d825d0252061c20f8b9a80b3002431783b1075633e46638389080a082c1f082eb1781015e5b68c6b075631da028c62d0af900ee0f081dc802b005401cc6310c5a002c12b8956802b108400a8215036607e420e8756802b002421086090c0a18b4115841d04510026004862d002a00e410c88b48073005401c86a9173d005600480150076014421580571a32016415589850732263a02cc62d0c62052c0534057801218b42f1857c80a300ec00480390caa18b4317805104462dc402982e516fe1084205842d252612c2029c62d0c620632028c6090c0a235a01dc6090c0a014401d88d680a3002401c862d0856160c68c8b9f254610840aa4009807218b4318800900a2160c5cf8d5100be006400d81f3073e326c68c854704ae2cea028c03900a2086402c40518012182432980510446014c21180ef0b3a01a407b405380a2088c00480150c5a18c468c8d511936151c286898280a301a400480390caa18b43298b3b00a6104c05f40098caa181431686530012018c10c82230aee0144211806900ae014a034c0150c623cdc155924a80c7002401dc0390c5a18c40a4858526de077409a863103ba18b493a92a3026600ea004c0390c1218142b5875700c600245cf4053807218b431780528013017c00d800880c700e402cc217173d014e1c480ed170500e601c86530846195402980579c964d8420e840e80a7014c0fd803908461954304862d0c5e194c318838900ae087c10c842b083a16740af8cfd00b2150c2be8375051605c202cccff18d2321c68480a32721015e31783890072107402b40538072107401c84230caa194c02981531c95014e029862f0712015e0618d3a80a700e432a862d0c5e194c318858526de077407c8e4b071200ee01d80c5176100ee00a897880730054316862f0c6200ec01c80531a1e423c1d983891a32344c1f085850962173c9b7850903ba31ac096802b00e1014e01c803b002a18b4317863107520e9469d8cff0b0a0e249b783e103ba04b416c8c72807300ec0a4800b007100ee0fd803902b207ec01c803b04323224317908f091203f41748c0c807707ec01c82190c5e0ea41d2803b19fe324c24480fd05d2305201dc1fb02b200e602b80150c5e128c1c483e126ee10140db8bd0802b1824302862f0c62095400a86e103ba0254995821f0422235c1cf84a4802b0954031806900b2107400a815917a24c3425240158446085c20e801517a200ec06840158caa18b4317865318f62f4464d8d191a564c3402981a906c234141d1803900290166034807b00b2088c69d405980f6018c03480c104aa02045c98d0f075634ec698821900b101ee0318069018209540a8808126ee01a412a806301820544040821902ba0166317862d096201a412a80630182020432a816524f601ec89c801702f214b4083805882f3147c841416580d218b43188467006a06320aec62f0d72122489c901b02ca4b8a040c6550ca6108c9b0840f00fe020400d8043073e10a4316862f08ce12c40f893510aee0ada0a8c6550ca64c1498b81510846054e9b0840e82a3085c11186090c0a15bc68c82230caa18b431786530c620e9c6a284b1021e119c168803517fa052e1cc8982818319543178653179203045df83891c9610545e0836d07520e3c0208b5c81830ebc5e8822316b901a6031862d0c5e01a4060814b039e4a8c099815d177d052e12a806300d204b43168631026b03145b6412d8caa18bc32980f917920ea41d78bc1177e392c1c440f98c5a18c409a862d0c620ea41d783b301f2031463540f98caa18b4317865308464d842078d01010212c42148466818334ec5e892a326ee2e7c04bd361018501a612a8149012d018e12a863100c603040a480688183018c0a9862d0c5e) (q (ReplayFast.packedGroup 6 0x251a029c01501a627dc07c8a8100a623ac034812a80a7015c06989f700a6002456c8aff08a605b202bc07915fe014c0048453181e2cfc07c8a810d86015c90287871559034e0298015058a39ac5a6921f02fa03a40f1407981f2041c540405381f22a040838aff010a2cb427b8b3f01f22a043e793130b720ca45a0844501a6029a00acaff025210fc03c8b3f002a02140538b2d088a13dc029401580f22cfc09489f7087e2bfc32580f915020024607845301de2cb4079801511d6015c3c38ad915a2033c904869507f9005600a84ef168103ce59f8009181e2bfc22980f281df03bc079d205155901e609489f7087e2bfc07c8a81057e03cc03c80090b56091c59680f70b6a16841dd86910a6604c207bc453185a055c3e8811d0eca094420b40f38362029a03cc9ed00f1029e21f8aad010a2cb41f48afe810b03e454086c3010703e45408aff15b2189c3e280030eaa27dc14480f701e601ce0018073025a020c1328a4113ee0b0421f8995014e33ec59f4073825a2654094843f13ee021415f80a7167e33ec520806980d201ca042c083034201342b04083825a138459680ff148204e40958083010a067409b8c2f004504b60ce86b300f1013673589f700e604b4026406980d2075c9364069825a139c0348d110b6504b60058c3912ad04a6002807881ff03cc07f81078c4e009421f40ff9c762bfa07cc34501e503de47580cb019e387456c40f3953a00140c640ef8b62139402c40ed895e138c72292cf02461262068d135069a4122062ce0104d614c2003c00718a5030e0038fba8183001c1bc40bf800e16da053c0070e89028600390628137001c6904097800e38fa040c00711f501ee003879480eb001c27f4071800e1e12034c0071e55018e0038b6280c3001c5f24059800e196202bc9b3167e014e6708b4080a3137c004404d800e32fc4e6889709ce00d409f929303a61a64945848101c6035c64c81410b6500ee00381a100c239d49a48a12807306742b04037895a31f200ac0070535002600a800913c60bc45354029800e0efa00ac02905ea005458d40298012278a00ac0ab095e00244f18b0b002a2b9445e84bc802b02345624009800a002c4a14007800e18b4317863102de001c004862d0c5e49b45684007802a001c0048105009900560148007002a04446a24029800e00e410d80150222325a00ac0090099001e00a80070012194c0e8401580a200dc01d80070b9e00240058053068a49b400a83590842041c02c802926b63524669828700ad0166316862f15a22fb202bc0a106dd014601b803b000e014402b8d43083a3454316862f09620e9422383891a05015e028803700760eac20e8d1480a300dc01d805900a210741d58c0c80a3016401b803b000e18b431780511832015c25883a5088e0e2460540598076001c02884850916015c20e8d1280af18b431784b108620024316862f0c62111c936858d076a22da028c03b00a21824302860d0c161c4c20d822680a30024936862d0c62029a01bc6550c5a18bc3188b9b006e2d940288b97090a2b4429581a3014d014601d80090c5a18bc2588527009b0d64029403780762e6c01b88af16c100de0268b97006e120c20e8b86809b00243168631020e0d640c6403b809a00ec00380090ca617cc32a862d0c5e10ac0288b65172e2b0425840518caa18b43178303096214b40838c1507523032026c009000e00e432985f308560134028803b0c5a18bc318805717362e5c02c8b8680af002407986530be610ac2bb862d0c5e18c402b83a91a6234dc02cc4b10916344405340578c5a18bc3298d1309620ba464481f9084e0084500405199f233fc1d48b82809b002400386530be600e4215862d0c5e18c41bf8181096234440c6403b8caa124c294935a802b002407f8358800f014401d8009044a18bc02b8007170612241c480151726195431686530c624cac026802106d60db43708b87082a2dbc1d3938d172e2d845fe84b101fa05e45b2848b1735001e00a80571726001c316863107422e1c5cf857d0aae020202bc03b002a18b402c8c9300ae33fc66d83a51a62343c69d857d0aae002432a86090c5a194c318860b05d230542118c43020e347c207859d09ae0d640b84057802a00ec02c8c930012262402881fb0caa18b431786530c620e242448d3b0afa150c02b932b009a00841b686e1082a2dbc1369381196a2fa4838929f183d0166003805103f600ec31783af075201646438c8907124d8436d842b07c22ed462f8c9f050e174439b405987520ebc003805103f60054316863100ae1cbc2be854300b2423c2ab807b1a11016632a862f0ca618c41c484892656013436d802106da1b8420a8b6f04da03d46558be120e24a7c410405780a200ec038400780a207ec01d8015001218b43178ccf16f232044c480070cf64aec1d783a9198a331c66c86db085615f463281ed2589001e00483af198a18bc1d48cc706d64d840038f4e80a318b400a805100ae01642c28d3a80b318b42c2872e80af18b402b40518c5a014402bc585173d0146316801500d2161469d809700ad00ee004862d0ca618c402c80510afe323c01d8c7b04f2031201dc0090ca618c40d9803a80a30024031805900a208b2031c1b3042a01640048f1e80b30054004862d0c5e194c318805900c6026c03a8b9f1726) (ReplayFast.packedGroup 6 0x124c00184f724e20c243ad875d13e61d4c3b28779010e11a2046c0150156124c00180ff13d6275c4fa83f313e1021e28982ff086204a2042c0150006020400a80ab0926000c4eb8e3d13e1020e4eb89f509d6267a040c25913d501ce21c80ab09260e1a031ce3d13f5014620d8062809f02dc00a404b81de1ee41d78120802300446e4403b811a0052004c4390321001e6bf82e71bd9000e04d8503009e000c05680030316020a001c0150076001402580030016023c00380811ef201445a68f0105b60b24163862105be3d7c042892d1222021c039872109e213ec004809d0349021e0258f01000a124c232811724ea3e5a042c04b07ea00ea028c08100963d7c001800701ca069201dc0150102012c7af8f79000a002c0478003000e24e456582e10076043424b80868077005400280071272023c565844d0096301c7bc8b4d05b63c0416f86210c2a187c16382c9007613c42168c091a9a100c2a2894a8077005451b8005011e2b2c49c8fa1010a1404004809d00a2224409e831501f10026004803b023a04f40ad92791d6639447cb829103d611946bd81111f3d0206040818b015a020e2498083023102b600a818b000e0014005808f0006012c041811301960394056893907962b2a056c005015a2fc42fb8a62815b296c0c7888c8103020402580b1000e000c0d24081800a0394757808109262fda040c0070096002c0728081015a2f7c3108147059e0a8c17480b10222370405a815b02ce02cc230808521b102d67518cb71d3502061748f18809f001402740078096005404180031a3a12bc003833d0016183c0478005089602041c48c3522be37ac1d583b322b210748ae4085800a13f427a8938810700142a8404b800e09d2024cfb707523f0a003cb4d000e000c07d8341115e060a01ec015017a01c42244007807a001c2388b4c807b001c5a682c50c96000c00280d9007a01240259337264e0a9403084991851012e00a800501690126162921f25ce0054001800724a6069408c403d802a494c0478007058a487c3258003000a050c1c4896f0235001e00a800301f6192c162921f169a18ec0038103007a01247bd82e70682433a024c00305d20b941a08f96807b00545a6810d0206043c06c863b058a487c005800301f6001402482e905ce00f41d28d9f1b8202140258dbe807b005431d8b4d01b2043c081810d000603ec01e804905ce0ba41a08189083a4352024c2c5243e2d34024800301f6192c04183a50136062433681b5017d026e00183408107002c00180051ae635dc1728d7b010a35e4025c34d123d00f61d7803d1aee0b941a08d7a807b0ba417383411b81001e239800680330054322801509d2195c0478083009615ec9228613003200f41c68475258e0a5c785901a8097012c1524083802a023c04d84e30156012c23080d3019a00540558a630136138c274865709e6126c041863d03564c5453d4083802a02ac22480832391034e00a808f05e2002c48440cd961e27aa041c43308722942025c015011e138c274857b0af20054055804b010618ac1788a63149e0fa4539408393d627d44eb80a90615012e06989f08083019c1d19044807b2eec23b8f711b5e010400a8645007a0aec11082230d8d01067b88bbb0032017c01ec01501561d2a00dd2450029006600a8ac709c6006400b8083003602ac020847b007a0124021804b0d8e10741cf80cd0c7a15e415c4041958e010423a843c81ab46c48e483ab1c41033600a86430c660332025c04b0092010c35c86c7089217b4102406380c60352099c4f708b104c69278ff2825b3fcc39991dc82530144052840e824340848e784b72389046e0d281988187030c80783b31b25030e1d380c2820f2424178891e81870eac6cb40238186109404e80088043007401085410046092411f4101814214a202cc09d00b102ce0598425001103fe12c801481f339440a68f5281ef12bc00a40f386b20164139840681df38b411e8d9c81d341d483483a91b51035604d803a81a70bc453d40c780c6026c23c40c389660f7a004c4d30011030626a80088167135c00440a7879a0022052c3d5001102862828008813b1384004409b89ba002204cc4db0011021e002840c810b0014059408389d211fa03cd2a3020205ca039c4f5033501b61978e42802b027400a406b9e4627d2034c0d5018d018e22b800880af1394060402f814a00ba029c1df13e501360618008807713440044031833a192c2b0402589560a7c01d8025001630d2012c4ab00760e24001829f08820684273850904aa051c1a280250b0a4184683808700b21b34365933b265e01345898ed7013201b4018802721522c14702404d9a0e4a8c03182731c0a42a49f99144804b02840e692a3141d005607c8a81002a01341548053001223ac0128015148218ac65c405380a6020c0264053809a03e43618a80809b2bfc5968015148200943158e3a804b04a44fb401580a62bfc07c8a81002a11342298ad9001204ec01280a6802b01e40298aff002a00240428b2d09ee1f143e793130b6a0ca408d89f7014e22743c04015809a23ac57f84fd002a265407c8a8100a61efc90187cf262648ec1dd85b50652048408e8323064208bc30f859d0b522ab492a806a809b03e4540805300e639ac0ce843f00ae026c0264057801203e45408b2d26ca)))) (q (q (ReplayFast.packedGroup 6 0x6424d83ab0732121c53a8d1d259e184c60d84790216360a015c00914c6125c52d80190022306c7d9800905ce0d048b340298012126c5394027802a002424984ad095e296c2268a73004e13dc3bd4023883e0142009c63f0029004600c89ff18ad003600a8011001a12a400983eb0af6021400a84a909d238cc1f5857b149a048c118863d073e0614375401393ae00244d789f50026004400680231506055c3ea81250cee267c679802912c5008e01584f1004500ae00a84a900a208ca011c015245a10c40508e44802716e44f9800d00ae0042006c01113d600344eb84f70936004c01581b90eea47b4616802313ea0f244f8402b8012126c27b89b508720f2427c8513093a26c42da877713e602443b2802a8027037c00a400d810a004c4f5801109ee126c303800c80570eec8f180a4804706ec035400d801227ac24d84f7136a23fc21c84eb093a0f4c27c8fdd133627cc4d885b50652450429c802312ba07240064013802a49040048013001623fa009c9eb002202140dc877523da30b404485bf0016242a008c0110026275c4f5802b0866002c480402b93d61364011c00b0781004e008801308960052009c0150022138c254801301da2eec309861900c2190a009c0230022004c05080150012004427184a9005614c409192c717ae008c009842925d20d042168425005a01ec4f98253133e04940618fed202a162c812402d801201d415985f30b4e48c2015c0150022008c0098521099d004e004801509c612a42958123002608cc61180610b01004600a801101c200ac4dd843513e900ae01189f1001226bc01589f48023005401184ad1e2202a422489eb0022002453189dd15f200ae1978e368047005418280152482008a012d21d0029008e00a8633095a34744f5844901520214008c49b1a5e442a002c011000a002c0018902800b0014010c0090bfd00462c98009802200840118025002a002402980ab092623a457e802b25b1008e01080230076004456b40258042008e01180530c5610e4012802100e60052012c31f15f1008607f803b159600840124011802a1024008402b889a009c3a84025873a2bba008c00b1276002c01d8931004a002c0048011002a1d4422680250156124c013d23323da04ca012c015001609644a440118022014a011c01500a6486c004800b112600ec49880cf073a24ea010c0ff0012014c01d8acb019e2372008d2d9112500260ce8039009a03fc224802106b2013402280ff012a00e4005802312aa002461280150156000c08181dd241a002c0a382550022313c75082e91cb1008e00a835900420254026804501fe013c001800b06aa00e40a3803b01560d1490d82ab043e00d4739863f01ae040c309861100463c4c1a18481025603c41c8849f0cca388c01580248047051c0018657013a058401381e30096084c2cf86e10045009e01d8345193a49e45ed80e901de00ac0248ee3004e31d2012c0251db900ae1d48ef5004b009c0314021805600e40108359055600c4012826901e6058c0b4811308c60c942b04025802a02ac1aa8021005600cc0818039009a00941ac82ab028e002c01d838908920d14016403382e605ac089809f025d00ae00a835900420aac1aa80ab021e4a8c02f808102e6051418d812e80430054026835506b200e4055802b262e043c15a82e302e605ac90d865700ba0d0c240873d02560084130402b80720d6401582b4805b255461a800900b100ae0278039009a03fc2248359008600ec1c48015006a03fc90d81fb052a051c029862b01560d1473981030056016c019802d00c641cc5bb89da80c722b463a817b1f8100ce7108d651b6a360c6d3817b00660e5c12d8dd923ce0ba46e4405b868a0ebc02d8bff1ad60f8c6ab405b8d161b3c02d81271b51016e0cb928d02ee361a015c34500b200ac6af8e031b4200cc0bd850f06660aba015c05b0056009c745405b81460ea402d867d0d024cbc36780631ec2415c73d82e90846069c075806e80c731d49c28fae80b337fc82d8fab0d12428a027c01701c6420a021c07f002e010c841404d802a096404b85608073005401c84ed06f6013c656403980720054055849300760964656819d197e0ca434b8059009a002c4968c3503aa24e202cc5a702560d0a01cce39002a000c031857b03ba00ec1c48259033a0d642f485ed0072192c0958059011611840058c35010613f40f34083802a014c055810f021222c4169820c81034a8c82f4063802a2b2431f861104b232b41a1812b0b8e09ea029c00313ae0054001825913d6014c0418087015e486c01d80ab0926020403189b9025a26f2043c4090029018e00a800304b227ac0408083243600ec0558493010e018c4e74087802a096400189eb08660054001825913d60204041921b007602ac24984f707a6144c09889ca8107002c00189088103014c001803b13c1014e00a8081000609644f5843900a606741ac829500760ee45bb4081802a014c656800309da013c1bd89f4809f193c027405380060204041805313e9020e920801480a70054040921b00a6000c01d83b912c6242414c8b7701fe10e44f54053802a173c05584930006275c07f89eb0872020c721849d02ea0ca4029408580162412040c0030076272400a8003010a0dfc04685ad13ae228c4f883990102005422686290156) (q (ReplayFast.packedGroup 5 0xee4675801c803f02a4178804a803b10bc75a838906da0af405384f5009d005e008800f000e062c00180830a321ddc3a9807f1fe60082008c0070006020403f400f806e001c030800300fe020400780db1e1e03f40fc82a2801f067c001805b000e01fc0408021006e003c1c18011043604141514011806e001c030807b0d720374221806a801f000c003807f010200dc8af800f01fa007400b801f150e018a007c2e71f59001e0308003003200440038037011e017c012861308f211dc085802300fe003c0d6841f023d017e0478037000e016c001805f018e045c230821b00fe0a8c241872a80bf039c0214023811e045c012861501b6039c02f807325d2008a003c05b011a02441d98061002200dc04781890436001a048c08d00b601840088003001a107c01b808f0312086c0fc8007076201fc08f808505ce110c5eb8fa6811b0184008808d011f006460d408d9f6a0b9c045c03722d102261cc807e810f27ac21c89fa810b126c041c9eb05e200e2040c497004101fe02882f113ad01ee001839f003e03d480d407980a20bc44ee40758b9a0e841d68069237501ce99392e9020101be24b849b159501560318092805f3cd48c7914320ba3b5402a814f005d013e06a804f1c1e0e9c713404f87663ffa024c04f07060122004c009020d003e004800e80d7002420840658012032200acf110029018e004939a80c3298400a405f80124cda02dc64500290166319801480af15ec00a4053801229d2028c00914c5013e0048a5a809b002441d404b80122942024c009149d011600488b8808700240d2403b801229fa01cc00914e500de0048340806b00244d74033801229ea018c009150900b62bc8014805712b400a402780120ada006c031000a005401382f10056000c182832f001a2be4019803700ca27aa006c015004e0bc4001802d13d6221400688a2805b00540048027065e000c178802b01be12b4016849b1c6e2772015c0270006002c018802b00720bc401a4039802a12b400c80e707de3bb422d901b024601e416b4035801a2222019c00d114900c60048015004e002c00182f1006a0cbc48284971c86131c2578d1d0c66242c0188032806b009c1788003006a27d4001802705e20cbc01c8e3713e100e690d8014806b005401382f1000615ec32280e1092627ac19780ba80670e648d7402b801608e2013c0090056009c531402b802a2a2c004802b14c600c48d7839900120d048bc8a0b05ce0b947df90f9188606f48f38326806300242158429239a47241a0895e805b0d048bc402b802a0024001802b0c66298468e84c70936298a015c02b00120054531849714b6) (ReplayFast.packedGroup 4 0x88c02d4017800e4b8a008c003002a004417889f48023005401d40018862001c030801500060004008852f0a62016c700801b0852006427386150d720aec03f8223010200dc0498055208a0194024802e8023020c0088431087201e41cc849b09ee007401b8017069200ea00ed065085241da00bc09308521442000c431000e018400a8003018a00040448011810e0bc4018843900a500060fd801500c210c400380c513fe000c008906500024b8c0e791b8800345241a68001237610b48db850f007100068a48431186e0134000808a8023021403f400f80520142003c061002a003c021801106fe005c2e68421054e001c006401780220dfc0078043006e018400a801708361074224825f003e01a4095801d00c60e8c8b7401f889213b420d825f0b5216748a681c30172150403b401d80d204ac0319184802f00440078043006e018400a800d075a001c00b8423079e01d2003c007001e004400a800301520bc4024401786fe4e641e385a900c601a48c24011801e010c0038015006e01840018011002e10c404184330872007c00e8423085610a411d8eb5004e3c3c9568b8103f201f200ec00f0086000c00a801700c2001c04184330872007c2768431002200dc0c5801d0b6a1734213842d054e16a411d8cf5008e3d145a580c0803b))) (q (ReplayFast.packedGroup 3 0xfec9b59270800b0014006c02b0001002e02c8007005a004a004c0f70001001e00180068003000c000800780160022000c01500020034003806100a2005c01b841f001e014c24d84f723aa4604172910104364b8a007c001001a005c00a8051083a00441cc85bb0842003c8dd4017802a01840198001002a01440088007260613c427e80990a55005601b8001001a005420f801e802b005c02e8001001a1074003801d0082005400186570032006c30a803f01a2018c190803d18863d5c08a401f80020034003841d003a019c822801f0042121c2418af31ed10086001807e803f001c2958003183601bc03f401d802e) (q (ReplayFast.packedGroup 2 0x124c27b80110732003a008c00109262ce421c806c801b0004249803900660fcc01d4007800a002c0008009001a001c249801100a2004c01c805709ee2dec02480330b5a0e6416a92710ea61d8496c87d7008a4dc403880628027000c01a4011800a002c00080090926000c17889eb13e2275c1cc84f7001f) (ReplayFast.packedGroup 0 0x210012001c002800b0006003452b800d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38951 : (runProg 6 (evenMask 217) (s38951,get4 s38951 0) p38951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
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
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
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
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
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
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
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
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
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
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h50 h52 h54 h63 h64 h76 h91 h94 h100 h103 h107 h114 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38951 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4219 u107 107),Z7365,(R u1 Z4 1)⟩,⟨Z973,Z5415,Z973,Z973⟩,⟨Z1961,Z6184,Z1961,Z1961⟩,⟨(R u57 Z2947 57),Z6859,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4687 u50 50) u114 114),Z7494,(R (R Z297 u69 69) u72 72)⟩,⟨(R u7 Z1132 7),(R (R Z5641 u50 50) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2193,Z6406,Z2193,Z2193⟩,⟨Z3355,Z6941,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z574 76),Z5077,Z7627,(R u76 Z574 76)⟩,⟨(R u28 Z1409 28),(R Z5807 u107 107),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u63 Z2420 63),Z6614,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3548,Z7044,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z720 7),Z5275,Z7791,(R u7 Z720 7)⟩,⟨Z1717,Z5996,Z1717,Z1717⟩,⟨(R (R Z2715 u100 100) u114 114),Z6758,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3787,Z7222,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4393,(R Z7390 u52 52),(R u65 Z33 65)⟩,⟨Z1012,Z5547,Z1012,Z1012⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6236,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u121 Z2963 121),Z6875,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4944,Z7540,(R u7 Z340 7)⟩,⟨Z1203,Z5730,Z1203,Z1203⟩,⟨(R u36 Z2253 36),Z6448,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3415,Z6966,Z3415,Z3415⟩⟩,⟨⟨Z605,Z5123,(R Z7671 u52 52),Z605⟩,⟨(R Z1496 u94 94),Z5832,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2489,Z6656,Z2489,Z2489⟩,⟨Z3616,Z7115,Z3616,Z3616⟩⟩,⟨⟨Z800,Z5336,Z7812,Z800⟩,⟨(R u36 Z1819 36),(R Z6024 u52 52),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2769,Z6785,Z2769,Z2769⟩,⟨Z3831,Z7262,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4519 u107 107),Z7437,(R u65 Z65 65)⟩,⟨Z1049,(R (R Z5575 u50 50) u114 114),Z1049,Z1049⟩,⟨(R Z2054 u39 39),Z6296,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6893,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z5008,Z7572,(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R Z5759 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6492,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3455,(R Z6990 u52 52),Z3455,Z3455⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5165,Z7706,(R (R Z649 u69 69) u79 79)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R Z5860 u50 50) u114 114),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127)⟩,⟨(R u121 Z2551 121),Z6688,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3670,Z7159,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z854 65),Z5371,(R Z7832 u52 52),(R u65 Z854 65)⟩,⟨Z1888,Z6074,Z1888,Z1888⟩,⟨(R u63 Z2843 63),Z6809,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3874,Z7284,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4611 u107 107),(R Z7466 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5618 u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2131 u107 107),Z6352,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6918,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z476,Z5038,Z7607,Z476⟩,⟨(R u28 (R u27 Z1343 27) 28),Z5784,(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨(R u126 Z2384 126),Z6576,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3501,Z7019,Z3501,Z3501⟩⟩,⟨⟨Z685,Z5198,(R Z7774 u52 52),Z685⟩,⟨(R u1 Z1672 1),Z5958,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,Z6724,Z2655,Z2655⟩,⟨Z3722,Z7194,Z3722,Z3722⟩⟩,⟨⟨(R Z914 u114 114),Z5390,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1924,Z6142,Z1924,Z1924⟩,⟨Z2910,Z6831,Z2910,Z2910⟩,⟨(R Z4087 u107 107),Z7327,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4259,Z7373,(R u1 Z11 1)⟩,⟨(R u28 Z981 28),(R (R Z5515 u50 50) u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1966,Z6200,Z1966,Z1966⟩,⟨(R u121 Z2951 121),Z6863,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4905,(R Z7499 u52 52),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z5648,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2200,Z6422,Z2200,Z2200⟩,⟨Z3375,Z6950,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5082 u50 50) u114 114),Z7637,(R u76 Z581 76)⟩,⟨Z1459,(R Z5814 u107 107),Z1459,Z1459⟩,⟨Z2454,Z6626,Z2454,Z2454⟩,⟨Z3575,Z7054,Z3575,Z3575⟩⟩,⟨⟨Z728,(R (R Z5286 u50 50) u114 114),Z7795,Z728⟩,⟨(R (R Z1759 u100 100) u114 114),Z6004,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2731,(R Z6762 u52 52),Z2731,Z2731⟩,⟨Z3805,Z7226,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4411,Z7396,(R u1 Z37 1)⟩,⟨(R Z1020 u92 92),(R (R (R Z5553 u50 50) u107 107) u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6248,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6879 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4950,(R Z7544 u52 52),(R u7 Z344 7)⟩,⟨Z1207,(R (R Z5739 u50 50) u114 114),Z1207,Z1207⟩,⟨Z2280,Z6462,Z2280,Z2280⟩,⟨Z3425,Z6970,Z3425,Z3425⟩⟩,⟨⟨Z615,(R (R Z5142 u50 50) u114 114),Z7675,Z615⟩,⟨Z1553,(R (R Z5839 u50 50) u114 114),Z1553,Z1553⟩,⟨(R Z2501 u128 128),Z6664,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3644,Z7138,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z814 1),(R Z5343 u107 107),(R Z7817 u52 52),(R u1 Z814 1)⟩,⟨(R u36 Z1825 36),Z6032,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2806 126),(R Z6791 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3839,Z7266,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4539,Z7453,(R u65 Z69 65)⟩,⟨Z1067,Z5582,Z1067,Z1067⟩,⟨(R (R Z2082 u72 72) u100 100),Z6308,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6897,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z436,Z5017,Z7582,Z436⟩,⟨(R u121 Z1271 121),Z5766,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2328,Z6508,Z2328,Z2328⟩,⟨Z3469,Z7003,Z3469,Z3469⟩⟩,⟨⟨Z653,(R (R Z5172 u50 50) u114 114),Z7714,Z653⟩,⟨(R u28 Z1612 28),Z5869,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2634 u52 52) u59 59),Z6698,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,⟨Z3677,Z7166,Z3677,Z3677⟩⟩,⟨⟨Z875,(R (R Z5376 u50 50) u114 114),Z7843,Z875⟩,⟨(R Z1897 u39 39),Z6082,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u103 Z2857 103),Z6813,(R u103 Z2857 103),(R u103 Z2857 103)⟩,⟨Z3878,(R Z7290 u52 52),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z247,Z4633,(R Z7472 u52 52),Z247⟩,⟨Z1105,Z5625,Z1105,Z1105⟩,⟨(R Z2159 u46 46),Z6370,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3320,Z6924,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5044 u50 50) u114 114),Z7613,(R u76 Z480 76)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z5792 u107 107),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R u126 Z2391 126),Z6581,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,Z7023,Z3517,Z3517⟩⟩,⟨⟨Z696,Z5222,Z7778,Z696⟩,⟨(R u1 Z1678 1),Z5968,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2660,Z6728,Z2660,Z2660⟩,⟨Z3738,Z7199,Z3738,Z3738⟩⟩,⟨⟨(R u27 Z926 27),Z5395,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1937,Z6150,Z1937,Z1937⟩,⟨Z2917,(R Z6837 u52 52),Z2917,Z2917⟩,⟨Z4107,Z7337,Z4107,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4279 u107 107),(R Z7381 u52 52),(R u1 Z16 1)⟩,⟨Z997,Z5519,Z997,Z997⟩,⟨Z1972,Z6210,Z1972,Z1972⟩,⟨(R u121 Z2955 121),(R Z6867 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4914,Z7518,(R u7 Z312 7)⟩,⟨(R u7 Z1148 7),(R Z5717 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2213 u59 59),Z6428,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨Z3382,Z6954,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z590 76),(R Z5106 u107 107),Z7655,(R u76 Z590 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5820,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2472,Z6636,Z2472,Z2472⟩,⟨Z3585,Z7069,Z3585,Z3585⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5299 u50 50) u114 114),Z7800,(R Z779 u12 12)⟩,⟨(R Z1763 u114 114),Z6009,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6771,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3818,Z7242,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4439,Z7415,(R u1 Z41 1)⟩,⟨Z1025,Z5562,Z1025,Z1025⟩,⟨Z2030,Z6269,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6884,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4973 u50 50) u114 114),(R Z7550 u52 52),(R u1 Z398 1)⟩,⟨Z1226,Z5748,Z1226,Z1226⟩,⟨(R (R Z2289 u100 100) u107 107),Z6470,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3443,Z6976,Z3443,Z3443⟩⟩,⟨⟨Z624,(R (R Z5151 u50 50) u114 114),(R Z7683 u52 52),Z624⟩,⟨(R u63 Z1563 63),Z5847,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2506 u128 128),Z6674,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3651,Z7145,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z830 1),Z5347,Z7824,(R u1 Z830 1)⟩,⟨(R u36 Z1833 36),Z6046,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 Z2818 126),Z6799,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3859,(R Z7270 u52 52),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4567 u50 50) u114 114),Z7457,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u69 69),Z5605,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2091 57),Z6326,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3198 126),Z6908,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z5024 u107 107),Z7598,(R Z461 u12 12)⟩,⟨(R u28 Z1291 28),Z5772,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2342,Z6516,Z2342,Z2342⟩,⟨Z3473,Z7010,Z3473,Z3473⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5178 u50 50) u114 114),Z7722,(R (R Z675 u30 30) u46 46)⟩,⟨Z1640,Z5906,Z1640,Z1640⟩,⟨Z2640,(R Z6710 u52 52),Z2640,Z2640⟩,⟨Z3707,Z7175,Z3707,Z3707⟩⟩,⟨⟨Z892,Z5380,Z7847,Z892⟩,⟨Z1902,(R Z6094 u52 52),Z1902,Z1902⟩,⟨Z2888,Z6817,Z2888,Z2888⟩,⟨Z3882,Z7298,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4651 u50 50) u114 114),Z7478,Z270⟩,⟨Z1115,Z5630,Z1115,Z1115⟩,⟨Z2173,Z6380,Z2173,Z2173⟩,⟨Z3326,Z6929,Z3326,Z3326⟩⟩,⟨⟨Z485,Z5052,Z7619,Z485⟩,⟨(R u28 (R u27 Z1395 27) 28),(R Z5797 u107 107),(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨Z2401,Z6589,Z2401,Z2401⟩,⟨Z3524,Z7027,Z3524,Z3524⟩⟩,⟨⟨(R Z703 u94 94),Z5231,Z7782,(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),Z5978,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2664,Z6748,Z2664,Z2664⟩,⟨Z3756,Z7209,Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z964 u67 67) u87 87) u91 91),(R (R Z5403 u50 50) u114 114),(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6160,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2926 u128 128),Z6851,(R Z2926 u128 128),(R Z2926 u128 128)⟩,⟨Z4139,Z7342,Z4139,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4371,(R Z7386 u52 52),(R u65 Z22 65)⟩,⟨Z1003,Z5537,Z1003,Z1003⟩,⟨Z1976,Z6218,Z1976,Z1976⟩,⟨(R u121 Z2959 121),Z6871,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4919,Z7533,(R u7 Z336 7)⟩,⟨Z1195,Z5725,Z1195,Z1195⟩,⟨Z2245,Z6440,Z2245,Z2245⟩,⟨Z3388,Z6958,Z3388,Z3388⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5113,Z7659,(R (R u76 Z597 76) u92 92)⟩,⟨Z1485,(R (R Z5825 u50 50) u114 114),Z1485,Z1485⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6646 u52 52),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3595,Z7098,Z3595,Z3595⟩⟩,⟨⟨(R Z783 u12 12),Z5310,Z7808,(R Z783 u12 12)⟩,⟨(R u36 Z1773 36),Z6016,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2761,Z6775,Z2761,Z2761⟩,⟨Z3826,Z7258,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4455,(R Z7421 u52 52),(R u1 Z45 1)⟩,⟨Z1044,Z5568,Z1044,Z1044⟩,⟨(R u36 Z2047 36),Z6278,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R Z3092 u52 52) u59 59) u64 64),Z6888,(R (R (R Z3092 u52 52) u59 59) u64 64),(R (R (R Z3092 u52 52) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4985 u50 50) u114 114),Z7557,(R u65 Z418 65)⟩,⟨(R (R Z1233 u72 72) u87 87),(R (R (R Z5755 u50 50) u107 107) u114 114),(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨Z2313,Z6480,Z2313,Z2313⟩,⟨Z3449,Z6981,Z3449,Z3449⟩⟩,⟨⟨Z635,(R Z5158 u107 107),Z7699,Z635⟩,⟨(R u63 Z1569 63),(R (R Z5854 u50 50) u114 114),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2544 121),Z6680,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3658,(R Z7150 u52 52),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z847 65),Z5363,(R Z7828 u52 52),(R u65 Z847 65)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6056,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u63 Z2827 63),Z6803,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3863,Z7278,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4591 u107 107),Z7462,(R u36 Z160 36)⟩,⟨Z1079,Z5610,Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z6340,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6912,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u76 Z469 76),Z5032,Z7602,(R u76 Z469 76)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5777 u50 50) u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2347,(R Z6526 u52 52),Z2347,Z2347⟩,⟨Z3491,Z7015,Z3491,Z3491⟩⟩,⟨⟨Z679,Z5183,Z7769,Z679⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5942,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2646,Z6716,Z2646,Z2646⟩,⟨Z3716,Z7185,Z3716,Z3716⟩⟩,⟨⟨Z907,(R Z5385 u107 107),(R Z7851 u52 52),Z907⟩,⟨(R u103 Z1909 103),Z6108,(R u103 Z1909 103),(R u103 Z1909 103)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6824,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,⟨Z3886,(R Z7318 u52 52),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4679 u50 50) u114 114),(R Z7484 u52 52),Z293⟩,⟨(R Z1124 u94 94),Z5636,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2185,Z6392,Z2185,Z2185⟩,⟨Z3341,Z6934,Z3341,Z3341⟩⟩,⟨⟨(R u27 Z512 27),Z5065,Z7623,(R u27 Z512 27)⟩,⟨(R u28 (R u27 Z1401 27) 28),(R (R (R Z5802 u50 50) u107 107) u114 114),(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨Z2408,Z6602,Z2408,Z2408⟩,⟨Z3534,(R Z7032 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5262 u50 50) u114 114),Z7787,(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z5986,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2701,Z6753,Z2701,Z2701⟩,⟨Z3760,Z7218,Z3760,Z3760⟩⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z5408,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z1955,Z6172,Z1955,Z1955⟩,⟨(R u57 Z2935 57),Z6855,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4175,(R Z7351 u52 52),Z4175,Z4175⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4223,Z7367,(R u1 Z5 1)⟩,⟨(R u28 Z975 28),Z5511,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1962,Z6188,Z1962,Z1962⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z6860,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨(R Z298 u69 69),Z4711,Z7495,(R Z298 u69 69)⟩,⟨(R u7 Z1135 7),Z5643,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,Z6408,Z2194,Z2194⟩,⟨Z3357,Z6943,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z576 76),Z5078,(R Z7628 u52 52),(R u76 Z576 76)⟩,⟨(R u28 Z1412 28),(R Z5808 u107 107),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2423 u39 39),Z6618,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3550,Z7045,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z722 7),(R Z5278 u107 107),(R Z7792 u52 52),(R u7 Z722 7)⟩,⟨(R u36 Z1723 36),Z5998,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6759,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3789,Z7223,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4399 u50 50) u114 114),(R Z7393 u52 52),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1015,Z5549,Z1015,Z1015⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6240,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u121 Z2964 121),(R Z6876 u52 52),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4946 u50 50) u114 114),Z7541,(R u7 Z341 7)⟩,⟨Z1204,(R (R Z5732 u50 50) u114 114),Z1204,Z1204⟩,⟨Z2254,Z6452,Z2254,Z2254⟩,⟨Z3418,Z6967,Z3418,Z3418⟩⟩,⟨⟨Z606,Z5138,Z7672,Z606⟩,⟨(R Z1497 u94 94),Z5833,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2491,Z6658,Z2491,Z2491⟩,⟨Z3619,Z7122,Z3619,Z3619⟩⟩,⟨⟨(R u76 Z803 76),Z5338,(R Z7813 u52 52),(R u76 Z803 76)⟩,⟨(R u36 Z1820 36),Z6026,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2770,Z6786,Z2770,Z2770⟩,⟨Z3833,(R Z7263 u52 52),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4523,Z7438,(R u65 Z66 65)⟩,⟨Z1054,Z5577,Z1054,Z1054⟩,⟨(R u103 Z2058 103),Z6300,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z3121 u92 92),Z6894,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u65 Z428 65),Z5010,(R Z7576 u52 52),(R u65 Z428 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5761,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2321 u61 61),Z6500,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3456,Z6991,Z3456,Z3456⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5166 u50 50) u114 114),Z7708,(R Z650 u69 69)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),Z5863,(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2613,Z6690,Z2613,Z2613⟩,⟨Z3671,Z7160,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z856 65),(R Z5373 u107 107),Z7834,(R u65 Z856 65)⟩,⟨(R Z1893 u39 39),Z6076,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R Z2848 u39 39),Z6810,(R Z2848 u39 39),(R Z2848 u39 39)⟩,⟨Z3875,(R Z7285 u52 52),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4615 u107 107),Z7468,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5619 u50 50) u107 107) u114 114),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2136,Z6356,Z2136,Z2136⟩,⟨Z3317,Z6919,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z477 76),Z5040,Z7608,(R u76 Z477 76)⟩,⟨(R u28 (R u27 Z1344 27) 28),Z5786,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨(R u126 Z2386 126),Z6577,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3503,(R Z7020 u52 52),Z3503,Z3503⟩⟩,⟨⟨Z687,(R (R Z5202 u50 50) u114 114),Z7775,Z687⟩,⟨(R u1 Z1674 1),Z5960,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2656,Z6725,Z2656,Z2656⟩,⟨Z3733,Z7195,Z3733,Z3733⟩⟩,⟨⟨(R Z915 u114 114),(R (R Z5391 u50 50) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1925,Z6144,Z1925,Z1925⟩,⟨Z2911,Z6832,Z2911,Z2911⟩,⟨Z4091,(R Z7330 u52 52),Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4263,(R Z7375 u52 52),(R u1 Z12 1)⟩,⟨Z982,Z5516,Z982,Z982⟩,⟨Z1968,Z6202,Z1968,Z1968⟩,⟨(R u121 Z2952 121),Z6864,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z307 7),Z4908,Z7506,(R u7 Z307 7)⟩,⟨(R u7 Z1143 7),Z5650,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z6424,Z2207,Z2207⟩,⟨Z3376,Z6951,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z583 76),Z5083,Z7639,(R u76 Z583 76)⟩,⟨Z1461,(R (R Z5817 u50 50) u114 114),Z1461,Z1461⟩,⟨Z2459,Z6628,Z2459,Z2459⟩,⟨Z3581,Z7055,Z3581,Z3581⟩⟩,⟨⟨Z758,(R (R Z5292 u50 50) u114 114),(R Z7796 u52 52),Z758⟩,⟨(R Z1760 u100 100),Z6005,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2735,Z6763,Z2735,Z2735⟩,⟨Z3806,Z7232,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4427,Z7405,(R u1 Z38 1)⟩,⟨(R Z1021 u92 92),Z5559,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6252,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6880,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z387,Z4966,Z7546,Z387⟩,⟨Z1219,(R (R Z5740 u50 50) u114 114),Z1219,Z1219⟩,⟨(R u76 Z2281 76),Z6466,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3427,Z6973,Z3427,Z3427⟩⟩,⟨⟨Z620,Z5146,(R Z7676 u52 52),Z620⟩,⟨(R u27 Z1554 27),(R (R Z5840 u50 50) u114 114),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2503 u128 128),(R Z6666 u52 52),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3645,Z7139,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z817 1),Z5344,Z7818,(R u1 Z817 1)⟩,⟨(R u36 Z1827 36),Z6036,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u126 Z2807 126),Z6793,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3841,Z7267,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4543,Z7454,(R u65 Z70 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5584,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2083,Z6316,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6898,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z440,Z5019,Z7584,Z440⟩,⟨(R u121 Z1279 121),(R (R Z5768 u50 50) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2330,Z6509,Z2330,Z2330⟩,⟨Z3470,Z7004,Z3470,Z3470⟩⟩,⟨⟨Z654,Z5173,Z7718,Z654⟩,⟨Z1614,Z5874,Z1614,Z1614⟩,⟨(R (R Z2635 u52 52) u59 59),(R Z6702 u52 52),(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,⟨Z3679,(R Z7168 u52 52),Z3679,Z3679⟩⟩,⟨⟨Z885,Z5377,(R Z7844 u52 52),Z885⟩,⟨(R u103 Z1898 103),Z6084,(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R u103 Z2863 103),Z6814,(R u103 Z2863 103),(R u103 Z2863 103)⟩,⟨Z3879,(R Z7292 u52 52),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z267,Z4635,Z7474,Z267⟩,⟨Z1106,(R (R Z5626 u50 50) u114 114),Z1106,Z1106⟩,⟨(R Z2161 u46 46),Z6374,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3321,Z6925,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5045 u50 50) u114 114),Z7614,(R u76 Z481 76)⟩,⟨(R u27 Z1352 27),(R Z5793 u107 107),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u126 Z2393 126),Z6584,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,Z7024,Z3519,Z3519⟩⟩,⟨⟨(R Z699 u94 94),Z5224,Z7779,(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),Z5972,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,(R Z6729 u52 52),Z2661,Z2661⟩,⟨Z3739,(R Z7200 u52 52),Z3739,Z3739⟩⟩,⟨⟨(R u27 Z935 27),(R (R Z5397 u50 50) u114 114),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6152,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2920,Z6848,Z2920,Z2920⟩,⟨Z4123,Z7338,Z4123,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4283,Z7383,(R u1 Z17 1)⟩,⟨Z999,(R Z5533 u107 107),Z999,Z999⟩,⟨Z1973,Z6212,Z1973,Z1973⟩,⟨(R u121 Z2956 121),Z6868,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4915 u50 50) u114 114),(R Z7520 u52 52),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5719 u50 50) u107 107) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,Z6430,Z2242,Z2242⟩,⟨Z3384,Z6955,Z3384,Z3384⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5107,Z7656,(R (R u76 Z593 76) u92 92)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5821,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6638,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3589,Z7076,Z3589,Z3589⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5300 u50 50) u114 114),(R Z7801 u52 52),(R Z780 u12 12)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6010,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6772,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3823,Z7244,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4443,Z7416,(R u1 Z42 1)⟩,⟨Z1028,Z5563,Z1028,Z1028⟩,⟨(R u36 Z2041 36),Z6270,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z3046 121),Z6885,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4975,Z7552,(R u1 Z404 1)⟩,⟨(R (R Z1229 u72 72) u87 87),Z5750,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2295,Z6472,Z2295,Z2295⟩,⟨Z3445,Z6977,Z3445,Z3445⟩⟩,⟨⟨Z625,Z5152,Z7686,Z625⟩,⟨(R u27 Z1565 27),Z5848,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2507,Z6676,Z2507,Z2507⟩,⟨Z3653,Z7146,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z840 65),Z5348,(R Z7825 u52 52),(R u65 Z840 65)⟩,⟨(R u36 Z1836 36),Z6048,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2821 u114 114),Z6800,(R Z2821 u114 114),(R Z2821 u114 114)⟩,⟨Z3860,Z7273,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4573,Z7458,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5606,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u57 Z2095 57),Z6328,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),Z6909,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z5025 u107 107),Z7599,(R Z462 u12 12)⟩,⟨(R u28 Z1302 28),(R (R Z5774 u50 50) u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2344,Z6518,Z2344,Z2344⟩,⟨Z3475,Z7011,Z3475,Z3475⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5179 u50 50) u114 114),Z7723,(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5918,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2642,(R Z6712 u52 52),Z2642,Z2642⟩,⟨Z3708,Z7179,Z3708,Z3708⟩⟩,⟨⟨Z895,(R Z5382 u107 107),(R Z7848 u52 52),Z895⟩,⟨Z1903,Z6097,Z1903,Z1903⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6821,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z3883,Z7301,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z272,Z4659,Z7480,Z272⟩,⟨Z1118,(R (R Z5632 u50 50) u114 114),Z1118,Z1118⟩,⟨Z2177,Z6382,Z2177,Z2177⟩,⟨Z3328,Z6931,Z3328,Z3328⟩⟩,⟨⟨Z486,Z5054,Z7620,Z486⟩,⟨(R u28 (R u27 Z1396 27) 28),(R Z5798 u107 107),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨Z2402,Z6592,Z2402,Z2402⟩,⟨Z3525,Z7028,Z3525,Z3525⟩⟩,⟨⟨(R Z704 u94 94),Z5237,Z7783,(R Z704 u94 94)⟩,⟨(R u65 Z1698 65),Z5980,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z6749,Z2665,Z2665⟩,⟨Z3757,Z7210,Z3757,Z3757⟩⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R (R Z5404 u50 50) u114 114),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1952,(R Z6162 u52 52),Z1952,Z1952⟩,⟨(R Z2928 u128 128),Z6852,(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨Z4163,Z7347,Z4163,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4379,Z7387,(R u65 Z23 65)⟩,⟨Z1006,Z5538,Z1006,Z1006⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6224,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u121 Z2960 121),(R Z6872 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4931 u50 50) u114 114),Z7534,(R u7 Z337 7)⟩,⟨Z1197,(R (R Z5726 u50 50) u114 114),Z1197,Z1197⟩,⟨(R u36 Z2247 36),(R Z6442 u52 52),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3390,Z6962,Z3390,Z3390⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5118 u107 107),Z7661,(R (R u76 Z598 76) u92 92)⟩,⟨Z1487,(R (R Z5826 u50 50) u114 114),Z1487,Z1487⟩,⟨Z2481,Z6650,Z2481,Z2481⟩,⟨Z3596,Z7101,Z3596,Z3596⟩⟩,⟨⟨(R Z784 u12 12),Z5327,Z7809,(R Z784 u12 12)⟩,⟨(R Z1791 u39 39),Z6018,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2764,Z6776,Z2764,Z2764⟩,⟨Z3827,Z7259,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4457,Z7422,(R u65 Z62 65)⟩,⟨Z1046,(R (R Z5572 u50 50) u114 114),Z1046,Z1046⟩,⟨(R u36 Z2048 36),Z6284,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3105,Z6889,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z421 65),Z4987,Z7558,(R u65 Z421 65)⟩,⟨(R Z1234 u72 72),(R Z5756 u107 107),(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6484,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3451,Z6986,Z3451,Z3451⟩⟩,⟨⟨Z644,(R (R (R Z5159 u50 50) u107 107) u114 114),Z7701,Z644⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R Z5855 u50 50) u114 114),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨(R u121 Z2547 121),(R Z6682 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,Z7152,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5367 u50 50) u114 114),Z7829,(R u65 Z849 65)⟩,⟨Z1871,Z6060,Z1871,Z1871⟩,⟨(R u63 Z2830 63),(R Z6804 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3866,Z7279,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4595 u107 107),Z7463,(R Z162 u12 12)⟩,⟨Z1082,(R (R Z5611 u50 50) u114 114),Z1082,Z1082⟩,⟨(R u121 Z2119 121),(R Z6342 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z3231 63),Z6913,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z470 76),Z5034,(R Z7603 u52 52),(R u76 Z470 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5779,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u126 Z2377 126),Z6530,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3495,Z7016,Z3495,Z3495⟩⟩,⟨⟨Z680,Z5188,Z7770,Z680⟩,⟨Z1659,Z5950,Z1659,Z1659⟩,⟨Z2647,Z6718,Z2647,Z2647⟩,⟨Z3718,(R Z7186 u52 52),Z3718,Z3718⟩⟩,⟨⟨Z911,(R Z5386 u107 107),(R Z7852 u52 52),Z911⟩,⟨(R u103 Z1911 103),Z6112,(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6825,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z4071,Z7323,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4681 u50 50) u114 114),Z7487,(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1126 u94 94),(R (R Z5638 u50 50) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2186,(R Z6394 u52 52),Z2186,Z2186⟩,⟨Z3351,Z6938,Z3351,Z3351⟩⟩,⟨⟨(R Z515 u12 12),Z5069,Z7624,(R Z515 u12 12)⟩,⟨(R u28 (R u27 Z1403 27) 28),(R (R (R Z5803 u50 50) u107 107) u114 114),(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R u63 Z2411 63),Z6604,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3545,(R Z7034 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z714 7),(R Z5268 u107 107),Z7788,(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z5988,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2710,Z6755,Z2710,Z2710⟩,⟨Z3761,Z7219,Z3761,Z3761⟩⟩,⟨⟨Z970,Z5409,Z970,Z970⟩,⟨Z1957,Z6176,Z1957,Z1957⟩,⟨(R u57 Z2936 57),Z6856,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4183,Z7362,Z4183,Z4183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4227,(R Z7368 u52 52),(R u1 Z6 1)⟩,⟨Z976,(R Z5512 u107 107),Z976,Z976⟩,⟨Z1963,Z6192,Z1963,Z1963⟩,⟨(R u121 Z2949 121),(R Z6861 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4713,Z7496,(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),Z5644,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,Z6416,Z2196,Z2196⟩,⟨Z3372,Z6945,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z577 76),(R Z5079 u107 107),(R Z7630 u52 52),(R u76 Z577 76)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5811 u107 107),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u103 Z2429 103),(R Z6622 u52 52),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3566,Z7047,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5279 u50 50) u107 107) u114 114),Z7793,(R u7 Z723 7)⟩,⟨Z1743,Z6000,Z1743,Z1743⟩,⟨(R (R Z2718 u100 100) u114 114),Z6760,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3801,Z7224,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z35,Z4405,Z7394,Z35⟩,⟨(R Z1017 u92 92),(R Z5551 u107 107),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6244,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨Z2965,Z6877,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z342 7),Z4947,Z7542,(R u7 Z342 7)⟩,⟨Z1205,Z5736,Z1205,Z1205⟩,⟨(R u36 Z2256 36),Z6457,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3422,Z6968,Z3422,Z3422⟩⟩,⟨⟨Z609,(R Z5139 u107 107),Z7673,Z609⟩,⟨(R Z1498 u94 94),Z5835,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2495,Z6661,Z2495,Z2495⟩,⟨Z3620,(R Z7126 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5341,Z7814,(R (R Z808 u72 72) u79 79)⟩,⟨(R u36 Z1822 36),Z6028,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2771,Z6787,Z2771,Z2771⟩,⟨Z3835,Z7264,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4527,Z7440,(R u65 Z67 65)⟩,⟨Z1056,Z5578,Z1056,Z1056⟩,⟨(R u103 Z2059 103),Z6304,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6895,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z5014,Z7580,(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R (R Z5762 u50 50) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2325,Z6502,Z2325,Z2325⟩,⟨Z3458,Z7001,Z3458,Z3458⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5167,(R Z7710 u52 52),(R (R Z651 u69 69) u79 79)⟩,⟨Z1606,Z5864,Z1606,Z1606⟩,⟨Z2626,(R Z6694 u52 52),Z2626,Z2626⟩,⟨Z3674,Z7162,Z3674,Z3674⟩⟩,⟨⟨Z859,Z5374,(R Z7835 u52 52),Z859⟩,⟨(R Z1894 u39 39),Z6077,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2852,Z6811,Z2852,Z2852⟩,⟨Z3876,Z7286,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4623,Z7470,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5621 u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2151,Z6358,Z2151,Z2151⟩,⟨Z3318,Z6920,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5042 u50 50) u114 114),(R Z7610 u52 52),(R u76 Z478 76)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R (R (R Z5790 u50 50) u107 107) u114 114),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R u126 Z2388 126),Z6578,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3505,Z7021,Z3505,Z3505⟩⟩,⟨⟨Z689,Z5204,Z7776,Z689⟩,⟨(R u1 Z1675 1),Z5962,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2658,Z6726,Z2658,Z2658⟩,⟨Z3735,Z7196,Z3735,Z3735⟩⟩,⟨⟨(R Z916 u114 114),Z5392,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1928,Z6146,Z1928,Z1928⟩,⟨Z2914,Z6833,Z2914,Z2914⟩,⟨Z4095,Z7334,Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4271,Z7377,(R u1 Z14 1)⟩,⟨(R u28 Z984 28),Z5517,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1969,Z6206,Z1969,Z1969⟩,⟨(R u121 Z2953 121),Z6865,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4911,Z7508,(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R (R Z5711 u50 50) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2210 u59 59),Z6425,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3378,Z6952,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z585 76),Z5084,Z7652,(R u76 Z585 76)⟩,⟨Z1464,Z5818,Z1464,Z1464⟩,⟨Z2461,Z6632,Z2461,Z2461⟩,⟨Z3582,Z7062,Z3582,Z3582⟩⟩,⟨⟨Z762,Z5296,Z7798,Z762⟩,⟨(R (R Z1761 u100 100) u114 114),Z6006,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2738,Z6764,Z2738,Z2738⟩,⟨Z3808,Z7239,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4431,(R Z7409 u52 52),(R u1 Z39 1)⟩,⟨(R Z1022 u92 92),(R (R Z5560 u50 50) u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6260,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6881 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4968,Z7547,(R u1 Z389 1)⟩,⟨Z1221,(R (R Z5741 u50 50) u114 114),Z1221,Z1221⟩,⟨(R u76 Z2284 76),Z6468,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3430,Z6974,Z3430,Z3430⟩⟩,⟨⟨Z621,(R Z5148 u107 107),Z7677,Z621⟩,⟨(R u63 Z1557 63),(R (R Z5841 u50 50) u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2504 u128 128),Z6672,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3647,Z7140,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z823 1),Z5345,(R Z7821 u52 52),(R u1 Z823 1)⟩,⟨(R u36 Z1829 36),Z6040,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u126 Z2812 126),Z6795,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3854,Z7268,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4555 u107 107),Z7455,(R u65 Z71 65)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5601,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u57 Z2086 57),Z6324,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6899 u52 52),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z457,(R Z5022 u107 107),(R Z7586 u52 52),Z457⟩,⟨(R u121 Z1280 121),Z5770,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,Z6512,Z2334,Z2334⟩,⟨Z3471,Z7006,Z3471,Z3471⟩⟩,⟨⟨Z657,Z5174,Z7720,Z657⟩,⟨(R u28 Z1623 28),Z5878,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2637 u52 52) u59 59),(R Z6704 u52 52),(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,⟨Z3689,(R Z7170 u52 52),Z3689,Z3689⟩⟩,⟨⟨(R Z887 u50 50),Z5378,Z7845,(R Z887 u50 50)⟩,⟨(R u103 Z1899 103),Z6086,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R (R Z2873 u87 87) u127 127),Z6815,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,⟨Z3880,Z7293,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z268,Z4639,Z7476,Z268⟩,⟨Z1108,Z5627,Z1108,Z1108⟩,⟨(R Z2162 u46 46),Z6376,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3323,Z6926,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z482 76),Z5047,(R Z7616 u52 52),(R u76 Z482 76)⟩,⟨(R u27 Z1358 27),(R Z5794 u107 107),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u126 Z2394 126),Z6585,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3521,(R Z7025 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R Z701 u94 94),Z5227,(R Z7780 u52 52),(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),Z5974,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2662,Z6730,Z2662,Z2662⟩,⟨Z3741,Z7207,Z3741,Z3741⟩⟩,⟨⟨Z940,Z5399,Z940,Z940⟩,⟨(R (R Z1948 u46 46) u54 54),Z6154,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2923,Z6849,Z2923,Z2923⟩,⟨Z4127,Z7339,Z4127,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4291 u50 50) u114 114),Z7384,(R u1 Z18 1)⟩,⟨Z1000,Z5534,Z1000,Z1000⟩,⟨Z1974,Z6214,Z1974,Z1974⟩,⟨(R u121 Z2957 121),Z6869,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4916,Z7531,(R (R u7 Z317 7) u39 39)⟩,⟨Z1182,(R Z5720 u107 107),Z1182,Z1182⟩,⟨Z2243,Z6432,Z2243,Z2243⟩,⟨Z3385,Z6956,Z3385,Z3385⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z5109 u50 50) u114 114),Z7657,(R (R u76 Z595 76) u92 92)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5823 u50 50) u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6642,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3591,Z7089,Z3591,Z3591⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5301 u50 50) u114 114),Z7804,(R Z781 u12 12)⟩,⟨Z1765,Z6012,Z1765,Z1765⟩,⟨(R (R Z2744 u54 54) u61 61),Z6773,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3824,(R Z7246 u52 52),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4447 u50 50) u114 114),Z7417,(R u1 Z43 1)⟩,⟨Z1032,Z5564,Z1032,Z1032⟩,⟨(R u36 Z2042 36),Z6272,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6886,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4982 u107 107),Z7553,(R u1 Z405 1)⟩,⟨(R (R Z1231 u72 72) u87 87),(R Z5753 u107 107),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2308,Z6474,Z2308,Z2308⟩,⟨Z3446,Z6978,Z3446,Z3446⟩⟩,⟨⟨Z631,Z5153,Z7697,Z631⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5850,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u57 Z2518 57),Z6677,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3654,Z7148,Z3654,Z3654⟩⟩,⟨⟨(R u65 Z843 65),Z5349,Z7826,(R u65 Z843 65)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6050,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2825,Z6801,Z2825,Z2825⟩,⟨Z3861,Z7274,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4575,(R Z7459 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R Z5608 u107 107),Z1076,Z1076⟩,⟨(R u57 Z2100 57),Z6332,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3205 126),Z6910,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z5027 u107 107),Z7600,(R Z464 u12 12)⟩,⟨(R Z1313 u30 30),(R (R Z5775 u50 50) u114 114),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2345,Z6521,Z2345,Z2345⟩,⟨Z3488,Z7012,Z3488,Z3488⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5180 u50 50) u114 114),Z7727,(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5926,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2644,Z6713,Z2644,Z2644⟩,⟨Z3710,Z7181,Z3710,Z3710⟩⟩,⟨⟨Z901,(R Z5383 u107 107),(R Z7849 u52 52),Z901⟩,⟨Z1905,Z6100,Z1905,Z1905⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6822,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z3884,Z7302,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z290,Z4663,(R Z7481 u52 52),Z290⟩,⟨Z1121,Z5633,Z1121,Z1121⟩,⟨Z2180,Z6384,Z2180,Z2180⟩,⟨Z3331,Z6932,Z3331,Z3331⟩⟩,⟨⟨Z491,Z5063,(R Z7621 u52 52),Z491⟩,⟨(R u28 (R u27 Z1398 27) 28),(R Z5799 u107 107),(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R u63 Z2404 63),(R Z6596 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3527,(R Z7029 u52 52),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5241 u50 50) u114 114),Z7784,(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),Z5982,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2697,Z6750,Z2697,Z2697⟩,⟨Z3758,(R Z7213 u52 52),Z3758,Z3758⟩⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R (R Z5405 u50 50) u114 114),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨Z1953,(R Z6164 u52 52),Z1953,Z1953⟩,⟨(R Z2929 u128 128),Z6853,(R Z2929 u128 128),(R Z2929 u128 128)⟩,⟨(R (R Z4165 u50 50) u114 114),Z7348,(R (R Z4165 u50 50) u114 114),(R (R Z4165 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4387 u107 107),Z7388,(R u65 Z31 65)⟩,⟨Z1008,Z5544,Z1008,Z1008⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z6226 u52 52),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u121 Z2961 121),Z6873,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4933,(R Z7537 u52 52),(R u7 Z338 7)⟩,⟨Z1198,Z5728,Z1198,Z1198⟩,⟨Z2248,(R Z6444 u52 52),Z2248,Z2248⟩,⟨Z3412,Z6963,Z3412,Z3412⟩⟩,⟨⟨Z599,Z5120,(R Z7665 u52 52),Z599⟩,⟨Z1490,Z5828,Z1490,Z1490⟩,⟨Z2485,Z6652,Z2485,Z2485⟩,⟨Z3613,(R Z7105 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z796 76),Z5332,(R Z7810 u52 52),(R u76 Z796 76)⟩,⟨(R u103 Z1803 103),Z6020,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2766,(R Z6777 u52 52),Z2766,Z2766⟩,⟨Z3829,Z7260,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4459,Z7425,(R u65 Z63 65)⟩,⟨Z1047,(R (R Z5573 u50 50) u114 114),Z1047,Z1047⟩,⟨(R u36 Z2049 36),(R Z6288 u52 52),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z3118 u128 128),Z6890,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4989,(R Z7559 u52 52),(R u65 Z422 65)⟩,⟨Z1235,(R Z5757 u107 107),Z1235,Z1235⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6486 u52 52),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3452,Z6987,Z3452,Z3452⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5161 u107 107),(R Z7703 u52 52),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R Z5857 u50 50) u114 114),(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨(R u121 Z2548 121),(R Z6684 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,Z7154,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),Z5368,(R Z7830 u52 52),(R u65 Z851 65)⟩,⟨Z1876,Z6068,Z1876,Z1876⟩,⟨(R u63 Z2834 63),Z6806,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3868,(R Z7281 u52 52),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4605 u107 107),Z7464,(R u76 Z181 76)⟩,⟨Z1088,Z5613,Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z6348,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z6915 u52 52),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z472,(R (R Z5036 u50 50) u114 114),Z7605,Z472⟩,⟨(R Z1339 u94 94),Z5780,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2380 126),Z6532,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3498,Z7017,Z3498,Z3498⟩⟩,⟨⟨Z682,Z5195,Z7771,Z682⟩,⟨(R u1 Z1663 1),Z5954,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,Z6719,Z2649,Z2649⟩,⟨Z3719,Z7189,Z3719,Z3719⟩⟩,⟨⟨(R Z912 u114 114),(R Z5387 u107 107),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1914,Z6124,Z1914,Z1914⟩,⟨Z2905,(R Z6827 u52 52),Z2905,Z2905⟩,⟨Z4079,Z7324,Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4683 u50 50) u114 114),(R Z7488 u52 52),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1127 u94 94),(R (R Z5639 u50 50) u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2187,Z6400,Z2187,Z2187⟩,⟨Z3352,Z6939,Z3352,Z3352⟩⟩,⟨⟨(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),Z5071,(R Z7625 u52 52),(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107)⟩,⟨(R u28 Z1405 28),(R (R (R Z5804 u50 50) u107 107) u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u63 Z2413 63),Z6606,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3546,Z7035,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z716 7),Z5270,(R Z7789 u52 52),(R u7 Z716 7)⟩,⟨Z1706,Z5993,Z1706,Z1706⟩,⟨(R (R Z2713 u100 100) u114 114),Z6756,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3762,Z7220,Z3762,Z3762⟩⟩,⟨⟨Z971,Z5410,Z971,Z971⟩,⟨Z1959,Z6178,Z1959,Z1959⟩,⟨(R u57 Z2945 57),Z6857,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4191,Z7363,Z4191,Z4191⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4231 u50 50) u114 114),Z7371,(R u1 Z7 1)⟩,⟨(R u28 Z978 28),Z5513,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1965,Z6197,Z1965,Z1965⟩,⟨(R u121 Z2950 121),Z6862,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4715,Z7498,(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z5645,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,Z6418,Z2198,Z2198⟩,⟨Z3373,Z6947,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z579 76),Z5081,(R Z7632 u52 52),(R u76 Z579 76)⟩,⟨Z1447,(R Z5812 u107 107),Z1447,Z1447⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z6624 u52 52),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3569,(R Z7051 u52 52),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z725 7),(R Z5283 u107 107),(R Z7794 u52 52),(R u7 Z725 7)⟩,⟨Z1756,Z6002,Z1756,Z1756⟩,⟨Z2719,Z6761,Z2719,Z2719⟩,⟨Z3803,(R Z7225 u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4407,(R Z7395 u52 52),(R u1 Z36 1)⟩,⟨(R Z1018 u92 92),(R Z5552 u107 107),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6245,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6878,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4948,Z7543,(R u7 Z343 7)⟩,⟨Z1206,(R (R Z5738 u50 50) u114 114),Z1206,Z1206⟩,⟨(R u36 Z2259 36),Z6460,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3424,(R Z6969 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z611,Z5141,Z7674,Z611⟩,⟨Z1499,(R (R Z5838 u50 50) u114 114),Z1499,Z1499⟩,⟨Z2498,Z6662,Z2498,Z2498⟩,⟨Z3642,Z7137,Z3642,Z3642⟩⟩,⟨⟨Z811,Z5342,(R Z7815 u52 52),Z811⟩,⟨(R u36 Z1823 36),Z6030,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u126 Z2800 126),Z6788,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3837,Z7265,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4531 u50 50) u114 114),(R Z7442 u52 52),(R u65 Z68 65)⟩,⟨Z1058,Z5581,Z1058,Z1058⟩,⟨Z2070,Z6306,Z2070,Z2070⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6896,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5015 u50 50) u114 114),Z7581,(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5764,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2326,Z6506,Z2326,Z2326⟩,⟨Z3467,Z7002,Z3467,Z3467⟩⟩,⟨⟨Z652,Z5168,Z7712,Z652⟩,⟨(R u28 Z1611 28),Z5866,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2632,(R Z6696 u52 52),Z2632,Z2632⟩,⟨Z3675,Z7164,Z3675,Z3675⟩⟩,⟨⟨Z864,Z5375,(R Z7838 u52 52),Z864⟩,⟨(R Z1895 u39 39),Z6080,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u103 Z2854 103),Z6812,(R u103 Z2854 103),(R u103 Z2854 103)⟩,⟨Z3877,(R Z7288 u52 52),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4627 u50 50) u114 114),Z7471,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5623 u107 107),Z1103,Z1103⟩,⟨(R Z2157 u46 46),Z6368,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3319,Z6923,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5043 u50 50) u114 114),Z7612,(R u76 Z479 76)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5791 u107 107),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u126 Z2390 126),Z6580,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3506,Z7022,Z3506,Z3506⟩⟩,⟨⟨Z693,Z5206,Z7777,Z693⟩,⟨(R u1 Z1677 1),Z5964,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2659,Z6727,Z2659,Z2659⟩,⟨Z3737,Z7197,Z3737,Z3737⟩⟩,⟨⟨(R u27 Z922 27),Z5393,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1931,Z6148,Z1931,Z1931⟩,⟨Z2916,Z6835,Z2916,Z2916⟩,⟨(R (R Z4099 u50 50) u114 114),Z7335,(R (R Z4099 u50 50) u114 114),(R (R Z4099 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4275,Z7378,(R u1 Z15 1)⟩,⟨(R u28 Z987 28),Z5518,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1971,Z6208,Z1971,Z1971⟩,⟨(R u121 Z2954 121),Z6866,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4912 u107 107),Z7516,(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),Z5712,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2212 u59 59),Z6426,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3380,Z6953,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z587 76),Z5086,Z7654,(R u76 Z587 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5819,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2463,Z6634,Z2463,Z2463⟩,⟨Z3583,Z7068,Z3583,Z3583⟩⟩,⟨⟨Z774,(R (R Z5298 u50 50) u114 114),Z7799,Z774⟩,⟨(R (R Z1762 u100 100) u114 114),Z6008,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6766,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3809,Z7241,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4435 u107 107),Z7414,(R u1 Z40 1)⟩,⟨Z1023,Z5561,Z1023,Z1023⟩,⟨(R u103 Z2024 103),Z6268,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6883 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4971,Z7548,(R u1 Z392 1)⟩,⟨Z1223,Z5744,Z1223,Z1223⟩,⟨(R u76 Z2287 76),Z6469,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3441,Z6975,Z3441,Z3441⟩⟩,⟨⟨Z623,Z5150,Z7679,Z623⟩,⟨(R u63 (R u27 Z1560 27) 63),Z5844,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R Z2505 u128 128),Z6673,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3649,Z7142,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5346 u50 50) u114 114),Z7823,(R u1 Z828 1)⟩,⟨(R u36 Z1831 36),Z6044,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2813 126),Z6798,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3858,Z7269,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4559,Z7456,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R Z5602 u50 50) u114 114),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u57 Z2089 57),Z6325,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3197 126),Z6900,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z459,(R (R (R Z5023 u50 50) u107 107) u114 114),Z7597,Z459⟩,⟨Z1288,Z5771,Z1288,Z1288⟩,⟨Z2339,Z6514,Z2339,Z2339⟩,⟨Z3472,(R Z7007 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z663,Z5176,(R Z7721 u52 52),Z663⟩,⟨(R (R Z1630 u30 30) u64 64),Z5898,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2638 u52 52) u59 59),Z6708,(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,⟨Z3696,Z7173,Z3696,Z3696⟩⟩,⟨⟨(R Z888 u50 50),Z5379,(R Z7846 u52 52),(R Z888 u50 50)⟩,⟨(R u103 Z1900 103),Z6092,(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨Z2878,(R Z6816 u52 52),Z2878,Z2878⟩,⟨Z3881,Z7294,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z269,Z4643,(R Z7477 u52 52),Z269⟩,⟨Z1114,Z5628,Z1114,Z1114⟩,⟨Z2163,Z6377,Z2163,Z2163⟩,⟨Z3324,Z6927,Z3324,Z3324⟩⟩,⟨⟨Z483,Z5048,Z7618,Z483⟩,⟨(R (R u27 Z1367 27) u59 59),(R (R (R Z5796 u50 50) u107 107) u114 114),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2396,Z6588,Z2396,Z2396⟩,⟨Z3522,Z7026,Z3522,Z3522⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5229 u50 50) u114 114),Z7781,(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),Z5976,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2663,Z6742,Z2663,Z2663⟩,⟨Z3754,Z7208,Z3754,Z3754⟩⟩,⟨⟨Z947,Z5401,Z947,Z947⟩,⟨(R (R Z1949 u46 46) u54 54),Z6158,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2925 u128 128),Z6850,(R Z2925 u128 128),(R Z2925 u128 128)⟩,⟨Z4135,Z7340,Z4135,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4307,Z7385,(R u65 Z21 65)⟩,⟨Z1002,(R (R Z5536 u50 50) u114 114),Z1002,Z1002⟩,⟨Z1975,Z6216,Z1975,Z1975⟩,⟨(R u121 Z2958 121),Z6870,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4917,Z7532,(R u7 Z335 7)⟩,⟨Z1194,(R Z5723 u107 107),Z1194,Z1194⟩,⟨(R u36 Z2244 36),Z6434,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3386,(R Z6957 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5111,(R Z7658 u52 52),(R (R u76 Z596 76) u92 92)⟩,⟨Z1484,(R (R Z5824 u50 50) u114 114),Z1484,Z1484⟩,⟨(R (R Z2478 u46 46) u64 64),Z6644,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3594,(R Z7093 u52 52),Z3594,Z3594⟩⟩,⟨⟨Z782,Z5304,(R Z7806 u52 52),Z782⟩,⟨(R u36 Z1768 36),Z6014,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2755,Z6774,Z2755,Z2755⟩,⟨Z3825,Z7257,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4453,Z7418,(R u1 Z44 1)⟩,⟨Z1038,(R (R Z5566 u50 50) u114 114),Z1038,Z1038⟩,⟨Z2044,Z6276,Z2044,Z2044⟩,⟨Z3071,Z6887,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),Z4983,Z7554,(R u65 Z415 65)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5754 u107 107),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2310,Z6476,Z2310,Z2310⟩,⟨Z3447,Z6979,Z3447,Z3447⟩⟩,⟨⟨Z632,Z5155,Z7698,Z632⟩,⟨(R u63 Z1568 63),(R (R Z5853 u50 50) u114 114),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u57 Z2521 57),Z6678,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3656,Z7149,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z845 65),Z5350,Z7827,(R u65 Z845 65)⟩,⟨(R (R u36 Z1842 36) u52 52),Z6052,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2826,Z6802,Z2826,Z2826⟩,⟨Z3862,(R Z7276 u52 52),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z141,Z4583,Z7461,Z141⟩,⟨Z1077,Z5609,Z1077,Z1077⟩,⟨(R u121 Z2115 121),Z6334,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3207 126),Z6911,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5030 u50 50) u114 114),Z7601,(R u76 Z467 76)⟩,⟨Z1322,(R (R Z5776 u50 50) u114 114),Z1322,Z1322⟩,⟨Z2346,Z6524,Z2346,Z2346⟩,⟨Z3489,(R Z7014 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5181 u50 50) u114 114),(R Z7728 u52 52),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5934,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2645,Z6714,Z2645,Z2645⟩,⟨Z3713,Z7182,Z3713,Z3713⟩⟩,⟨⟨Z904,(R (R (R Z5384 u50 50) u107 107) u114 114),Z7850,Z904⟩,⟨(R u103 Z1908 103),Z6104,(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6823,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z3885,Z7314,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z291,(R (R Z4675 u50 50) u114 114),Z7483,Z291⟩,⟨(R Z1123 u94 94),Z5634,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2183,Z6386,Z2183,Z2183⟩,⟨Z3335,Z6933,Z3335,Z3335⟩⟩,⟨⟨Z493,(R Z5064 u107 107),Z7622,Z493⟩,⟨(R u28 (R u27 Z1399 27) 28),(R Z5800 u107 107),(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R u63 Z2407 63),Z6600,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3531,Z7030,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z710 7),Z5243,(R Z7785 u52 52),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z5984,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2699,Z6751,Z2699,Z2699⟩,⟨Z3759,Z7216,Z3759,Z3759⟩⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u91 91),(R (R Z5406 u50 50) u114 114),(R (R (R Z968 u67 67) u87 87) u91 91),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨Z1954,Z6168,Z1954,Z1954⟩,⟨(R Z2930 u128 128),(R Z6854 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩,⟨(R (R Z4167 u50 50) u114 114),Z7350,(R (R Z4167 u50 50) u114 114),(R (R Z4167 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4391,Z7389,(R u65 Z32 65)⟩,⟨Z1009,(R (R Z5545 u50 50) u114 114),Z1009,Z1009⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6232,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u121 Z2962 121),Z6874,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4942,Z7539,(R u7 Z339 7)⟩,⟨Z1201,Z5729,Z1201,Z1201⟩,⟨(R u36 Z2250 36),Z6446,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3413,Z6965,Z3413,Z3413⟩⟩,⟨⟨Z602,(R (R Z5121 u50 50) u114 114),Z7667,Z602⟩,⟨(R Z1495 u94 94),Z5829,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2487,Z6654,Z2487,Z2487⟩,⟨Z3615,Z7112,Z3615,Z3615⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5334 u50 50) u114 114),Z7811,(R u76 Z797 76)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z6022 u52 52),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨Z2767,Z6780,Z2767,Z2767⟩,⟨Z3830,Z7261,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4463,Z7428,(R u65 Z64 65)⟩,⟨Z1048,(R (R Z5574 u50 50) u114 114),Z1048,Z1048⟩,⟨Z2050,Z6292,Z2050,Z2050⟩,⟨(R (R Z3119 u92 92) u128 128),Z6892,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z5007,(R Z7562 u52 52),(R u65 Z424 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5758 u107 107),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6488 u52 52),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3454,Z6988,Z3454,Z3454⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5163 u107 107),Z7705,(R (R Z647 u69 69) u79 79)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R Z5858 u50 50) u114 114),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R u121 Z2550 121),Z6686,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3666,Z7158,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z853 65),Z5370,Z7831,(R u65 Z853 65)⟩,⟨Z1879,Z6070,Z1879,Z1879⟩,⟨(R u63 Z2836 63),Z6807,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3873,Z7283,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z4607 u107 107),Z7465,(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5615,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),Z6350,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6916,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z473,Z5037,Z7606,Z473⟩,⟨(R (R Z1340 u92 92) u94 94),Z5783,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u126 Z2382 126),Z6569,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3500,Z7018,Z3500,Z3500⟩⟩,⟨⟨Z683,Z5197,Z7772,Z683⟩,⟨(R u1 Z1666 1),Z5956,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,Z6723,Z2651,Z2651⟩,⟨Z3721,Z7193,Z3721,Z3721⟩⟩,⟨⟨(R Z913 u114 114),(R Z5388 u107 107),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1922 u69 69),Z6136,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2908,Z6828,Z2908,Z2908⟩,⟨Z4083,Z7326,Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4685 u50 50) u114 114),Z7490,(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1128 u94 94),(R (R Z5640 u50 50) u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2188,Z6404,Z2188,Z2188⟩,⟨Z3353,Z6940,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z573 76),Z5075,Z7626,(R u76 Z573 76)⟩,⟨(R u28 Z1407 28),(R (R (R Z5805 u50 50) u107 107) u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u63 Z2417 63),Z6610,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3547,(R Z7036 u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5271 u50 50) u114 114),Z7790,(R u7 Z719 7)⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨(R Z2714 u114 114),Z6757,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3763,Z7221,Z3763,Z3763⟩⟩,⟨⟨(R u28 Z972 28),Z5413,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1960,Z6180,Z1960,Z1960⟩,⟨(R u57 Z2946 57),Z6858,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4211,Z7364,Z4211,Z4211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38951 ok38951)
