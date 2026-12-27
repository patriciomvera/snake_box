import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s25328 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116561118134324) (lf 90117) (lf 90117)) (node (lf 11879702699) (lf 138000521789488) (lf 11879702699) (lf 11879702699)) (node (lf 57731273252903) (lf 7231871355800711905300) (lf 57731273252903) (lf 57731273252903)) (lf 3359091)) (node (node (lf 80999653353768227677749252) (lf 1053967669344944228) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15235326147) (lf 1103500669518282826) (lf 15235326147) (lf 15235326147)) (node (lf 974947) (lf 8560262110191096102934) (lf 974947) (lf 974947)) (lf 9060401204)) (node (node (lf 10805747849) (lf 1026940568519524438) (lf 10805747849) (lf 10805747849)) (node (lf 5302214727) (lf 6272613635771236352008) (lf 5302214727) (lf 5302214727)) (node (lf 1810621) (lf 1044943976207810630) (lf 1810621) (lf 1810621)) (lf 1035947770123173978)) (node (node (lf 105563922088092) (lf 1130522263121756172) (lf 105563922088092) (lf 105563922088092)) (node (lf 122610245001371) (lf 6124985642184786214924) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506485) (lf 999910180299456586) (lf 3506485) (lf 3506485)) (lf 1026906483659030556))) (node (node (node (lf 1597575) (lf 1026937269984591924) (lf 1597575) (lf 1597575)) (node (lf 434227) (lf 138001058676774) (lf 434227) (lf 434227)) (node (lf 1908841) (lf 909828289731313684) (lf 1908841) (lf 1908841)) (lf 3391869)) (node (node (lf 1140957193) (lf 1117009268706312276) (lf 1140957193) (lf 1140957193)) (node (lf 15369543813) (lf 5903588682303826657288) (lf 15369543813) (lf 15369543813)) (node (lf 2056419) (lf 7969876230037792391194) (lf 2056419) (lf 2056419)) (lf 116560447496276)) (node (node (lf 1269787) (lf 137999447662624) (lf 1269787) (lf 1269787)) (node (lf 1744981) (lf 1044925282631090184) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 999900283486847014) (lf 3178765) (lf 3178765)) (lf 1117021359777448042)) (node (node (lf 125355399856260) (lf 1130494776001740822) (lf 125355399856260) (lf 125355399856260)) (node (lf 14832803997) (lf 7231817308207136849932) (lf 14832803997) (lf 14832803997)) (node (lf 3342663) (lf 8781560015069509140550) (lf 3342663) (lf 3342663)) (lf 981879282806980652))) (node (node (node (lf 11074084997) (lf 1053968763756265524) (lf 11074084997) (lf 11074084997)) (node (lf 1107986675685179542) (lf 1103509463463952426) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 61030211084363) (lf 8781695095570539806740) (lf 61030211084363) (lf 61030211084363)) (lf 85765396856843)) (node (node (lf 14161207443) (lf 116554004594760) (lf 14161207443) (lf 14161207443)) (node (lf 126457193447558) (lf 6124985639985762959368) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121147495) (lf 7231916398394055458848) (lf 8121147495) (lf 8121147495)) (lf 126456723202150)) (node (node (lf 10478164982626875818004) (lf 1130496974085505032) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 52232775721031) (lf 7305703361494888349704) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277079) (lf 8781623047872106397734) (lf 3277079) (lf 3277079)) (lf 1053928081825628188)) (node (node (lf 162734700625958) (lf 1130494776270176282) (lf 162734700625958) (lf 162734700625958)) (node (lf 193520355442720) (lf 8560036924712169029644) (lf 193520355442720) (lf 193520355442720)) (lf 3359063) (lf 981890283426496556))) (node (node (node (lf 1630343) (lf 128655075131464) (lf 1630343) (lf 1630343)) (node (lf 106115557171377) (lf 138004682702958) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315742765) (lf 8191102048734865047574) (lf 7315742765) (lf 7315742765)) (lf 94563771711499)) (node (node (lf 152833659912198) (lf 1117019159478976584) (lf 152833659912198) (lf 152833659912198)) (node (lf 58829979639883) (lf 7231799291609604079624) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905775325369) (lf 882802294994272304) (lf 136905775325369) (lf 136905775325369)) (lf 136348770959432)) (node (node (lf 8117414157133615939724) (lf 1103463281961631756) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8120901717) (lf 7453376393276635529224) (lf 8120901717) (lf 8120901717)) (node (lf 3227943) (lf 8560181059691454447664) (lf 3227943) (lf 3227943)) (lf 1035933477881298972)) (node (node (lf 1351139264859291660) (lf 1130500274231050272) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 107598678076773038304280644) (lf 8560262104693537964044) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375461) (lf 1035922479141011500)))) (node (node (node (node (lf 155659) (lf 126456722931764) (lf 155659) (lf 155659)) (node (lf 16040452267) (lf 134703463301190) (lf 16040452267) (lf 16040452267)) (node (lf 128108608643239) (lf 8560036929110215540756) (lf 128108608643239) (lf 128108608643239)) (lf 3539315)) (node (node (lf 10537246853) (lf 116561118134344) (lf 10537246853) (lf 10537246853)) (node (lf 15235375299) (lf 1130534361910591562) (lf 15235375299) (lf 15235375299)) (node (lf 811059) (lf 747687708432056346) (lf 811059) (lf 811059)) (lf 119856096297012)) (node (node (lf 14563844233) (lf 1117018059967332438) (lf 14563844233) (lf 14563844233)) (node (lf 7449731143) (lf 7305631303900850290696) (lf 7449731143) (lf 7449731143)) (node (lf 909407) (lf 1044953871812460632) (lf 909407) (lf 909407)) (lf 1117012562409111563)) (node (node (lf 11208532131) (lf 1103512759985618956) (lf 11208532131) (lf 11208532131)) (node (lf 9224362949183415074970) (lf 7231790286609372577804) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440955) (lf 1071975470918910040) (lf 3440955) (lf 3440955)) (lf 8486484144393913319452))) (node (node (node (lf 1335443) (lf 119852807929908) (lf 1335443) (lf 1335443)) (node (lf 12282388627) (lf 1130512369261789222) (lf 12282388627) (lf 12282388627)) (node (lf 8121032807) (lf 7305793440084505690132) (lf 8121032807) (lf 8121032807)) (lf 3506557)) (node (node (lf 3288473609) (lf 128655746220118) (lf 3288473609) (lf 3288473609)) (node (lf 47833655337027) (lf 6493884492663606050824) (lf 47833655337027) (lf 47833655337027)) (node (lf 1859763) (lf 792723705108496416) (lf 1859763) (lf 1859763)) (lf 125356540518500)) (node (node (lf 120407060603027) (lf 1103458883646619656) (lf 120407060603027) (lf 120407060603027)) (node (lf 102762974726246480931749908) (lf 7231871349203642138632) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3162383) (lf 7453367402570055188518) (lf 3162383) (lf 3162383)) (lf 7822194192156302082076)) (node (node (lf 1324114368157466630) (lf 138001058545686) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 778331) (lf 7305631306099873546252) (lf 778331) (lf 778331)) (node (lf 3490121) (lf 8560289158177139441734) (lf 3490121) (lf 3490121)) (lf 1116987273641361452))) (node (node (node (lf 13221601413) (lf 116561118937172) (lf 13221601413) (lf 13221601413)) (node (lf 16711622839) (lf 1130514568956166192) (lf 16711622839) (lf 16711622839)) (node (lf 61030076604459) (lf 828750302432985110) (lf 61030076604459) (lf 61030076604459)) (lf 85770967367708)) (node (node (lf 10182836931262867980292) (lf 1053958868151468104) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 57730333745223) (lf 7305577260705321746440) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798679) (lf 8191246169420499304480) (lf 7986798679) (lf 7986798679)) (lf 116557292929096)) (node (node (lf 88521223397517) (lf 1103489669972656136) (lf 88521223397517) (lf 88521223397517)) (node (lf 52232641372183) (lf 882806691161735176) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244315) (lf 999900283755282474) (lf 3244315) (lf 3244315)) (lf 954863187030343708)) (node (node (lf 7181017131) (lf 1130511268944838682) (lf 7181017131) (lf 7181017131)) (node (lf 7181475939) (lf 7305703363693911605260) (lf 7181475939) (lf 7181475939)) (lf 3359067) (lf 1116998272247857196))) (node (node (node (lf 9740205138888510980100) (lf 1026937275487649876) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 106115490054320) (lf 1103500669115629636) (lf 106115490054320) (lf 106115490054320)) (node (lf 61030076833871) (lf 7969786155846221561878) (lf 61030076833871) (lf 61030076833871)) (lf 1053936879865249836)) (node (node (lf 12282159251) (lf 1035944469373567060) (lf 12282159251) (lf 12282159251)) (node (lf 14698504387) (lf 8191029983444245594120) (lf 14698504387) (lf 14698504387)) (node (lf 1121531563521802424) (lf 107764488896580) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1035944471588290644)) (node (node (lf 10805829783) (lf 1103469879031496716) (lf 10805829783) (lf 10805829783)) (node (lf 16711885013) (lf 8781541966586139164680) (lf 16711885013) (lf 16711885013)) (node (lf 3457321) (lf 891820490707484740) (lf 3457321) (lf 3457321)) (lf 85767678918684)) (node (node (lf 103915460059301) (lf 1130514567882424352) (lf 103915460059301) (lf 103915460059301)) (node (lf 13134604257418583777348) (lf 828747003763834900) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3539301) (lf 9150620983040286703660)))) (node (node (node (node (lf 1106053) (lf 5771952180) (lf 1106053) (lf 1106053)) (node (lf 3288702993) (lf 138003608797278) (lf 3288702993) (lf 3288702993)) (node (lf 128108608413863) (lf 828759098391920660) (lf 128108608413863) (lf 128108608413863)) (lf 3424633)) (node (node (lf 647185) (lf 126456722931784) (lf 647185) (lf 647185)) (node (lf 11953868501719538221060) (lf 1130531064315183192) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2056437) (lf 6272640667264605274138) (lf 2056437) (lf 2056437)) (lf 128651921014836)) (node (node (lf 14564139169) (lf 9150612001129799385178) (lf 14564139169) (lf 14564139169)) (node (lf 6107603027) (lf 8781370829800298774536) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 8191120071929467584550) (lf 3260675) (lf 3260675)) (lf 1117018059967332363)) (node (node (lf 11476983971) (lf 1130494775867523092) (lf 11476983971) (lf 11476983971)) (node (lf 6241869853) (lf 8191020978444014092300) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 7969885260326791331908) (lf 3350935) (lf 3350935)) (lf 9150611967044938924060))) (node (node (node (lf 872488965) (lf 136347495612468) (lf 872488965) (lf 872488965)) (node (lf 101717107957927) (lf 1130531060959739942) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047258185) (lf 7969885233938512265236) (lf 7047258185) (lf 7047258185)) (lf 3408255)) (node (node (lf 1812111379) (lf 1053962172457893978) (lf 1812111379) (lf 1812111379)) (node (lf 98531217785703672605851654) (lf 7453115184498247565320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958565) (lf 1044925284241702944) (lf 958565) (lf 958565)) (lf 128655075369066)) (node (node (lf 981870491076804746) (lf 1130485978969063432) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117112149942421) (lf 8560036922513145774088) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293455) (lf 7453376409769309945894) (lf 3293455) (lf 3293455)) (lf 100066027536412)) (node (node (lf 1035923583015338118) (lf 1130512368188047382) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14967062686) (lf 891802895568650252) (lf 14967062686) (lf 14967062686)) (node (lf 3293515) (lf 8560289168072744091736) (lf 3293515) (lf 3293515)) (lf 100067101556780))) (node (node (node (lf 1105927) (lf 126456723587174) (lf 1105927) (lf 1105927)) (node (lf 417819) (lf 1130534360165761072) (lf 417819) (lf 417819)) (node (lf 13355929156955920744490) (lf 747687708163620886) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 1035913685262712860)) (node (node (lf 14295408787) (lf 126450683002952) (lf 14295408787) (lf 14295408787)) (node (lf 48933166948361) (lf 8559955857719852957704) (lf 48933166948361) (lf 48933166948361)) (node (lf 136356019617974) (lf 101166211170342) (lf 136356019617974) (lf 136356019617974)) (lf 119852807815179)) (node (node (lf 103914386186381) (lf 1103492968507588616) (lf 103914386186381) (lf 103914386186381)) (node (lf 1777753) (lf 999900281473581064) (lf 1777753) (lf 1777753)) (node (lf 3391773) (lf 891813893100847152) (lf 3391773) (lf 3391773)) (lf 1035927980323160092)) (node (node (lf 783720904639398026) (lf 999883787524096026) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15369789635) (lf 909828289194442764) (lf 15369789635) (lf 15369789635)) (lf 3539291) (lf 1035922479140896812))) (node (node (node (lf 221195) (lf 125356540198998) (lf 221195) (lf 221195)) (node (lf 869298094524989600) (lf 1130534361507938372) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16040943791) (lf 7305793441184017317910) (lf 16040943791) (lf 16040943791)) (lf 12214919220)) (node (node (lf 12416376981) (lf 8634058127770183745620) (lf 12416376981) (lf 12416376981)) (node (lf 1663173) (lf 738675010411118600) (lf 1663173) (lf 1663173)) (node (lf 2056411) (lf 122058140057694) (lf 2056411) (lf 2056411)) (lf 119855827861590)) (node (node (lf 14966579351) (lf 1130496974353940492) (lf 14966579351) (lf 14966579351)) (node (lf 51133398212635) (lf 8560262102494514708488) (lf 51133398212635) (lf 51133398212635)) (node (lf 3457325) (lf 1044942878038360132) (lf 3457325) (lf 3457325)) (lf 1116978477548503068)) (node (node (lf 97318390243469) (lf 1103509462792863776) (lf 97318390243469) (lf 97318390243469)) (node (lf 128108474179749) (lf 828750302298767380) (lf 128108474179749) (lf 128108474179749)) (lf 3391851) (lf 116560447045684)))) (node (node (node (node (lf 1597573) (lf 128649974579252) (lf 1597573) (lf 1597573)) (node (lf 12953460911) (lf 138004682539118) (lf 12953460911) (lf 12953460911)) (node (lf 8781695141208057757862) (lf 8560081965106489327636) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539321)) (node (node (lf 1302663) (lf 981901279884951636) (lf 1302663) (lf 1302663)) (node (lf 15369543875) (lf 1130534363923857512) (lf 15369543875) (lf 15369543875)) (node (lf 2056439) (lf 7453232287984164061210) (lf 2056439) (lf 2056439)) (lf 136348770959412)) (node (node (lf 972878685320429716) (lf 9150639028225121796196) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 14295916691) (lf 101166076723208) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 882806693175001126) (lf 3178761) (lf 3178761)) (lf 1117019160485757030)) (node (node (lf 125905692565667) (lf 1103509461987557396) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832853205) (lf 7231799293808627335180) (lf 14832853205) (lf 14832853205)) (node (lf 3211591) (lf 8560262135479863541828) (lf 3211591) (lf 3211591)) (lf 105564659417132))) (node (node (node (lf 4630618117) (lf 1117012562409111604) (lf 4630618117) (lf 4630618117)) (node (lf 828762948696850582) (lf 138001058709546) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16712016103) (lf 8781559987581718446100) (lf 16712016103) (lf 16712016103)) (lf 9060401163)) (node (node (lf 12013707411) (lf 1117018064799334500) (lf 12013707411) (lf 12013707411)) (node (lf 13356253318) (lf 8781280757807751200776) (lf 13356253318) (lf 13356253318)) (node (lf 2007269) (lf 7231871362397781671968) (lf 2007269) (lf 2007269)) (lf 12886040648)) (node (node (lf 18143888236557) (lf 1130491476527284232) (lf 18143888236557) (lf 18143888236557)) (node (lf 9003002018649834406036) (lf 7305676339897124077576) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227925) (lf 8560199068592405823526) (lf 3227925) (lf 3227925)) (lf 85767678754844)) (node (node (lf 3288653833) (lf 1130531059885998102) (lf 3288653833) (lf 3288653833)) (node (lf 6376071201) (lf 828753600296828940) (lf 6376071201) (lf 6376071201)) (lf 3424597) (lf 1053942379906416684))) (node (node (node (lf 581639) (lf 12214517832) (lf 581639) (lf 581639)) (node (lf 12953559213) (lf 134704671424600) (lf 12953559213) (lf 12953559213)) (node (lf 1126030764498567338) (lf 828753600967917590) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 1116978478555529244)) (node (node (lf 14295408773) (lf 1035947767908483144) (lf 14295408773) (lf 14295408773)) (node (lf 12101532526851584983048) (lf 738672811387830280) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1693419988264583256) (lf 101166479605802) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 126450682888203)) (node (node (lf 121506572181645) (lf 1130525561388253192) (lf 121506572181645) (lf 121506572181645)) (node (lf 5973401673) (lf 7453367386077380771848) (lf 5973401673) (lf 5973401673)) (node (lf 3178785) (lf 7453367408067613327408) (lf 3178785) (lf 3178785)) (lf 954868684588482588)) (node (node (lf 1053937981793255562) (lf 134701181567008) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15504007331) (lf 7453376395475658784780) (lf 15504007331) (lf 15504007331)) (lf 3440993) (lf 8043735273822407524396))) (node (node (node (lf 1269899) (lf 1026940574022533210) (lf 1269899) (lf 1269899)) (node (lf 5033746499) (lf 1103509465343000646) (lf 5033746499) (lf 5033746499)) (node (lf 16040927409) (lf 7969885235038023893014) (lf 16040927409) (lf 16040927409)) (lf 12886040628)) (node (node (lf 14563942551) (lf 9150611997831264501844) (lf 14563942551) (lf 14563942551)) (node (lf 1810629) (lf 7453178234893030866952) (lf 1810629) (lf 1810629)) (node (lf 2056413) (lf 1044942876696182852) (lf 2056413) (lf 2056413)) (lf 128649974693899)) (node (node (lf 10805829789) (lf 1103489670241091596) (lf 10805829789) (lf 10805829789)) (node (lf 12765570287955625001034) (lf 5534689831825006821388) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3375413) (lf 999907981276201030) (lf 3375413) (lf 3375413)) (lf 8486457122796149047324)) (node (node (lf 792728653582860428) (lf 137999850700838) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1099005867796758692) (lf 1044925283436396564) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3285391) (lf 126456051843124))))) (node (node (node (node (node (lf 155653) (lf 12885606452) (lf 155653) (lf 155653)) (node (lf 11879702695) (lf 16443179172) (lf 11879702695) (lf 11879702695)) (node (lf 61029808136231) (lf 7305658332095684329492) (lf 61029808136231) (lf 61029808136231)) (lf 3424627)) (node (node (lf 9887580933094851559428) (lf 1117018064128245860) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 13624729795) (lf 1130522267282505802) (lf 13624729795) (lf 13624729795)) (node (lf 974931) (lf 828750302701420570) (lf 974931) (lf 974931)) (lf 5771788299)) (node (node (lf 12416458901) (lf 1035947767908483158) (lf 12416458901) (lf 12416458901)) (node (lf 6375989323) (lf 6493974564656153624584) (lf 6375989323) (lf 6375989323)) (node (lf 137455329837244) (lf 1071965573972082758) (lf 137455329837244) (lf 137455329837244)) (lf 1035947767908483083)) (node (node (lf 2886000675) (lf 1103503963892465676) (lf 2886000675) (lf 2886000675)) (node (lf 9224371956933029675210) (lf 6272559594774731063308) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522869) (lf 1044946176573243466) (lf 3522869) (lf 3522869)) (lf 1035913683047989276))) (node (node (node (lf 1204363) (lf 1035944469373550644) (lf 1204363) (lf 1204363)) (node (lf 3557187619) (lf 1103489671985922086) (lf 3557187619) (lf 3557187619)) (node (lf 66527500755045) (lf 999900282278887444) (lf 66527500755045) (lf 66527500755045)) (lf 3416479)) (node (node (lf 2214731789) (lf 119859653066838) (lf 2214731789) (lf 2214731789)) (node (lf 125908377182341) (lf 738667313829609480) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056403) (lf 7969885237237047148570) (lf 2056403) (lf 2056403)) (lf 12214919254)) (node (node (lf 6107144219) (lf 137999850315814) (lf 6107144219) (lf 6107144219)) (node (lf 48933972254741) (lf 6272640657369000624136) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195149) (lf 1044936279760633894) (lf 3195149) (lf 3195149)) (lf 774704901304713244)) (node (node (lf 1026915284114751620) (lf 1130496975025029142) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1810589) (lf 7305604284502109274124) (lf 1810589) (lf 1810589)) (node (lf 3375433) (lf 8191327255104513048646) (lf 3375433) (lf 3375433)) (lf 1026915279751774252))) (node (node (node (lf 13221568645) (lf 1117019159478976564) (lf 13221568645) (lf 13221568645)) (node (lf 1107986125593821334) (lf 1130531061228175402) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 61030211084331) (lf 6125012669280108625942) (lf 61030211084331) (lf 61030211084331)) (lf 100066028216348)) (node (node (lf 7748434236364146507923) (lf 981901273039798344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 48933166964805) (lf 6493920521460625080328) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121147479) (lf 7305703374689027883040) (lf 8121147479) (lf 8121147479)) (lf 128655746457706)) (node (node (lf 10478164982626875817996) (lf 1130500272620437512) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 52232775720983) (lf 7453277314084833198088) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326231) (lf 8560289140584953397286) (lf 3326231) (lf 3326231)) (lf 1116978477548339228)) (node (node (lf 162734700544008) (lf 1130496975293464602) (lf 162734700544008) (lf 162734700544008)) (node (lf 193520221224992) (lf 7453250294686092181516) (lf 193520221224992) (lf 193520221224992)) (lf 3408215) (lf 1026926279700283436))) (node (node (node (lf 1122313) (lf 136351656640584) (lf 1122313) (lf 1122313)) (node (lf 106115557171361) (lf 1103490773510832196) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315693613) (lf 8560036930209727168534) (lf 7315693613) (lf 7315693613)) (lf 1026915282369413164)) (node (node (lf 1252047976952643590) (lf 1117021358502264904) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12175256455500754599946) (lf 7305586267904576503816) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136904835801273) (lf 891809494249029680) (lf 136904835801273) (lf 136904835801273)) (lf 116557292945492)) (node (node (lf 8117414155484147122316) (lf 1130484879725854732) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 66526426865737) (lf 7969885227341442498568) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260711) (lf 8191327243009885143088) (lf 3260711) (lf 3260711)) (lf 1053947876390813724)) (node (node (lf 97318390292645) (lf 134702523744288) (lf 97318390292645) (lf 97318390292645)) (node (lf 13134604257418583777378) (lf 8191029990041315360788) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3391845) (lf 1116987273641639980)))) (node (node (node (node (lf 548875) (lf 128655746220084) (lf 548875) (lf 548875)) (node (lf 16040452263) (lf 134703731736650) (lf 16040452263) (lf 16040452263)) (node (lf 131407277777095) (lf 8781397857995132813332) (lf 131407277777095) (lf 131407277777095)) (lf 3252619)) (node (node (lf 11610988677) (lf 12885606472) (lf 11610988677) (lf 11610988677)) (node (lf 8338874188302428700867) (lf 1103503968992739416) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 679987) (lf 792723704705843226) (lf 679987) (lf 679987)) (lf 125351036878859)) (node (node (lf 14564139157) (lf 1053968763756265558) (lf 14564139157) (lf 14564139157)) (node (lf 7449862223) (lf 7453205256490795139080) (lf 7449862223) (lf 7449862223)) (node (lf 210014640652382) (lf 1071975469576732760) (lf 210014640652382) (lf 210014640652382)) (lf 1117012563684425818)) (node (node (lf 11476967587) (lf 1130534357749841932) (lf 11476967587) (lf 11476967587)) (node (lf 1810525) (lf 7305577262904345001996) (lf 1810525) (lf 1810525)) (node (lf 3473723) (lf 1044957171689521246) (lf 3473723) (lf 3473723)) (lf 9150566931048665137180))) (node (node (node (lf 1597587) (lf 125351037157428) (lf 1597587) (lf 1597587)) (node (lf 100067571941522) (lf 1130514568285077542) (lf 100067571941522) (lf 100067571941522)) (node (lf 7047274569) (lf 7969876226739257507860) (lf 7047274569) (lf 7047274569)) (lf 3539325)) (node (node (lf 3288604689) (lf 136352327729238) (lf 3288604689) (lf 3288604689)) (node (lf 47834058006599) (lf 828739306377019400) (lf 47834058006599) (lf 47834058006599)) (node (lf 1728691) (lf 101166076919840) (lf 1728691) (lf 1728691)) (lf 126456052113510)) (node (node (lf 711654513434574986) (lf 1130480481410842632) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 102762974726248130400518164) (lf 7305658325498614562824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3211535) (lf 7969876236634862157862) (lf 3211535) (lf 3211535)) (lf 8412490002516081475612)) (node (node (lf 127005875298467) (lf 1103489670912180246) (lf 127005875298467) (lf 127005875298467)) (node (lf 778327) (lf 747687707492532236) (lf 778327) (lf 778327)) (node (lf 3162443) (lf 8781650087062056714310) (lf 3162443) (lf 3162443)) (lf 105565331488812))) (node (node (node (lf 11074183301) (lf 12886392918) (lf 11074183301) (lf 11074183301)) (node (lf 16711688377) (lf 1130522265537675312) (lf 16711688377) (lf 16711688377)) (node (lf 58830516477995) (lf 7231844335302459260950) (lf 58830516477995) (lf 58830516477995)) (lf 981870489734168604)) (node (node (lf 10182981046450943836164) (lf 1117009263874179144) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 48933166964745) (lf 7453151213295266594824) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712130791) (lf 8560181050895361425440) (lf 16712130791) (lf 16712130791)) (lf 9060401224)) (node (node (lf 103914654638235) (lf 1130511267736879112) (lf 103914654638235) (lf 103914654638235)) (node (lf 65426780905495) (lf 891813890416492552) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277083) (lf 8560172049193664806954) (lf 3277083) (lf 3277083)) (lf 100066027814940)) (node (node (lf 10994736873683535806474) (lf 1130512368456482842) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7181492323) (lf 8560081960708442816524) (lf 7181492323) (lf 7181492323)) (lf 3391835) (lf 954857684640268332))) (node (node (node (lf 9195012228) (lf 1035944474742407252) (lf 9195012228) (lf 9195012228)) (node (lf 106115490054304) (lf 1130525565414785092) (lf 106115490054304) (lf 106115490054304)) (node (lf 7449960527) (lf 8560081966206000955414) (lf 7449960527) (lf 7449960527)) (lf 1053936880133685292)) (node (node (lf 12282224791) (lf 1117009263874195540) (lf 12282224791) (lf 12282224791)) (node (lf 15772246211) (lf 8559964864919107715080) (lf 15772246211) (lf 15772246211)) (node (lf 9187586568371679461560) (lf 108864000524358) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1035944469373550603)) (node (node (lf 14966595743) (lf 1130491476795719692) (lf 14966595743) (lf 14966595743)) (node (lf 16644776148) (lf 8560199052099731406856) (lf 16644776148) (lf 16644776148)) (node (lf 3326251) (lf 909834889216999492) (lf 3326251) (lf 3326251)) (lf 981870486714122268)) (node (node (lf 95119232770189) (lf 1103500666699710496) (lf 95119232770189) (lf 95119232770189)) (node (lf 128108474425541) (lf 7231817312605183361044) (lf 128108474425541) (lf 128108474425541)) (lf 3408231) (lf 9150638997438796218412)))) (node (node (node (node (lf 1138821) (lf 119852807815220) (lf 1138821) (lf 1138821)) (node (lf 167129056116752) (lf 134705745002600) (lf 167129056116752) (lf 167129056116752)) (node (lf 131407143297191) (lf 7231916391796985692180) (lf 131407143297191) (lf 131407143297191)) (lf 3449251)) (node (node (lf 1216014781417340934) (lf 128655746220104) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 11953940559313576148996) (lf 1130531064717836382) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2007267) (lf 828753601236353050) (lf 2007267) (lf 2007267)) (lf 128652189450292)) (node (node (lf 14564139145) (lf 9150621008329054142554) (lf 14564139145) (lf 14564139145)) (node (lf 6107619411) (lf 747687707224096776) (lf 6107619411) (lf 6107619411)) (node (lf 3285391) (lf 828759099599880230) (lf 3285391) (lf 3285391)) (lf 1117018061242564708)) (node (node (lf 12013854883) (lf 1130500273425743892) (lf 12013854883) (lf 12013854883)) (node (lf 761941) (lf 8559955859918876213260) (lf 761941) (lf 761941)) (node (lf 3547567) (lf 8560181070686570725444) (lf 3547567) (lf 3547567)) (lf 9150620974244193681436))) (node (node (node (lf 1409359877) (lf 1026940568519524404) (lf 1409359877) (lf 1409359877)) (node (lf 101717107859607) (lf 1103512761730449446) (lf 101717107859607) (lf 101717107859607)) (node (lf 8121032777) (lf 8191246162823429537812) (lf 8121032777) (lf 8121032777)) (lf 3441023)) (node (node (lf 1812127763) (lf 1117012567241195610) (lf 1812127763) (lf 1812127763)) (node (lf 98531217821732469624815622) (lf 7969624018563054534664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 958549) (lf 1071946882005975072) (lf 958549) (lf 958549)) (lf 128655075401834)) (node (node (lf 981871590588432522) (lf 1130488177992351752) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 121510599237781) (lf 8781397851398063046664) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326223) (lf 7969885243834116915238) (lf 3326223) (lf 3326223)) (lf 105563585675292)) (node (node (lf 1035927981061849222) (lf 1130514567211335702) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14967062686) (lf 972867688861466636) (lf 14967062686) (lf 14967062686)) (node (lf 3342667) (lf 8781695132953935151192) (lf 3342667) (lf 3342667)) (lf 981884785868357676))) (node (node (node (lf 73735) (lf 128655746842730) (lf 73735) (lf 73735)) (node (lf 352283) (lf 134703329247300) (lf 352283) (lf 352283)) (node (lf 131407411765419) (lf 792723704437407766) (lf 131407411765419) (lf 131407411765419)) (lf 1035913683047514123)) (node (node (lf 117108525670547) (lf 128649974693960) (lf 117108525670547) (lf 117108525670547)) (node (lf 57729259970569) (lf 8781316786604770230280) (lf 57729259970569) (lf 57729259970569)) (node (lf 2039929) (lf 891803996690890790) (lf 2039929) (lf 2039929)) (lf 125353386082376)) (node (node (lf 103914654638229) (lf 1130514566271811592) (lf 103914654638229) (lf 103914654638229)) (node (lf 5973401685) (lf 1044936277747367944) (lf 5973401685) (lf 5973401685)) (node (lf 3440925) (lf 972878686393663536) (lf 3440925) (lf 3440925)) (lf 1053942378832674844)) (node (node (lf 8633859947400709554314) (lf 1130525562596212762) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15369789603) (lf 1044936278015803404) (lf 15369789603) (lf 15369789603)) (lf 3318163) (lf 1053936877918814252))) (node (node (node (lf 352267) (lf 126456051843158) (lf 352267) (lf 352267)) (node (lf 1597507) (lf 1130514570432561222) (lf 1597507) (lf 1597507)) (node (lf 16040911023) (lf 7453367393773962166294) (lf 16040911023) (lf 16040911023)) (lf 12214239243)) (node (node (lf 14563860629) (lf 9150566961834990714964) (lf 14563860629) (lf 14563860629)) (node (lf 1810635) (lf 6125012661583527231496) (lf 1810635) (lf 1810635)) (node (lf 958573) (lf 127555698196584) (lf 958573) (lf 958573)) (lf 119852807929867)) (node (node (lf 999887088878043286) (lf 1130500272888872972) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 52232909905995) (lf 8781623031379431981064) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522861) (lf 1071964475802632260) (lf 3522861) (lf 3522861)) (lf 954848888681562140)) (node (node (lf 103915728511117) (lf 1130531060557086752) (lf 103915728511117) (lf 103915728511117)) (node (lf 1099005867797004484) (lf 7231844334202947633172) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3441003) (lf 12214517812)))) (node (node (node (node (lf 1138823) (lf 136347495497780) (lf 1138823) (lf 1138823)) (node (lf 12953460909) (lf 1130496976098770982) (lf 12953460909) (lf 12953460909)) (node (lf 9076843046387410583718) (lf 8781442893991406600212) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3187075)) (node (node (lf 1433735) (lf 1026937276158738516) (lf 1433735) (lf 1433735)) (node (lf 125908377182403) (lf 5460866824533992112136) (lf 125908377182403) (lf 125908377182403)) (node (lf 2023651) (lf 8191102050933888303130) (lf 2023651) (lf 2023651)) (lf 12214919240)) (node (node (lf 972878684649324680) (lf 9150639029324633423974) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14698569923) (lf 891802895300214792) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 891813892429758502) (lf 3211529) (lf 3211529)) (lf 1117019159478976523)) (node (node (lf 125905692565637) (lf 1130488178931875862) (lf 125905692565637) (lf 125905692565637)) (node (lf 1810651) (lf 8559964867118130970636) (lf 1810651) (lf 1810651)) (node (lf 3227975) (lf 8781623064364780814404) (lf 3227975) (lf 3227975)) (lf 94562832252972))) (node (node (node (lf 4630683653) (lf 1035953265466703924) (lf 4630683653) (lf 4630683653)) (node (lf 1107986675685277862) (lf 1130512369530224682) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16712016101) (lf 8191327227616722354196) (lf 16712016101) (lf 16712016101)) (lf 136348502523915)) (node (node (lf 14161191059) (lf 1053968769527660646) (lf 14161191059) (lf 14161191059)) (node (lf 126457193447558) (lf 5534689829625983565832) (lf 126457193447558) (lf 126457193447558)) (node (lf 2007253) (lf 7305658338692754096160) (lf 2007253) (lf 2007253)) (lf 12886007894)) (node (node (lf 15944730714125) (lf 134701181370376) (lf 15944730714125) (lf 15944730714125)) (node (lf 9002984002601856041108) (lf 7969759126551875895304) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162391) (lf 8781559997477323096102) (lf 3162391) (lf 3162391)) (lf 981870486713958428)) (node (node (lf 7046832167) (lf 1130534358420930582) (lf 7046832167) (lf 7046832167)) (node (lf 193520355475544) (lf 7231871351402665394188) (lf 193520355475544) (lf 193520355475544)) (lf 3473749) (lf 1116992774689718316))) (node (node (node (lf 1122439) (lf 119858981978184) (lf 1122439) (lf 1122439)) (node (lf 12953559197) (lf 138003608961118) (lf 12953559197) (lf 12953559197)) (node (lf 1126029114627145898) (lf 7231871356900223533078) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 1116978477548142603)) (node (node (lf 117108525670533) (lf 1117012562409111624) (lf 117108525670533) (lf 117108525670533)) (node (lf 12101532535098123534344) (lf 6272568599774962565128) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1693419988130267224) (lf 891806195714146346) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 128651921014856)) (node (node (lf 6936696433977169445004) (lf 1103509461182251016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8120901719) (lf 7969876220142187741192) (lf 8120901719) (lf 8120901719)) (node (lf 3211553) (lf 7969876242132420296752) (lf 3211553) (lf 3211553)) (lf 105563585953820)) (node (node (lf 1417261) (lf 137999716450336) (lf 1417261) (lf 1417261)) (node (lf 15772442819) (lf 8560181039900245147660) (lf 15772442819) (lf 15772442819)) (lf 3490145) (lf 8412670155297269645356))) (node (node (node (lf 1400971) (lf 1053962171786805338) (lf 1400971) (lf 1400971)) (node (lf 13356277955) (lf 1130531063107223622) (lf 13356277955) (lf 13356277955)) (node (lf 1958065) (lf 8191246163922941165590) (lf 1958065) (lf 1958065)) (lf 4832264203)) (node (node (lf 12416376969) (lf 8634112170965712289876) (lf 12416376969) (lf 12416376969)) (node (lf 1613965) (lf 7969687068957837836296) (lf 1613965) (lf 1613965)) (node (lf 2056381) (lf 909835987386449990) (lf 2056381) (lf 2056381)) (lf 136348502523990)) (node (node (lf 106113677910173) (lf 1103490769752735756) (lf 106113677910173) (lf 106113677910173)) (node (lf 12765570287955625000986) (lf 5682263784414951669772) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3391797) (lf 1044943977549987910) (lf 3391797) (lf 3391797)) (lf 8634031075386093895708)) (node (node (lf 846773498580123788) (lf 134701584252970) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1892455) (lf 6272640663966070390804) (lf 1892455) (lf 1892455)) (lf 3309935) (lf 128655075131444))))) (node (node (node (node (node (lf 548869) (lf 119859653066804) (lf 548869) (lf 548869)) (node (lf 16040468655) (lf 16845832356) (lf 16040468655) (lf 16040468655)) (node (lf 108203214782563847118798918) (lf 7453232284685629177876) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473779)) (node (node (lf 9887652990688889487364) (lf 1117019163639873638) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 14161600707) (lf 1130525565817438282) (lf 14161600707) (lf 14161600707)) (node (lf 974899) (lf 7231844337501482516506) (lf 974899) (lf 974899)) (lf 119855827861556)) (node (node (lf 14563942549) (lf 1117012562409111638) (lf 14563942549) (lf 14563942549)) (node (lf 7449731147) (lf 828750301493461000) (lf 7449731147) (lf 7449731147)) (node (lf 974959) (lf 972888581193007178) (lf 974959) (lf 974959)) (lf 1117012562409111559)) (node (node (lf 3422871587) (lf 1130525561656688652) (lf 3422871587) (lf 3422871587)) (node (lf 9224371956933029675162) (lf 6493920523659648335884) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359035) (lf 999917876880851032) (lf 3359035) (lf 3359035)) (lf 1116978477548617756))) (node (node (node (lf 1335435) (lf 1053958868151468084) (lf 1335435) (lf 1335435)) (node (lf 3557187603) (lf 1130511269750145062) (lf 3557187603) (lf 3557187603)) (node (lf 7047274597) (lf 1044936278552674324) (lf 7047274597) (lf 7047274597)) (lf 3441021)) (node (node (lf 3288473613) (lf 125357211287638) (lf 3288473613) (lf 3288473613)) (node (lf 1026937276495052932) (lf 6124949611188743929864) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056371) (lf 8191327230915257237530) (lf 2056371) (lf 2056371)) (lf 12214952022)) (node (node (lf 10404368996933625331722) (lf 138000118751274) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 102762974726248130400632900) (lf 6494001586253917896712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3244301) (lf 1071957877524906022) (lf 3244301) (lf 3244301)) (lf 819749700650762268)) (node (node (lf 125355869642884) (lf 1130500273559961622) (lf 125355869642884) (lf 125355869642884)) (node (lf 1826911) (lf 828750301761896460) (lf 1826911) (lf 1826911)) (node (lf 3408201) (lf 8560262136579375169606) (lf 3408201) (lf 3408201)) (lf 1035922479140732972))) (node (node (node (lf 10000375941) (lf 1117021358502264884) (lf 10000375941) (lf 10000375941)) (node (lf 12953526455) (lf 1130534359763107882) (lf 12953526455) (lf 12953526455)) (node (lf 59930564976683) (lf 7231817313704694988822) (lf 59930564976683) (lf 59930564976683)) (lf 100066028249116)) (node (node (lf 1220629) (lf 1026937269984591944) (lf 1220629) (lf 1220629)) (node (lf 57729259987013) (lf 828743704423596040) (lf 57729259987013) (lf 57729259987013)) (node (lf 974951) (lf 8560081971703559094304) (lf 974951) (lf 974951)) (lf 136352327852152)) (node (node (lf 10478164980977407000588) (lf 134702523547656) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 48934106488855) (lf 7969786148149640167432) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162395) (lf 8781650069469870669862) (lf 3162395) (lf 3162395)) (lf 105565331357724)) (node (node (lf 162734700625928) (lf 1130500273828397082) (lf 162734700625928) (lf 162734700625928)) (node (lf 1859683) (lf 828759097855049740) (lf 1859683) (lf 1859683)) (lf 3424599) (lf 1035933478955040812))) (node (node (node (lf 4899020805) (lf 116560447062100) (lf 4899020805) (lf 4899020805)) (node (lf 106115557105825) (lf 1130512371275055172) (lf 106115557105825) (lf 106115557105825)) (node (lf 1957999) (lf 7231916392896497319958) (lf 1957999) (lf 1957999)) (lf 1035922479140667403)) (node (node (lf 152837887811590) (lf 981901273039814740) (lf 152837887811590) (lf 152837887811590)) (node (lf 12175328513094792527882) (lf 7453160220494521352200) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1121531563521933528) (lf 972874287541846064) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 116554004594699)) (node (node (lf 8117414157133615890572) (lf 1130485979237498892) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8120901705) (lf 8191246156226359771144) (lf 8120901705) (lf 8120901705)) (node (lf 3309863) (lf 8560262124484747264048) (lf 3309863) (lf 3309863)) (lf 1116998271174115356)) (node (node (lf 103915728511147) (lf 1130511269347491872) (lf 103915728511147) (lf 103915728511147)) (node (lf 13134604255219359170628) (lf 8559964871516177481748) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3424613) (lf 9150566939844758159404)))) (node (node (node (node (lf 548883) (lf 136352327729204) (lf 548883) (lf 548883)) (node (lf 1071953480082866342) (lf 134704671260760) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 131407277777063) (lf 6494019607249497178132) (lf 131407277777063) (lf 131407277777063)) (lf 3375481)) (node (node (lf 11611119757) (lf 119859653066824) (lf 11611119757) (lf 11611119757)) (node (lf 1613893) (lf 1130525566756962392) (lf 1613893) (lf 1613893)) (node (lf 13651122103079349665842) (lf 101166076870682) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 126452897726516)) (node (node (lf 12416458889) (lf 1117019159478976598) (lf 12416458889) (lf 12416458889)) (node (lf 1728595) (lf 7969714090555602108424) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 828755801064947750) (lf 3195139) (lf 3195139)) (lf 1035953267681312868)) (node (node (lf 12013838499) (lf 1130488178797658132) (lf 12013838499) (lf 12013838499)) (node (lf 761947) (lf 7453151215494289850380) (lf 761947) (lf 761947)) (node (lf 3506491) (lf 1071978769453793374) (lf 3506491) (lf 3506491)) (lf 8486529180390187106332))) (node (node (node (lf 1597603) (lf 126450683002932) (lf 1597603) (lf 1597603)) (node (lf 169332575739954) (lf 1130525563401519142) (lf 169332575739954) (lf 169332575739954)) (node (lf 66527500738633) (lf 8560172037099036901396) (lf 66527500738633) (lf 66527500738633)) (lf 3359103)) (node (node (lf 1204243) (lf 1026940574693621850) (lf 1204243) (lf 1204243)) (node (lf 56630687899719) (lf 7231754255613330292744) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224480056518695862450) (lf 891802896910827552) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 126456051843083)) (node (node (lf 8043492070650799079562) (lf 1130484879457419272) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 119311307530437) (lf 7969741112153366380552) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244303) (lf 8560172046994641551398) (lf 3244303) (lf 3244303)) (lf 8633850931400998748188)) (node (node (lf 127005875364007) (lf 1130511268676403222) (lf 127005875364007) (lf 127005875364007)) (node (lf 6376087639) (lf 792723703766319116) (lf 6376087639) (lf 6376087639)) (node (lf 3195211) (lf 8191327257303536304202) (lf 3195211) (lf 3195211)) (lf 100067101442092))) (node (node (node (lf 13221666949) (lf 119859653820506) (lf 13221666949) (lf 13221666949)) (node (lf 136352328261814) (lf 1130525564072607792) (lf 136352328261814) (lf 136352328261814)) (node (lf 13355938164705535475786) (lf 7969714098252183502870) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 1026906486007955484)) (node (node (lf 10182981059645083369476) (lf 119852807929928) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 57729259986953) (lf 7969660047360073564168) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712130743) (lf 8191327234213792120864) (lf 16712130743) (lf 16712130743)) (lf 9328836680)) (node (node (lf 86322065875085) (lf 1103490769484300296) (lf 86322065875085) (lf 86322065875085)) (node (lf 103367511432038939215151174) (lf 909828288926007304) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326235) (lf 8560262121186212380714) (lf 3326235) (lf 3326235)) (lf 981884784794615836)) (node (node (lf 129204361732267) (lf 1130514567479771162) (lf 129204361732267) (lf 129204361732267)) (node (lf 15504023779) (lf 882806691430170636) (lf 15504023779) (lf 15504023779)) (lf 3440987) (lf 94563771940908))) (node (node (node (lf 1138699) (lf 1053958873251922004) (lf 1138699) (lf 1138699)) (node (lf 106115489988768) (lf 1103509465208782916) (lf 106115489988768) (lf 106115489988768)) (node (lf 1648378493627318350) (lf 999900282413105174) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 1116987273641295883)) (node (node (lf 819742003734659206) (lf 8412697198885266473044) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15772377291) (lf 8781325793804024987656) (lf 15772377291) (lf 15772377291)) (node (lf 1121530463204868280) (lf 111063023779914) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 1117009264881107028)) (node (node (lf 10671579287) (lf 134701181403148) (lf 10671579287) (lf 10671579287)) (node (lf 1794139) (lf 8781559980984648679432) (lf 1794139) (lf 1794139)) (node (lf 3391789) (lf 972885284000301124) (lf 3391789) (lf 3391789)) (lf 1026906483658915868)) (node (node (lf 103915460059277) (lf 1130522264463933472) (lf 103915460059277) (lf 103915460059277)) (node (lf 128108474425509) (lf 7305604288900155785236) (lf 128108474425509) (lf 128108474425509)) (lf 3457383) (lf 12886392884)))) (node (node (node (node (lf 1204357) (lf 125351037042740) (lf 1204357) (lf 1204357)) (node (lf 106114751783085) (lf 138004279885928) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076870068535266394310) (lf 7305703368091958116372) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473785)) (node (node (lf 1302667) (lf 136352327729224) (lf 1302667) (lf 1302667)) (node (lf 97926681115941660810297348) (lf 1130534363252768862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2007251) (lf 7231871359099246788634) (lf 2007251) (lf 2007251)) (lf 136348502523956)) (node (node (lf 828750302433935496) (lf 9150639022727563657306) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 14698586323) (lf 765702105733611528) (lf 14698586323) (lf 14698586323)) (node (lf 3318163) (lf 7305703377987562766374) (lf 3318163) (lf 3318163)) (lf 1053968763756265483)) (node (node (lf 15235080355) (lf 134702523645972) (lf 15235080355) (lf 15235080355)) (node (lf 761885) (lf 8781316788803793485836) (lf 761885) (lf 761885)) (node (lf 3195205) (lf 8560199085085080240196) (lf 3195205) (lf 3195205)) (lf 9150638988642703196188))) (node (node (node (lf 4630585349) (lf 1035947767908483124) (lf 4630585349) (lf 4630585349)) (node (lf 135802102669479) (lf 1130534359494672422) (lf 135802102669479) (lf 135802102669479)) (node (lf 15638257893) (lf 8560181044298291658772) (lf 15638257893) (lf 15638257893)) (lf 3473791)) (node (node (lf 10134659219) (lf 1035953271506518116) (lf 10134659219) (lf 10134659219)) (node (lf 98531217821735768226848774) (lf 8190984947447971807240) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 958517) (lf 6494001599448057430048) (lf 958517) (lf 958517)) (lf 136351656763512)) (node (node (lf 1286173) (lf 720650715021967368) (lf 1286173) (lf 1286173)) (node (lf 119311307415701) (lf 6494019600652427411464) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178773) (lf 8191246172719034187814) (lf 3178773) (lf 3178773)) (lf 85766739230748)) (node (node (lf 1035927981531652230) (lf 1130525562327777302) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1826974) (lf 1044925282899525644) (lf 1826974) (lf 1826974)) (node (lf 3375445) (lf 8781695136252470034526) (lf 3375445) (lf 3375445)) (lf 1026920782142144556))) (node (node (node (lf 188423) (lf 136352328237176) (lf 188423) (lf 188423)) (node (lf 3422904347) (lf 134703463465030) (lf 3422904347) (lf 3422904347)) (node (lf 1126030764498763978) (lf 101166076837910) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 1035913685531148316)) (node (node (lf 10537312389) (lf 136347495612488) (lf 10537312389) (lf 10537312389)) (node (lf 57730333745161) (lf 5682272789415183171592) (lf 57730333745161) (lf 57730333745161)) (node (lf 13872496543863466164312) (lf 972868789983707174) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 125353654517832)) (node (node (lf 103914654638221) (lf 1103500665089097736) (lf 103914654638221) (lf 103914654638221)) (node (lf 48934106603593) (lf 1071957875511640072) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490077) (lf 1044936280431722544) (lf 3490077) (lf 3490077)) (lf 1116992773615976476)) (node (node (lf 1053937981860438154) (lf 1130531060154433562) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15772475619) (lf 7305793435686459179020) (lf 15772475619) (lf 15772475619)) (lf 3375457) (lf 1116987273641525292))) (node (node (node (lf 614411) (lf 128655075131478) (lf 614411) (lf 614411)) (node (lf 4765294659) (lf 1103500669249847366) (lf 4765294659) (lf 4765294659)) (node (lf 131407344877742) (lf 7969876227838769135638) (lf 131407344877742) (lf 131407344877742)) (lf 12214951988)) (node (node (lf 10805764233) (lf 8486529211176512684116) (lf 10805764233) (lf 10805764233)) (node (lf 1663117) (lf 828747002958528520) (lf 1663117) (lf 1663117)) (node (lf 893021) (lf 130854233079918) (lf 893021) (lf 893021)) (lf 126452897726550)) (node (node (lf 1318945) (lf 134702523580428) (lf 1318945) (lf 1318945)) (node (lf 52232909840411) (lf 8781650052977196253192) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 909835988728627270) (lf 3178801) (lf 3178801)) (lf 8043735265026314502172)) (node (node (lf 103915460010125) (lf 1130534359092019232) (lf 103915460010125) (lf 103915460010125)) (node (lf 1099005867797004452) (lf 7305631310497920057364) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3457387) (lf 119858981978164)))) (node (node (node (node (lf 1204359) (lf 116554004594740) (lf 1204359) (lf 1204359)) (node (lf 105564995961004) (lf 1130500274633703462) (lf 105564995961004) (lf 105564995961004)) (node (lf 9076870068535266164902) (lf 882806691967041556) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3219847)) (node (node (lf 1433759) (lf 1035944475413495892) (lf 1433759) (lf 1433759)) (node (lf 15369674949) (lf 5534653800828964536328) (lf 15369674949) (lf 15369674949)) (node (lf 2023635) (lf 882806692369694746) (lf 2023635) (lf 2023635)) (lf 12214952008)) (node (node (lf 972878685320429704) (lf 137997837049864) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 14698569875) (lf 909817293809729544) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 909828290939273254) (lf 3227913) (lf 3227913)) (lf 1117019160754192486)) (node (node (lf 94569074278532) (lf 1130491477466808342) (lf 94569074278532) (lf 94569074278532)) (node (lf 14832853149) (lf 6125012663782550487052) (lf 14832853149) (lf 14832853149)) (node (lf 3260743) (lf 8781695121958818873412) (lf 3260743) (lf 3260743)) (lf 954857684640104492))) (node (node (node (lf 9463472261) (lf 1053967664244621364) (lf 9463472261) (lf 9463472261)) (node (lf 1107986675685277846) (lf 1130514568553513002) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 136355080093924) (lf 8560262109091584475156) (lf 136355080093924) (lf 136355080093924)) (lf 774704900767711243)) (node (node (lf 10403111059) (lf 1117019164310962278) (lf 10403111059) (lf 10403111059)) (node (lf 126457193447558) (lf 5682263782215928414216) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023543) (lf 8191102054232423186464) (lf 2023543) (lf 2023543)) (lf 119859653435482)) (node (node (lf 51129237069837) (lf 137999716253704) (lf 51129237069837) (lf 51129237069837)) (node (lf 9003002017000365523092) (lf 828759097586614280) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211543) (lf 8191327237512327004198) (lf 3211543) (lf 3211543)) (lf 1026906483658752028)) (node (node (lf 7046750217) (lf 1130491477735243802) (lf 7046750217) (lf 7046750217)) (node (lf 1585318752055656480) (lf 7305658327697637818380) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3490133) (lf 105564659580972))) (node (node (node (lf 1237127) (lf 125356540198984) (lf 1237127) (lf 1237127)) (node (lf 12684992669) (lf 134705745166440) (lf 12684992669) (lf 12684992669)) (node (lf 9224444022773874507946) (lf 7305658333195195957270) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 94561490010123)) (node (node (lf 954848892909928580) (lf 1035953265466703944) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12101532535098123517960) (lf 6493929528659879837704) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 136905775456473) (lf 972870989006962730) (lf 136905775456473) (lf 136905775456473)) (lf 136348502523976)) (node (node (lf 8117288054694580748428) (lf 1130531058946473992) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 66526426882121) (lf 8560172030501967134728) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244321) (lf 7969885249331675054128) (lf 3244321) (lf 3244321)) (lf 981890282352754716)) (node (node (lf 26941055131661) (lf 1130494776672829472) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772442787) (lf 8781559983183671934988) (lf 15772442787) (lf 15772442787)) (lf 3514795) (lf 8634031084182186917932))) (node (node (node (lf 1663115) (lf 1117012566570106970) (lf 1663115) (lf 1663115)) (node (lf 13624713411) (lf 1103512763877933126) (lf 13624713411) (lf 13624713411)) (node (lf 1908913) (lf 8560181045397803286550) (lf 1908913) (lf 1908913)) (lf 116557292929076)) (node (node (lf 14563860617) (lf 9150621005030519259220) (lf 14563860617) (lf 14563860617)) (node (lf 1810573) (lf 738678308946051080) (lf 1810573) (lf 1810573)) (node (lf 2007261) (lf 972886382169751622) (lf 2007261) (lf 2007261)) (lf 136347495612427)) (node (node (lf 12953329823) (lf 1130512367516958732) (lf 12953329823) (lf 12953329823)) (node (lf 12765570287955624935450) (lf 5903624713299868942348) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3424565) (lf 1071965575314260038) (lf 3424565) (lf 3424565)) (lf 9150539909450900865052)) (node (node (lf 846771849111306380) (lf 138000119136298) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61029942616135) (lf 6494001592850987663380) (lf 61029942616135) (lf 61029942616135)) (lf 3342703) (lf 136351656640564))))) (node (node (node (node (node (lf 548871) (lf 125357211287604) (lf 548871) (lf 548871)) (node (lf 11745452199) (lf 134703329083460) (lf 11745452199) (lf 11745452199)) (node (lf 108203214755541699262988326) (lf 8191102047635353419796) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3506547)) (node (node (lf 95118293049477) (lf 1117021362663129194) (lf 95118293049477) (lf 95118293049477)) (node (lf 15235342531) (lf 1130531063375659082) (lf 15235342531) (lf 15235342531)) (node (lf 811091) (lf 7305631313796454940698) (lf 811091) (lf 811091)) (lf 119852807651339)) (node (node (lf 12416360585) (lf 1035953265466703958) (lf 12416360585) (lf 12416360585)) (node (lf 6375989319) (lf 7231844327605877866504) (lf 6375989319) (lf 6375989319)) (node (lf 974943) (lf 999917875538673752) (lf 974943) (lf 974943)) (lf 1117012563415990362)) (node (node (lf 6644097059) (lf 1103509461450686476) (lf 6644097059) (lf 6644097059)) (node (lf 9224371956933029609626) (lf 828743704692031500) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391803) (lf 1044953873154637912) (lf 3391803) (lf 3391803)) (lf 8412697168098940895260))) (node (node (node (lf 1597579) (lf 1117009263874179124) (lf 1597579) (lf 1597579)) (node (lf 12282388643) (lf 1103490771497566246) (lf 12282388643) (lf 12282388643)) (node (lf 66527500755017) (lf 1071957876316946452) (lf 66527500755017) (lf 66527500755017)) (lf 3473789)) (node (node (lf 2214731785) (lf 126456722931798) (lf 2214731785) (lf 2214731785)) (node (lf 1630279) (lf 6272523563778688778248) (lf 1630279) (lf 1630279)) (node (lf 1859795) (lf 747687708834709536) (lf 1859795) (lf 1859795)) (lf 119858982379610)) (node (node (lf 120407194837147) (lf 138003608412254) (lf 120407194837147) (lf 120407194837147)) (node (lf 102762974726248130400632852) (lf 828753600028393480) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3260685) (lf 7305793449980110340134) (lf 3260685) (lf 3260685)) (lf 774704902646890524)) (node (node (lf 1368103) (lf 134702523662358) (lf 1368103) (lf 1368103)) (node (lf 6376087639) (lf 7231844329804901122060) (lf 6376087639) (lf 6376087639)) (node (lf 3457353) (lf 8781623065464292442182) (lf 3457353) (lf 3457353)) (lf 1053936877918650412))) (node (node (node (lf 11074117765) (lf 12886392904) (lf 11074117765) (lf 11074117765)) (node (lf 136902151184567) (lf 1130512369932877872) (lf 136902151184567) (lf 136902151184567)) (node (lf 61030076801099) (lf 738678309885575190) (lf 61030076801099) (lf 61030076801099)) (lf 85771235688476)) (node (node (lf 46732801187861) (lf 1035944469373550664) (lf 46732801187861) (lf 46732801187861)) (node (lf 40136939708425) (lf 7231790284410349322248) (lf 40136939708425) (lf 40136939708425)) (node (lf 974935) (lf 8560172043696106668064) (lf 974935) (lf 974935)) (lf 136352327884920)) (node (node (lf 88521223397525) (lf 138001058430984) (lf 88521223397525) (lf 88521223397525)) (node (lf 47834326425623) (lf 8560081958509419560968) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195163) (lf 972878685991010346) (lf 3195163) (lf 3195163)) (lf 100066027700252)) (node (node (lf 1400875) (lf 138001058578458) (lf 1400875) (lf 1400875)) (node (lf 6913040483) (lf 7231916387398939181068) (lf 6913040483) (lf 6913040483)) (lf 3342681) (lf 1053947877464555564))) (node (node (node (lf 4899086345) (lf 981901279213862996) (lf 4899086345) (lf 4899086345)) (node (lf 106115288670369) (lf 1103492972534120516) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449960551) (lf 7305703369191469744150) (lf 7449960551) (lf 7449960551)) (lf 1035922481624170540)) (node (node (lf 1252047976952643590) (lf 1026937269984608340) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 99740291233317385788735498) (lf 7969669054559328321544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1121531563521933496) (lf 1044931881579905072) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 981901273039798283)) (node (node (lf 10805829787) (lf 1130488178260787212) (lf 10805829787) (lf 10805829787)) (node (lf 12691900403601495457864) (lf 8560181037701221892104) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3408169) (lf 8781623053369664536624) (lf 3408169) (lf 3408169)) (lf 954848888547246108)) (node (node (lf 97318390292621) (lf 1130512368859136032) (lf 97318390292621) (lf 97318390292621)) (node (lf 13134604257418382426180) (lf 6493947549655459119124) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3457381) (lf 9150611975841031946284)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116553870278708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 134705073913950) (lf 1450033) (lf 1450033)) (node (lf 135805324288167) (lf 828755799856988180) (lf 135805324288167) (lf 135805324288167)) (lf 3408249)) (node (node (lf 774704907278172292) (lf 125357211287624) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 55531042054213) (lf 1103509466550960216) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023669) (lf 1044925283839049754) (lf 2023669) (lf 2023669)) (lf 126450682724363)) (node (node (lf 14563942537) (lf 1117021358502264918) (lf 14563942537) (lf 14563942537)) (node (lf 5839167571) (lf 8560009900915381501960) (lf 5839167571) (lf 5839167571)) (node (lf 3219847) (lf 7453250308979743342630) (lf 3219847) (lf 3219847)) (lf 1035953265466703883)) (node (node (lf 15235063971) (lf 1130491477332590612) (lf 15235063971) (lf 15235063971)) (node (lf 6241869909) (lf 7969660049559096819724) (lf 6241869909) (lf 6241869909)) (node (lf 3522875) (lf 1071984267011932264) (lf 3522875) (lf 3522875)) (lf 8634103132980131954716))) (node (node (node (lf 7158066364012550996100) (lf 128649974693940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1387172460461703188) (lf 1103509463195516966) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8121032805) (lf 7453376399873705295892) (lf 8121032805) (lf 8121032805)) (lf 3383707)) (node (node (lf 1543675923) (lf 1035947773948379226) (lf 1543675923) (lf 1543675923)) (node (lf 98530627489893313900199942) (lf 7305541231908302716936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 991349) (lf 972867690203643936) (lf 991349) (lf 991349)) (lf 126456052146278)) (node (node (lf 981871590655615114) (lf 1103464381204840456) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 119311307530389) (lf 8191102041038283653128) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260687) (lf 8781532975879558823974) (lf 3260687) (lf 3260687)) (lf 9150359765465805717532)) (node (node (lf 819750800901554310) (lf 1103490770423824406) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1827034) (lf 101166076755980) (lf 1827034) (lf 1827034)) (node (lf 3260747) (lf 8781695125257353756746) (lf 3260747) (lf 3260747)) (lf 954863188104085548))) (node (node (node (lf 13221798021) (lf 125357211959396) (lf 13221798021) (lf 13221798021)) (node (lf 417835) (lf 1130531061630828592) (lf 417835) (lf 417835)) (node (lf 13355938164705535475754) (lf 8560009908611962896406) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 1026906483658555403)) (node (node (lf 10537312403) (lf 125351037157448) (lf 10537312403) (lf 10537312403)) (node (lf 57730333745221) (lf 8191020976244990836744) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781943) (lf 792724804888559654) (lf 16577781943) (lf 16577781943)) (lf 119855827861576)) (node (node (lf 103914386186389) (lf 1130512367248523272) (lf 103914386186389) (lf 103914386186389)) (node (lf 103367511432038939215151126) (lf 972878683709308936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3375389) (lf 882806693846089776) (lf 3375389) (lf 3375389)) (lf 1026920781068402716)) (node (node (lf 129204227498147) (lf 1130522264061280282) (lf 129204227498147) (lf 129204227498147)) (node (lf 15772459235) (lf 891813890684928012) (lf 15772459235) (lf 15772459235)) (lf 3490139) (lf 1026915279751938092))) (node (node (node (lf 106507) (lf 1117009268035223636) (lf 106507) (lf 106507)) (node (lf 106115221553312) (lf 1103512763743715396) (lf 106115221553312) (lf 106115221553312)) (node (lf 16040943847) (lf 1044936278686892054) (lf 16040943847) (lf 16040943847)) (lf 1116987274916986924)) (node (node (lf 10805764245) (lf 8486484175180238897236) (lf 10805764245) (lf 10805764245)) (node (lf 1053962173196812426) (lf 5903651732698609958920) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2056427) (lf 118759605174360) (lf 2056427) (lf 2056427)) (lf 1117009263874179083)) (node (node (lf 14966579355) (lf 1130494775330652172) (lf 14966579355) (lf 14966579355)) (node (lf 52233044189259) (lf 8191327221019652587528) (lf 52233044189259) (lf 52233044189259)) (node (lf 3440941) (lf 999906881764573252) (lf 3440941) (lf 3440941)) (lf 1035913683047874588)) (node (node (lf 103915728511141) (lf 1130525562998865952) (lf 103915728511141) (lf 103915728511141)) (node (lf 125909316706469) (lf 6493974571253223391252) (lf 125909316706469) (lf 125909316706469)) (lf 3359083) (lf 12214403124)))) (node (node (node (node (lf 1335429) (lf 126450682888244) (lf 1335429) (lf 1335429)) (node (lf 11879702701) (lf 134706147655790) (lf 11879702701) (lf 11879702701)) (node (lf 9076870068535266394278) (lf 7453277320681902964756) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506553)) (node (node (lf 1433739) (lf 116561118150740) (lf 1433739) (lf 1433739)) (node (lf 14295802051) (lf 1103512766159634536) (lf 14295802051) (lf 14295802051)) (node (lf 2007219) (lf 7305658335394219212826) (lf 2007219) (lf 2007219)) (lf 136347495333899)) (node (node (lf 972865490509791368) (lf 9150621013826612281444) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14295916739) (lf 792723703497883656) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 7969786164642314584102) (lf 3350935) (lf 3350935)) (lf 1053968765970890854)) (node (node (lf 15235113123) (lf 1103489670777962516) (lf 15235113123) (lf 15235113123)) (node (lf 6241820701) (lf 6124994649384040972300) (lf 6241820701) (lf 6241820701)) (node (lf 3162439) (lf 8191327254005001420868) (lf 3162439) (lf 3162439)) (lf 100067101278252))) (node (node (node (lf 1409392645) (lf 1053962166686400564) (lf 1409392645) (lf 1409392645)) (node (lf 135802102669463) (lf 1130500274902138922) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904835916005) (lf 8560199058696801173524) (lf 136904835916005) (lf 136904835916005)) (lf 3506559)) (node (node (lf 10403094675) (lf 1053967670016032868) (lf 10403094675) (lf 10403094675)) (node (lf 98531217821735768159698950) (lf 8559919828922833928200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040053) (lf 828753601639006240) (lf 2040053) (lf 2040053)) (lf 136351656796280)) (node (node (lf 18143888236565) (lf 1103469878763061256) (lf 18143888236565) (lf 18143888236565)) (node (lf 9003002018649834406084) (lf 828755799051681800) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195157) (lf 8560181054193896308774) (lf 3195157) (lf 3195157)) (lf 954848888547082268)) (node (node (lf 8486322024707295297670) (lf 1103509462121775126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14967062686) (lf 6494001588452941152268) (lf 14967062686) (lf 14967062686)) (lf 3391829) (lf 1035927981396901932))) (node (node (node (lf 319495) (lf 116560447045704) (lf 319495) (lf 319495)) (node (lf 172626681348122) (lf 138002266783818) (lf 172626681348122) (lf 172626681348122)) (node (lf 1126030764498763946) (lf 1044925283570614294) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 1053928081825431563)) (node (node (lf 14295474325) (lf 1026940568519524424) (lf 14295474325) (lf 14295474325)) (node (lf 12101532535098123534404) (lf 5903633718300100444168) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1693419988264583272) (lf 1044926384021766182) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 126452897726536)) (node (node (lf 103914386137229) (lf 1130522262853320712) (lf 103914386137229) (lf 103914386137229)) (node (lf 66526426882133) (lf 7305793433487435923464) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522845) (lf 7305793455477668479024) (lf 3522845) (lf 3522845)) (lf 105563585839132)) (node (node (lf 1053936882281627786) (lf 1130534358689366042) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15504007363) (lf 8560172032700990390284) (lf 15504007363) (lf 15504007363)) (lf 3408225) (lf 954857684774584364))) (node (node (node (lf 1155211) (lf 136351656640598) (lf 1155211) (lf 1155211)) (node (lf 5033730115) (lf 1130525565549002822) (lf 5033730115) (lf 5033730115)) (node (lf 1958121) (lf 8560172038198548529174) (lf 1958121) (lf 1958121)) (lf 12885327883)) (node (node (lf 12416458903) (lf 8634103163766457532500) (lf 12416458903) (lf 12416458903)) (node (lf 13624713357) (lf 7305604282303086018568) (lf 13624713357) (lf 13624713357)) (node (lf 208914994790492) (lf 972885282658123844) (lf 208914994790492) (lf 208914994790492)) (lf 126450683002891)) (node (node (lf 158331889221648) (lf 138001058463756) (lf 158331889221648) (lf 158331889221648)) (node (lf 50033349713947) (lf 8781695088973470040072) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309873) (lf 972886383511928902) (lf 3309873) (lf 3309873)) (lf 8412670146501176623132)) (node (node (lf 846773498580123812) (lf 134701315817510) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1099004218327990436) (lf 101166076821524) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539307) (lf 125356540198964)))) (node (node (node (node (lf 1335431) (lf 981901273039798324) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 134702523793446) (lf 1466419) (lf 1466419)) (node (lf 9076870067985174806694) (lf 891813891221798932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375485)) (node (node (lf 95668115947654) (lf 1053958873923010644) (lf 95668115947654) (lf 95668115947654)) (node (lf 14295801989) (lf 5682227753418909384712) (lf 14295801989) (lf 14295801989)) (node (lf 2023603) (lf 891813891624452122) (lf 2023603) (lf 2023603)) (lf 116560447463508)) (node (node (lf 972878685320413320) (lf 137999045009434) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 981901281160872082) (lf 972867688593031176) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3260681) (lf 972878685722574886) (lf 3260681) (lf 3260681)) (lf 1117021358502264843)) (node (node (lf 125355869642914) (lf 137999716368406) (lf 125355869642914) (lf 125355869642914)) (node (lf 1810645) (lf 828747003226963980) (lf 1810645) (lf 1810645)) (node (lf 3293511) (lf 8560199086184591867974) (lf 3293511) (lf 3293511)) (lf 94563771777068))) (node (node (node (lf 10000343173) (lf 1117018059967332404) (lf 10000343173) (lf 10000343173)) (node (lf 9076626847213796245654) (lf 1130525563669954602) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1925227) (lf 8560289130689348747284) (lf 1925227) (lf 1925227)) (lf 85770967089180)) (node (node (lf 12013723795) (lf 1117021363334217834) (lf 12013723795) (lf 12013723795)) (node (lf 15436669062) (lf 5903624711100845686792) (lf 15436669062) (lf 15436669062)) (node (lf 991351) (lf 8560036935707285307424) (lf 991351) (lf 991351)) (lf 119859653468250)) (node (node (lf 18143888187405) (lf 1130494775062216712) (lf 18143888187405) (lf 18143888187405)) (node (lf 9003002018649834291348) (lf 7231916385199915925512) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227927) (lf 8560262118987189125158) (lf 3227927) (lf 3227927)) (lf 1035913683047710748)) (node (node (lf 7046832137) (lf 137999716401178) (lf 7046832137) (lf 7046832137)) (node (lf 193520355475488) (lf 7453232280287582666764) (lf 193520355475488) (lf 193520355475488)) (lf 3539285) (lf 954868685662224428))) (node (node (node (lf 1368199) (lf 126456051843144) (lf 1368199) (lf 1368199)) (node (lf 105565801250972) (lf 138004280049768) (lf 105565801250972) (lf 105565801250972)) (node (lf 7315742821) (lf 7969741119849947774998) (lf 7315742821) (lf 7315742821)) (lf 100067101990956)) (node (node (lf 1237015) (lf 1117018059967332424) (lf 1237015) (lf 1237015)) (node (lf 1663051) (lf 828744803935240200) (lf 1663051) (lf 1663051)) (node (lf 136905775456441) (lf 101166882258992) (lf 136905775456441) (lf 136905775456441)) (lf 136347495497739)) (node (node (lf 8117414157133615939732) (lf 1130534357481406472) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5973385289) (lf 8781532959386884407304) (lf 5973385289) (lf 5973385289)) (node (lf 3277089) (lf 8191246178216592326704) (lf 3277089) (lf 3277089)) (lf 1026926278626541596)) (node (node (lf 1351139265060642858) (lf 1130496975696117792) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 1876069) (lf 8191327223218675843084) (lf 1876069) (lf 1876069)) (lf 3539297) (lf 9150539918246993887276))) (node (node (node (lf 1155085) (lf 1035953270835429476) (lf 1155085) (lf 1155085)) (node (lf 14161584323) (lf 1130534361642156102) (lf 14161584323) (lf 14161584323)) (node (lf 15973810352) (lf 8191327228716233981974) (lf 15973810352) (lf 15973810352)) (lf 116553870114827)) (node (node (lf 14564139159) (lf 9150639019429028773972) (lf 14564139159) (lf 14564139159)) (node (lf 120959836651660) (lf 6125039683181291503624) (lf 120959836651660) (lf 120959836651660)) (node (lf 2007229) (lf 999907979934023750) (lf 2007229) (lf 2007229)) (lf 1026940570868416602)) (node (node (lf 12953329821) (lf 1103500665357533196) (lf 12953329821) (lf 12953329821)) (node (lf 12765561280206010400794) (lf 738671712144621580) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3473717) (lf 972888582535184458) (lf 3473717) (lf 3473717)) (lf 981870486714236956)) (node (node (lf 846773498580074636) (lf 134701986906160) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61029942616103) (lf 828753600833699860) (lf 61029942616103) (lf 61029942616103)) (lf 3482023) (lf 12885491764))))))
set_option maxRecDepth 524288 in
private def p25328 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39642ae4213825e084c4c684ef138e091408580f1133614ec4544e9d80b600fc0354e8180c209ec15c457583e2087229dc9cf09e20d0c7614213825e03144e38245042603dc0868111133624cc4e7805500663ac474e853b0c3614642ba89c50406087474080690142259c0f889be9d030b544c7c47d13a915d60df80a913aa01a416582d11396272420882ba8427084c4e284fb09f203140af89c7025e09142ba898f123e26fa2bac4ef0ec5084e27d84f9018a057c09789c7048a13bc3b184f9018a04bc4e38245092213bc251821306723a044054213818a263c4de80ab138e03fc089899b1266015474e81b90a7626fc4e0861b008e06242ba819d03b6084a740c0c7113d247e03b81f11d011ac60c8820703b113664e081b9138904be27d812f02ea13e43588eb902be263448f8eaf04d6124427784a30ea61fec063886d067203fc08984d912653ae675c8ec189e20eba75cc6b1025e069427d8eaf02ea09ac27c849109463ae449384d91d8e092c08983391d813b2e28489ba9d93080c0d74ec589ae248627b860f0c4618822b4c5ff0ad104be75784f109de21ec359892102fe05f409783a913db0ecc4e949218d623abc27d826b137a24840d284d913da24e2744c015007a059409849ed89f2124427784a30496044c443833913da0d8443644d989f63abc13584ef0d62018c12581170ff6221c1a88221097e136430786231d111ac627886b100f202dc0988e2f028e05bc7624ec792b23ae627884ef1d7221ea762c4fb1d5e09ac06b824b02163b0627884ef10f621b44438875075a0d5c54646b19d5e13ec3588269020609b2358ceaf1d8a24cc06286b1138e092c76046b189de1ac2760c91f09de1fec4438221045e160c2c986191d7a06f44df8ec113813b1627d8101020e09aa761c3af13a53b061018e369d7f37fc1de4ebd897e135a75dc6310b97188c2e54eb9875a21d275bc20f0842119423f46118c261842298c531012516de31185b69d6b12d4110822e9d6713bc3e34eb1894a12641218eaf89de214a756c22104593aae03c84ef03ae0754014809d1c5d3aa674e899a9d4f059c2d741a582da0692752c07909e202dc0a681308a6f14dc30e851a9387270c22489cc9d47004c6f14e91860e0c0c7484ea18312067274fc1bf13e538ee04a8e3a931f263c74f8963026e259a74fc13f027226324c7c98f137a04ec4b54e9d81c202cc057898c9d3713c42778a3d1bf228ea74cc183080606a274bc0a9014a24aa74ac1b912791476305851c9d2713c427789531bf2253a748ca2b1bf228a252fc05501cf024c52f80e69d1f13c41a483b714591616317858492fb13c42778df905ea25f2746c0ab015224e2745c4b5045a389426b4e898af608b2743ca2b080629ca742c61d0a45374e24684f71ba61802741c3e31c87123472185e09d03011c0474e7f827239f604980831cf714a430d85209cf313ec27c803d007e058a73bc305061229ca28bc5a10126145c2994e758a5a024a2cfc60b0b3515962b285d30b3d39ce02b8059145139c613c8349056d39be27883b69cdb16bc4f04e6b89e213bc18283091cd329246fc8a46834b01e40d24e679bf229da732c9cb1bf22732731c0b31cb539860208de29cbf01f404f4e5d94be024a72dc51301253966305853e94bf14fc305852c8a27144c2974577928e06fc52f4515812614c410985150aed395e03880731385395630d853a8a9717e42a54e5380b6394601e806a8a27144c2a080e08b5f0524727459783fe151e0c581d88a1f186c2cb4007824a151c2a5850f0a2614ac2d78093000e0b8a727c4f11c9b01e40974e4b837228d2724c5410bf2158a723c53b0c361462722c61d0a6d390e31786009c8301f41774e3d8c6217c631185f0834b13c471e419f833e005c0d24e3f80f238f605e81329c7701140474e3989e213bc183830314fe37e45444e37831206ba71acdc709a938ce00c802d033938c60218de28c3f187c27b4e2f89e238b603c81329c2b38542c24193832606542564e2b896e092c2744e2984b612ec2814e2782ea09c2712c60f1c47188c2bd4e2189920ab41a64e1f896e09242744e1d899a12dc12384e89c1712dc7054e1b831e00ba70cc3a10a05385e1ce85028c5b18b470ac62f0af137be117857d89ee37bc2be4e13895e1362708c3af1c1f0e6c28146038c0612322dcc6130b7116d62da85c98c5e1722706c5c90c5e1832705c43909c938261a685b50b8318bc2e045538aa6381e309857c9c0b086404f4dd98942124c6ec4e0384b6140a700c3bb1bff184430985d887e712e41f94dfd89660d5418783249bf7062c0f481d09bf301f414182ee9bef05c41d84df58b3a37ce2fc85409be313dc2f28def8c2618920c7c18d031e12b26f6c061057137ae03e84ef05dd37a605d831e97c730ec5f183451865379e04c818089db12dc2764de5813a060215dc06104f60aea6f1c05b00d537860b583b29bbf0e8c6eec25d0a05376e25184951bb3096c6ebc3a30a0537561bc84f70b92374e317861e9ba308240ea4dcf832207426e6c4af09ae0f8c6e5c60f0bc7188c2f14dc9871a0dea6e3c60d1b8b18bc3164dc3895e10cc1b284da86330c5c18c802e9b83064410381b69b7f0e341d38dbd86260de26ddc35b06ca222a6dcc35b06ca21626dbc8ab06b2225226ac4af09a9) (q (ReplayFast.packedGroup 6 0x14b4305859b0aee025402984f109de142423389b102d627a46fc82ef13ce09cc13e82b1058e27924d8c09500a613c42778a851bf20bbc53b827304fa26c22bbc4f109de2854185857694cb084c1298a1193be05ac4bec509147d15de184816b1c6d05ce001853b1dbe395c04e809900a613ec0b9897d08fe15dc0ed81f703f6062417a81b108221454500ce7714fe0c0454445778a763b0404e80990aee28424f9c529012526d60df8a4292fb14ec2b08edf000606fc4ea8253148505ce0ba853b1dbe000c04e84fb09f213bc0b9830b06060c1c7328e391d3611d42b0841314e629ec17a82f112fa05840fd8a6502720774169872682e7000c29d8edf1cae027404c805302e611fc28a81db1de615de0c481b1086a067a0b9c3a502ea14ec2b0853b0006018c4da857713e608cc0b9453b8a763a9c7718a0114393b8e23d853a9ccb13c42778303060e3992527ca4f0816291a753c53b037206f423d8477149d14ee04e809509de14ec7538a4503b2062c50c4ea78006094c4eb4a3185ea262a29dc53b000614244e98a311ccf094c51f4e379cce2a124d8c9b114d528c604e809509de07640c58a1093833b744df454784a6277a29dc1710a7626840dc89a5037a11f44dc453b894a126406f853b1382090c2a34a1589e213bc18283091df5263e0ed81d48a8f000c0dc81bd131e06e450a81b902d628c404e82530a8e38dc13383a9144938de51c8edd140928c60dc81bd1e02293250ac9e104a63bf24eec9d302d626f24e0c53b13ba05ac5168e37013a037c25284990486000c4e08071012a014c27884ef142a286c0ec81d5005a076c1778a2b06ea289410d8a1d01521452512c4f11099285600182531381280623b899d837e28c24c7c98f1389264610d826c8ac70274277843908e914ee001817501be3b040b94469948a3b7450c4003813a025427884ef02de059c234899d000628b44ee8a2514363aac0ec81db005200b409882ef026a28ac03a8ecb1d4e05dc29d855f1dc617e44c885271d4a02044b7400382ce027427d84ef1dbe28042b1800306060c2c1838e391d3611d42b0841314f629cc23d897d05ea0bc413681fb148e29940ee82d30f79158e039806f00ea25c417a8a3c80073b7c0b380530006277c05380931e062802001ca15133a014c2b180031cb5158e50a899d012a014c2788563026202b472d4f058a5e024a50ac16700c6029c74680a1142a27822b1c16700c6158c7848a0100a63c122b1ca0100a6158c50a8f0581263c0e4ce80530a5a182c29f8f02942b04842bd8167014e25ac17a8a1513d1158e09a816700a6028478281db012614a430d85590ac60624761819c9e0b02840298e7b0101280676f899d02ce05bc02989ef147e029c0398f05012614a4296861b0c16156429f8a009e0b3b7c0b78a3f00e6025427884ef1e0a2a146fc82ef14ee00ac13e8309026229ac54a8135006a0b1c17a898508f63b4c0ee8a4c9e0b02742778301060a29dc54a8ef9882611d277bc449150928962348e37133a3a9c090857b013a014c2778073012614b4305859b144a28ac2248a3508ea0fec7388a29081628c40df847b14393b2e018803312de3a944c84e9180a600d41698068944b11a471b899d012a014c27884ef1bf20bbc514827304fa0d2415782c7144938de27884ef1d2128562248f0493e7027404c8e36936b06fc50a49b1858e0ac24cfc3fb036126760d2816f136a11a44d0899f134a06fc4ce499f834a05bc4da85091df126764dc8ecb0ac30274277840d08e911a60b3816f034a027402984ef08d226744da80a7136227cc77b80930a5a182c2b0899f1dba268c0c181a907f611d476549f3834a11a40dc89a488d3059c03189f308d23c260538e8d13c111a64f981210af6059c0b7809d00a606e44f0854708d217e42a0855f14013c1e1858e389e0b11ec4fa4f0387560392780c47d15253bee4f48df913cd3bce2848a1893e7059c0de89f302de3bec7808a111de62852780c16f1dba28fc52184791dff14245224efd93be3b744ed49f3814e11f44f94efb824215ec0b3816f013a014c23485f90a82157c50089ef13e6142423c89f49403025402984f101c205dc0568a009df311ec4dd4ef780e601bc4d18eeb12c926c627884ef06060c1c4d98df91361280609a81308ac705dc4ed4469830601cc277852f0ac6024c0d483fb08d211d471c8a948a8f13bc5008a3700f6151a77acef113ad3b760c58edc9de7142423c8a189de3094c5224eef833e0684776c18b03f516862c885a09dd701dc27781e703a939ee73d80929dd3011c0f58ee783160672772c52b01253a9e05380a113ba3a9c4b74ee3816202bc4e081a513413b861298a369dbf01ec3584edd89de01ec0f181d69db7082c23f4ed9826a05da76bc21b03f53b560258ea09da7014c050808100d23b4628e85249d9f02cc0704eb1871a0c4c1d3837a931b02340fe457b894a12640978213034a090c09782131d622634122857b09de069c767843311253b3e75e81c10ad218522bdc4af037e3af430786230af613bc756880a9d9b080c04f4ebd895e3af2763ce2f016e0592761c07909f613e427880150096011c098813302ce059275cc20103b13ac60978213131a092412284ef117d1ac627786b0931b069425284990479161e31185868a77014c053817701c2) (ReplayFast.packedGroup 6 0x3a7a516c1b9145525ce00180a7015239b44b9499384f20c0403a84f100f2000c09980ad034a014c049852b0a5a1874305850d0a7e39dc4c989dd93423a3c071499389e201e40018133016e02b40298183001e00cc0dc89928e0313c403c80030e0127564be8469138a11a40df847713a925f6234800309e213bc4be89dd00fa37e44f2c2ef139600ac09949dd92fa11ec00184f113ba25ac1db820113c2268c2848a2c934713c403c8003026602b40d284690af6014c03a83050892268c07085410bf214bc04980a70142277c2d7897093c313c403c8003026602b40d28053148a2a5453880731e0e15042fc852f146a024a4eec4690006272c4dc806112cd25f600184f1076e11ec234800309e213bc4be807d05de00ac71789dc92fb11ec15384690af6000c50089e112d608044be807313ca13c403c8003026602b40d289bb150e297c51ac0a7014228d24b5c4f112d526e623489b894e3014c07089ba94cb11244d14a3593ea16bc4c54a158756240a4f0c46913bb275c4e9c50913a525ae03c87018266007404f450f8a1e1462234c25308d1158607b824288d311a40548a35014e1c044f085608e0311a40508a35014e25ac5328469014238e4053896b146a29dc0018a150e0227740308ece8e0313c42508499054e100c20f87011d9d28d623480a9000611ec5384a2d89e213bc71b46b1948a01ec3588e4a8b5b39ac528446984a616b423480031dbe26d627883b712f911a623485ad04a6082c76f84ef08ea10344da45ad8b5a399451a8a6b0a1228b2732c1b908d116b612984690b5a3992234c4691cce29ac2b04e6788d2000c538ca711dc1259627884ef1cd116b60018a708ac31584528453b949a0d244d244698006083c2348edf040616b429d89651e0e399a29dc203054e14ec23d8a008b5b16b423482031dbe083c4b28ef304a63bfa2d6c07100a6024c129852b0c3a16b423482031dbe285403880030a763b8c51e4ef39dbe399e00184f1076e399a775c34901c53b8e13c82e29d4f39bc542446994d611ec753847b1dc611a4129806100063b3a771ca15000613c42508499083e277423484030e02094c767c50912ce28fa234c25308d13b3630e85ac92cf08044b34ea7945a142451a4e3994363bac4b74deb812614a4296861b0c1614642cd8069000a0aba549c4f11bd529ee02f8ecc93c313c46f089e092d713c46f089df1dd625aa53bca451dd6262a2bbc20b0aed293e0dc81bd149d28c60388a30942b29ac50a4a71841238e2535c4f100060eda518c0b314bd28565498a311d9e3b8c5358071142929ae0508a7a942b2a5427784f11bf229dc1848053012614a430d8521142a293417a8a711309285627784f11bf229ac54a8a770612014c04985290c361464296860b0b363a9c54a8a770612014c5168403142a0ac2771ca311d9e28fc03e86b1145a3bcc7714a6b89de13c46fc8a77058e0bc45354ef38006080429d4ecf94623b3c05480a1149a26147338eeb84023baa767ca31150a28c47678edf1ccd3b3e5188e67146228b45498a95060a01c402980931d9e3b8e0dc8a4c9d9f01ec294861b0a4228c403884ef04023bac0ea898503b63b02753c003040614ea538c1dd1d8128c67538a9300fa13c427782ef04fa09cc6fc8f0700e2014c5388093014214245184a718a1214b4305859b1e0e014c53f8a71058e0eb41574ec180620212753ca9306ea3a6a74fca2b0372292274dc50915112a4e1d4847b08ee29340df8a9292e702a405089729cef28dc732c1b9143514ee27884ef0a7538e6277807b1387076400f896780f6027a29dc07d05de008404f417380f6082404f4003800605cc05480a10a7627144b382f508f6270a532cedf12f925962bb847b148d14ee4b2816b0a763b7c5328a10950f2a541a489ba94f70bd44c24a6582e602a429d8edf08f63b824b2c173014e14ec76f854682e714ec001809d09e213bc4b28173139637e42bb89c2942b001403441739d8205cc29d8edf1423094c4be49e58a123bda299c5330125277653f850914ed25f64be8a44933f014c07149658a763b7c0b98965133e29124b2c17312ca094c4e1c53b1dbe000c4dcc57b1363270c4eb49ad84a2374a4cfc53b1dbe14247608a3e92cb025427884ef05be0bbc17882f5005a26e40b980030a763b7c72b809d0132014c0498965133e1424538499f8a5a182c2cd8273005a014c163899f05612596001853b1dbe395c4dc8053012614b4305859b013a02644b2816b133e26c24b2c0030a763b7c72b89b900a6024c294861b0a3225944ee89e492cb26e4001853b1dbe395c029896502e2274c5358a15130925964dc80030a763b7c72b8053142226b44b2899b142b00d473f4a11800614ec76f8e571372014c049852d0c1614fc294861b0a323b3c4f3c9c913bb00d41638068937305cc18483071d822a520b9c47b0a763b7c0b98a370006094c4e2457789de3be22b0c509149905ce001853b1dbe395c04e809500a613c427781730aee11d42b083fb0826279c0b4816b13ba024c296860b0b3628440df8a93137239c41a48a87056e09cc1774a11837e29ea4eec53b1dbe000c4ee89cb04a628ea4eec53b1dbe000c18389dc93cf15dc29d856102e63a7a4eece6713b915de29d8edf00063bd402980030a7605cc76f8e5714ca284422485770126))) (q (q (ReplayFast.packedGroup 6 0x10c1b7800312a60dc4035436f89b2010c12884fb04da3b7c2358075034a000c4a18e8d126224e402a836f125a02bc1db816f12b20c0c72d43b780060694498805500ea13c4727813502ee157c2fc852f01260c0c1db895886df000c4a08943123a13ec2788ea5016e24ac0fd8e2f03ba3acc3e0816f088a112c1b7895889b3010c001850709b2254a283c04304a206942528499048613ec13684d9144a048409782e100ea069415e8079000613c44a18e8d126224e404985290a5a186c30585590a7e11a449680b71db204c2234c0af01c109461288203008611a40b3896a88d30944234804308d70dc4235446984a2080c02f8043000611ec4af846900f205bc04f4251808601e4278825102ce04cc01485070a2b13bc75c4507808609440d284a50932090c278807902ce04cc00a8121025e141c6f185138006251a283c10d0006254c4a0844908f6257a282ca3908922982128c043034a129424c824304a213666f18371807e01e427d84f909e23a2215ec05500ae2682128c121025e000c4a9847b12be11244a08edd1279010e1288edf0086273415e857713960c0413c84d906e23b7c72b89bd0aee272c02c89c50156024c296860b0a7e166c10580031266017c2528499137e062428281af036208f41fd80fd05620adc1ac89ce8a0b15dc4e58059000624cc08380fb1d511366021850488d7017c035444783120682021c251088e017c03584f9007a010c17f44479dbe141a1b8c9c70006043449942b980f63742128c251000624cc73089be84a313c41288de104a20ae4001870085730dc412882b90006111c3588958888f129424c83750a261584512440b800611a21b8c2b909f609a44b28251021a1362128c965057201c427d84a5093213bc13685ad012a02741288a2b14922a244f4805701563a6c542817104863abc129846b147a263c28a42518b5a027404a84fb057209b44b284ef081605c422381d503b2165c0f589db03b6129424c8243144a01c44b780ab1d5e0b8450c8371124609421b8c0570a290946512837106ee09447574447894a126412184fb04da3b842a38a2506e20ddc0558eaf05c226cc7788449088e11044928a31098e26b22d6c9650b5a3a6c75345ad9cde102e15c89650816394c26c440b89f609b427c816109b2102c4fa850913dd102e27884ef12e216b4493898502721d74205876292e313c454a898b06ea04e43ae459780f613ec277859703a916b625284990b591c06380895292cb0ae4277896500f608240ec818b003e005c4b7806b00063a5449f496f803e005c001806b1285259615c847704a628dc50d81bb14851c060868a568d63043452d45ad86ea144c51280fb0485144e27d84a5093208ec1348a2485730ae4282c47b13820af215cc2b9013a025400184ef0a26254c1298a3d0a0a0762289c2b9013a025427785131dba0764282857b800624f229dc0a31cfd144e15c853b02d6144c23d80990a0e39442528499048613ec27c816104a613c42778a45124a25c44ef81390e9a102c3a9453b88f60ae404e809509de28440ec850509b1144e23d82b9013a0254277817109b2144c00b81d91421144e04c806a8a0f000c12989408a0b007c00b806a85730ae4277807b0402270a128c447088209442828dd289b3000c4af84698a122562177ce7b01090ae623d82ef0571102e128837706e2141422384411ba50dbe283824f06dd0bbe12982bd9362084a15cc47b1369039e029809300a6144a001c97d0006039c15c8edf05de13bc2788df900fa11a400189e509de13c403e800308160af4234800300a613c44e2899b1cae275c0548309012614b4305859b152609cc13e89c9058e0abc1a489ec881711a402981a5138a395c4eb80a90612024c294861b0a322a4c13e89e685df017c1058e5e857325f415c80e6857b04cc01582ee857311a40018a93005638bc26c40e7881614ec76f89b909e201e400181330056039c15e8a7300be0ae215ec40b0a763b7c4dc84f100f2000c099802b12fa11a42bd870101ce11a42bd8edf00be0af422482b914750af602f8a7f037e2a6420882bc8a7725f4073853b145a259229dc40b12fa264c29d81c712de16b418286b092df3aac0ed807509e201e40018133015a393c09a8973034a014c04985290a5a186c30585210a7e268c0dc8ecb010225bc0f589f89347014c07089a48a77268c53589e081cf102c4be853b1dbe26e44b984f100060ecc4dc84f100f2000c09980ad034a0a9c50084690af6014c0738075012614b4305853f136626ec2248a8701c526ee0298eeb147d26ce53289ba81cf014c51e89b3150a01cc1a480e68e03292451b844914a114ee2788003076e102c4be870100f206944b984f1000604cc05682a71402014c4e980930a5a182c29f89dd081625f438081a509e201e40018133015a25cc1538a01037214ea4e9c499054e128420f8075151226cc5428e8706921bda29dca49134a14ec03a8a5e8e0311a44eb846914d6274a205c46900061c04205805f041615dc4e5899d80f2027a205c97d0e02264c03c800309e204cc00e802b13aa287451482c1081626724eac97d0e02264c03c800309e204cc00e802b037225f45238a4f0581264e23484d886df0dcc1b78dd28e03000c27889d500f204cc00e87010416027a380c9d512fa25cc38082091326) (ReplayFast.packedGroup 6 0x1ab433249819302140a515ca830a051ab61c984b300de01cc35685b303ee0782514c43b13411ab64de871b08c61c3c21d84e5099a1ab22aac07100de264c12e8554944b16f430049a380e201d45128977134528964d185cd0b720d7c1c589bd0e360c44192828d051e1c3c21d83f30936139250ec39f14321c0c03a806f067e1bdc1d68359075e36b417b8bde94370ea41c683bc94330e6418a83389423117c4be4a01895e17724fcc315067927d62778502930b26140a249bd937a183c2c3899293d30e6c25f83cf05da0e0c4f4845493e70c544f7c29d067927b61d5835b077927a623283a50a15279e2d985f508a1279630789c493c30a741fb49df872a194a4eece071d69276e23184610e1e1c544ebc3cf08a927561cd82ed0705274e2db89cf875627362eb83ba937b26f44e249cb87a600ba4e4c3a906f9271e2de86171c25271625f8e1293870a341f049c181b60cf24dfc3d307a200ba4dec35b0ded26ee1b08327018a05944dcc175078526d618a8382932701c403989929367085c04f4977871e25da4d8c0d7067115562c6868f0ca615544d6c0c7028926a62b981e0934b17d42d949a387361c0a4d0c3cf07e9266e30f82210b0a095a490c92109a9264e347898f8442095a4c5c18b03a525f603a807312f92616063868e92fb0f24228497786220dfa4b9c015033925c61cd838892df012c0d0496b82d6027a4b2c03700aa028c4ac895f88d23954290495d98d60b346334959827e02024abc4b90341254e1ea845492a300d416382b1129f143c034494b929635741688d5692970b1c1658d5a928f2f742018bd8928705b405e812a834712b40c7802f07a2068a4a0c9510a050b061ee82c0927f0db41d84287850e0a14256426584ca140a293c54b0a4e020a49ec2610a0524e61e783f292670e342d74205840a0872498c1f30a0524b61ea845a925709d41574927879e116a492c5390a49248e72280ca8c27147429c8e590c2601a248ec39f06711f0601681a0835339240d4470181c637cc00746b183ea140a317c4b70a0514d60718e550a6918ae19180ca8c53007c0ce4627873e140a312c04703ea05560aa808e8c470fc4152462181960c841b5461d85fa140a30dc27b0549184e065835501c50a06140827f0959182e28d8e850105127e1d1824182aa140a11cc239093e09022b2c5650561001e03a800685df01bc177460980b23a62303c3031ce118160378ed28c0736ec6db45ff80c2027a2fec06f1d8117ee025819c80d3014c03443e589620f921f3c4b107cd02160378084839701cc0e5412580e20492159c05905650ac602c82b0810301bc04042e580ea0b92157c059055d0ade02c82b6856b016415a41a980ae06a2071c05501c5039602a80e485c701d4171408380de020a117c4b5045d0cae259832a865312cc194432789660c9a116c4b504590b9e03a82e689af12bc26b44db895e136a192c4b306490fa625883e887c312c41f043e389620f8a2fcc6130c05171630985c48bcb184c2f245dd8c4617e22b6c6230ad9154631185508a73182c29c45ab8c3627ca2c9c61b0b55163e2c9858e8b07164c2c145738b2615ca2abc5930aad176e2ee85da8b9f17742e745bd8bba16f22d4c5dd0b5115562ee85548beb17fc2fa45ed8bfe17b22d3c5ff0b4d179e2ff85e68a2318bc28845ef8c5e17ba2c8c5910bf9171e2c885c68ba7174c2fd450d8c3a14322cac61d0b2913de31584f68c0318a427b45f98c4213da2d9c62709ed16be31284f6891b182424645ad8c0e12322cdc60509191446300848c801f1444007450d8a1a003a2bbc0b301c30154070457180be3b222b0c4b51d59157e03d8dfa87eb12e41fa41af80be06ba22bc4ef08ad06de02f81b68367017c0d941b180be06c20dac05f0369076603d81d883a301ec0e841d380f6074a0eac07b03a9151e03d8dce83af01ec0eb44e5896e139219cc4bb06710e16278838488b713bc22d438789e20e1a1c4c4f107110e0e278838281db0174076408f80ee023a1fcc4b907f10fde25c83f6867f12ec19f433b89760cea19bc4bb066d0cf625d833c88b313bc22c445d89de117222ac4ef08a9139e25b84e689d712dc27544e9896e13a2096c079025904ae03c812a826301e409842bf80c20afa2a2c2df0085145603d85148a83000c749453f8996382a297c2831bd914b602f8dc08a57000c4af452980062562291c00312ad141e00189528a0b000c4a744d98006252a252c00312851246001894088d7000c49f444b800624c2222c00312590ede001892a86e3000c499436f80062572145c3d105150b860ed819c85830f6c01742bd83c209462bf81f78bfe15c20aec25903ed056e0ae850102b5069603082c0826705ac1da40938b2216ca035c61b0a89010e1b88a57008606941b8806b02ce04842528499047a04bc0498edf09e201e4099801d005206bc10585048127010c09084a5093206941b8823d025e094427d8269144a0b84035836f09e201e40b38133015a16bc03a8491057a378408784e9135203842a085f90a5e024c1db80a512ed0ede5268a4b068636e443b437184a2010c001806b021a254c1b7c07502ce393c0a381350b5e069400184f1128624c474b892b125a015401b836f0102148c30e852b01260c0c6f0895886df000c0ed81dd1d562502035c4d900be)) (q (ReplayFast.packedGroup 6 0xb1c771cd191dc306e46a74623804200443114e839cfe3a0a76fc157011d3b76030805f1a3606f46a8847d1af53b6600e8011029e037276bc33506d53aae1f88e6e990f01bc0188e7c975304fc7554ba39746321c09d8ba8974704fc09b8ba29da7122c242834c93df0e7c4f74ed1897e142a767c2ed08a93b2e0f9821c9d930d941ac86fa9d830cb41b54ebb84f20b8a75cc099003a38b2759c09900b613c41d985289d5f39dc3074ead95de2afc54d813915792bbe7568aa102762bba756c13f026e2a7a755c083124b24940654ea980c2016c21582ad16cd1a8623086a0852700d403482930b2a146a753c46307d13a961878e209d3f096410d82709d37133412384e69d330c3c192495184ea254274bc06100be334a749c35306be1b2a355cdab0d5536d6705822c9b53018402d8b7308062d8a69ac25b1a891aae3558d3500be34f47498e95037a06e46d8847d1ac534d63558e931d2a36d4030805d1a6a31ec16582490d35357e2ca82909a6b3a4c1a286ab1d2a017c0308d35037a06e46d4847d1abd3a56030805d00b62dbc574834516c93a4e6da8e6d84961aea6dac05b1b562d443558dab00ba01846c28d7918da0b2c1a286ca9b5702641da4d4589e2383a6a1cdab1a8634d41fe8d449b5736d46d483ff1b5536d620084031b691aae35584e30132017c1da8d210d5639b404c83b509c6018423b8d7908063632736c6ab09c602641b483b50042004421c843b0dae1ba438682a5051e35ba355c35106d23a4c27082491cda018402f869f0d461aac1c984c7083a1c3e1dd84650e1e1752749c36906a23a4c32f8e6d0d553a4e26684e69d1f097404681fe8e37097438d4e8d95fe06ec5814cb5837a06fc65a4e8998322b0c0de8bfc9d0f2f7475a4e8380be334273fc1b919bd39b634d86a31cda1a7a73bce23045939c61e6841a9aa3018402d8b4b03723542737c011003e0682736c393061e3884735c3bb0b821752542c4ff150939a61ce81649ccf09d416182ae88bb0f5422e4e658822290a6eeccc5037232fa2d8c0b1027604922c8c0a51ce915ae0c981ae84230b9423685d30b61072e02c840300ea11240c18211039615ac2c8846c842308446ee846c9cbb0a8c02583f69caf053c2aa4e558b6617d42264e518bde15e2727c489045d374e1e483e09afb120c2428dac93470f3c49389a308a935ce17682fe95330f3c0e68456952b0e341d4837894d7097404681fa925b01f403d892c93a335cc5aa82c71af91aa625a8dd28d4f2c9c68c82c71a351a9653883b08d4316bc703822c8ceb0e6c1c3465f8996139a322c025035d0ec654c807d00f2197c35483b10d4e2f6435084b3072618042de86a513a21bdc1d28387073a1914063867493a31aa41c984b30c0216f403b807906a60c3c5128175064e03140ad8645026e29aa1d8c07700f20ec4322825b152a2742512ca1d077927461d8864504b60e3432f86a900ee01e435084b30d4a0e8c0b180c5144a1bda1d8c123071a0db432f86a9012a01e41d886a51d620e9c2e789d10c0116b62d685bd0649392e2de85ac9c530e847144a9587422a524f2c5dd13c93926237847e9c73384c523ca470c1d2fc62ee860f09b52fa65f88be902722e1a54cca9914e2197a71bc077002601ec01281a103f9382e2f3857e94e309645384dfb80ee01e41d080d702c537762e985308b13162427b4a9984961adc54c8645095e1aa433a83951ba715f42b04dd18972140a6e7c60f1b83388c2b04dbb87920f8a6dbc311064d2f6603e807907322f6254cc3a3153136b61938c6b845e2f762c185be97b30c541c44a9984b601dc03c8a9582fe0582544c013004a0672543c095004603b2542c95703f92a0e2d985e707c129fe2fa844e94ef07f4539c013004a06824d2c9a5089d29c603b807b1dad29ae03b807919062e7c09f8be88d5301f403d846108c61aa43594a6587520dea530c03100d23b442fe46a9924e1aa252bc17f04d529465128324949f081c0c881b0949b3a4472380e09497080c5214a498902121c1a64a479c463ad2522c5cb0bae0ef2521c189036128fe133821c947b0c1413c8403056d28ee03a83030b5528e605280ab154128de10081e30316074251ac3c907cd253e4a782ae94573aec1bd4a2986ea0b8a50ec5db0c0118ae01d862a93bf0bc45c6453785a20c8c29b806893bb02bc0598b7a8a6f14dc06549db809e0fc40d049cd899e12b24dec16d017a03b24c9ce5d01c926161c983bb0bae17642db861106560c9c162848309a91c6e1d1808d02c91c3e6e2850a8e070f1c1f146f7861e0d4c19346eb878e3a0a329c5db0c6d177e266843b09cd155605b812a84af1c3c37585550e06095c329807100de26141a887030aae177c37b871587560eea387c9bd0e360da42aa470393be095e2aa82570e060d440388075071a0ea44e4868f8b962732332c315066d095e12b839d09e2264a12bc07100de01cc12e86650d1e088412b858b03ee07844de871b08c2118c38a870f05da28a449389db134708242af4993937a18bc38d4981850606922c4c557028915562aa80c5132616244ee868e8db317942f946ad896e37722aac6d9143a1bac1c986ad0aaa0d7c4d189bd0e3612dc03a8a2b0db2287437589a306be0e4c3568555137a1c6c25b806f05ea2602516c4a10a051ab636c8a1d0dd6) (ReplayFast.packedGroup 6 0x2aec166866917c9061e02d8445083a16a4600828d030e0b343348187060e017c60482f105f630dc5c98591147a310423d81b918311646050807500a2145a0c3c05b060e017c02e805115762b040c382f105f62b2c54d82790b222b4420086070b323b34171836d06ea3ae455e459180b6017c560805108ee11f45698ac3147a167c2c845a982a610741d2800900c2042c1788c2f0c460be4196838306d20a7414683510dea1bfc383842d09b616a416b46f580c20dd475c8bec8c47042c1b5805b00c22b2402f8c0309c606f461a40098012016c0308edd169516762c18eb48013167417c805b083a0024562805b05e22d3460086f516a6188c58c46f584f2016c02e8adf00be2c9c183851300a2100430385991d9a0b8c1ba8af51db2140a004c41d060e0bec02f805d059a1bd46378d2317a60d24050800903723552004c05f1a46017463782f11b06014423d8d8f001228f237ac59d0c4611f4741459d80b6054c030805f066a2b1460f8bff059a309423e81b91821054e0a9859d0dea0be4030805b130b26145a582d11ad1261616582c316911bd62ce815300c2016c5a78d7705f20b1c6b6467d8986384a2cec15300ba016c17c839f0746167437a867d022e092c6f346f580c2016c5668c31058e30aa2cec98502a71bd40a9859d00c2017c3518c3d1a7e1a8c00182c7184219a46a881b900be007c60a8d2a9aa3018402f801f182a252a69fc6a300be35441668d65037234fa6a8c6a300c2017c61ecd5d161b06e469946a386b2306a2cec1530dea017c2ce86399a3e06e46a9459d80c2017c1658d511a35054e20e806100b630f42ce851316962d3c4a2834100ba016c281811d06ca054c37d8de71c3a1a8a2cecc3d0dea10742ce81030c720d0460d463980c2016c6c8459d80c2017c02e805b168a2d8c5738b2d060e0d242ce81bb16e1167631c805b00be2cb402e8ae700c22d8c028847702062dcc58680ab0b393626030805b0a0a140a6bfc2c9059e2d5a61ec41d00c2017402d8ac9158a2aec566834918370d94606ce6d0df51bd6030805b0dea30345648acd059211f45684c0d8dea303416682cb08fa30f2606c06118620b5423e8c348deb10746068d7f00c2017c02e801f183611f423d84191b120b341658d3f190236cc1a484030de936260308d8905aa33f26c4c0611a0135fe030805b1afe040c23e847b1b122d8c6c8c3b91611362602f80610832017402d8d8915ce2cb46d483490de9362602d82c907722c3a6bfc06100b62d2c5a782c908fa2d4a68bcd171b220b546c94d1785a20b4c6d24c0d80c2345c6008c0d08fa351c53a82d114c5351e16382cd0596366268bcbe70a0530e62318eb5184f382c1f44c21980229a260dc1ef0bf5305e23e894a982706e474b4b5d96ce0b0c5ae4c0f80223b7a606c06100b625544a682c31291302e2d382dc9803008400884bb09720a925f3c05b00422a4c5bbc5450a0d2b3e1c78db693272d4c1628b48830f01bc03a8a9b05ee2b2a0c2c187030a14422cec4031cea167c2ce82b6883b016c20e89931b562b3a5afc05d00b62aec02f8ac100c22b24028847d08ee2b0c56980ab0612100c00482b7001616760068a5e801316742cf8df31cea002407144278802109c38c49939dea1074030805b13262d2c0858b6293271aac764899296ab2ddc1628b5e93271aac20e805f00b630045938b1913262d4c23b8b5508062f9c21a8e6e9803107402d810b1b562dba5fdc3c908be0f8a4c9c05b083a2d3c35582c51dae2d22386c3cd07e9109e213842d0e19261600e8011073e0e8c06e467d86ca0d7c37645a98b52185a20ec41d0cfa042c607467d97f6108420e801f18020b2c4c9898509b6183c30b8e230bb60eec1c5838d1816304c75a86850cca19f2605c05f180918fe06b863e9327300416582c717f61074355805f003e302c38c8993181a30566028c1387e225ba606c4771b35302e02f801f086a25bc602ccd5037211f4672499386121aac31d82cb055a100c23e805f1a2e02a402e8c5f00a2264a600c6ab1d922fec030805f1a6611f40dc8d5c97f710746078bfb1802042c16a806100be06f46994c018d563b24030810b1b492fee1658c0f083a042c1668dab1b612f9e38c898509b61ba430b80d70bb619441ca83ba883b2f9c20e82cd1b5630fa20ec09900c20ed46194419883a126c20c4be797ce017c0308c0317df11f40dc8c1497cf3acc1638669132f008400884bb09720a944cb466988ee19a402f8c0108fa06e4609466988fa0bc417d82f90a0619a45f78b8d187201bc1848be697df01d41808be7981a0264028801d04ba0964095818103722fbc5c28be7006214ea334c05f00a22ff46028b8101520c04018866903b60bba334c05f1816301404d801f03a211645fd81dd089219a2606cc0d0372306a606cc0d0372305a606c4030612026c00f8279042210fc22481d303723032607c09b00c2017c00f8d47183e2ffc16382cd183a309417884771842309c18082790806084421f844903b2303a6a3ceeb020a026c030805f003e3bcc77a8d1f1aee0b1c23b8d6d1b120bc418484031afe09e4108843f089207646a34ef58d563b22779cef305aa0b2c6bd4ef39aee0b346c34eeb80ba016c08e86ab00c20dac19a8eeb1de33bc416982c71af53bc66b482cd1ae13bae02f847d1dba)))) (q (q (ReplayFast.packedGroup 6 0xcc0288011003e11a429e8e8505c20202310ce450c4116c637182ad0dd1152634082ad0d19098e18f84ac801f032c2228549001e0d24606400f819615240078009088a031402e805b0d56045c13186ab05960b1c61080030a06188c12286b484c7098c36245498012003c06582cd00660b2c05780c500ba016c26d81170c2e05d42ed83c10786054c1c98395124614f2007c00f01960d1460d84448483184475e418385ea2ab2007c009018a017402d811700b6255429184450012003c1318503048a05fc1cf869f0c86031c338400f80b6032c04c80090302188c1208ab300de00dc4aa805f165a148c057809b00a2007c3268b6f1bc20db4281814b04ba2bec0e885b1167615242a581831cb2003c15480e28c9b032c1a486ba8483016c4aa85230481169e2918502888b11142d3864d0a861684065805b169209d44c9805d15be017c593809900c211dc4e8830908060adc1a483b516a1193602d844500ba2b7c0048613815e03822d3c00900b601742228adf015e032c17d8aab006e0bc45a6830104f2184c29e85a68c27017c02d8b270136014400f8ecd1d0a14341728b37087e2c640e981db03c602140528b3c8b4f111402d80510012017456f894505f62aac06582f1169a0c043098b05015e038c1a28349169e2d443558de106d60c544b885a71a89184e01b806f0ab705240518e7a888b032c03082cd088a02842ad8ef105f62f4a2adc4450152028406582c708fa353c17d8bc4888b032c163806100be11142ad847d1d563a0a2adc0cb059a156c1788d828ab7032c166800900ba31bc05780750602017463782d580a2396a133cd8d1b0211246a441538692038a065c1531dba032a0a9c1530196018413386130cd2156c6ae82d51ac201847558ce28ab719a430981530196018402f855b0c9a0b5437ac1b91a6d156e1338eab0ab519a608881528c27054c30980ca8c9b018402f8b0c8c27099c030805f0222252c586806100be0b440dc8d2684cf099c23e86128c9707bc303463b894e115a133c2670c46018402d85050132140c0c0825d013628fa311c09907460602309c061180229e41698a6282a7032c03081530c26330c030805f197606f423e8cca8c27032c0a9806100be06e465d45a3813200740a8812a82a7032c00480a7006601840a985a30c26188c6c482f90c960b4c31d852502922f6c23e81b9179118ee030805d00a206e431d8c7d08fa319a325c06100ba2f5463881490c5302bc2928e5901c1188e062806100ba12e427e8c01135e298c4bd8165015e04fc5d4828f0c99184e03082fb05fa362425d84b714c60b441b58a748b47032c030805b0a0a002402f8a270b4618745de45a380ba018402f8c5d015e289c053803300b6141409f8149175214941908e590c26267c699836b0d560e9c2818d450746192a0a9c0cb0012029c030805f0b46054c3148623177a04fc0bb462388fa018402e8edd03722f24633862303b62592314c5a301960024019806100be0174028862918ba2ef44af81488c77396423446298196018476e81b9037a188c6b081ef1a01188e28084ff00c2016c28286070a6a338a2d1c0cb0a0213fc030805b0a0a026c76e85a30ab624f4765455b9826018467141538196002405380330ab63a14030805b0a0a13fc280815312b2076c76e85350c0e304c6714607802218a229ac09b127a08720a9c06100be2ef40dc81bd179211f45ed40cb80b6018402e8ae300122d2c0a980cb015e038c29e805b00c22c2429a8607006e00ec55782fb16ad181e742805b00c2017457180af00be2cac0288149155e0bec5ab82f50c0e2d8459c82770a19181e030805b0c0e2c6a0a4c13f0291181e00885a983d6023a29ace8500b6018402e8ae3161202bc02f8b2b018a026c028801f026a1c6c29a8aaf05f60bd45ab8b61007609dc28681d11671143603981830a1914d601b81498146020a065c06100b6032c0888b6281973a4c02d806100ba0d440628099003a16a40658aaf0a6a2bdc0968149022d14d606285a90a6a192409186f08a6b016c030805d01962abc1a880c5022e016c030894d0a0a127a065c05b00c2017457180af1d722bdc29a80ca8b530d4450c86e2819700dc09d80ca8b4f026400e814b0255168e008801f0d62067216dc037030f028c5d441538012016c030805d15c602bc5a5805106b22d8c0888b0902a61084271847708fa0b6c5b48b410b4a168c2d380ab1c46170430a84db0c76396c34a830b1da608b20a9c153030d14ce1f9841d894e0cf20e5c29d0b21061e030805b16ce017c59584331d5206ec38c8b4108f610620a9c3ab0d550026030805b083a054c0048187039616a402d853302162b1a299c53300b60b140858ad08a67017402d811102162aec55f834916bd072e0c38009083a018402f805d00b601442898945158a2d2c5938adf16920c1c4c9834904ea11dc23e89d1167a100c15b85a10a662aac17e82f50a062d3460781cb03da2cda299c06f014a14ca2d4c10b1591061e0a9806100be061c2d48d1b0216300a2d4c5a905a6061c0a98edd00c2042c5f78c348b53018400481871ad2054c0858c288b230f341f94187858e0024030805f030e11167788d1908fa3b820c3c15300120b1c166810b0006265c3348c2c801300240a9810b00b611142d48c01051a107402e81870692) (q (ReplayFast.packedGroup 6 0x1816018860480a305bc0284149806e052231ec45f1469188e1c986f68c4305ac0c045fd814217f2303c4f1026200ac2778e410085151e10385468ab701bc03986570c7a156c32745f780e201cc4c745a3831206ba2adc97d135217da2aac42508c61c0a29dc203036914360148015034100066f580010016253a283c189036511a6255823e889705d41e044459c8e01a2159c2750565109e02580dc85c3133c1e6841485ab0c541c241f382de15520f6c3d9005d032e25f8e350a15020666981b919c501461c083b2801f0f6c175845480130d841ad86e2800f017c02e80cb088a003c003800905960b3462f8c8108fa06e4634400980ba016c3518ae6800f017402d800f088a032c003800900a2044456b4051858e07cc02e811105f2312a004c00700ba016c007844b019600240408033058e07b416a850300ba01441cd8eb905f20bcc5cc8c4518e601bc17042d585fa07ce16381ed05a90206004800f00ba016c0408a9d006e01bc00380cb00a207cc1cd82f31d722b9456a82e1860214ea0f9c05b00ba24bc0f941d387460592040c00f000e016c02e892f08961872003c00f088a032c004809900ba016c08882e1058e00ec1628ad715d611f423b8add15da02ac18480810b460bd456a8ae5016204dc003837506da0ecc574408180b6017423e8add15ae02ac0e98a9d027e0202170c4450222017402d800f0196002402882e115ae074c57082fb05e22a745728037060209e40a485210b260b8c1b68eb90a762b52170c2cd05c20174166806100be109c63181b918ae192c4ae442788fa3aac02f805d18a206e462942e180ba017c62d8c7708fa06e463242d580ba016c0f9c44b0a0507b602e8c011355020602d805d00a23b94742808115b2076c30341d38136017402d801f00e601bc56d8a9d03da07420c3c39f0679060e1c78311064900862858dc71c25003e0078009088a032c0e9818305aa0444234802100220a941b482e1002200841528321015e017c02d803703e6061c57f41f380fe016c02881f316160c042138b031472141a213c06100be016c23e847b161e1064213446988d204441a8806100be016c028829d0a1a11f423d84190ab607cc49a8b0b161e2c44180827908021ba41088393088228741e1455b80be00dc037805b00a22bfc334855a8a1b01fc02d805103e62c0c5858a390602141e028806f015e396a0f9c03700de02bc05181f3029111a608882e1815e026402d805105f62ac45508075060209e42348aa9015616c417083491d9a2ad449f82e288d309e4180805b00be0bec552809b003e11f455b847b08022ae4108843f0892076455342d585e2060a0f9ce8505c1060e0e9800f088a044400480cb03e6141c28680af00b601440c18275058a0b54048830908d2188458784771621188604c805b003a05dc09a813f026e04ac17a8a9e830702bc02d8051160e2cfc055846902ee04fc0c1450d8196003c0e9850703e611140888009015e016c0288621060209e416a8b07167e02ac72d42d5815e017c02d805100760b5457f8b0301c2396c29e8a390a1a2c047748afc85ab00ec057805f00b6014416a8b2501c214f472d850d01462cd45548ee9162d0b5605580af05a9188602d805116162d645a182c501562dac72d830908ee2db22d8c0ab14bd15660ce83f68a6b12ec25b836a8a0f016c01080750a6a2a4c28345358ab214d403a805b05fa0bd44a045598a6a01d4037805b12520edc558854985e6140a29ac07100de01cc04d809900b6007400f8535153e2a9c0e8825d025514d6038807500b6168c17a8af885c314f41708ee488d315742ac8e590b560b8615580e283e7074c007844501960024088806100be016c23e846908f610645aa81f30a02351475c83a305fa2bbc32883fd08062cc20f9c05b08fa11a423d805f00c2106408882e117ce031428181f306d21aac2d883490a9214d438d80c70c9107ce5f3805b08d214d404c805b003a076c12e81f302562bbc4b2865908662ada234c95b058a2522170c05b160e0b1423e8b0e83a7074c06582cd058e003c222811100be0b8465f8cb91d56329a170c1d301960b34163800f088a0444170846908fa331a234c2cd0006044460082f908fa32c428181ef0a690b860e9800f088a032c170811103720b346628eab19510b860e980cb058e003c2228111037233020e9c0cb059a0b1c004803300a2029c0e982f905fa0bcc31181b90c862f1c6ac813f0602321a0e9c0a701960b3416380090006111404d801f0c4206e417082fb05ea11a423e847b14da36546ce8503060209e4201821103e610fc22481d31a9511a617a82fb001202bc06580511ab201d41808e5a85c301440dc82cd058e11a43218bc705c23382321c0a708fa11ec5eb8d9d027e0c24643446983720b340198003180211a429e8e850292190c23e85030a6a07bc5da464397963aac5d6446980a211a2310c0cb059a0b1c004800f088a029c019805f00a2188431182f10c9a190c5e08d3902920c0473d464385e2017c23b866900be1934321466986120c0469d464d80de01d45df4643814e00cc02f80511dca3a140a48eab1755188e02f80511a5a2eec23b806f029234bc29083090b5518860538033000602bc02f805105f60bd46968a231a52138c28180750602168c64a8ee5026e1882170c13f014e) (ReplayFast.packedGroup 6 0x115c23884790a06027c0ab86251b6d18b631685609b6f06241b58ce30cd218e26d9c3cf13ae116c0c58d888ab3023417d855896071f2466388bf160622f25b1c2c516c536c602e81169b53136c010860f1b822aea31cc639169d367642b836110c5366624e8bc49b2b133c6a984ac9b2700cc0344d91889208426c7cb191cfe33426c6c5830ac1362622d847103a1360e1e7845b1dce0fd26a9c2271aa5360602185029afb1f541af87de9ae7047c1268d5981d2045a6aacdb30a1236c26a9c229005d354610581b09a9f0ed46a5c09d08e9352628584c51179008625f80209a7f03e411c4d2f8196214e429846710a12aee55d880a96a72d4c6aa81b91a4534a618983ad1c4105e60b2816302f238b268bc3a50481338e12680eb022d3386255823a99a712d44cd4c1b983621ba665cc15112a0d7c4504c1586c23052000c0590001331e1d488b2817302e405d84ac997f32fc68981bd167933161d182fe81e3090c11d80eb01ee03c4716815a998712e412e8cc189de375a4f3c9e70ac132fe0dd81bf164d09061208ed0984f309c1164cbb99ba34142248d0a889b0f242264cb986220c3c4514c45988a187a515c4c7075a0c4c515850a890b05d475f42719c0a09c21ebc48507c507b61eb81ec990f118c6434c6998d23ac265ac3c912fb117c4be47d786b60d843eb4c959b6a18f2643c4b10b5e17947038eb5045a031424483e706791fae231845f0fd530ae2e48c2a9903164c2904c7798ee136a3eec46308be1f7263bcdcb1b7531ce265843909cd31c65ee832898df31142bc4c698242057a633c24b14ad2b262658ac898cb120c6e44c63874618ba1f3c28d07cd1f661c987d897a70ea45e94c5f8792113a62ec393071a23b262dc393071a207a629cdb51b7529fe2d983c914fd314614381a4956712c45594c4b87e6013c0ce468f871a1a3c1bc4c458b920dea4e9c35f13a637f2620c5cd0b72060a275c24909d530f626288d0986f1774318850a98630e941dd4c2f841606ba616ce011c2530ae1888dc8939b12e41e689cc94cb0c445324c29885210cc4634c218746006404482a117dd306e1af88628ca3194440d835f104d1946328881c982b0d94444499f9ca60452334c669133e305260cc38d11e510666f68418982b23ac1ac88ca8ab300b400c83d10ab1304e609836506b220c2609c81b06b62042607c3ab075220a25f8c4af17e1303603c807702c5300e261884a980312d46f74bef9c820bfa5edc369049613b25ebc3a70d1e36fa5eac0551cc52be606b8af8946b0c342458a3497a70eac4514bc9893a0cb42724bc7875a3b425e2cded083528d651a833c977b063c0ce48f187260e344784bbb9c46170a5d6c5c50b992eae75e8dcd0c1e122473b4485890a36d25d4c35106750116022808e973303141a88a47948e136a5b6c0d7067d2dae3c784630e592a861d48aa096bf13341b48e1e96b3080c23f4b559c0e393a1ecc4cf07b212b25a1c38d12211e2e1c683950f152cb6253849d16591cee1c683950e752cee1c6875c966f0e7c59ac0d706792cb60d5841e924312bc49049e5895e2792592c3cd086a0fca588c52f08312c361ca87908e57117c230872a8f87117c3e14b0b872a1d0a584c399062a2c1e027804b06791f661c687d88eeb0e341ca8774960711845814b059c02136a581cac31c7a2bb2580c4630bb92bfe6f88dd295f305fc0b24af786be0a3c1924aef809e0a92576c467098a142a3e1c4610f852bae1448e4095d331ac1954ae795be1802572c3ab0a151e8e22f84610f4525661e5846712b1272e1fc83f50542272a570c3950bb920761ad881c95bf176c38a4add8492177a56dc3cd086a2b5e17883f295ab10cc3ff4a5189662942569c4cd158d2b361b08393064d2b2e23180c71d6a0e5c259857c959310e4563c24909cd2af6063839715790d5e1ab8870851300b400c828895870f2c233844c85130a2413e8558957f0d840638326957b0d84193cd7d064d2aee23388089573372c26d4ab5879a10d41fa49ab887226aa559c3c908be2ac66f883e2955f0f2422f8e548caf195c3454aad873e0bc419b8317062a3902329c65307752a9e6ff84d495430eac48049c1873e0a7c4e04a9f84b218ba51ec4af096220fa36ec0070db926ee1b089bb09b528e60bf826c946b03141174a2382f2027a50ec2891c8126ee1d1860f0c2e16dc2ed89ba93cf389475e4197832e062c1fa49d1848a08ea319c259043609141344241848218ca193ce130c1e388c2db832693933abc26d49af886e0f344d54591886e16424d5c4cb082926a61d483ab11c9267e1ad83651181265e1888a9492bf2014400880d06222a5425f895e93270e9c6d1497d885e37324bdc0190341257e70684d692bb263c70a856092b30ab4202494f88760fd21a7c28f1bf9026e04d802e81bf037c1a74941854224fe0cd83f6926b12bc2598826925317743078ebc92471004065470786c20d4c37d46ff897e373237bc3ab105d1ba60638e8706551b2600386c88d47378c08b469f9bc60452346c191040e0762338c0b701b919a61af836106a6235232cc1670301195e258845f0cad0c9e193848b045d195e1e489e68b1312cc06385888ca30d7c1b0881a84230c14108464f996a377202bc0571ce919366a38d168c970e6c6b94649806e2562321c38d1391))) (q (q (ReplayFast.packedGroup 6 0x6140d440119b561b02004c099076a017c00e8011003e18fc06e81350d020eac74a86ab001234f400381b91ac6341c0ce81db03e218145ef46818c7e031432986810dc61a145668da71c561aea342c3930d561c1c19386fa8c7f1b2c35e86f101320ed431f8099076a1a1435586950d691a16030805d0d0a31b234ac6ab048a1b12342cd85068a35e231fc63f098e03141ad8e388c7f1aac34a835b0c7e1a1404c801d026a04b40918ca48d7b02641da831507320e1404c801d136204aa329c6531b521aaa329c6bd1b56194c36246bd8d7a1b066d486ab0db91af632986bd07561aea35ec653097a126c709860f0c1a172c6e286cb1b6e133c3608aed00421b0c232845505be36fc17686bc97cf3ad409b898e8d9f115c0e3898e8d930b7c22a46539ba61b245f38653097a001c70986cf19c6185a6e9cdab0ca526c61d089b08d93194c6d586c91b6f001c34d46c98d9236dc04c805d00b60074122812b02fe035c08a46c997ce194c36484bd1c260e4c7004db781320ed424e839b07092dd60918eb096cb018402d8b6508062dd26d5c35b0d97001c3654923861e0d3238cc46500411bb620189228ca736dc6d586fb0dda002404c83b51b4e0dac1c9806100be34f46d18653097a142c20186b5099e1c626d5c6ab17cf36ac378848f093a0e6c5f346f187560ea43784da9800e36a26dbc6dd0d5636ac1d5848f093a0ea4378839917cf2f9c1c24da987561b2a6d3c3ab0df52f9e5f38099003a140c12d812a9acb0e5c1954d55844214426a6c21b08fd35262db8e98883b10741fb400980120d4c3764cc7811a3312226c45f0899317e22f8c5e8eeb0e4c3ba4c4188be374a324c0a30c9119961cc8664947b12d451e4c1b80aa396a5f0c0411c352c062588b00842b085404f4bd7818e3ad22a9c5531d692dc622b8547083d2d8e03b807d05fd2d6e3268b5b16c62dc25b6c3d105360fca04dc0970135257e254849b04791566267841a82ab257c60d40f181e209740aa8559053a2db456a8e610a2609741d08dd096db0e8406b816502220cfa51cc3d303320fd22d3c19703b1156607881550ab212e473083a304ba0dac33485a68ab30e8c12e84b915aa15641508de3147200a428184f11b762cd6289810302f12b560fe81ff07ee085c1e983cf03b128e60fe81ff042e07624cbcc41132d266e0e4899a83bf07240ef40f1947203c41d1835119960a745b649359ca2113a316c38d17ad080614d8317067903c610080f10afb0a74592428988de115a078c20107460554078829d05fe0a2459a8bee81e3080451c8155079e15f414e89e107e6192c4b9847708ae293c77389c1093a12ac07888548afb0f3c277820114720e8c0aa84b9138a185c2ed829d13c20fcc17f864b0a0611dc6fe84571dce036c0ad817517a60f022acc4ef1ba108061008559147224d445087c9117e20342308561072615f22acc20114720f3c2ac8d8307ea0fcc176804f1dce115c2378465101a331c3168d488ab3080451c8dff05be0bb445088ab11660e4c5eb429380fa36da100c201147227143078e2315a908062ac8293040205545f08a39138a183c7118dea97c30dac6b28be103ba34246e48d4c99bb2ecc0ee8cdc852728e421a85590746055414982ff07e211dc70642939472156421084351b520e9423b8435130228e4100855908420f7c70a83f11b523984284836b16e635546b38da701520b1c13a82929c2b28e42ac84351c1b10841b58da90a12342a56bc3930f7d15661e7855915ae360a2acc5591bff11dc4eb45599472108417682df0ab137f617683cf08ae0bc41fb89730abe02747164def874637426f5c5610f3135566cb85091b35080651c8205189627143078e2308fa2b541da820095ab158456a420186d635520eac20103a9379e2818ec702c137761da83869baf0f3c55a846f146e115a6c1c3cf07ea360c6e6c04f07e5371e21a8e489897027410e4a3984b6055425c8dc70746140c625821b1471312e0bf8c4a9b93062c0eb4c4b84b6059451685fa831b12a40c68c4a92e700a44b94dc784b6055425c83a30a0612841fb817f1b772f9c0b0816500f228b405b804d008636de13e802e9b6302bc0714d9d843607fa697c2f5008505560aa8d2f0746096c72984b90af6140a697c1550746011c12d84b90a0628b4046819c945b00b4106ca93008505560aa82fb041a34bc1d084b9145a0fda697c08d097205541068047033a0e840168d2e9ae70e8459ac315166934be6c08a930a0508360aa83a105f62c940ab825d067a0cfc24e84a709560c5418b83f707e63ba41068b0388ee115a482c3a907562412106c42108ee2c0c1064ce38bb6099e1c683ba841b011c0ce81891dd20ebc106823b1c8221f41d48267117d2c0e1a88047033a0624106823b17a634ba106c20d0499257e1b28d9c926b12d449a46258476083607f824282ab19a4312808d05f612e40aa8047033a0f4c1f982f5073a083231cc09d076918961d18155008e36dc04682fb164a12e40ce83d307e61084665895f05be083623e84770312007c7748e5300ee010c281820d02ae189404f836b19c618e24afcb030ab3279c4af4155874612e417d83f70942022404683d30ab2394c03b850302ae05541b58db11ae600ba6dbc08d05f612e41e783f707e60e8c02384ef1ca601dc0ce8ee9003e) (ReplayFast.packedGroup 6 0x1b1c52a8a53059a38c44a2461b859e1adc0f8861b140d1ade38c82cf0d6e3a044a446b7859e3a04297897914ce11ec16781db0d6e3a0453746b780620284029830505dd0b3e0ed82cf00c60b441698a8f0daa03fc08581110d6e26644f88965130e07c450946d5859e0b4c52e42cf8926123c24b84ff04360b3c4ad86c708f639847298719082a07f453c8a4f05862a3c08980fd047d0b3e25b821b058a0b3c1268a550e322512167c2cf058a124c247849709fe1b544a68a7508f6044c7308e5301fa105411f8a4f03f91b5616784b709761c641b589548d8f12dc1268a5c8d7f00b400c8a848d6f24bc16989b68d6714244c1461b8092186a352ccf319a206f458c46758cea1a9455481bb15491a960de81bf176d19d65e586e3156d19be65f8b5283cb13bc25b81e51c21193e3278e8d161d09861d9845d013d079633784e704c2079423f846f049214ea130c66f09ca139c089867503cb11ec13083af05da0ed422c81e5189519d632383af076a05bc17686ab094e116c0f48d83033d06de74481b715a206e460441b7836e06ec56046479642191c33a8b210c8e2c5a33ac1bb162519be24e83af0cd70ed40b786aa8a2f131c61e401b849208e2009c01b0866004c35c43b189a603c2009ca710cde0ec4122866b127e004c03d8025033a2ad428b8af30e2d19ae214801a8ccf01ec22f84630cd60a24333466f803610bc00d84330da9198e1d5834c8c8b031c5d5456f873e0a745b14517803610bc2148663156a199a22ec09500fa01e46ee41b7837a06fc5fe401b804e37b400d409789622aba036c07d00f6117200dc1b70ade006c2668c48803702541da807d00f219d4337801b012a025c32281bd0d4a01f403d807900da324468783750d7d01b600d8095012e19140de86a5150e01e4029807d00ee01b41298c99192e2e746218303059a02841a4851705a91a9603d80791a22094c64d466f88423a6c3524647837a06fc667456f8c8e1c840db81bf0d8e29c4337846103be15bc70385610d31191e03d893f0e261094144871c8893028453041b7836e108456984490e3a10ac3704449962a06dc2678421156a2a245388ac70d8d06de58a8421036e025c04a801b0c8a39c426586b6836f2c54751893f012e1adc323844908ea06dc59c464780ee01e421084e509ce042c088815b1d5a191a32acba30df506de04b8b15127e11d401281b716d2100435946478caa10ac3234b159d462c52579c1c919b1264612584e68d67025c01281b700f601e4591825315e5112624d84490d661abe03e807b08b5112604b8025036e01ec21f84751322112420086ae88932c8c2248b329323025c01281b700fa26443574c4d812a0ed2624c421158d2c56009807b004a01e40d08af104a62c525b4cb6907fe2caa5b0c0970a7e11d259cc93f00f62ce403e8b6116d2112439089af0e2d10761cf829d08390026626800918913216015831b190725c4103838298ff0e543ac4c7b87261df2636c4f518cb10bc1eb4777872a0e4c3bb4b3b872a2cea630c29705d20bfa49fc07b00fa249a151c2a3127d313e1e9819913c130ce25c8c328913178c73b848907c90e061c08de093ff11f44ff4c3f896e12ec3344c359abe146a3e0c04f0f820a92619c1f1033d301e244822c8a1f143c16a43e19c860f82600ce8502912fb639a812310252f8e1e38a8295ff117c57f461b897212ec30d4bdf88e611fa5e0cecd05c5026601d80988a771a6c29d847e97570e5c6004ba78976097470c41f392e207cc1c14ba5873e0a7419b4b219642335c0dc8ce695c7014c02a805915c52e8625f846317552e7e25d84f10732140a5cdc3a91da12cbe28081fa8de33a641878e0885130f5414446ed965e1bb43784b97816e02ec1c24b6588de254a597c13f0de12b3624e8ce0953b08240ec4a7f875237142e48c650a1526c61cf833e933b264469c8d9f080636ba4c8c9911a620ff469d499188020ffc6d0497d92fa04ec09b8ba692fb2e8409f8c848df71bec5c547199bda00646f1470797d604e45f946fb97ea04e45f646f1974a04dc5cf46ed8276320a322c645013d1b8e0dc8bc08dbb06d40d8823503251b6e59082cb1a01038e05980e28daf063c4b746d381660492365c35d098610cc75784d48d8b30fc1a48c348d870bc41c146c1881212b235ec60706e11aee01880688d6b0b7c1c1420782de04aa0c8c191040e06ba355c2ed12e11a6e10581b487af2eac24083d6864f031c1cb83268d2b06ac0ce46858982119c285468189de18ba329c17d04dd18d62f686348c7f09140bf826e8c5309644c84613896229fa302c167133914de0b3812a888b0c1c73340cd8a7a391406642d5860209e415741a9816204920c2c0330a6d026613a82c306460a42030c6290291016e5cd8a9d037a2e5a00fc3cf08ad00761cc82d480233ad45ee86228013138c62740078ca6002436086cb00220d4400383ab0042119400e401180121b04365801106a202641da810b02220eac38c800700be017402d83ab004201846308cbd165e007c603406180c201742018b65199231ec619801f814e184c0198444803b130c030805f0dae107c1ea83cd078a1b6c4be86d28023001c02f805d04721a6a004c00901320ed4030805f00ba1b0425784bf0022271430686cb0756368c69e8c7f17c60d1c37680af01c2)) (q (ReplayFast.packedGroup 6 0x251642088190e822514412828f105e2536156894987561bc24a2c4b1106e068c3a0860904b21e9c387c4631be21552242c741097e1c3c2108629090a135233ecebf0cf924ee10d8eef1b39168e26589af1ce21c3410585a281bf0c3406f84fe926f0d6440c492f84b62e7a494c39315bd20de3fd82af84b60aba387c70f1a991d061ca883704b61d0241bc393071a20945cf88368897112c31445d38722048c622446d895e24a2109c5d308d9068e3a084f10c0e084c0918836831b1e9c231883d164a206426984b90d221a4c1fc83f3031a38cc4b984a70942126c5f081a30096061c4128363034a0dac5ad448f84b2123a48fc4371d351f4e0638d648283031c1cb81408f9f0e6c174829905fd1f1e22f84630f8d1ca654e81f88e2f0e7c19b459d92e6109a199c7ad0f3603145698421066610ec21c87cf0fa21c0c2ce85e886672b4c3de82471c3a10ec21c87cf0fa2117c3e984ef0e2e0ccc19a86090f9a096c1d586d5075e33c238bc3c7098a387406287170f961ca43e6821f061e392c311472984921334079823c8e43094c6864717896a1e6a389c3950e511bee2578ec48b6712d42d984f70bce160c60383e28ddb0ff425386aa8dd308d420b46e382e20ed2246c3c709921232370c221184d1b5618a82ed03e60cf22d4c3cf07fa0ad432580470b511a6e206869a8847108c2608e8a8d8304ac098816f07051afe0ee8cd88d6f00a401689cb05490abe1228a568123166428d82af012201a20c2c0b10309075e1818a28812b02540c0416784b22e7a096c0b702ce04b20e8c38d075229141bd400f805a07440eb8209001d15d62ba8eb48d6712cc573468f86c2248230dc3dd07f9149e6548afd0372329a092c039014604e429381248c2708847454609873e18ba2ffc45f0c2515de238809e8aeb382c1f245658096010408d4483871a1a3c1dd8483154d147e280826a89ff1274255823c892f12d44cd448f843609a2209c3970dd11046232801e87fb0bb422d42b1872a31ea11fc393183108ee1d08089053e0bfa11ac4a9093608ea02fc91f0746380c2ba402784b609b2002c3fb057d000611f800107fa2e02000c49700be08fc00285ff1536014c000896312c2397c5c68075004e2e2c1808279037e2e4c5bf8b871486168c118823507f610242568e750b3e0ac416582c7171e2e242718ec0804f017c000809f004e004c27f8b92847f2e142b280130bfe2a6c00081bd047d0b3e0c981b0856b0f3c1fb423f94f62e02073c1b3081e1b02006c227165a0f62005c0a700d1000611f80011702002c5c981b901cd002e00081bd1701001605580a916fa123c54d40018bfe02740008a4316fd00060008b93081a2e540028b7902e2104a002c001172610345ca841117160c2454d800b172205ac0028b7c80172e2c1a483fb01ca150c2d082b5056e019c005800d1835000654d809d037e2dfc5c38b850b4608cc5bc800116fa059c51f8b7b03c6094c5c142b586920ad2073c47d170900165bf800117262a6c053809d031239945218b8b07f610345ca830912a2276c5c440019536029c0738b950c122dfc52582cf07f62e2c1668001172205bc5bd89dd0aee29342a18df31712168428f8069000a0ac418089de8c132a6c0df8b8481cf2a6c05380e716f605bc209c50917210b3e04e84131485000605382cd06920c1c00040e795360b3c5c5830901cd0b3e54d80e7060a0b3a073c0b300e2039a24bc20b172a027428484968bff39845bf456588fa2e4a27fc41103490a1e1438dec892f0ed45c8448f821a2e1a1fec1b9047f08fc5bf42cf8a5e2e3211fce611535079e3768be881f722843b280c7101901760f3805d047e24dc167811101f50b3e0f38945047f017411f810d022630fc4f5423f80ba278c61f810f14b1017629a805d03ce03ee61f895480bb0174249848f09fe11f423d8719082a394c371405d847e03ec02e821b03ce0b3c07586d481f708fc07e80fb187e296211fc3fd091e125c25b821b047e090c12643ff9bc600640d2423f83ce123c24b821b03b608fc1678975134e259474e899487fb07c40f38e5312750b260578c1a83cf186c16483fd03ce159423d849308fa261c25c8a73091e085c30485ff082a292c1ff4609931205ac359456583b611221fec2c903b625b4050861b14c10b260f8807703ce085c10789ff08f6285c370805f12d6142450741e7842e086c0f380a7014227642ba896883fb013406e41e78d6e11f423d8493091e0b241fd841509fa12e46f6852f005a00640d08a0703fa079c17f41fd942e13fc0fe89fb05ea282c13b8d90859311f4164847b097212dc10b8565149606c45098a17005a069450483fd0df5159635b847d059211ec10b821b0dc215d40f186bf034a0ffc5368a97145e290453c827506121824201856487ff12e425b83ff0df7238421788dc8dc3284c0de89f68dab12e427f89b312ce01dc53b46b788fa0b240ed82fb0df6078c530896c8c3711f416443ff8c360ffc2008a7c8c3728cc1fe8a26859f12dc12689448593086c167861b0d6e124c247849709fe11ec20a86d514da298c16482cd14d225240898e5301fa1b8c11f46d58c3638c425b84bb06d61b8436a46fb897213fc25d81fd0d7e2bba371ca4f149607f2370c4b7097619a453a82cd12a91b564ad8a7905962a3a35bc4b7049a) (ReplayFast.packedGroup 6 0xabc6f281b1047108f6009842107ea272c24d80e904791b760c08e3109a606b407881810542123c560836b0b3a15940758421033a1b640098421145219ba2b2ce610235060654281ad08420fcc0c6849b0952128425384d3158219a41b584bf01e212e40098181137e03a411e82450dba378c11e82450ac91b76062810716b638e43ff4181950a06b421083f3031a126c25484a1094e0fe42698ac10cd20dac25f80f10972012c0208b5b158e06042b280eb076a29ec26986690dba14c461646dd8736250c1c24565822e379436e8242830301040258565023e03ac0c04ac788420fe41f983d3048a08d46a88a4b08fd2b060098421155f2db414e853307e60f4c4224a85835a10845928299099e0f345e281ab156a013c009802f145e134c14e866906d6398429184b90172274c6ac80f10eea2a124b4c25905f237420d6c1ad06791c6612d8af8859f13fc16746e981de08e2214c17b04d50cf62178433085106b64b48013067a06b2157c1191d3a04720d6c96908420abc267824509a6004c37481ad013e05f4075895f082a0dac38c811c855f25a400982af067b11ec2398653013d0abe1578245091e133c210839f155e05f4075895f09fe105419e8e810a5e38ec17f433d822a38c419e41f3862a0e640f94aaf802610845148bdf013d24ee12c893a955312ec18c8a328dd3133c3744aa79a9218c2552c28d1d312a6e1cf8a9706720cdc14b8844952f0e7c18b8319108a0a7c19f4a8f876a05bc1c44a878742129c06983388f471e8c0654a85938a185c2ed89b894c312fc1c68a60826302dc09849638722258a4dac129136929f618780c71b5900861d5835b00410e3e407838f102529ee1c983950ecd29e652c886294ef118c3544a6f871e0c446388eb494db05d43144a6784b227d2532c4a30c4d29861d48c2c94bb20644084a59944e2172298c3a90a61295e04683a302c129560c88b10944f20643f74953944e254a529c4b11505293612c862691bb097c281442988522372522c45f11c529061108692947f31dc065498d84ba26324cdc4a70956266a4eece0b1331001e00389dc93a7001c4e9431b800e0c6a234c00708d12116003884481a7001c06946b7800e1ada0f6c00703d915de00385769467001c6ca49bf800e26fa130c00704c105ce0038172842b001c10a4a23800e288a149c007052528be0038d5284e3001c13849cb800e272a4b3c00712cd28a60038e04813f001c04f402f800e00ba18cc007063117a61e383e31b1a17a2513c52f083d1b163628be4942f096c6314a138af21582507c3d516e11a0612d83a30d0127ce1cc89f28583001c1604411838e1042505c2970e2d1816003808d1d1e085c1d1871b0c0a058a504cb2908062d5a503c275052112ce18784b293f30e644fc49ff8c9e04fc33a467d86b619f24f5c9eb19d527de26584e893e333ac66889eb880633d2470c9eb122e10c447049eb8856109446f49e399be138c6724533853a0e7c29949b7878e10c44db46d987a606241fa444d8db21132386c70d05491f4e3e980c718d5277e0388bd493bb0c6419e49d98626226214ac32300760a524e9c4f1095a0c6e18e831b005d1d7e05d84268eb70cc46f44757884e07f41fb45df8bbe2b243b045df84922d7c3ac87570bbe1d7c218875b051e0f1c2dd89b78bce0f923adc75912a21d5c1a7875a87bb0f740e78456936b0c740614999878e26624d9cc3113a926be6e784d48c4f12ec31349199232056a4d6cdf501c52466734816c8fd702345f747e78fd61f9c2308918934f0bb44a9499b850e107a4ccc42507c926565d284a713c1262e23288369313048c0a08bd7077230ac2bc498797ba2b3a4c1c4b115fd25e62148433102d25d6260842909ad25b6214876e8e530bec39442038362293c10181f892d700ac00c80dc92d310bc219888e8283048c063814092c7048c6378eb492c33a1c567495b84421e9a4a8c39318fd24de6a882428aa7029417741418aa6050216dc0af05b524a618983ad0699211606880d9005d21061aa8928907b0e4c57b4837898e2b92417c39918c120961748c8483bf11840ef4819885e279a3a0c4a70e81202e1cb89ac8ff70c0475d418d8926063235dc0a10d75057610d815c888b0d0422241a9826e06a2329c2450ca5051e1cc89b4825b051c096416d82da38fa2d6c1111a7d12ce25985ac8f4f117c6294589872e16223a0c31b1b311bde27d8dba8d27118462941e188c60782348c2591b390f661c78a64844f089c1ec468f84f60a1419e453187562332264c19f0342062c5974485895e12d441c44698096386a02ac0550a61114e10484531315105e24e8468831b126c25484a118a1034e06d80d303d9032e40587fb090a20f40d18845103220bc1d58365031a119421980ca834710ec74d418d831a1084242883d0876211440c83650e821bdc582418d890a20f43fd8417108213143a086910d26353423f8e9b0432211421484c9034625cc3d383f3031a129c4df868f1242012c5d488248f4f121441e8741051a0a7440c882513a620ba0d1c485107a12e441b81a307f238c435282f9127913260d88a4b07a60fd220bcb25156a10d41e684cf009e35347508416890b121449b882e890b1d042648845105e0eac24287a71602273a264c4c9128b10e4125865e899321044a284c9105d))))) (q (q (q (ReplayFast.packedGroup 6 0x1204541445b89762c821edc3db08b5282e18b8a0a878730341e14a7d872e29f202fcc3300bd2dfe1638a6886af0d5c5f84b7d80263af4580860e941f14bc5074b7b93ea032a5bcc4d30ca22e843eb402782fe009a22bc19508ad0e1e03c807d070d080612e82008d9311943644b71908a27e25b5c0811635197e23383cb0cbd036e1d0801501b605e238cc3a10e311d5e05c875696d30e7427887288e7320a4091873896bb35dc08fc84b108e0ab4428411b823e046c0b480ec96b711dc17889d696b310844d0818096af11dc326495387aa254a3afcbf10ebe1bea5a9c1c7124f0b7c49349f385fa07ea003c9f3000d2ce60918c8e9667044408989fe8fd70e8c3f54b2f872a1e524bec4c7098a241a383c8eb11fa0ab4465428186a623f2000c97d0e0e0002131c28104c5270e1e289c2965b15dc22b4b29838e1bb23afc4c10ebd2c8e2588be296430e7c4fa4b15930206940168b14870b0c6c1c24b1789e2385a58ac3db15fd2ac62588ab095ff362422a4af9881a115a57bc8250736117401746e98dd209ba22dc2eb08b5291e1da838492431184490464d96b619346bf8a4693ff27fc0db4af38caa3ab4163897d00022bcc09c8bea819b02bc0668db095e72fcc1638bf495cb00ac1524a5588de2d9452a8288941f11bc5074adf87a60fda525ca4b04d126961cf82fe930b26144d24ac18512007c21e4abf99aa2c7c0dc8ce4954b01341524a7b858e34da4a5c94b037234ac1638d32889b11345fd4a478c9a2d724d2ca471ad9197e0e489a4886f10dc32f4a47969e0b1c6bb49bb824604ba100c4f1073a3742003c41d0ade0a741cf820117de011c0038c4f011d26be094802e898726ec43a84c303020d6c4d780ca937736e44dd8a7b148e0ec436e4a478302136c3078e23053a2a941ca838d0e621d3440e8a4681a315bc20e89e101a203644df4aa5853a035c4fc838d0ac21fd253dc1811b72136c3078e23097e29ec2b087f693772b040c088c909b62fc4307860d0b6e26ec2308ac111922a943d787970f620c3c74c84c3051a2c9455f87b693771fb4424884b157a0c3c4dd8744958f117c2d94ac19b722a940c084db0c1e388c306829d073e1fb46018a35164a214455fc3cb11c12a960c08aa506b611b422f8870954b06045f8845f109d1dee1c9877a8b3b135c308859c8653121c1944a97883a0a74627819b000d2a167298b2694f7135c30787798bc62fea3b9c7730ef20ab43b34a5187261e72521c3950e69288e2b78c4f152e2e924b4ccb912d10f861e483e09377097404689ba942b06641fb49d9872a2fc24e5c1c908ce317a4e3c46115c124a60d28285066d238625a8d548c0b0974302433d867a238235bc4c71251009601286b68eb709fc3ad48258736209237bc4f90ded148e1e88522807b39e400a860709f613e4278803d007e05e24ddc3931375167625885ae885f10bc309455b8b3a156a2d1c4370b451236258848c8d6f005c35b46d587361b523ebc7d71af9266e2db8aa492f312744cd47ab909e118c3d5477b872a1dea4b6c39310d11f6e1c987da91e31f640e488f092d3276444b45d386260eb42e948c986c20d6c432481d818a27e23eec36110391f1e1b087f08f870e4c1ca877886af0d5c434478f91ee2af43c747b98726226a3dac3a914291d7e1b0886a8e5738c41fc47298972380a36ec393072a1d2235ac6b50f6a117c3dc46b588c2118c44046638f8e1f0c45b459d8e562daa239c7dd0fb6118447b4419861e198a0c0c181158211ca0c0c59d0866060420c459d89a603c4239c181067910664bc8c2914f62afc4b64181884216740e58419030210cc44441818832305420c859d164a0a3426980f1086629ec25f89c50302183c2458e23045a1ffa20cc013086611cc20c885688e71674592842104b2086c6a6847305f607ec2cb896888330d84210859d156a38cc592804f033a062420c846508660a3426980f1002629ec35a449788c2125a35ac4af0d6a032c20987528d6b1b7423086b50dbb1e5c20987248d6b07245288487134919c62168a588c4305f404f459d802610cc52c426b820a042c1354565853a0fe2291c29907e50596023804b02c90f0e511816484f70f34738827b17890cae1c983950e6d0c7e14e83f284872b0c1d286b4832f065c192423d94720fe44d08728846f06c46a88b58832f0c441878197105106b612280eb0471065e2458311061e1f4c3bf4181938e0c92061c3f90532272a009c1811c62134c0d680f115820604150823d01860fbc33489c50c1e16dc14c828d06d612e400984210a46090c0748237005e063c0cb8199061a0c7c1fe843314f60c942b288c88487134c0d680f1150a2b040c082a1047a030c195824500260a64517836b022e379452183c3093a090a1e1c23d048a134c0d680f11582060415080c306560dac08b8669138a185c2ed817505e20be431083830eea0f0a195c75f0655030e11e8245002606b40c08299054228bc2698ac106d603c421083f51396129c074832b018619647188116865712fc0628671065515964f284610f950cae2698669138a183c2db828d05e225c43ba832b135230b211ec013035a060414c82a1145e2a142698ac106d603c411e83ef0dba159407480eb0eae38c4269836b0026047c6f2809e8acb004c517823d0aca2b04210859d1472) (q (ReplayFast.packedGroup 6 0x186446d80f10ee2048c2d14619893210ec272836f0226139a304c4f109a6296407885a317da13bc302c18113cd168e25081ab0d79164655788568a2f0c7c21089e6885f164474085a283972044445842f119e072c46885610b06186442c81a312ea2352240c461039224d475a442f8396145c4458481085e2352240c4810442072c28b88d1078e12d42b0857f0af2179c28886050f9a10945fd88d309de2e5430488cd06222302302c1cb0aaa2342240c1cb11a209643e682e18ac215fc2f385548397072c46782e108de120220ac0131741072e21a881110b2133c1e684b90d9a10543e683f514720fcc0cd828d039628ac46089d3119a29bc06280c70ed21c6c0bf888a882b21640ed827a87b7133c1e6852303960fcc1508bc50d2a1c32170c41516ca0a2429783db086a2c44170819087b70f6c20a83d516ca156629789aa882b1054467848191a60f2422f8559090223522acc1810dfd12065648858882b216426783cd164a10d4740841484a3077c128856087b7235452e88ce863312c425a881485d70da429f4297855a06f211dc19b033200ba0f6ca3708fd06fe32789ff036e19d401b89250c9106f60de81bf16ce06ec59541bf837e1bd20decd61168206f468a41ab9cc238c41fb40db80b201d41808e7480f72d3406d80d3099e01ea074c3d7147d034e0bd84c280f7036c25d807b09e20c544978bd91382130c06982971465034e03d8bd901b624bc2618315138212a40f680d301d101ee1fd807b094e0f140d58a8701a6061c146835115720f920d5c3a116c637ec146825d0cce0bac529407b87420f7c1fd81ab04760a5c18c807b16c60a34539898d07b50c664e084bb146601b214bc297166d08ee02182f1166d06ae18b84ab0946036c1d084bb07be0fec1438e41047606ac18c8b63051a0cc4539860507b7199c24082eb98ca1a220d5c4bb00da00340d584770ab1036e03683d50d5e11bc5b282891d9e0bac06d8547179612ec4e083da81b70f5427783dd04ba036c5544bcb893a254a5a6c01300d92bd65a68b5106ea2bd25dec18108d919360d2864c952f0e4c4374845886a295217bc199073e0bdc4228a9693bb27742b0447988f21a925dbc60f0c1a172c6e286c89757010c16f811f0a812b9600a8ae497530c6419d4aab979e2aac1638bcc9747014c02c8b4a86170c2c1848d78973f346c1838d20973b11f45354a838a0207d417f429b866e0a6c4224a1587522a0a061ca39005e066c06143d387a62852151c4a705460c625cac4f107362a7a31ac3ab0c692e4e1768d829723119c2308c3692b30e6c1768c8284f7133c5928435156a09ec02786948c6b131c576863512b116d606385b4959f17e43f345b587b216d4567465f88c2197a584c31509e212ec5848bbc971f0f3c7674b8d831a0aec1f94af987aa151c57c4a2f8746379a515c299054228ba367c3131ba917e611084c7072a048c1898a2b16ea11942e685d10bf2163c1e286ce8f2b1e5406388fe971723f4063879297130a343254b85872623fa5bcc7df018e1cba135c46304d50b3e26684b7059e08e2214c25b08512d56147894c95c30bac6634ac18726209a553c3931141283e5538836929b0d7c262894c84c30e6413049b586d238723e3c9d51d9e0ff4355816f02e5098618a8a4681d303a44da41279d9e1aac4ea8471024e0982344c38d0d111bae25886ea8e270bb43258aff002e023a363c3930e2509ae258826a8b3b0e4c3e3442d941e2d921edc4ef0b39036e04380da85ef0e7c1ed829705d607ac17f41799566032a036c14705ee09741d1817b098613bc26983df14b210b403686c70a0501b6046825d074611dc23e843d07ba01b47478ae10a1a068406a817885ef0f7c52c842d05ee05ec26983df049a1eae0cf8cf285ef0f7c269814702f6130c2778477087a2b045b2819105e20bdc25d8979166d0bde23b817b09860f7c269843d07aa3b3c52c842d1d7a183c3d582f6944f073c4c641cd839a29aa3e3c38d11311c66088810b0e350bde3e387d91742316a0bdca2702f509ae2d78b55156105ee0bd814704b6189c6ed804301ae1c6417b818682f7051c0bf862902f612fc40c8cb5019505ee0a38dd902f6009c23d82f508a905ee0a38dd90d5e0e8c12d89f5004e09ac0bd8a2884d70f7c0cf814704b6074c1358b7914192dfe5bf8a7492f700b44bd4b5d88c62ac21ecc12307b11cb612c8ae08cd7048c3214147944e051c39687451d7a183c2e5884d16ea212a0a3c72d09860bb45ae83150cd6051a5aec72d0986134c1768b65104a19a41b581a5049a2d72590c2ad06ba1ada396c72d144f10b45134ae187360bb46a2849509260e0c4b88ecf02de15da4ddc73b0f8f12c42ee472d9d7a183c2f18bfb0f8e032c570872d04b22af443681670c4e26ec43d4ae18f8e1d4a396c7c70e5a3af430784b115c20f7c35a4a959d7a183c258846315c11cb63e38ebd0c1e178c5fd80cb17421cb2364cb9b0d922a523a6c395071a1d323e3cb2104b22e1427786270f8e134c5c3815514c12e1e4338abd0e991f1e12c8b8509de189c3e38a610fe92e166a2849509262e02590cebd0c1e12c459085dd07ae3af430785e30e760cac18a8b8113861b52590c46316412e0e18a8b819d9e27542328d16964312fc217879695070eac3bf459d87aa28ca240c4af0b3a) (ReplayFast.packedGroup 6 0x316405b80bb1d02346c0268a1f144208ec68f836b02122c9c12180b907d6139a121c4dd1a460b340e583491a420ebc178897084770d1410ac1cb0596378c593411d842a047468d8e81143e288438b849d09560a1a096c90500da2a8208ec2151416347c08e8d190cca08ea08ec12d196e085468f811d07721b8c690423f859608fa08ec12d042a38c408e412d842a347c09682fb05e22ee468e810101de2c9c62c82cb068a08fe28786ba825b347c68c86651bc204b40778d21192631641a189ad0889085619a8d1902122c9c1908105196e085416986a71a4637b415f843508fa25ec6c7423b9bda346c16181cb068a0d0462c8df71a410856053803500d2146c2ca8a070522346c1398dec82c711dc69241279d02346a074c0fd18b1033e22481db03ba33442298d0c80ff1b64617400f80fe003c14c407f8476033c03f8ad2819f03a400980ce81d3058c0788215001e2a9c0748ba1024d085600787b880ff058c03f80f1047e08540078393113d08fe03f816301e20bb45b2843c842b003c06784bf196a1ee2067c00f154d01fe21084b7087210ec00780e902c613d406787b90ac20884370857f0d260a342f381f70aaa01fc10a423b801e167203fcd450c9601fc0a88b2903c1049e067800f801e058c12d80e903b6049c11d8b17033e09145014127824e05ec0b1800f09e2096c6f7896c8477058c00784f107161ca2093c12704762b02093c38b02c6003c2788729024e0ecc11dc163001e07562788a16824f0e2c0b1825b001e13c431780e91bb2376c093842114821f1c5c241278716003c0b18ddb1bb2049c1c5816304b6003c278862f162e03a40ed8b85039208fc23f81d5047508fe07481db170a072415c823b833e27ea10ac39311f5003e07481db001e067c10a80f102c5085607481db001e067c0b1825b07161a043178dc911e230846f18490801f03a40b1825b03b60e2c10a823f0d0218bc47889fd001e083210acc5b076e31745ac89e681d308ec10a823f01d2058c1218329076e317210ac163054203a4121838b08ba091412d8429042a09a2150c23b01d20a840bd8a96854303a40b18243065225b2121c7d909e2058c11d831d01d20e2c5288c6d0e521f6a11dc23b01d212dc0b1825b048508ee074838b153e010c2478247025e2a4a074c23b154e08ec56b82a102c6023419583e301d10ede27a83b681d313d41eb80e918b50f8e27a83d70fb903a626d8dcb01d10ede6328c5a81d313d41f48b8901d10ece1c988f886572a9c0b18013005e19c43dc431d87261f7a158c4e31ab904a6094831d0d550a860b1802f0f710a661c98848847712dc11d824302c60e2c35684f10b39090e0b18b170fb1022604482a105fd08ee0b1825d15ad058e0b186dc83c70e2c27a82430d09058e3ba81e30eee13c41c581630c5e0ac4636832a83c71dd4278838b1ba2058e19581630842004c56982b082c7058c3e1822109ea17a43bb8add03c60ac20b1c95104b2058c14c8777123e08ea1bbc01313cd0a6611086c70eea13d420a8561056215fc74d85e708423a9c1f18693051a0f14389877a84770884158801303c719a44e4416384b60caa067c393100101f61aa8ea48073128401c80cf07e500e627c84f109de076c03e868d02c606640f183f103d62a7417f82df1bf239842a08e7309b212941db852b061200e42a9416389420fdc067ce3105e22dda03ec4fb1a5e11f40fd402f89720974046807d0e36295c05b802f1bbe28bc25086f7145a02741f981d9173900be06783cf128224fc11d8a27005d033e14c8ae080fb330c078843b06ee01f406780c280fb0e8c12e84b900fa3602067c37701e202341d1825d019e058c09487eb05e2010c3174377811a0e8c12e84b900560a641e887cf07ee398459a850286530ca41b8c43b01e10dbe046869086530ca410d8a6a8653330c2d382091a990af612e89f485032f5c2bc85c90b0a25dc5a9898e82830d640a0413d827a22f2138c4f1073637420e3c5bd065104f6442813d02fe091412d871d085209c20a0c3a7071a180451285cf02ea31a209ec13d09de1e4c42181c704b20a04489862711fa2e2c188814112c20ee44b14281838e04f438e872c838f210c1408917027a1e4c3f48463057a071c2a3895d0242048c48986ab093a12ac4e842bd827a0af4489861b0dda0ff417689430952126c49b8458857b1e4c1c886a8850304f43c98843072a24343c982bd051a0a7447e828108250af63c985a91226158409183130af225742e481c7124e0dfa09ec7931086246c09e86330fd104f623081c90d5225742b0813d05790a4e4618813018e1daa136c755018e21ba018c0310142075c640808284ab31f42718c7884a70cb4152420b86da0eba0ddcb790f5105960b2819c825f00640168de3025e06ec021846b09f613c4250849909de0064015802d05be37e4149854109b20b141b7847d08ee14ac20f840310a214241368de10a5106ee27881af013a082c29583b3081504be00c8de3005a0954210837108d613c4250849909de06ec28a8b770a8a12446fc8541108e094c20d8401043604bc0e487d08377095400c8de3037612921b8c5711db606ba12ac6090032378c27884ef005600b42d18a7906de10e442e886110be117c23384c50a56158c54e8e2f09220dc412a86eb089a0ddc42d45a389e2))) (q (q (ReplayFast.packedGroup 6 0x139c0e58857001e126c1a989cf13360fca080c815020212dc08e885d111e096c1238e1d06a215842c085db024a067c5028c62824b3a7c69a81751436235a08ec88f0202088442e8e1d06a226d43b688c514fa072a08cc1cb06b60eac582410191be0ddc53c4087810e268207ac369144503be4f98dd081d3003c2d740dd96ca11bc1ea855881b70d4426989950ca1033e18a89f90c961b540a686aa80770f242308221039215844ae8c950afe00ec0fb85f503c2077c2278451014a04ec1828e7c819b19945cc89f88187148c06140bb80263af205bcb3d09c62d1a05ac28f136d02c6730872a814f37341fa40a388c22ef2050c26d0ff902660f780391ba1024e428884b052e211a048c1230501021e0f6801e8107375c6e34069898a2e42029c3530d65013618a8129170627041604035811e2fba019c08703f500c62d9817880572bc464481b91915002e0058cb7006200d40154031806637b414282bf009a34640668b2700620b4c1688d231a3e061c0674035806637b400c803117fe0334593800b196e287c51080351b261aec0548bb91a260bf424f8931011d00d601a8d1d0606013468c82770a32164c1d482e2809b3a04019c053001632dc02680351a3a346c13c803117fe03d459380f90066347c11f82cb1772024417d859501323462029c00b196e01340b48d1b00a6347c1a083b51a41014e0058cb701f201360668053009a2c9c62c80351a3a346c180803117fe02bc01a8d1d00ea0bec5dc80a114bd014e62c8d1b001632dc1a4802a809b00c45ff8c59015e00d468e8d1b0602002c65b8d190d4e02ec015c1331a41002e05a800b006a34740188bff014e00ac5dc80a30292149429083a71cb228ec6d88053009a3162015c0b50106002c01a8d1d00622ffc0158d1b0162036c0348e59016e1a9a015c02b012501a60188bff0106346401d80351a3a02c406d859f0a3a01a2053c093006a34740418d1904ee00c45ff800b060603a45dc802b1a362f0406e406980d20b540538b26805700d450f8a21005503a613b814919020b8a015cded050a00ac17e850302a21b0206ec0351a3a002c181807500b202c47724093806a34740418d1904ee002c0188bff19260dd40d4854d0126075a05bc0fd016e0472067c43906d502d668f83b90015029e05b800a810705d401880831c620452041ce310106324c053836d02d9029e0058e811a360eac01a8d1d04f202d47188b27019e348c053805300160c0c03a80db1dca167c76682b705ce119c0b140cf859a049a041cb27014e00c45ff8053006a3474005830300ea0dd40d4854b1e09013607e8b268017013468f80351a3a00c45ff80831a3200ec1918277019a2c9c1688c35001503367308cd08107020c0268d1f016a0b2c09340b580622ffc17d8bb9027e03a2026cd21009a02c605180a7150a2ee2026c0351a3a013468d830104f202c402c80751dc902c676680351a3a082c171404d80620132055ca8f075d01366f682bf075e0e6c3478c7306d500d629782f5177200d465b803117fe04fc1788d19007602ac0588b270d4e013201ac0b505e202ac08780350a5e1a9a01ac03101560bc45ff8035192604ec0878b271a3200ec026403580de02ac0188bff01f2316405783811a4214bc68d8b9f0692297c05080348177054c1a485430b4224aa055c0b5019a32dc0778d210156014464940ab819a32dc0778d2100622ffc09f8d1f017605c40558539020102ae2ae80aa819b347c0188bff019a2c9c05080cf192604ec0c280dc819f033416f80cf07023482066c52f01ba346c68f80f518b20b0c68d827500622ffc1918059006e01bc057834502320acc6d880cd0e0214f42a182230b2a171c14a842306cd046619180371abe1662077c3b91a3d033e68e8d1f164e00c45ff8033143e288417a82f305e22ee468c82d1009a04d409f813b196e324c32c82651a26033c2848d2481d3020c0188bff006e0132071cdb1180214f2058c2df05e20bd40778d1917721494742806f014639640588c930a5e0462058c03117fe0d4405881250c5a038c074411980a2046208ecdb118b1046668d8059173e3b92080c03117fe04dc0588d1f0c560372077c03117fe0bd40a48bb8815702ac68989670e4103761788d18817705d40188351023102ae0558176816f0d041a480e91a3d00d60878b26801700d400540839c622c9a035c8a7084a2292026c6bb0142182a018c04d0062041465b4031810601340848b27014e00c468c8035023a25ac0798c591bda346c3538069039614641a4806b0b2634841da83af02de0db464986d30ff604e468e80b585ea2ee2041c0b5009a28840848b27014e020c0ab81590c5d020e0188d19009a04245938035026a02d45dc80830a4a147474886bb1a461a9c21c8981198902d6026811d06d5013605a8d211a3e00c468c804d077232da026c10101de2c9c62c82d10686072a018c04d1d02346c0188d1f016e34841a08214816f00c405ac3b5026605c41574031823a0dac1788031016a10ec273849d017502d6018811d01e631640848b2706d63a0405b8d1a80633a0468d82f11a3a09e417d8bb905f204740848b27016a013450f8a210476348428180dd026a053c0188c9284770474552827f05e202ee1d783b502de25c205bc43b1a42348c1a482cd039502d608e8ae5016a) (ReplayFast.packedGroup 6 0x15a135c06f14bd09a60378f0484cb01bc772426180de16aa12bc9e70f35026e04d81b084a70a8c14d8338845f031c4c3822e848712dc21d84e7091e34d424e849b129e0fcc4b9839b047f0bc4641422386d202d210acbad16e907de23185b28083394c02041e1856235820eeca390b4e2a7410b847e816f02dc5a241d583ba336a0b5c6bf19bd05167308cf28143028475a41439b1610046bc40df899a13aa01dc06f0075023e5278457036501f6212870280e72384509407185e226044c2406f80de01f425f80bb00fa135c4ba84210302295412b406f811e183c03880df0b0e05140b381d50b0e15b40378073028505162c381d5028a17dc33f414580fa05ec2c385f1142205ac00981451a6a12542498b8100f9051603e817b028a19041cb8b01048a123c32e41458b0e17da06fc60f0be2161c06f81d5142205140b541d58bee1a2a0a2c45b0b0e15b4037807304b2050e0f0814481bf172c2c385f703a901d65ad89a080e3183c0fb84b900fa183c2c385f70c1a17042e58551095e01c403a806f097e190c3438d350c820e540a181750c52091432e851f0d06271c1ad83ab02d6037c0af41f78b0e17dc33941d580e201d433f89770d0d05ae2fb80ca828b17dc32e407d80fa023e038807312ba19da00ec39d02c200740b5826080fb023c03e86970e1201c403a86430ba2163c2fb407d80fa1a1c05a83690dce1b4437988410b1a17da03ec0b506d2092c0a285d10b1e17dc0a285cd0b8a16e4341867b0cfe0c4c1d3883d00fa1a2c21b8256828b01c403a89771b7e1b92047c14503aa023c0f289d5093a2642047cb95096e34d421c8257162a0bb40fb84771d9e023c253801512b107de03a806f00e62f0c2a38477128e2efa0eac1d509e207dc10a822307160e5454f855a844701d403982230cae032a111c07100e6334a10ac1f70876068c03880730272003c669867283ef2e5427a80b506a207dc23080cb0bee161c4e786f883ef13d405a83510cba17dc2c389cf0cc1051627881450cb60e7434b81f70e3e17dc2c585f514221ca438841f7842a1c4434b806f00e617dc2c581f703c205443364215828a2da432d41458d2e0e54038806f096a088c336823f09ee16242ab85730dde051410a881c847f19b41ca813508c2118c38f871105da16a437e8b650dbe0a3414e8257129a1bba111c22302ce1bba111c07100de202c2a785850bed0856037807303c20a7438841e3881a354203dc2a904210136026817b0176183c2f180130446118c03d831503c6033c4e18b8083c705ec05d860f0bc610540c2407b809a05ec20a807b0176183c23189ba80f701340bd8013097e118c37d81e3009a05ec20a822304b60e7c05d860f0be212ec5bd838d139601ec41a41e3809a24bc111404d844608540368013082a02ec307860d0be2371411f8679071a201402683150196078c03d8808847f2df40364215842a051c20a873284770a340674223801e118c26982230ca22792111c00f08c6105446489e4842b04d40a38013152907fe77681fe841b2c1c0d041df878e10945ae40b5849602d208dc39f14ca0ce2024c2a5009207fa020c1ff00821322086cd411ace06e40868b72807b00f46f140b589da10ec05a811b084238740eb848f0fee0f1c3cb873108c60e5455840b5891e13b421d819f09da10ec05a811b13ee3874080820d10e102d6274849d03be0854276843b023602d421089f71c3a123c0cf826b0f5a1ec4106c2ad06b20afc67e41df89d23874276843b03be040408d8421093611dc178845510e218d444041df82360f1c14680b509da10842ba411b89da10ec274849d023608540ef80b513ee13b470e820d084209ac43f421587160cdc007420d93ee387424787b6823713b44fb811b0876067c10687e10fa20d64677420d83be046c276843b033e27dc21080b5051a30e40808cef06b2241a0f6c2cb19d5046e274849913ee12dc0f6820d02362e546ef83af0f6a07f42868cf0823708340f68e311c3a2b9408d420d887613b20f6c4e9093229320efc9f71c3a1fe20ebc25b18cd02d606289f709da387421d81d70fe61fe43f787f703da1fc40ef830f06aa0a3c1cb8325016a16ea0ebc0c509d2127448e81d683db13a424e891c83af13b421d842113ee38740f6886b10d2003c0eb41ed89da10ec27484bd093227dc70e80c7096a285c3a8874b03a61d1c18783c7016a08842cd41df89d2126470e8a170e61075e0bb848f0f5d074e3fb80c70e9d04be267895281b304bc1064035873e282c003829d01b2199401a411d86ca04720e4cc0b0b75071e6c784e30c8d06a61ac8ae6830b032c0c08bfa82f3148c4bd40238052008c54d8ae482ef0f1c5ae4171848e144a0b7c97b034905b61cb8169818e059675a8575038e16020b1c9890b69057e17680ab13a905661e7831e82af0e8c0af81d3137a267a094c4b10251049e24a81268067097401940898746022203fc69b00fd054e13f825282a329c4396414f8d5e2cb209cc56f155d026630384fb09f228b40b28ec301320682099c10b166504a622f83e0824f128c4bc4125851a1f4a08ec35b03950336080811d084210ec07888630e8e3af455e860f0c1a215c71185cb1b8a03441f683f1045a3ad4066848b018a216c3648006823b0404423869d023a218c0788747157a164208ec24b17b6)) (q (ReplayFast.packedGroup 6 0x2b4c03f8078801312e401b80090942377a004c009006e0f3c02b8077143a0774250847f047a0fbc54180ee801301dc01b849b09ca139c0858ad3079e027c03783d1079a069407a8057147208dc23d8009014e350c42840a7981e14c4054842b17f21d140638848801301dc569809f006e126c1e784e509ce0444037847b021603fc02b8a1d07a20f340d2811306a228e411b83df03b60fbc42881f11a8626742988303085600240604057806e128425c8e0f040200dc03b8a39079a08dc24d83cf094e027c280805707060bc417a83f903de01e627384e515ba04cc3a2403780ee28e41fa83f3014e0554280825d03de05d401b807901920c6c36140c988fe0fd41788e4d13462b7404e842f08e900de0ba807707ea05540f7847f08ca0fcc7188e8103ea097428084fb013e0a340538a3903b6066417889a303362b7401b8b6104a604fa01bc47f00fe0c7c21783510972003c3378133037a19d4270811102161dcc256864f036e065c10f822b006e19242df80ad0a4a160c29c822d0191066e718847f051a12e424e84ab17921d6c27284e704c6003c56e8351022202b403f81bf0266193c33a81b7032e192401b85bf0a4a160c29c8561019106661c3838482eb055403b81e500ad04fe007828d027e212a0aac07707e60be401c862e827f21241a98a0e81cb027c0aa406f80ae12e46a283ae80af01dc280805707ea0fe4253805b85e202aa02bc07703de11fc02b83cd1a9d015e03b850107e60bc40558077189a066c51c831b075d00260668057001209545f2805b055a04fc3a5405780ae2b4455b8965161d015e033805700de396436280e481530eac09240a1817618346e28837100501de05080a900ee11c454c40a9814200e425c84770a92275a03bc07701420fb42af8b02814305d421d8077015202ec01786170bb60fc40cc819b023a02841cd882501c22bdc730800f06d626e425f8d59172e0e9461640a182ea10d404f80a90176183c7118561157602820bac435087604f404f8421112a22fc31a88aa815310ec04f80a902ab130c42a40a9813e10d442880a9013e108426084d70c1e388c2b087ec815300bc03b83f10b5210ec43e87fd02aa0884054415580ee24fc17b40a98eaa0554117886e80ef02a456f807701a210ec21a847d1c6207e40868669149e2afa054c077005e10ec04f810d01520ad41fb8ad5094e0f442808bef08fa07e40ec809d1bca291c72b812b1286005435140a988fa0fac03b81ab08760344334810d086a080c55f4077886a0bec1fb818d01a20bec17e82f5011601dc1fb89bf094e394c21d810d0cd202ac1c18175163e02a467e41758cd214c4683410d81a20daa050c01304820ea4402409f8c6608c40508d4d0412086c12c8a71097208f40f585970a060be404f8b251272352a050c03908ee09d4118819b04e20f4c21a8a4f06e210ec119821b04b229c425c83df0a060e2c24786290222040c1798ba913ae03340ba80a1075209dc284810c84ef0d941af88f281430efc2eb85d90baa388c3088dc51b8604f457680a1019509d6138825909721a441fb84a10c3909c61f882fb0d2109a672986908463096410d81fb097208c2066c0cd0fdd08ce12c8270846300e430e421d81961e9423084d3177a0e54078873e824b229c0928421043a092c273849b016a088c00788e90466241c118882d06a2123c1f9828d0fa61e0c34082748467049421881ca824b0494111821c824b08741198231105a02d41a888e9001e09a43f081f7120e0f3c340843b07e604943c1426984b223a41198231105a087405a8351096e35143408903045e1e0a119c82d121608cc13a8269158e241a134c21d044609a213ac90b046220b425a86a10fc109a612c80391ba223a4416821d016a0d441d18b950f0616d44814233846220b43d38907072a0e343c18b69120508c6110882c843b21cc1188907027a091424787e1043a20b2118c13d103220b210ec4d301e221cc10e839f053a1e0c25a80bb0c1e388c4e38a3512160f3c2d48bb71205087647483b1157a1e0a0f1c233043a22840f1889d098a003c60a8c2c843b08c410e889a84670eac44b423195ba212210ec849043a227c22f84b1001e078c44e8df100f90876258800f03c6227410e870f0f7d0876277821d114212dc6ef87591002078c44e800f0ac208842bc85810b0617242ed889711120d645ba848d11320c344d9421d8176183c71185611001078e0f1889f01ba078c44f8b651002228440c8adb1135078e400843f03c6181445041e39002003c29f83510ac2388c4e7889682f3109456340e7843a11fa070cbd916e103066968a7b166102f618b828a812b0ddc2be8435012a134c1b58669002609146c3409589a60dac3348013086a361c269836b0cd2003c1e684cf0176185c2ed801307ea029c1ed8179152200bc0cc8bc5017a08cc7308231022e27340ba80950636303c1de40bf8176280430740bd89721d5a054cd4708fa0a9c05482cb129502a616382cb1a8e0a9c01481e31b360c2405480bf017a31d2054c0a9182d02fe15380bf054e351c23e894a817f030405f82c714d2351c00180630052039c1198984817b018c163805904d237cc05e89df04e902f605680bd01c231d213acca319420b1c57d406f80de0b2202ac06f00a909ce03785b084db01bc60d405780de) (ReplayFast.packedGroup 6 0x4f441c85610afe15a4020842b00e2083c0e081a7035a28a2038c653079e0914020826f035615dc0a789d70a8e16b403840ef81be04f43f282e11071037e3f288390f16037c53b891081bf020c48a84610d51033606f80cd01cf051c43c40cd819a21f206fc0cd10fa12fc3fa809f0082037c0c0874d0f6621ec1b2892081bf0f3c28b8b8681b710cc02040d990820102066c0410446092c06680d59052207c007800918e620cc5aa8834819b0024066887881a7088c00488ec819b088c4338223001e092c02080b506a20a3c20980c98efe25346398788814f00243c340a38012240204bc43f014501fe04b807f06a2032203fc07f1cc201fc50181131419025e730807f987e01fc29a895480ff025c03f84fd092a14bc0554097812e010429a80d2812f01fc27e849500b501fe27e84b9096e12ec24a80970082029c29a80cd01a60a3417882fb070619a453a8a8112fe0c1c166827900fe2a84482804d017617f430785210bc6164c62082e481a72dfc16882cb14c5033629a80a7008213f425c84bb092a3a046f68283070630fc5348aa1051e26a2064cc3f1419029e25b84bb0a6a19a45454097896e12ec29a866912a902260e9886880ff12e425b812c80fb0da406f4041808201f45af807e8083010403e8ac900fd01060448101012e01f40078041118e236406487d108c6029a064c041102e058c3b780931121025e03f807d049201fc0048096814f014c0e540978082025c4488c7300fd025e04b810100fe31cc03f8041102e231c5658b950fa1025e080800f008201fc04b8c73102d025e03e807f099a010425b8c7309ce1dbc2108b1703ee09743e8407d80fe01f44a2884680fb217c020c07f00fa029c26280c900820f2c23380cd172a204c04481010632117c2ff80970c3e30dc1b9824f0a210336020807d011205e40804041814e0104064807f091e091c43040c9808201f403f8009020210943ff807f00120404563889280e705fc74f404180fe029c27780cd0012096410d8a9f0082032428683fb096e01cc0698ddf073e0a4c213885b048e292c0058c1103722b12069c07f172a029a039c07f019a02d41a880a709de2a7c10d8259096e01cc6ef839f0e6a203c091831103a2092c713407380fe002405380cd09de2a7c08084b1096e377c1cf80730ece17e40e54073878e13141888072819b032435c807f001204041e384c509de029c25b8ddf0a1a25ec3ff85610afe15e42f388e113320c34146884712b2133444684690622061c44440c980fe002408083fb014e13bc06980cd078e13142b0857911c20c3442380c90736057a069c7ff019b01fc00480b5153e096410d815d0082293c0e340c980fe09241d7853119e1029e0448101014e1e6c03e81de814f029c03f822300fe002403f80b500fa04040cf842502ee1f2c19980c909c628145fb80c7142e1c9a064c07f049633ca053c07d0f7a02240ef81008113002403f407d80fa02241c5807f0f36029c54f84f104460e3a053c7ff00fb01fc0048101044213d46da807c8113022403f8009020215542f085ef00fe0024080838b096e1ffc4e580cb13ea096c521408980fe0024170810080ff01fc06480bb0c1e388c2b08089001e029c0808a43071a0a746b988128193029c066408980fe02240c08118814f022403f80d30176185c2ed80a70396047438a40a780fe022406980bb0c1e06043bc8c6d01950226044810100fe01b404480a7020201fc40c87fe814f029c064838b001e12ec53340c980fe029c0e583ab14da19f2053c07f0112029c009825681830ea413340b18746017612e808d057a02c402e8e8f03fe0f0c06a89568163085c0e640a7809a0402044c07f0112029c07880b106ee01fa058c1db017618346e2860f0b9616dc1e78a430e6a02c415a89e101b60a34407832503060c344f48812816336cc16f82ed0cd6204a053c0a70f36027c3ff40a780fe0ddc044c3df019901fe43180b10faa022405887d500fe040406080a70ee1030640d84b511b6072c2e985f9148902c640d807f11b602c4078838d0ee215840918579092e29fc4ae841111c502c640d807f11b6040423180a9871a1aa203fc81b00fe1f54058810108c602a4354800f125e2252058c0f101531dc4054839500fe1f542b086a90af211846e288e3171e262c0e540a98ee201fc3ea81011596232c18a8399072a321a03fc08914f201fc053c8950127086c31f407f8ee2022440d822100fe238c080845f112a19140b388ca8113027c44a407f82a2225203cc78f0195015e036805680df044c0a2405f82d62eba024caef0091015e0078356806f13c425c825f1c1d002656e8057087600dc0f28009085e0ed404e8d4b01cd015e125803704860eba01bc057016a01bc07c81a3087626f45ed80090496139c24d894f12e60fcc24c8523142e07f401b821900be090c21781a50a76002c0f38a1502861d42037c05708762f6c004824b09ce126c4a7897307e6126450b81fd151200dc05882190c42045202bc43b15a610ec0048037085e14ec15f8205109621441d58d42806f10ec23f8ad3085e01fc01b824b09ce126c1f98e310cdd00de21d8ad308fe01fc15f805705e200da02bc3f91cc2024a01bc009087611fc569803701b2374412f82bf00fe02246f18092806f10ec1d182f907e60bf424d843b08fe)))) (q (q (ReplayFast.packedGroup 6 0x2fdc1328e8502920bec5d740519c623a045d18ceb051a0d241a5834704ca33c47668e8504da02b411280af016604a461c8bf7191a0b94042833503fa05340288bd080473a040208431051a12242eb85a500c238c402a817700460d44082847709c603e416b82dd17ee33d462a8067061202bc13583490781008e0208e3100c23a0402a817708620a3424485a507be01640ba806100aa09240208e311d0205dc07b83df08620a3424485a500b2008c2b3857b05f203fc17882fb025a0294165847d16d502960e282d915b22c745518345060202945188af1029614da07fce311d022b8c02081a70d3606440e181c100ca019c1658d0305e20bec67d8bb1060a07541774059816a38c42bd828d00820b5c16e8cef00b20194033824909be03fc6f282f905e20bec356847d180a34145d9854713c60c0466e82ee81ff38c423e8abf036a04fc0d7827f002e0bac1524055824232ac0208e3115fa3a0465682cb195e03fc623806107be11f423b8cb3061210f4293806707f615ec218836b065a0152090c06107be11dc23e843d07f60104218828d0912183c0b585a50ace38c42bd812705ae0b740338179022203e41b58cf51b1e3154196830900ab048410f87a7042601520bcc43d08ee0fec6028d0b081205e41788ecf1a0a1a3413c8cbb042105e66f089051a0d049e7408e310082049c1658ceb02060d443348a191bc2241467f412786a2070c58c81a7020619a4093891c82ef2bf46558cad09c60b2c6574061808210c467981771a1201840888cb080c3010421881771a1233cc17d8bb5021603fc5fc806118ad05de718804108623a0436d41218812103c090417583da2c62069cd6f1ad60dd464e406b82ea05dc0bc880300d6229456380d3115105e60b78ac9109505de0ba88a5008210c440184f5071a00ec0ba88a504421b843d3828d051e22a406781e282eb00240b7417186ee00f20b7c16f0c1e388c2b0880282df22ac0b5c0bb0079034e2b08579103222ac0b5884b01ba04941e384c501a505ae2b08579103222ac1cd80dd024a0f1c26288e1061a057a03fc07f08d1057603f8286801b01fc006415980fe1b5a0abc07f1bbd02e603f80b882ab01fc113414780fe24f20a1c07f032504fe03f856a827701fc358413380fe063a096c07f0a05048603f84ac82031d0c5ba883081eb02ec3068dc5173503be03f89f481cb01fc46e40d5848a1ba201aca23006901161cd803a807b00f406484d301ca03c40208045156a10d45928973009e06740c480d507361d0411f40458192134c01e80e503020114078804106ca12bc25f84d50c1e03bc06580f5138e1e5a07ac0f10e6103be1b28181097e13540778725064e03d2077c365030212fc26a860f1c46003c2578eb501de1d7c06384610ea503d630784af01df21b43a489c70f5d00f606484d3079e03bc04f807707e62114126803d0576047c6bd40ef819203bc26980f10b520362077c0c916b6032449c82f11b050116064804501ea10d407783cf13c238cc0d283f1097e108426980f1008216a4730803b09a204044d8818706a20c3426a860f1c46172c08c8ee9134a0b7c0908a150905048601d839106f20dfc60781211d6a2bcc09d81111555046623b801e820301fc4b98e33079e24fc2778e5d08d23b9c1978b57003d011606480ef01ea10d426980f1053a001c02289a515d603442688b0881eb01fc0648b6d09a603bc0788565151225cc0ac80f5094e128424d8469000d03d618f80c881df032426980e500ee0562064c06d0192213a06fc07f1a690326064804102f621c411086ca81b3010406ac36514c200ea064c17b0fed028e03f80d8807b01042158041086604f201dc03d109a00ec00480b50146096c01e817f04963a7c0cf8157142e04242bd403d814600ec0648a17007a05c2064c0df115e010401d824901aa228c1d783ab0191037e564803a81ab002401dc0d50076028c07888ac807700ec06f806c81cf02ec30785e300262fea06fc0df06ee00ea06fc80501ab01fc051825b198200ec06a817b0176183c2f1801317f6206406540d581aa03c405140d59066035403f80a301b3096c66040d58c0a00ee051803b01e2244201dc87d014622cc01d80930fc900ee03f80a3074622cc12d89f5122a1c1441c83c9007629041288eb70901033614780408147033400480a3100a1d7459d88ad096a0354458845f0b5e16e406c81e3018e188c45140d9814603345af884c81ab028c42680a3019a201400488ad01ba22bc1e384c50ac215e4069c8e116be25a2066c0a3100a22cc066837701cd0336051880500820d944e2860f0c1a213471185c1045a228c04a8bd30916388445740a780ee04e2051c0ef0146037c06680d3017e029c39d40d381a6029c06584610f41034e06980a301be029c3d0804d1065034e06680a301be12fc00983cf01a6184c05180df019a02ec30b882901b2207a069c0a301be01041b280cd0026034c39d8c0f1609034e051851701bd029e05180df097e03340098612814703341238223008203541118041019a091c05183df075e31cc05388e5135223bc064c2ad19e205bc6bc40a7819a088c02080a3001e3a6c2108247051e05a406440a381a6028c00880c7014d037e06f80ef8c66033206fc0df027a1f94242878b01de197c48a40ef8e160334077891101be) (q (ReplayFast.packedGroup 6 0x278c6758bf718aa32ac6788307015e0d2413940938492133427480fd002e06c400d404f901222d44ad88ba809304cc1064043811a096404f80490126010c348897b01b60bcc06f8b65087a013a06fc259013e086c02181fb00b2003c009802508be18a40be81731a9a108401840db81de04b42788bee8087096417a82fd008604b2024c05904b2086c04f804900320bec49d409380b20daa046ce6104d10166247862904b2040c088811a804f06a4020401d814e097471b8025002628f401383c908be028403584c70756022c6e0863115da03542b0808d04ba15e470388e112660c3401d89c109e220bc00e8155135d009601280928027004c02c40d98026040206bc01303750356009813c819f004c38340c980262c2a061c0130fcd030600980fa817f004c45040bd80261e2a05dc0130d3102ce00988ea815b004c43b40a9802620c2052c0130e5d0286009880c812f004c3fe40958026209a049c013117d022e0098854810f004c3ef407b80261f2203cc0130f7501d6009876480e7004c3f1406d80261ea202bc0130e8501460098784807b004c3be4025802600943198886804b004c06580250fce00f40098b2f0d5100f600980cb004a1f9c06f80a9007500de497803a804b03c400980cb004a1e5447f8011121d0096009803501a2001c08580f31daa08e44434021862a00ea009c01300420322009c4d301e2004a010c01309a603c401080130746015402b4013807a02ec3078e230ac2004c01b8021004a00f439e80131056014401d8151100d014605d860f0b962dd201bc025013e00840128077007a02842328086804b00f4009805102e220ac05d860d0b8218542f68037107613040cf80db0042134c020843d06ba0ab401283c50952126c0c684071b4a069c312402580820d74694803b05da1c4c5c1802515fd0146010805100ea0ad2028c0211b660bb406c40398f02031c4734037804211bc4d380d88043008401e809500420ec402880370072008404f803b007a02ec3078e2300a2008400380c51d6a03d406584670439014601e83770072008404f80bb0c2e003c06580970f3a0104420879e807301b403987330042130c02880bb00e601e4053803900ee28e430785cb03c619e41ec80c300760054114831b139a2aec0504079819611843cc407386ee130a036c3b10041014626180bf098602ec30884af001e24cc01b803a809f193402040378042013c01e8315174a27bc14e84d3166e043476a813908fa035401b404f807a0a746278095057e038417480bc80430604027806d0042047430281810f462762010c0130042014447b8013116e059c06c40518042004c027832100f100860398051007613c40c0802104b20e6c0964021872a3af430b85db0c1e161c71184d308da05bc1ca8013004227b42218be7100d01460c08ebd0c2e176c00984af075204742258051114901ce0c0804f00db004c4f3873c809f032402780930192015e05d860f1c46004c2b08806809f12bc027800f00ae130c05d860f00da177202bc04f001e037c01d8057017602fc30b84730bb60d84060405783021ad402b404f809e24bc06c406d86ee1e8a027c0130302279c403404d93f200ea013c027174d00ae12e812c8027206403d807300da004c01583df09a619e402682ed015a2d94052808b0c9610f4027829f09a61f741b58d08814b0e6c18d815e809b01b403d8073014a1cec01d80bb0c1a170430785cb181e01341ea8b65176e0b7c189873906f901360268040815b073c30d40a5805602c4039407b80da18cc015407380da02ec30785e30309013601d8809164201aa015c04d014a01ec0bd80bb0c1e388c0158561019500ae03d83df02f6067c05d860f0bc6004c26980ad0056129c1e28dd907aa0f94391828d00e603343ce4073819e061c21e803b02622ce2015c07b015a13bc1ef817b033e004c26980b3073e2e0c7148073007604c43918123191a323c0a38107087a2be401540b3815a1e74066807b02f602ec30785b70bc6004c1f483e509ea121c1928363008101ce03d84ef014a05ec05d860f0b96178c0098b831c5200ec3918391024601cc14683e5090e0dec1d6879e80e701041cf833f0f3e0d4403940ad80f60ddc0bd40a580f6039c0bd4099870600ea03dc04d10321e62039c60d0b82371430785cb178e0eb418986b71c4201ec6de402786de13e412d817f004e07c404c816080c30d540204059907e12d44848059007601840398791159e174a039c90900b200ec5a18061014a23e441f84b51172096c06b83a100e6050402040a5907e22e41a985b50f22096c1d1805300e703bc3f34061910622e412c8059075e00ec48483ab048a296c030862711f1018645c8245107e058c039879080b324240308b0d09e220fc45c839b025a0964441824500b218c441b8465014a1f9c35440a585da3b3c22c85470469021609981a080c3037c45c40599c46158441f405584b603ba028c38d0c1e18342e585dd1b8a36fc220883680470f7c0208431051a38c458c8e8119d60b2c677805105f62ebc03380651746008c030805518aa038c61c8bf705de0cd4552830104fa33b202ace3116323a0467582cb19de019c5d180f317ee05242908261061211dc67a4051808238c458c8e8119d60b2c677806700ca2e8c011843105560aa40288c5501e6) (ReplayFast.packedGroup 6 0x1cf441d897d01b6001c1cb80b506a20eac7358922806b0eac0894031800e0094007824b18e600c424780cd006a00ec1d580368077118c0294037800e02d41a887a5098e044a01ac12503be1e7a018c007004a1cdc1ca824b18e6208c24781df0f39009e6398006804b088c00340138026034a00fc1b50366027401480ec803b10e4003401395ea010408d40118a7e001a006c009000f001c00680a70021001e00680070022028425a807b00d615f402b801d01aa027c1d68069002500760068011017602bc003805701c9004e012800d0022001c02b84ef073e0392006c01307520074006800700d601d43018313098e08541a64013800e0074008809f002601ac013801f0049009e258845f004d007601b800704420044035800d0026180c1d5801d00f6118c11686a90afe15e41c685e70b82008452483e7166d00360068031003b00441d0805d003900c6018803700260884231800700d6036c06a803501c21e9c0128007051211bc0458547025d00d607186e08063001c03d400d81fe00d401880d9013e0a9c0098983004a003406a80db1646118c039400d89de0d440088007125a11bc54d800d011500c607f8035013e004c01b81f700e6036c06a803b018600c201dc07316ca0b7c31680c8806f001c05040358026038c0038075000e004403580710026256c2b080250af217245ba801e805f2d3c6b680411aed001e003801100b215f401784cf085a00d40128037002500be0178007002215f40098463147a00ec0128b6501460b7c064809f015a0ea4367403b8022001c2be8013006a00de0718ab2805f004402c8007005e09ec03c402f8022016403684b500e6001c1cf802f01862d9405180c90bf2029201ac011013e0e3401b402f8022016403682210026038c35487a7013e0154012401f873e008406480ab019200ba003c0430076001c2fd818b003e012c5448973137e004402b831f007a046401a403d802200ec54480071cc225cc71981a51daa0354085832f01e600f406d850500fe08e4268403d81e6042c11c80ac8077007c0688010800f004400f841d000e004400f803b07e201341d48371013e03546d982df13de26c4186835106f2173470385c50ac2043405440078022007c01d8371000d00ee00f8533002100be0108104803f0cf400f801100b2067c21e80d5057e340406d80ac803f004402c8245087a0cf43d54011803e025400880530151007e008800f0d51004600f8221005e010c008801308be009427a80bf019a332c05880c115d100be008801308be009423184f5010e1f5c066803b16ca03541e384c5005e12cc039403b85be265c064402f8442007a008c0f10022007c03581e300ee01d2008c02f004a11840218073010e007c07880d7002100be33480f1005e0f3c279801f00a200f405985610bf2131c1d58579019200ec2e08b65061a033c1a64051805e03c404180d5098a007c33483cf01260144048841301920a346d983f68127007c06d83ab0ac22eec4914077818e0042017c3cf005e01dc04183f3171a19a41b580d5051a037c6d280cf01b6024a08dcd79193e0dd46ba4107820e3072089c0db0de1043606d86b6820f2b140208c1e82030bec0ad407d8202108403e84cb06d21392082c0bb0131040614e80ff81c6004a03ec07d053a0cf203ec07d0012020203ec42100f903ee01080bb0671020606f80e310fd011604080f7157d00ee064804515fe00ec04c8029040d0106163804081ef0b2c020406580ca0102033c067008103d6166804081df0b4402040e388620102070c2c500810366161804080770e2401d40c985da00ea05ec39d007502ee1cc803a815f13c401d40978bbe01d202bc00901e1014e1c98052803f13d460980af07760284021806d08c6004c05d843501aa131404b80af00ae17546e2850b08ca2e3c00f40bb8142010c03684630026025c02b8b93003d025e012846100da01c602180a080af015c04b80710049025e230845f00da00bc009407189de015c038801308c6055c036407181e2015a00fc03b017604d4050804300da118c2308013004a02bc04b80d90106035426280430b9e18dc2858465003e01c42a381ad12cd02be1d580a8813f027c05e800f053a16a4012831513de031427a857d03e6035416f8ac30be6381c75a80c8813f004c00780bd09ea0324020843112b61b8411d8024812702a411080a900a219a43e9403f9c62006c04f83ff012611dc6f18e61002e00fc05789b11c62006c04f83ff012611dc7308de3002e02bc020800901c2038c07380b503c633dc14788b481cf0d6402040e3816a0ab467e835503c5038600d809f07fe024c23b8e611bc6005c05780b500d502be0d980410842018c1a884e306d202bc4f88124815f27c4004887f001e21ac1a7828f0391024e04f8093015e01bc06fc42b008102be00d8e3109ca13b424e8107067602bc02084ed020e10ac730886517f233e41918d0881b70ab402040af813e0ffc0208e61055a10ac680409f8a7e044c6394093824a01041ff809f1c6239840498113015e10c41ac8d08815f002445a40938126051204fce31016a044c0208e6118e60ffc037809399d20b14675401b899a2b4c21c8de30126398472980170492080c27480fd0035024e01f8009033e133421c847d07fe0924274835101fa043c049809d076a))) (q (q (ReplayFast.packedGroup 5 0x5c0238000802f002c0388e610a2602142238acc800303ac00b80010115005e023819f04ba2462009c00b12f601c45398e61009e11f4289850d033e004c08a80170266021411c81b1149e00cc048401789fe002a009c00b12be01c403f803f082d002e0138017005e007c07e809b01e600dc15f800d0016004c00c8035017a00ac0cf80291b1d00660178351158a041c00c81b9007211f40464013804e005c017801f137a03e407980fd006e0afc006820b0026056c01a83a91845004e17a82fb0025005e013803d07460054289802b002d00a623c8050802f00340cf80150a2600bc02c81b30a76005c014802d00e6010c0d2815300750166006819f002a363c23e86a4807b00bc01b800d004e016400780230102015c01e805480b3009c0628059006901be0668948806b00bc01a802301120204066806f1ae21f043524035801e00bc1a88421004602240668099014600d43f940a3819a031c244874b0b86036c263841881331fe4063875080b306d40d98091002e1a7a028c00b13d60162017c015005e004415f80a300a2127417c82f10156026401283ad16a203dc6bc402f8022014424e8015057e00bc17c82f1015636141d480988147028c5a580ef1ad1028e06c80f71691028605380a90146010405040a981b203bc5a040a7967e355c07b8d5a81070fc40ac401b8106033402a40078036001a027cad3000d0026004804e814b002408f40a3816e001a050c1e1000d027e06e8006813700245d54097859e001a04ac0091095024e0048662812300246f2408d93c6001a045c009012d021e004874481070024424407b8012214a03cc249000d01de272800680eb137c003407389ba001a038c4cd000d01b6265800680d700243b0406980121d8a02cc00910a1015e00487ec80ab0024427405389c6001a028c4e9000d012e00487c48087050c04d403f800e062402585070136133405c403987e21f0201bc369000d00c61cf82bb12510096004806a8047078c004c0070496001c00480070046009c01b8031016a0d440128043007e0a3415d8ae519d607f45fb803901b61e3420988f4807f001c0218027007e0132011c027004a0144011819f0f820964046821b1692292c7714023806201440118ce880a3001c01380b5019a010c028810f0212394c07e8cab17ee2ebc16d8c5480a30a34026c2bf0075010e247819e807b03340b240398062009401c4019958a307c07a8c24802b00fc0034001802a006409581a5000219540208eac807733ac6748041163100de0eb8006806b131c01a4031800e075c0188945000d00c60038031004a00dc0048820806f001c01880091056) (ReplayFast.packedGroup 4 0x160018e31012a039c1d3820b000633340028c3b022e26f465281370202021a002c09501ce2a3400983310106341a001c013073e0cdc19f84a30956008474e820b012a039c1d38b6f1b2e01040ae8da28003003400b83fb00f6003c1fd8017002a0014001801308ca023c000839f025a00940cf804903d218ea000c00f002e005400283fb00c6004421080270f82006c0dc847d0001009e23283fb002e003c00a8005011e0096031801108fa011200dc5070036349c07b8d2a802b0fec15f801507f6119c00780171cc2141c008800d033e009444080cb004e0a344ee402787f62824066886d073e2ab404d813b05fd0096006819f07f6141c008846507ba25bc4ed8a091362006a00ac01708ce00541fd8025163614b40d981b501b6065404e814f10e9009658984031635003e013800d098a009406d802300c2005c02a800f00dd009e1fd82bf004a036c06f8037003f039c6d240018142000200cc7190001005e03c8000802701d4000401180a60002005c1030001001e000811100210006013800700160afc5d1804f000211dc23e801705f6004c6c78cf5149e0c2c02f801900ce01941778bae803314245a840138016001c28986390025005e00380010099004e3718096800f001c0054001801a002c0178e61006e1f0400980f301f2)) (q (ReplayFast.packedGroup 3 0x12d401180070002027c00480cd01c605b4034845f0c7a179407440098006001c0008005013e008c06680e30012024c3704009800201b400e801900ed0006003800b00060004002800700460e8c2b0857f0bce03340718ea700120174025400b80060004011806b072e000c01180cd0002001403580e302d100060068001000f005c02a40018006008c00b8001098a001421283c707f6033424485eb014a1012002c01700ad000e00b8003012a001c05280e7006e002c01880fb0416264a001c037000601dc0368031073e127419b807d012a029400f40038006004c1cf809501ce0014057802101f6020c02d83ab1a0d) (ReplayFast.packedGroup 0 0x68003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25328 : (runProg 6 (evenMask 217) (s25328,get4 s25328 0) p25328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h18 h20 h28 h29 h30 h31 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25328 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5342 u32 32) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1158 71),(R Z6360 u18 18),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2623,Z7099,Z2623,Z2623⟩,Z3833⟩,⟨⟨Z268,(R Z5495 u27 27),Z268,Z268⟩,⟨(R u65 Z1695 65),Z6658,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2939 57),Z7288,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u76 Z583 76),(R Z5790 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u7 Z1990 7),Z6781,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3209 126),(R Z7550 u18 18),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4630⟩,⟨⟨(R (R Z808 u72 72) u112 112),Z6088,(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨Z2336,Z6888,Z2336,Z2336⟩,⟨Z3569,(R Z7756 u28 28),Z3569,Z3569⟩,(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5376 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z6412 u28 28),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2666,(R Z7131 u28 28),Z2666,Z2666⟩,Z3874⟩,⟨⟨(R u7 Z335 7),(R Z5615 u32 32),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u102 Z1757 102),Z6716,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2958 121),Z7373,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4332 u27 27)⟩,⟨⟨Z599,Z5894,Z599,Z599⟩,⟨Z2136,(R Z6804 u18 18),Z2136,Z2136⟩,⟨Z3372,(R Z7594 u28 28),Z3372,Z3372⟩,Z4716⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6184,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u126 Z2393 126),Z6924,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3651,Z7822,Z3651,Z3651⟩,(R Z5200 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5408 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1392 u95 95),Z6486,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2722,Z7172,Z2722,Z2722⟩,(R Z4059 u90 90)⟩,⟨⟨(R u65 Z428 65),(R (R Z5663 u100 100) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6735,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u57 Z3020 57),Z7436,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4450 u32 32)⟩,⟨⟨(R Z675 u30 30),Z5984,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z2194,Z6832,Z2194,Z2194⟩,⟨Z3427,Z7629,Z3427,Z3427⟩,(R Z4948 u90 90)⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u28 28),Z6244,(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),Z6969,(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩,Z3716,(R Z5239 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5450 u27 27) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1643,(R Z6568 u28 28),Z1643,Z1643⟩,⟨(R u62 Z2781 62),Z7224,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4219 u107 107)⟩,⟨⟨(R (R (R Z514 u12 12) u15 15) u27 27),(R Z5700 u100 100),(R (R (R Z514 u12 12) u15 15) u27 27),(R (R (R Z514 u12 12) u15 15) u27 27)⟩,⟨Z1885,Z6756,Z1885,Z1885⟩,⟨Z3107,(R Z7514 u18 18),Z3107,Z3107⟩,(R Z4508 u100 100)⟩,⟨⟨Z702,Z6030,Z702,Z702⟩,⟨(R u48 Z2254 48),Z6863,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3501,Z7716,Z3501,Z3501⟩,(R Z4986 u32 32)⟩,⟨⟨(R (R Z1101 u18 18) u30 30),Z6308,(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨Z2581,Z7032,Z2581,Z2581⟩,Z3775,(R Z5280 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5347 u32 32) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1171 71),(R Z6374 u18 18),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2643,Z7105,Z2643,Z2643⟩,Z3841⟩,⟨⟨(R u102 Z291 102),(R (R Z5588 u32 32) u100 100),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u65 Z1704 65),Z6672,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2946 57),(R Z7307 u18 18),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4284 u90 90)⟩,⟨⟨(R u76 Z587 76),(R Z5805 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u7 Z1996 7),Z6786,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7562 u18 18),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩,Z4643⟩,⟨⟨(R u65 Z840 65),Z6098,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2346,Z6893,Z2346,Z2346⟩,⟨Z3593,(R Z7765 u28 28),Z3593,Z3593⟩,Z5031⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5382 u90 90) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1277 121),Z6424,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u20 Z2675 20),Z7145,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3878⟩,⟨⟨(R u7 Z340 7),(R (R Z5621 u32 32) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1767,Z6720,Z1767,Z1767⟩,⟨(R u121 Z2962 121),(R Z7400 u18 18),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4348 u27 27)⟩,⟨⟨Z632,Z5954,Z632,Z632⟩,⟨Z2161,Z6810,Z2161,Z2161⟩,⟨Z3382,Z7606,Z3382,Z3382⟩,Z4927⟩,⟨⟨(R (R Z943 u23 23) u27 27),(R Z6196 u28 28),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6939,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3658,Z7830,Z3658,Z3658⟩,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5433 u27 27) u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u76 Z1430 76),Z6512,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2735,(R Z7192 u28 28),Z2735,Z2735⟩,(R Z4086 u107 107)⟩,⟨⟨(R Z461 u12 12),(R Z5668 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1826,Z6741,Z1826,Z1826⟩,⟨(R u57 Z3032 57),Z7471,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4474 u100 100)⟩,⟨⟨Z680,Z5998,Z680,Z680⟩,⟨Z2207,(R Z6840 u28 28),Z2207,Z2207⟩,⟨Z3445,(R Z7649 u28 28),Z3445,Z3445⟩,(R Z4956 u27 27)⟩,⟨⟨(R u29 Z1032 29),Z6264,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u57 Z2512 57),Z6985,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3733,(R Z5245 u32 32)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5467 u27 27),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1654 u95 95) u128 128),Z6614,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2837,Z7244,Z2837,Z2837⟩,Z4238⟩,⟨⟨(R u76 Z522 76),(R Z5756 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u102 Z1902 102),Z6761,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z3120 u128 128),(R (R Z7523 u18 18) u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4570⟩,⟨⟨(R u71 Z736 71),Z6042,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u76 Z2284 76),Z6868,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3512,(R Z7741 u28 28),Z3512,Z3512⟩,(R (R Z4993 u100 100) u107 107)⟩,⟨⟨Z1107,Z6328,Z1107,Z1107⟩,⟨(R Z2586 u18 18),(R Z7058 u28 28),(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3783,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1194 20),(R Z6392 u18 18),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2649,(R Z7118 u28 28),Z2649,Z2649⟩,Z3860⟩,⟨⟨(R u7 Z306 7),(R (R Z5593 u32 32) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1734 u38 38),Z6696,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2950 121),Z7320,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4298 u90 90)⟩,⟨⟨(R u76 Z591 76),Z5826,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u57 Z2089 57),Z6792,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,Z7575,Z3323,Z3323⟩,Z4687⟩,⟨⟨(R u65 Z849 65),Z6120,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u62 Z2358 62),Z6898,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3613,Z7799,Z3613,Z3613⟩,Z5045⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5388 u90 90) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1369,Z6444,Z1369,Z1369⟩,⟨(R u20 Z2682 20),Z7154,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3882⟩,⟨⟨(R u1 Z392 1),(R Z5628 u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1788,Z6725,Z1788,Z1788⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7409 u18 18),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4354 u27 27)⟩,⟨⟨(R Z650 u93 93),Z5964,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z2171,Z6816,Z2171,Z2171⟩,⟨Z3388,Z7612,Z3388,Z3388⟩,(R (R Z4937 u27 27) u90 90)⟩,⟨⟨(R Z966 u84 84),Z6208,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),(R Z6952 u18 18),(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3668,Z7849,Z3668,Z3668⟩,(R (R Z5213 u27 27) u107 107)⟩⟩,⟨⟨⟨Z88,(R (R Z5438 u27 27) u32 32),Z88,Z88⟩,⟨(R u31 (R u29 Z1459 29) 31),Z6532,(R u31 (R u29 Z1459 29) 31),(R u31 (R u29 Z1459 29) 31)⟩,⟨(R Z2744 u61 61),(R Z7202 u18 18),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z4102⟩,⟨⟨(R u76 Z470 76),(R (R Z5675 u100 100) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1833,Z6746,Z1833,Z1833⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7491 u18 18) u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4483 u100 100)⟩,⟨⟨Z686,Z6006,Z686,Z686⟩,⟨Z2242,(R Z6845 u28 28),Z2242,Z2242⟩,⟨Z3452,(R Z7690 u28 28),Z3452,Z3452⟩,(R Z4961 u27 27)⟩,⟨⟨(R Z1070 u93 93),Z6281,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2541 121),(R Z6995 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3741,(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5475 u27 27) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1658 u128 128),Z6628,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 Z2855 120),Z7265,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R (R Z4254 u27 27) u90 90)⟩,⟨⟨(R u76 Z575 76),Z5764,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6765 u18 18),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7528 u18 18) u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4590 u107 107)⟩,⟨⟨(R u71 Z749 71),Z6056,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2304,Z6879,Z2304,Z2304⟩,⟨Z3531,(R Z7746 u28 28),Z3531,Z3531⟩,(R Z5000 u100 100)⟩,⟨⟨Z1114,Z6342,Z1114,Z1114⟩,⟨Z2602,(R Z7072 u28 28),Z2602,Z2602⟩,Z3803,(R (R Z5317 u27 27) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5359 u90 90) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u120 Z1217 120),(R Z6400 u18 18),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2662,Z7126,Z2662,Z2662⟩,Z3864⟩,⟨⟨(R u71 Z327 71),(R Z5609 u32 32),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u102 Z1744 102),Z6712,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2954 121),Z7326,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4308 u90 90)⟩,⟨⟨(R u76 Z595 76),Z5858,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u121 Z2119 121),(R (R Z6796 u18 18) u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,(R Z7589 u28 28),Z3351,Z3351⟩,Z4702⟩,⟨⟨Z897,Z6162,Z897,Z897⟩,⟨(R u126 Z2380 126),Z6909,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3644,Z7813,Z3644,Z3644⟩,(R (R Z5195 u32 32) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5395 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1388 u95 95),(R Z6456 u28 28),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u120 Z2697 120),Z7162,(R u120 Z2697 120),(R u120 Z2697 120)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u65 Z421 65),(R Z5641 u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6730,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7415,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4424 u32 32) u100 100)⟩,⟨⟨Z654,Z5972,Z654,Z654⟩,⟨Z2185,Z6822,Z2185,Z2185⟩,⟨Z3415,Z7621,Z3415,Z3415⟩,(R (R Z4943 u90 90) u107 107)⟩,⟨⟨(R u20 Z976 20),Z6228,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u48 Z2461 48),(R Z6961 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3710,(R Z5218 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5445 u27 27) u100 100) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u126 Z1541 126),(R Z6554 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2769 u118 118),(R Z7217 u28 28),(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z4114⟩,⟨⟨(R u76 Z481 76),(R Z5682 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1841 u40 40),(R Z6750 u18 18),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7502 u18 18) u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4495 u100 100)⟩,⟨⟨Z696,Z6020,Z696,Z696⟩,⟨(R u48 Z2247 48),Z6857,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3469,Z7706,Z3469,Z3469⟩,(R Z4981 u32 32)⟩,⟨⟨(R Z1075 u93 93),(R Z6294 u18 18),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2548 121),Z7016,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3760,Z5269⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5482 u27 27),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u1 Z1672 1),Z6646,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2911 120),Z7274,(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R (R Z4264 u32 32) u90 90)⟩,⟨⟨(R u76 Z579 76),Z5777,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6773,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u126 Z3198 126),(R Z7544 u18 18),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4607 u107 107)⟩,⟨⟨(R u76 Z785 76),Z6070,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z2316 u61 61),Z6884,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3563,(R Z7751 u28 28),Z3563,Z3563⟩,Z5016⟩,⟨⟨(R Z1125 u118 118),(R Z6352 u18 18),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2612 u118 118),(R Z7093 u18 18),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3823,(R (R Z5322 u27 27) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5343 u32 32) u90 90) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1161 71),(R (R Z6362 u18 18) u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2632,Z7100,Z2632,Z2632⟩,Z3837⟩,⟨⟨(R Z269 u38 38),(R Z5497 u27 27),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u65 Z1698 65),Z6660,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2940 57),(R Z7297 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u76 Z584 76),(R Z5791 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u7 Z1992 7),Z6782,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7551 u18 18),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,Z4631⟩,⟨⟨(R u1 Z823 1),Z6090,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2342,Z6889,Z2342,Z2342⟩,⟨Z3570,(R Z7757 u28 28),Z3570,Z3570⟩,(R Z5024 u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5377 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1244 57),Z6418,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2668,(R Z7134 u28 28),Z2668,Z2668⟩,Z3875⟩,⟨⟨(R u7 Z336 7),(R (R Z5617 u32 32) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1758,(R Z6717 u18 18),Z1758,Z1758⟩,⟨(R u121 Z2959 121),Z7379,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4334 u27 27) u107 107)⟩,⟨⟨(R u29 Z609 29),Z5902,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z2151,Z6806,Z2151,Z2151⟩,⟨Z3373,(R Z7595 u28 28),Z3373,Z3373⟩,(R Z4921 u90 90)⟩,⟨⟨(R Z915 u90 90),Z6188,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6925,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3652,Z7827,Z3652,Z3652⟩,(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5410 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1393 u95 95),Z6488,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2723,Z7175,Z2723,Z2723⟩,(R Z4062 u27 27)⟩,⟨⟨Z436,(R Z5664 u100 100),Z436,Z436⟩,⟨Z1820,Z6737,Z1820,Z1820⟩,⟨(R u57 Z3021 57),Z7437,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4454 u32 32)⟩,⟨⟨(R Z676 u30 30),Z5988,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z2196,Z6833,Z2196,Z2196⟩,⟨Z3430,Z7630,Z3430,Z3430⟩,(R Z4950 u90 90)⟩,⟨⟨(R (R u20 (R Z994 u18 18) 20) u28 28),Z6248,(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨(R (R u48 (R Z2480 u40 40) 48) u64 64),Z6976,(R (R u48 (R Z2480 u40 40) 48) u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64)⟩,Z3718,(R Z5241 u32 32)⟩⟩,⟨⟨⟨Z141,(R (R Z5452 u27 27) u100 100),Z141,Z141⟩,⟨Z1644,Z6602,Z1644,Z1644⟩,⟨(R u62 Z2790 62),Z7225,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4232⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z5703 u100 100),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R Z1893 u38 38),Z6757,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3117,(R Z7515 u18 18),Z3117,Z3117⟩,(R Z4554 u107 107)⟩,⟨⟨Z703,Z6032,Z703,Z703⟩,⟨Z2256,Z6865,Z2256,Z2256⟩,⟨Z3503,Z7727,Z3503,Z3503⟩,(R Z4987 u32 32)⟩,⟨⟨Z1103,(R Z6310 u28 28),Z1103,Z1103⟩,⟨(R Z2582 u18 18),Z7050,(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3776,(R Z5283 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5348 u32 32) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1174 71),(R Z6378 u18 18),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2645,Z7106,Z2645,Z2645⟩,Z3854⟩,⟨⟨(R u102 Z292 102),(R (R (R Z5589 u32 32) u100 100) u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1706,Z6690,Z1706,Z1706⟩,⟨(R u57 Z2947 57),(R Z7309 u18 18),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4291 u90 90)⟩,⟨⟨(R u76 Z588 76),(R Z5807 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u7 Z1997 7),Z6787,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7563 u18 18),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,Z4644⟩,⟨⟨(R u65 Z843 65),Z6100,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2348,Z6894,Z2348,Z2348⟩,⟨Z3594,(R Z7766 u28 28),Z3594,Z3594⟩,Z5034⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5384 u90 90) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6428,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u20 Z2676 20),Z7148,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3879⟩,⟨⟨(R u7 Z342 7),(R (R Z5623 u32 32) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1770,(R Z6721 u28 28),Z1770,Z1770⟩,⟨(R u121 Z2963 121),(R (R Z7401 u18 18) u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4350 u27 27)⟩,⟨⟨(R Z646 u93 93),Z5956,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z2162,Z6811,Z2162,Z2162⟩,⟨Z3384,Z7608,Z3384,Z3384⟩,Z4931⟩,⟨⟨Z958,Z6202,Z958,Z958⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6946 u18 18),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3661,Z7831,Z3661,Z3661⟩,(R (R Z5209 u27 27) u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5434 u27 27) u32 32) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u76 Z1439 76),Z6520,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2738,Z7194,Z2738,Z2738⟩,Z4090⟩,⟨⟨(R Z462 u12 12),(R Z5670 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1827,Z6742,Z1827,Z1827⟩,⟨(R u121 Z3046 121),Z7472,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨Z681,Z6000,Z681,Z681⟩,⟨Z2209,(R Z6841 u28 28),Z2209,Z2209⟩,⟨Z3446,Z7665,Z3446,Z3446⟩,(R (R Z4957 u27 27) u107 107)⟩,⟨⟨(R Z1046 u23 23),Z6268,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u57 Z2518 57),Z6990,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3735,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z5468 u27 27),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R (R Z1655 u95 95) u128 128),Z6620,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨(R u63 Z2839 63),Z7246,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4240⟩,⟨⟨(R u76 Z525 76),(R Z5759 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u102 Z1903 102),Z6762,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z3121,(R (R Z7524 u18 18) u28 28),Z3121,Z3121⟩,Z4571⟩,⟨⟨(R u71 Z740 71),Z6044,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6872,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3525,(R Z7742 u28 28),Z3525,Z3525⟩,(R Z4994 u100 100)⟩,⟨⟨Z1108,Z6334,Z1108,Z1108⟩,⟨Z2589,Z7060,Z2589,Z2589⟩,Z3786,Z5308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5355 u90 90) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1206 u23 23) u32 32) u56 56),(R Z6394 u18 18),(R (R (R Z1206 u23 23) u32 32) u56 56),(R (R (R Z1206 u23 23) u32 32) u56 56)⟩,⟨Z2658,Z7120,Z2658,Z2658⟩,Z3861⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),(R (R Z5594 u32 32) u100 100),(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨(R Z1735 u38 38),Z6704,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2951 121),(R Z7322 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4300 u90 90)⟩,⟨⟨(R u76 Z592 76),Z5830,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u57 Z2095 57),(R Z6793 u18 18),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3324,(R Z7578 u28 28),Z3324,Z3324⟩,Z4688⟩,⟨⟨(R u65 Z851 65),Z6128,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6899,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3620,Z7801,Z3620,Z3620⟩,Z5049⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5391 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1375,Z6446,Z1375,Z1375⟩,⟨(R u20 Z2686 20),Z7155,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3883⟩,⟨⟨(R u1 Z398 1),(R Z5630 u32 32),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1789,Z6727,Z1789,Z1789⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7410 u18 18),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4356 u27 27)⟩,⟨⟨(R Z651 u93 93),Z5968,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z2175,Z6817,Z2175,Z2175⟩,⟨Z3390,Z7614,Z3390,Z3390⟩,(R (R Z4939 u32 32) u90 90)⟩,⟨⟨(R Z967 u84 84),Z6212,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R Z6955 u18 18),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3670,Z7851,Z3670,Z3670⟩,(R Z5214 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5439 u27 27) u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u31 (R u29 Z1461 29) 31),(R Z6538 u28 28),(R u31 (R u29 Z1461 29) 31),(R u31 (R u29 Z1461 29) 31)⟩,⟨Z2761,(R Z7204 u18 18),Z2761,Z2761⟩,Z4103⟩,⟨⟨Z473,(R (R Z5676 u100 100) u107 107),Z473,Z473⟩,⟨Z1834,Z6747,Z1834,Z1834⟩,⟨Z3071,(R Z7494 u18 18),Z3071,Z3071⟩,(R Z4490 u100 100)⟩,⟨⟨Z690,Z6008,Z690,Z690⟩,⟨(R u48 Z2243 48),(R Z6846 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3454,(R Z7693 u28 28),Z3454,Z3454⟩,(R Z4962 u27 27)⟩,⟨⟨Z1072,Z6284,Z1072,Z1072⟩,⟨(R u121 Z2542 121),(R Z6999 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756,(R Z5254 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5476 u27 27) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1659,Z6632,Z1659,Z1659⟩,⟨(R u120 Z2858 120),Z7266,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4255 u27 27) u90 90)⟩,⟨⟨(R u76 Z576 76),Z5766,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6766,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u62 Z3188 62),(R (R Z7529 u18 18) u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩,(R Z4591 u107 107)⟩,⟨⟨(R Z754 u95 95),Z6060,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z2306,Z6880,Z2306,Z2306⟩,⟨Z3534,(R Z7747 u28 28),Z3534,Z3534⟩,(R Z5012 u107 107)⟩,⟨⟨Z1116,Z6344,Z1116,Z1116⟩,⟨(R Z2607 u118 118),Z7074,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3805,(R (R (R Z5318 u27 27) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5361 u90 90) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u120 Z1223 120),Z6404,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2663,Z7127,Z2663,Z2663⟩,Z3866⟩,⟨⟨(R u71 Z328 71),(R Z5611 u32 32),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1746,Z6713,Z1746,Z1746⟩,⟨(R u121 Z2955 121),Z7329,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4322 u27 27) u100 100)⟩,⟨⟨(R u76 Z596 76),Z5864,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u121 Z2126 121),(R Z6799 u18 18),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,(R Z7590 u28 28),Z3352,Z3352⟩,Z4703⟩,⟨⟨Z909,Z6172,Z909,Z909⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6915,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3645,Z7814,Z3645,Z3645⟩,(R (R Z5196 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5403 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1389 u95 95),Z6468,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u120 Z2703 120),Z7167,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3967⟩,⟨⟨(R u65 Z422 65),(R Z5643 u32 32),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6731,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7416,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4434 u32 32) u107 107)⟩,⟨⟨Z657,(R Z5974 u18 18),Z657,Z657⟩,⟨Z2186,Z6825,Z2186,Z2186⟩,⟨Z3422,Z7622,Z3422,Z3422⟩,(R Z4944 u90 90)⟩,⟨⟨(R u20 Z977 20),Z6232,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R u48 (R Z2475 u40 40) 48) u64 64),Z6963,(R (R u48 (R Z2475 u40 40) 48) u64 64),(R (R u48 (R Z2475 u40 40) 48) u64 64)⟩,Z3712,(R Z5220 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5446 u27 27) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u126 Z1542 126),(R Z6560 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2770 u118 118),Z7219,(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z4115⟩,⟨⟨Z484,(R Z5685 u100 100),Z484,Z484⟩,⟨(R Z1843 u40 40),Z6752,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7505 u18 18),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4498 u100 100)⟩,⟨⟨Z699,Z6022,Z699,Z699⟩,⟨(R u48 Z2248 48),Z6859,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3470,Z7708,Z3470,Z3470⟩,(R (R Z4982 u32 32) u107 107)⟩,⟨⟨Z1076,(R Z6296 u18 18),Z1076,Z1076⟩,⟨(R u121 Z2550 121),Z7020,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3762,Z5271⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5484 u27 27),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z1689 65),Z6648,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7275,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R (R Z4267 u90 90) u100 100)⟩,⟨⟨(R u76 Z580 76),Z5779,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6775,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u126 Z3199 126),(R Z7546 u18 18),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4614 u107 107)⟩,⟨⟨Z787,Z6074,Z787,Z787⟩,⟨(R Z2318 u61 61),Z6885,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3564,(R Z7752 u28 28),Z3564,Z3564⟩,Z5017⟩,⟨⟨(R Z1126 u118 118),(R Z6354 u18 18),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2613,Z7095,Z2613,Z2613⟩,Z3824,(R (R Z5323 u27 27) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5344 u32 32) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1165 71),(R (R Z6364 u18 18) u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2634,Z7101,Z2634,Z2634⟩,Z3839⟩,⟨⟨(R Z270 u38 38),(R Z5501 u27 27),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u65 Z1700 65),Z6664,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2941 57),Z7299,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4282 u90 90)⟩,⟨⟨(R u76 Z585 76),(R Z5794 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u7 Z1993 7),(R Z6783 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z7553 u18 18),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩,Z4641⟩,⟨⟨(R u1 Z825 1),Z6092,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2344,Z6890,Z2344,Z2344⟩,⟨Z3589,(R Z7763 u28 28),Z3589,Z3589⟩,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5378 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1245 57),Z6420,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u20 Z2670 20),(R Z7135 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3876⟩,⟨⟨(R u7 Z337 7),(R (R Z5619 u32 32) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1762 u100 100),Z6718,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2960 121),Z7392,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4336 u27 27) u107 107)⟩,⟨⟨(R Z621 u15 15),Z5906,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z2157,Z6807,Z2157,Z2157⟩,⟨Z3375,(R Z7596 u28 28),Z3375,Z3375⟩,(R Z4922 u27 27)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6192,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2401,(R Z6936 u28 28),Z2401,Z2401⟩,⟨Z3653,Z7828,Z3653,Z3653⟩,(R Z5203 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5413 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u76 Z1426 76),Z6492,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2729,Z7180,Z2729,Z2729⟩,(R Z4064 u27 27)⟩,⟨⟨Z440,(R Z5666 u100 100),Z440,Z440⟩,⟨Z1821,(R Z6738 u28 28),Z1821,Z1821⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7442,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4462 u32 32)⟩,⟨⟨(R Z677 u30 30),(R Z5990 u28 28),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z2198,Z6835,Z2198,Z2198⟩,⟨Z3441,Z7631,Z3441,Z3441⟩,(R (R Z4953 u27 27) u32 32)⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u28 28),Z6252,(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨Z2507,(R Z6982 u28 28),Z2507,Z2507⟩,Z3719,(R Z5242 u32 32)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z5464 u27 27) u107 107),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1646,Z6604,Z1646,Z1646⟩,⟨Z2825,Z7240,Z2825,Z2825⟩,Z4235⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u27 27),(R Z5753 u107 107),(R (R (R Z518 u12 12) u15 15) u27 27),(R (R (R Z518 u12 12) u15 15) u27 27)⟩,⟨(R Z1894 u38 38),Z6758,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z3118 u128 128),(R Z7518 u18 18),(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R Z4555 u107 107)⟩,⟨⟨Z704,Z6036,Z704,Z704⟩,⟨(R u48 Z2259 48),Z6866,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3505,Z7728,Z3505,Z3505⟩,(R Z4989 u32 32)⟩,⟨⟨Z1104,Z6320,Z1104,Z1104⟩,⟨(R Z2584 u18 18),Z7051,(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3778,Z5290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5350 u32 32) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1177 u95 95),(R Z6386 u18 18),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2646,Z7107,Z2646,Z2646⟩,Z3858⟩,⟨⟨(R u102 Z293 102),(R (R Z5590 u32 32) u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1712,Z6692,Z1712,Z1712⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7310 u18 18) u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4294 u90 90)⟩,⟨⟨(R u76 Z589 76),(R Z5809 u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z2083,Z6789,Z2083,Z2083⟩,⟨Z3319,(R Z7568 u28 28),Z3319,Z3319⟩,Z4674⟩,⟨⟨(R u65 Z845 65),Z6108,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6895,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3595,(R Z7767 u28 28),Z3595,Z3595⟩,Z5042⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5385 u90 90) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),Z6440,(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨Z2680,Z7150,Z2680,Z2680⟩,Z3880⟩,⟨⟨Z387,(R Z5626 u32 32),Z387,Z387⟩,⟨Z1773,Z6723,Z1773,Z1773⟩,⟨(R u121 Z2964 121),(R Z7404 u18 18),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4351 u27 27)⟩,⟨⟨Z647,Z5960,Z647,Z647⟩,⟨Z2164,Z6814,Z2164,Z2164⟩,⟨Z3385,Z7610,Z3385,Z3385⟩,Z4933⟩,⟨⟨Z961,Z6204,Z961,Z961⟩,⟨(R u63 Z2413 63),(R Z6948 u18 18),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3663,Z7837,Z3663,Z3663⟩,(R (R Z5210 u27 27) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5435 u27 27) u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6524,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2740 u61 61),Z7198,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z4098⟩,⟨⟨(R Z464 u12 12),(R (R Z5672 u100 100) u107 107),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1828,Z6744,Z1828,Z1828⟩,⟨(R u121 Z3048 121),Z7483,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4480 u100 100) u107 107)⟩,⟨⟨Z683,Z6002,Z683,Z683⟩,⟨Z2210,(R Z6842 u28 28),Z2210,Z2210⟩,⟨Z3449,Z7683,Z3449,Z3449⟩,(R Z4958 u27 27)⟩,⟨⟨Z1053,Z6272,Z1053,Z1053⟩,⟨(R u121 Z2535 121),(R Z6993 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3737,(R (R Z5249 u100 100) u107 107)⟩⟩,⟨⟨⟨Z194,(R Z5469 u27 27),Z194,Z194⟩,⟨(R (R Z1656 u95 95) u128 128),Z6622,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z7254 u28 28),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,Z4247⟩,⟨⟨(R Z545 u107 107),Z5762,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u102 Z1905 102),Z6763,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z3123 u128 128),(R (R Z7525 u18 18) u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩,Z4582⟩,⟨⟨(R u71 Z742 71),(R Z6046 u18 18),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2295,Z6873,Z2295,Z2295⟩,⟨Z3528,(R Z7744 u28 28),Z3528,Z3528⟩,(R Z4996 u100 100)⟩,⟨⟨Z1110,Z6336,Z1110,Z1110⟩,⟨Z2590,Z7061,Z2590,Z2590⟩,Z3789,(R (R (R Z5314 u27 27) u32 32) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5357 u90 90) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1210,(R Z6396 u18 18),Z1210,Z1210⟩,⟨Z2660,Z7121,Z2660,Z2660⟩,Z3862⟩,⟨⟨(R u71 Z324 71),(R (R Z5596 u32 32) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1736,Z6708,Z1736,Z1736⟩,⟨(R u121 Z2952 121),Z7324,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4306 u90 90)⟩,⟨⟨(R u76 Z593 76),Z5833,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u121 Z2115 121),(R Z6794 u18 18),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3326,Z7581,Z3326,Z3326⟩,Z4695⟩,⟨⟨(R u65 Z853 65),(R Z6130 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6900,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3633,Z7806,Z3633,Z3633⟩,Z5052⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5392 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1376,Z6448,Z1376,Z1376⟩,⟨(R u120 Z2693 120),Z7156,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3884⟩,⟨⟨(R u65 Z415 65),(R Z5638 u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1790,Z6728,Z1790,Z1790⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7412,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4362 u27 27)⟩,⟨⟨Z652,Z5969,Z652,Z652⟩,⟨Z2177,Z6818,Z2177,Z2177⟩,⟨Z3412,Z7615,Z3412,Z3412⟩,(R (R Z4940 u90 90) u100 100)⟩,⟨⟨(R Z968 u84 84),Z6224,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R Z6957 u18 18),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3707,Z7852,Z3707,Z3707⟩,(R Z5216 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5441 u27 27) u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u29 Z1464 29),(R Z6542 u28 28),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R Z2766 u118 118),(R (R Z7205 u18 18) u28 28),(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z4104⟩,⟨⟨(R u76 Z477 76),(R (R Z5678 u100 100) u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1838,Z6748,Z1838,Z1838⟩,⟨(R Z3092 u64 64),(R Z7497 u18 18),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4492 u100 100)⟩,⟨⟨Z692,Z6014,Z692,Z692⟩,⟨Z2244,(R Z6847 u28 28),Z2244,Z2244⟩,⟨Z3456,(R Z7695 u28 28),Z3456,Z3456⟩,(R Z4964 u27 27)⟩,⟨⟨(R Z1073 u93 93),Z6288,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2544 121),Z7009,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3758,(R Z5256 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5477 u27 27) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z1663 1),Z6638,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2877 u103 103) u127 127),Z7268,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,(R (R Z4256 u27 27) u90 90)⟩,⟨⟨(R u76 Z577 76),Z5774,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6769 u28 28),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u62 Z3191 62),(R (R Z7530 u18 18) u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4602 u107 107)⟩,⟨⟨Z758,(R Z6062 u28 28),Z758,Z758⟩,⟨Z2310,Z6882,Z2310,Z2310⟩,⟨Z3545,(R Z7748 u28 28),Z3545,Z3545⟩,Z5013⟩,⟨⟨Z1119,Z6348,Z1119,Z1119⟩,⟨(R Z2608 u118 118),Z7075,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3806,(R (R Z5319 u27 27) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5373 u90 90) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1229 u72 72) u84 84),Z6408,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2664,(R Z7129 u28 28),Z2664,Z2664⟩,Z3868⟩,⟨⟨(R u71 Z330 71),(R Z5612 u32 32),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u102 Z1755 102),Z6714,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z2956 121),(R Z7354 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4324 u27 27) u100 100)⟩,⟨⟨(R u76 Z597 76),Z5874,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u121 Z2128 121),(R Z6800 u18 18),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,(R Z7591 u28 28),Z3353,Z3353⟩,Z4704⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6176,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u126 Z2384 126),Z6919,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3647,Z7817,Z3647,Z3647⟩,(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5404 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1390 u95 95),Z6472,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7168,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z4055⟩,⟨⟨(R u65 Z424 65),(R Z5645 u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6732,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z3018,Z7420,Z3018,Z3018⟩,(R Z4438 u32 32)⟩,⟨⟨Z661,(R Z5976 u18 18),Z661,Z661⟩,⟨Z2187,(R Z6829 u28 28),Z2187,Z2187⟩,⟨Z3424,Z7627,Z3424,Z3424⟩,(R Z4946 u90 90)⟩,⟨⟨(R u20 Z980 20),Z6236,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6964,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3713,(R (R Z5235 u32 32) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5448 u27 27) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u126 Z1546 126),(R Z6562 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2771,Z7220,Z2771,Z2771⟩,(R Z4191 u90 90)⟩,⟨⟨(R Z491 u90 90),(R Z5693 u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1844 u40 40),Z6753,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z3105,(R Z7508 u18 18),Z3105,Z3105⟩,(R Z4506 u100 100)⟩,⟨⟨Z700,Z6024,Z700,Z700⟩,⟨Z2250,Z6861,Z2250,Z2250⟩,⟨Z3471,Z7714,Z3471,Z3471⟩,(R Z4983 u32 32)⟩,⟨⟨Z1079,Z6300,Z1079,Z1079⟩,⟨(R u121 Z2551 121),Z7026,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3763,Z5273⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5486 u27 27),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z1692 65),Z6650,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u104 Z2923 104) 120),Z7276,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,(R Z4274 u90 90)⟩,⟨⟨(R u76 Z581 76),Z5781,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6779 u18 18),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u126 Z3205 126),(R Z7548 u18 18),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4615 u107 107)⟩,⟨⟨(R u76 Z790 76),Z6076,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z2319 u61 61),Z6886,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3566,(R Z7753 u28 28),Z3566,Z3566⟩,Z5019⟩,⟨⟨(R Z1127 u118 118),(R Z6356 u18 18),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2619,Z7096,Z2619,Z2619⟩,Z3825,(R (R Z5325 u27 27) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5346 u32 32) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z1167 71),(R Z6370 u18 18),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2637,Z7104,Z2637,Z2637⟩,Z3840⟩,⟨⟨Z290,(R Z5504 u27 27),Z290,Z290⟩,⟨(R u65 Z1701 65),Z6668,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2945 57),Z7300,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4283 u90 90)⟩,⟨⟨(R u76 Z586 76),(R Z5802 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u7 Z1995 7),Z6785,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u31 Z3230 31) 63),(R Z7561 u18 18),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩,Z4642⟩,⟨⟨(R u1 Z827 1),Z6094,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2345,(R Z6891 u28 28),Z2345,Z2345⟩,⟨Z3591,(R Z7764 u28 28),Z3591,Z3591⟩,Z5030⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5380 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1276 121),Z6422,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2674,(R Z7136 u28 28),Z2674,Z2674⟩,Z3877⟩,⟨⟨(R u7 Z339 7),(R (R Z5620 u32 32) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1765,Z6719,Z1765,Z1765⟩,⟨(R u121 Z2961 121),(R Z7398 u18 18),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4340 u27 27)⟩,⟨⟨Z629,Z5942,Z629,Z629⟩,⟨Z2159,(R Z6808 u28 28),Z2159,Z2159⟩,⟨Z3376,Z7605,Z3376,Z3376⟩,(R Z4925 u100 100)⟩,⟨⟨Z917,(R Z6194 u28 28),Z917,Z917⟩,⟨(R u48 Z2402 48),Z6938,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3656,Z7829,Z3656,Z3656⟩,(R Z5204 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5431 u27 27) u32 32) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1427,Z6508,Z1427,Z1427⟩,⟨Z2731,(R Z7188 u18 18),Z2731,Z2731⟩,(R Z4076 u100 100)⟩,⟨⟨Z459,(R Z5667 u100 100),Z459,Z459⟩,⟨Z1822,Z6740,Z1822,Z1822⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7466,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4464 u32 32)⟩,⟨⟨Z679,(R Z5992 u28 28),Z679,Z679⟩,⟨Z2204,Z6837,Z2204,Z2204⟩,⟨Z3443,(R Z7648 u28 28),Z3443,Z3443⟩,(R (R Z4954 u27 27) u100 100)⟩,⟨⟨Z1023,(R Z6256 u28 28),Z1023,Z1023⟩,⟨(R u57 Z2509 57),Z6984,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3732,(R Z5243 u32 32)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5465 u27 27),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1649,Z6606,Z1649,Z1649⟩,⟨(R u63 Z2836 63),Z7241,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4236⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z5755 u107 107),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1897,Z6760,Z1897,Z1897⟩,⟨(R Z3119 u128 128),(R Z7520 u18 18),(R Z3119 u128 128),(R Z3119 u128 128)⟩,Z4559⟩,⟨⟨(R u71 Z733 71),Z6040,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z2266 u12 12),Z6867,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3509,Z7729,Z3509,Z3509⟩,(R Z4992 u100 100)⟩,⟨⟨Z1105,Z6324,Z1105,Z1105⟩,⟨(R Z2585 u18 18),Z7057,(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3780,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5353 u90 90) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1182,(R Z6390 u18 18),Z1182,Z1182⟩,⟨Z2648,(R Z7108 u28 28),Z2648,Z2648⟩,Z3859⟩,⟨⟨(R Z294 u72 72),(R (R Z5592 u32 32) u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1726,Z6694,Z1726,Z1726⟩,⟨(R u121 Z2949 121),(R Z7318 u18 18),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4295 u90 90)⟩,⟨⟨(R u76 Z590 76),(R Z5812 u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u57 Z2086 57),Z6791,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3320,Z7572,Z3320,Z3320⟩,Z4675⟩,⟨⟨(R u65 Z847 65),Z6112,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u62 Z2354 62),Z6897,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3596,(R Z7768 u28 28),Z3596,Z3596⟩,Z5043⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5386 u90 90) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6442,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u20 Z2681 20),Z7152,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3881⟩,⟨⟨(R u1 Z389 1),(R Z5627 u32 32),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1787,Z6724,Z1787,Z1787⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7407 u18 18),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4352 u27 27)⟩,⟨⟨(R Z649 u93 93),Z5962,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z2166,Z6815,Z2166,Z2166⟩,⟨Z3386,Z7611,Z3386,Z3386⟩,Z4935⟩,⟨⟨(R Z964 u84 84),Z6206,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R Z6949 u18 18) u28 28),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3666,Z7842,Z3666,Z3666⟩,(R Z5212 u27 27)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5437 u27 27) u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u31 (R u29 Z1458 29) 31),Z6528,(R u31 (R u29 Z1458 29) 31),(R u31 (R u29 Z1458 29) 31)⟩,⟨(R Z2741 u61 61),Z7200,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z4099⟩,⟨⟨(R u76 Z467 76),(R (R Z5674 u100 100) u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1832,Z6745,Z1832,Z1832⟩,⟨(R u121 Z3059 121),(R Z7490 u18 18),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4482 u100 100)⟩,⟨⟨Z684,Z6004,Z684,Z684⟩,⟨Z2212,(R Z6844 u28 28),Z2212,Z2212⟩,⟨Z3451,(R Z7689 u28 28),Z3451,Z3451⟩,(R Z4960 u27 27)⟩,⟨⟨Z1056,Z6280,Z1056,Z1056⟩,⟨(R u121 Z2538 121),(R Z6994 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3739,(R Z5252 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5471 u27 27),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1657 u95 95) u128 128),Z6626,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨(R u120 Z2852 120),(R Z7255 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z4248⟩,⟨⟨(R u76 Z573 76),Z5763,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1923 u103 103),Z6764,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7527 u18 18) u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4583⟩,⟨⟨(R u71 Z746 71),Z6052,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2297,Z6878,Z2297,Z2297⟩,⟨Z3530,(R Z7745 u28 28),Z3530,Z3530⟩,(R Z4997 u100 100)⟩,⟨⟨Z1113,Z6340,Z1113,Z1113⟩,⟨Z2596,Z7071,Z2596,Z2596⟩,Z3801,(R (R (R Z5315 u27 27) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5358 u90 90) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u120 Z1212 120),(R Z6398 u18 18),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2661,Z7122,Z2661,Z2661⟩,Z3863⟩,⟨⟨(R u71 Z325 71),(R (R Z5608 u32 32) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u102 Z1743 102),Z6710,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2953 121),Z7325,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u76 Z594 76),Z5855,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u121 Z2117 121),(R Z6795 u18 18),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,Z7584,Z3328,Z3328⟩,Z4696⟩,⟨⟨(R u65 Z856 65),Z6138,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u62 Z2367 62),Z6904,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3642,Z7812,Z3642,Z3642⟩,(R (R Z5193 u27 27) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5393 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1377,Z6452,Z1377,Z1377⟩,⟨Z2694,Z7161,Z2694,Z2694⟩,Z3885⟩,⟨⟨(R u65 Z418 65),(R Z5639 u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1791,Z6729,Z1791,Z1791⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7413 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4364 u27 27)⟩,⟨⟨Z653,Z5970,Z653,Z653⟩,⟨Z2183,(R Z6819 u28 28),Z2183,Z2183⟩,⟨Z3413,Z7616,Z3413,Z3413⟩,(R Z4942 u90 90)⟩,⟨⟨Z969,Z6226,Z969,Z969⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6960,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,Z3708,(R Z5217 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5444 u27 27) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z6548 u28 28),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R Z2767 u118 118),(R Z7213 u18 18),(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z4107⟩,⟨⟨(R u76 Z479 76),(R Z5681 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1839 u40 40),Z6749,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7499 u18 18),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4494 u100 100)⟩,⟨⟨Z695,Z6016,Z695,Z695⟩,⟨Z2245,Z6856,Z2245,Z2245⟩,⟨Z3458,Z7705,Z3458,Z3458⟩,(R (R Z4979 u32 32) u100 100)⟩,⟨⟨(R Z1074 u93 93),Z6292,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2547 121),Z7014,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3759,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5479 u27 27) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u1 Z1666 1),Z6644,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u104 Z2910 104) 120),Z7270,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,(R (R Z4263 u32 32) u90 90)⟩,⟨⟨(R u76 Z578 76),Z5775,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u102 Z1957 102),Z6772,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7542 u18 18),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,(R Z4603 u107 107)⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),(R Z6064 u28 28),(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨Z2313,Z6883,Z2313,Z2313⟩,⟨Z3550,(R Z7750 u28 28),Z3550,Z3550⟩,Z5015⟩,⟨⟨(R Z1124 u118 118),(R Z6350 u18 18),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2611 u118 118),(R (R Z7085 u18 18) u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3809,(R (R Z5321 u27 27) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5374 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1235,(R Z6410 u28 28),Z1235,Z1235⟩,⟨Z2665,(R Z7130 u28 28),Z2665,Z2665⟩,Z3873⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z5613 u32 32),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u102 Z1756 102),Z6715,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2957 121),(R Z7355 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4330 u27 27)⟩,⟨⟨(R u76 Z598 76),Z5890,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z2131 u107 107),(R Z6802 u18 18),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3355,(R Z7593 u28 28),Z3355,Z3355⟩,Z4715⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6180 u18 18),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6922 u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3649,Z7821,Z3649,Z3649⟩,(R (R Z5199 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5406 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1391,Z6484,Z1391,Z1391⟩,⟨Z2719,Z7170,Z2719,Z2719⟩,(R Z4058 u90 90)⟩,⟨⟨(R u65 Z427 65),(R Z5648 u32 32),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6733,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7421,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4440 u32 32)⟩,⟨⟨Z663,Z5980,Z663,Z663⟩,⟨Z2188,Z6831,Z2188,Z2188⟩,⟨Z3425,Z7628,Z3425,Z3425⟩,(R Z4947 u90 90)⟩,⟨⟨(R u20 Z989 20),(R Z6240 u18 18),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R u48 (R Z2478 u40 40) 48) u64 64),Z6965,(R (R u48 (R Z2478 u40 40) 48) u64 64),(R (R u48 (R Z2478 u40 40) 48) u64 64)⟩,Z3715,(R Z5237 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5449 u27 27) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z6564 u28 28),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u62 Z2777 62),Z7223,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4196 u27 27)⟩,⟨⟨Z493,(R Z5696 u100 100),Z493,Z493⟩,⟨Z1871,(R Z6754 u28 28),Z1871,Z1871⟩,⟨Z3106,(R (R Z7512 u18 18) u28 28),Z3106,Z3106⟩,(R Z4507 u100 100)⟩,⟨⟨Z701,Z6028,Z701,Z701⟩,⟨(R u48 Z2253 48),Z6862,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3472,Z7715,Z3472,Z3472⟩,(R Z4985 u32 32)⟩,⟨⟨(R (R Z1098 u18 18) u30 30),Z6304,(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z2560,Z7031,Z2560,Z2560⟩,Z3764,Z5275⟩⟩,⟨⟨⟨Z247,(R Z5494 u27 27),Z247,Z247⟩,⟨(R u65 Z1694 65),Z6652,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7287,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,(R Z4275 u90 90)⟩,⟨⟨(R u76 Z582 76),Z5784,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6780,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u126 Z3206 126),(R Z7549 u18 18),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4626⟩,⟨⟨(R u76 Z796 76),Z6086,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z2320 u61 61),(R Z6887 u18 18),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3568,(R Z7755 u28 28),Z3568,Z3568⟩,(R Z5021 u107 107)⟩,⟨⟨(R Z1128 u118 118),(R Z6358 u18 18),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2620,(R Z7097 u28 28),Z2620,Z2620⟩,Z3830,(R (R (R Z5340 u32 32) u90 90) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25328 ok25328)
