import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s36132 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 882806692101259286) (lf 57349)) (node (lf 87045020344130017658339344) (lf 11543412780) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729259987013) (lf 1035953265466703956) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007267) (lf 1103509465208782916) (lf 2007267) (lf 2007267))) (node (node (lf 9740205138888510980100) (lf 1008908577555300359) (lf 8560172045895129923620) (lf 9740205138888510980100)) (node (lf 90068884532267570048622602) (lf 15033172052) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714439) (lf 134702523547656) (lf 16040714439) (lf 16040714439)) (node (lf 2105533) (lf 6051252706886319079432) (lf 2105533) (lf 2105533))) (node (node (lf 139273) (lf 5771788312) (lf 8560289157077627813956) (lf 139273)) (node (lf 3959857203) (lf 1035930175722176564) (lf 3959857203) (lf 3959857203)) (node (lf 139652943691934) (lf 134704671129620) (lf 139652943691934) (lf 139652943691934)) (node (lf 3408153) (lf 8559955859918876213260) (lf 3408153) (lf 3408153))) (node (node (lf 50031738724379) (lf 774704903854850076) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197695649) (lf 1144016568389943354) (lf 141300197695649) (lf 141300197695649)) (node (lf 127008828350631) (lf 1103509463061299236) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227975) (lf 828752501322055700) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597573) (lf 85770966892568) (lf 8560199059796312801302) (lf 1597573)) (node (lf 1008911880453079184) (lf 15033172020) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 119310502109321) (lf 136347495776342) (lf 119310502109321) (lf 119310502109321)) (node (lf 958549) (lf 138004280311912) (lf 958549) (lf 958549))) (node (node (lf 1663115) (lf 136348502523990) (lf 1044953871946678310) (lf 1663115)) (node (lf 1351106279510458380) (lf 16643981402) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 46734814781461) (lf 1044909888595886088) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153061709118619886) (lf 972868788104249352) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 3422740499) (lf 1144019866924613656) (lf 3422740499) (lf 3422740499)) (node (lf 12013854871) (lf 1026932871938015284) (lf 12013854871) (lf 12013854871)) (node (lf 1153045214430691488) (lf 138001058545686) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3178789) (lf 7305631306099873546252) (lf 3178789) (lf 3178789))) (node (node (lf 1286173) (lf 1144000075715215388) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 8486529200181396406336) (lf 15235326147) (lf 15235326147)) (node (lf 8121032805) (lf 1130514568285077542) (lf 8121032805) (lf 8121032805)) (node (lf 3473749) (lf 882806691967041556) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630585349) (lf 425995) (lf 828752502127362080) (lf 4630585349)) (node (lf 15235113123) (lf 139650460008506) (lf 15235113123) (lf 15235113123)) (node (lf 113263389532298) (lf 9371972933313251541088) (lf 113263389532298) (lf 113263389532298)) (node (lf 2039929) (lf 7305541231908302716936) (lf 2039929) (lf 2039929))) (node (node (lf 7526974222789667537028) (lf 85767544340504) (lf 891809487940730928) (lf 7526974222789667537028)) (node (lf 8707709976289488486540) (lf 864785690750517292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16644776136) (lf 1130500272888872972) (lf 16644776136) (lf 16644776136)) (node (lf 3260675) (lf 1044936277747367944) (lf 3260675) (lf 3260675))) (node (node (lf 29139004465171) (lf 139646433132568) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916399583387) (lf 123151745499188) (lf 103916399583387) (lf 103916399583387)) (node (lf 13134604255219359170628) (lf 137999044558874) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3178801) (lf 1071953477733056524) (lf 3178801) (lf 3178801))) (node (node (lf 103914654638221) (lf 918820091662532636) (lf 103914654638221) (lf 103914654638221)) (node (lf 112713432342723) (lf 109958277054536) (lf 112713432342723) (lf 112713432342723)) (node (lf 1630370142498668586) (lf 134702523875376) (lf 1630370142498668586) (lf 1630370142498668586)) (node (lf 3440993) (lf 999917874464931860) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221798021) (lf 15436144742) (lf 828753601907441700) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 123158724870216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990904631520952460) (lf 666607519493423112) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9445854496202495295672) (lf 8559955857719852957704) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1433739) (lf 704536) (lf 1044943977549987910) (lf 1433739)) (node (lf 1071953480082866342) (lf 94563772039212) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 53332690034719) (lf 1130491477332590612) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293453) (lf 130856380334088) (lf 3293453) (lf 3293453))) (node (node (lf 47830836387863) (lf 94568469331996) (lf 47830836387863) (lf 47830836387863)) (node (lf 69823350956063) (lf 9371810782835944980538) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892455) (lf 1130514567882424352) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 7305586274501646270484) (lf 3309887) (lf 3309887))) (node (node (lf 6375596059) (lf 1144000075715493916) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 9150611993433217990732) (lf 56630687899719) (lf 56630687899719)) (node (lf 974965) (lf 134705745166440) (lf 974965) (lf 974965)) (node (lf 3285391) (lf 6272631657866327261206) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548869) (lf 3473789) (lf 1044936278686892054) (lf 548869)) (node (lf 87046201075363972785569808) (lf 125355869110316) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 57729259986953) (lf 139646433312852) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023651) (lf 134704671539270) (lf 2023651) (lf 2023651))) (node (node (lf 900799099506311300) (lf 109960223178824) (lf 972870989140803622) (lf 900799099506311300)) (node (lf 102816082649251) (lf 16643981396) (lf 102816082649251) (lf 102816082649251)) (node (lf 647241) (lf 1103489669972656136) (lf 647241) (lf 647241)) (node (lf 1941725) (lf 7305631303900850290696) (lf 1941725) (lf 1941725))) (node (node (lf 9731940489) (lf 126450682724376) (lf 1044953874362597450) (lf 9731940489)) (node (lf 1466531) (lf 918839882200645684) (lf 1466531) (lf 1466531)) (node (lf 123710025212121) (lf 1130531059751780372) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195163) (lf 6272568601973985820684) (lf 3195163) (lf 3195163))) (node (node (lf 85232590831888008332066826) (lf 837755296490618908) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1153027620096901280) (lf 8265060184905422045248) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 135805189808295) (lf 1130496976098770982) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162443) (lf 828753600833699860) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597575) (lf 105562176487448) (lf 7231844337501482516506) (lf 1597575)) (node (lf 2885984291) (lf 16643981364) (lf 2885984291) (lf 2885984291)) (node (lf 972888033719779464) (lf 123152416637018) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8523817079) (lf 134706148212840) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000833945388945089052676) (lf 1117015860944044039) (lf 8560081977201117233194) (lf 81000833945388945089052676)) (node (lf 130304007577771) (lf 15033253984) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531287650685190164) (lf 666609718516678668) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17249067257) (lf 7305676339897124077576) (lf 17249067257) (lf 17249067257))) (node (node (lf 10134659219) (lf 1008916274136809496) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675349635222) (lf 6040485940) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6778806339) (lf 1130514567211335702) (lf 6778806339) (lf 6778806339)) (node (lf 3162407) (lf 972867688861040652) (lf 3162407) (lf 3162407))) (node (node (lf 18143888187405) (lf 837755298638151708) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 918844280918343752) (lf 14161633475) (lf 14161633475)) (node (lf 136904835916005) (lf 138004682555430) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408215) (lf 1044936278552674324) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483200005) (lf 12886007872) (lf 882806692772347936) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 12885606464) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5167996997) (lf 9371981942711529554020) (lf 5167996997) (lf 5167996997)) (node (lf 206716307144808) (lf 5534689829625983565832) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 253969) (lf 1026906483658555416) (lf 8560172052492199690288) (lf 253969)) (node (lf 3288719403) (lf 1144008871808237612) (lf 3288719403) (lf 3288719403)) (node (lf 52232909840411) (lf 1130514566540247052) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 7305793433487435923464) (lf 3514795) (lf 3514795))) (node (node (lf 46732801155093) (lf 139646433148952) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126003273486385306) (lf 139646433181748) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 13134604255219358924836) (lf 1130525562596212762) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3375413) (lf 1044936278015803404) (lf 3375413) (lf 3375413))) (node (node (lf 8117288054694580748428) (lf 9150503880653881835548) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 112713432342661) (lf 112155958083660) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906480301) (lf 1130512369932877872) (lf 15906480301) (lf 15906480301)) (node (lf 3391845) (lf 5903651740395191353366) (lf 3391845) (lf 3391845)))) (node (node (node (lf 188423) (lf 1138794) (lf 972870989006585892) (lf 188423)) (node (lf 11745419427) (lf 136352864600136) (lf 11745419427) (lf 11745419427)) (node (lf 1062970472097415308) (lf 1103464381204840456) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1007707) (lf 6493929528659879837704) (lf 1007707) (lf 1007707))) (node (node (lf 1695879) (lf 15435874328) (lf 127557845844072) (lf 1695879)) (node (lf 4362477613) (lf 1026915279752085548) (lf 4362477613) (lf 4362477613)) (node (lf 69825364451415) (lf 1130496974890811412) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 5903624713299868942348) (lf 3244303) (lf 3244303))) (node (node (lf 10256777031044749778950) (lf 109961632350236) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 11732696719620923834398) (lf 918836585679126586) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 13208400238713586335814) (lf 138004682506272) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3440961) (lf 7231817312605183361044) (lf 3440961) (lf 3440961))) (node (node (lf 10805829787) (lf 85769021243420) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768226848774) (lf 6040502356) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974947) (lf 16846274744) (lf 974947) (lf 974947)) (node (lf 3359091) (lf 828753600967917590) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 1044917583901868054) (lf 286739)) (node (lf 106113677893777) (lf 139649520484396) (lf 106113677893777) (lf 106113677893777)) (node (lf 7047028745) (lf 7114276950) (lf 7047028745) (lf 7047028745)) (node (lf 2056403) (lf 1130531063107223622) (lf 2056403) (lf 2056403))) (node (node (lf 109960827576452) (lf 112159246434380) (lf 891813892429758502) (lf 109960827576452)) (node (lf 837764100167843978) (lf 15435874390) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 794697) (lf 1103492968507588616) (lf 794697) (lf 794697)) (node (lf 2089087) (lf 6272631650169745866760) (lf 2089087) (lf 2089087))) (node (node (lf 11879456905) (lf 102260219002904) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461703204) (lf 1144019866924613684) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 141302345490593) (lf 1103469879702585366) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326235) (lf 7453160222693544607756) (lf 3326235) (lf 3326235))) (node (node (lf 102815008792731) (lf 85767544537116) (lf 102815008792731) (lf 102815008792731)) (node (lf 1597507) (lf 1026926274868363328) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 134702523793446) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178833) (lf 6494019607249497178132) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335443) (lf 123154362794008) (lf 972867689800564762) (lf 1335443)) (node (lf 11208532131) (lf 112162668904506) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1117018059967332442) (lf 1663051) (lf 1663051)) (node (lf 8523800663) (lf 5903588682303826657288) (lf 8523800663) (lf 8523800663))) (node (node (lf 95118293082253) (lf 1144050653854679160) (lf 972888581595545642) (lf 95118293082253)) (node (lf 97318390243469) (lf 136354743648356) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 1130485979237498892) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018049) (lf 828759097586614280) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403111059) (lf 1008918473160097816) (lf 10403111059) (lf 10403111059)) (node (lf 16644571321) (lf 136347495596084) (lf 16644571321) (lf 16644571321)) (node (lf 15504023779) (lf 1130531059885998102) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 7305676342096147333132) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397517) (lf 864776896402423836) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734143692867) (lf 1026930672914825288) (lf 46734143692867) (lf 46734143692867)) (node (lf 1117020816129425608) (lf 138000118300714) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440987) (lf 7453367392674450538516) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000343173) (lf 13690830855) (lf 8560172043696106668064) (lf 10000343173)) (node (lf 94569074278532) (lf 126456722931776) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495237412451287052) (lf 9372063008604333998182) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136905775325369) (lf 6124985639985762959368) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 647215) (lf 1144000075715018776) (lf 130856380661808) (lf 647215)) (node (lf 4228243499) (lf 837764094328520748) (lf 4228243499) (lf 4228243499)) (node (lf 12765696389844702937114) (lf 134706147459084) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227913) (lf 8560172030501967134728) (lf 3227913) (lf 3227913))) (node (node (lf 83418980732527781374738436) (lf 139646433181720) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685107373) (lf 1117018059967332404) (lf 12685107373) (lf 12685107373)) (node (lf 130307766132901) (lf 1130493677161185312) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506485) (lf 8560181039900245147660) (lf 3506485) (lf 3506485))) (node (node (lf 8117414157133615890572) (lf 1035913683047972892) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 918844288368394372) (lf 1144026463994544204) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 139654017630414) (lf 1130525564072607792) (lf 139654017630414) (lf 139654017630414)) (node (lf 3359079) (lf 6125039690877872898070) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1237127) (lf 1008900883859898412) (lf 7305703376888051138596) (lf 1237127)) (node (lf 1400875) (lf 123158993305676) (lf 1400875) (lf 1400875)) (node (lf 778319) (lf 1130491476527284232) (lf 778319) (lf 778319)) (node (lf 25502367860) (lf 972859992011096072) (lf 25502367860) (lf 25502367860))) (node (node (lf 7600842271574581133446) (lf 94561490010136) (lf 118760543928382) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 9150593961442522431532) (lf 106114751766673) (lf 106114751766673)) (node (lf 105785658228184424395685918) (lf 101165002874900) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178773) (lf 6493920523659648335884) (lf 3178773) (lf 3178773))) (node (node (lf 18143619768341) (lf 10469720092) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926223028272) (lf 1116994970223018042) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643239) (lf 134702523777060) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359043) (lf 6125039689778361270292) (lf 3359043) (lf 3359043))) (node (node (lf 14966579355) (lf 1008892085552283676) (lf 14966579355) (lf 14966579355)) (node (lf 127007486173379) (lf 7114244180) (lf 127007486173379) (lf 127007486173379)) (node (lf 1007699) (lf 138003608223806) (lf 1007699) (lf 1007699)) (node (lf 3408249) (lf 7305676347593705472022) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1106053) (lf 9059893259) (lf 7453376400973216923670) (lf 1106053)) (node (lf 864779649745649808) (lf 13690830900) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 128107668906183) (lf 125351439925334) (lf 128107668906183) (lf 128107668906183)) (node (lf 1728691) (lf 1103509465611436106) (lf 1728691) (lf 1728691))) (node (node (lf 614411) (lf 9060434006) (lf 1044936279760633894) (lf 614411)) (node (lf 26941055131661) (lf 15033172058) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 138003205914632) (lf 5839167571) (lf 5839167571)) (node (lf 14093884496544902398014) (lf 972867688592605192) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1543675923) (lf 105559156588568) (lf 1543675923) (lf 1543675923)) (node (lf 12416606359) (lf 1026930672914726964) (lf 12416606359) (lf 12416606359)) (node (lf 1013431976714764448) (lf 1130494776001740822) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178785) (lf 7305604284502109274124) (lf 3178785) (lf 3178785))) (node (node (lf 711654513434574986) (lf 1026906483658752028) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 97322144410151951708749891) (lf 8486511185782886891584) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7047274597) (lf 1103489671985922086) (lf 7047274597) (lf 7047274597)) (node (lf 3342673) (lf 828759098391920660) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1089541) (lf 85770967351324) (lf 1044936278955327514) (lf 1089541)) (node (lf 11476983971) (lf 123157785346106) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1144050653250650202) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2040055) (lf 6493884492663606050824) (lf 2040055) (lf 2040055))) (node (node (lf 112710479093893) (lf 837755296490422296) (lf 909828291610361904) (lf 112710479093893)) (node (lf 130303739076749) (lf 139653412798566) (lf 130303739076749) (lf 130303739076749)) (node (lf 136904298930377) (lf 1130493675819008012) (lf 136904298930377) (lf 136904298930377)) (node (lf 3187075) (lf 882806691161735176) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 125351037141016) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 125351037157428) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007331) (lf 1130494776270176282) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 828759097855049740) (lf 3309867) (lf 3309867))) (node (node (lf 103914386186381) (lf 900805693153017884) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042054213) (lf 1026930672914841672) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355080077512) (lf 1130525563669954602) (lf 136355080077512) (lf 136355080077512)) (node (lf 3318163) (lf 8191246162823429537812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 1138774) (lf 999917875270238240) (lf 11074117765)) (node (lf 1026915284114751620) (lf 112163608428616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871693) (lf 16845283390) (lf 130305886871693) (lf 130305886871693)) (node (lf 9445854497302812360920) (lf 7305577260705321746440) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1302673) (lf 12885426200) (lf 1044942878038360132) (lf 1302673)) (node (lf 16040468655) (lf 864785693569187884) (lf 16040468655) (lf 16040468655)) (node (lf 14832738461) (lf 1103466581033435156) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 972888579313844232) (lf 3178765) (lf 3178765))) (node (node (lf 10000416900) (lf 1035953265466703896) (lf 10000416900) (lf 10000416900)) (node (lf 12684992669) (lf 139646433312820) (lf 12684992669) (lf 12684992669)) (node (lf 9003074085041039229092) (lf 134702523744288) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522875) (lf 1071984264059093004) (lf 3522875) (lf 3522875))) (node (node (lf 4228128799) (lf 85767947468828) (lf 4228128799) (lf 4228128799)) (node (lf 1026932878649892996) (lf 1117004865827717196) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1144045712428351662) (lf 16845832254) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3391851) (lf 7231844335302459260950) (lf 3391851) (lf 3391851)))) (node (node (node (lf 40133852209157) (lf 136348502523956) (lf 118759605174308) (lf 40133852209157)) (node (lf 32438747488291) (lf 136353133035596) (lf 32438747488291) (lf 32438747488291)) (node (lf 13893198023) (lf 1130494775062216712) (lf 13893198023) (lf 13893198023)) (node (lf 2056381) (lf 7231817306008113594376) (lf 2056381) (lf 2056381))) (node (node (lf 3288473613) (lf 1008900880973791256) (lf 8560181070686570725444) (lf 3288473613)) (node (lf 864788446912544912) (lf 918836583665713204) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123160269275294) (lf 1130511268542185492) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227927) (lf 7305577262904345001996) (lf 3227927) (lf 3227927))) (node (node (lf 1261025489527685140) (lf 139648446742556) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115557171361) (lf 1008908577555562554) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805324288167) (lf 1130512369127571492) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293509) (lf 972865490374623252) (lf 3293509) (lf 3293509))) (node (node (lf 53328528777241) (lf 102266124582956) (lf 53328528777241) (lf 53328528777241)) (node (lf 1035941177416278150) (lf 7114276948) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 679987) (lf 1130512371275055172) (lf 679987) (lf 679987)) (node (lf 3506553) (lf 828759098526138390) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 90117) (lf 3391869) (lf 891813891356016662) (lf 90117)) (node (lf 87046200935750735069642768) (lf 11543429164) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 40136939708425) (lf 125351439925332) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007251) (lf 134706147917892) (lf 2007251) (lf 2007251))) (node (node (lf 9740205143286557491204) (lf 102263910383674) (lf 972886382169604132) (lf 9740205143286557491204)) (node (lf 90068884532267569981440010) (lf 15301640276) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 101164197568520) (lf 16040845519) (lf 16040845519)) (node (lf 2007277) (lf 6125039683181291503624) (lf 2007277) (lf 2007277))) (node (node (lf 3288604689) (lf 6040223768) (lf 972888583474593862) (lf 3288604689)) (node (lf 3557187619) (lf 102261695397940) (lf 3557187619) (lf 3557187619)) (node (lf 1843297) (lf 118757188919316) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 1071938084570038284) (lf 3424537) (lf 3424537))) (node (node (lf 50031738740763) (lf 8486276978811053899804) (lf 50031738740763) (lf 50031738740763)) (node (lf 141300197630113) (lf 9150611983537613340730) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805726941383) (lf 134706147655716) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260743) (lf 7305649324896429572116) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138823) (lf 1105944) (lf 999917874599149590) (lf 1138823)) (node (lf 1008911880453062800) (lf 15301640244) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 128106595131529) (lf 139646433312854) (lf 128106595131529) (lf 128106595131529)) (node (lf 958517) (lf 16443621592) (lf 958517) (lf 958517))) (node (node (lf 1155085) (lf 139647037456470) (lf 828759099868315690) (lf 1155085)) (node (lf 1351106279510409228) (lf 17046683738) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1531287650685304900) (lf 1130531058946473992) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1153061709118619870) (lf 8560036922513145774088) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 5570224147) (lf 918844280247222296) (lf 5570224147) (lf 5570224147)) (node (lf 101167016493206) (lf 1117004865827602484) (lf 101167016493206) (lf 101167016493206)) (node (lf 1859683) (lf 137998776123414) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 972865489837752332) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236565) (lf 7527109337371195686940) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 9371972915721065496640) (lf 13624729795) (lf 13624729795)) (node (lf 7047258185) (lf 1130525563401519142) (lf 7047258185) (lf 7047258185)) (node (lf 3490133) (lf 891813891221798932) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409392645) (lf 1138740) (lf 828753601639006240) (lf 1409392645)) (node (lf 1351717) (lf 109964048269376) (lf 1351717) (lf 1351717)) (node (lf 112163810721930) (lf 9150621011627589025888) (lf 112163810721930) (lf 112163810721930)) (node (lf 1693419988264583272) (lf 7453115184498247565320) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7527046280383705464964) (lf 85767678558232) (lf 118759067467824) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 94563637559340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136354476007624) (lf 137998105034764) (lf 136354476007624) (lf 136354476007624)) (node (lf 3318163) (lf 130854232850440) (lf 3318163) (lf 3318163))) (node (node (lf 29139004497941) (lf 6040502296) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816351084699) (lf 126450683035700) (lf 102816351084699) (lf 102816351084699)) (node (lf 13134604255219359170596) (lf 1130511268944838682) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3244337) (lf 882806691430170636) (lf 3244337) (lf 3244337))) (node (node (lf 121506840682637) (lf 918820091930968092) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907571876035) (lf 1117002666804461640) (lf 125907571876035) (lf 125907571876035)) (node (lf 13355992207350703931434) (lf 138001058758704) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3490145) (lf 1044953870738718740) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7231862348606289805445) (lf 15436177510) (lf 6494019616045590200356) (lf 7231862348606289805445)) (node (lf 1324114368157466630) (lf 125357748158536) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1062962225558880396) (lf 1103463281693196296) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056315) (lf 1071938084301602824) (lf 2056315) (lf 2056315))) (node (node (lf 1695883) (lf 737304) (lf 130855172767814) (lf 1695883)) (node (lf 1450033) (lf 1116987273641623596) (lf 1450033) (lf 1450033)) (node (lf 69825498701911) (lf 1103472078591655956) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326221) (lf 8560289124092278980616) (lf 3326221) (lf 3326221))) (node (node (lf 10256524826167014998022) (lf 10469408796) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823216705583) (lf 900822186095870010) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273252903) (lf 134704671227936) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 972859992816402452) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 1008892084881145884) (lf 4228112407) (lf 4228112407)) (node (lf 56630687883331) (lf 1117004865827848268) (lf 56630687883331) (lf 56630687883331)) (node (lf 958563) (lf 138004280049768) (lf 958563) (lf 958563)) (node (lf 3408241) (lf 6493992586751244533782) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 155659) (lf 3506557) (lf 130854232965142) (lf 155659)) (node (lf 106113677910173) (lf 126455380754476) (lf 106113677910173) (lf 106113677910173)) (node (lf 7047028805) (lf 1144050653250650196) (lf 7047028805) (lf 7047028805)) (node (lf 2023635) (lf 118760544362566) (lf 2023635) (lf 2023635))) (node (node (lf 900799099506311300) (lf 1026930675263766600) (lf 828759099599880230) (lf 900799099506311300)) (node (lf 6862972516324592599178) (lf 17046683732) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 794703) (lf 1130511267736879112) (lf 794703) (lf 794703)) (node (lf 1941693) (lf 972865489569316872) (lf 1941693) (lf 1941693))) (node (node (lf 10805715085) (lf 7113965592) (lf 1044957173837004894) (lf 10805715085)) (node (lf 1466515) (lf 105558753935412) (lf 1466515) (lf 1466515)) (node (lf 123710025212065) (lf 134706147524628) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244315) (lf 6493929530858903093260) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897477251082) (lf 864776894657495068) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1153027620096835744) (lf 105559156768832) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 9076870068535266394310) (lf 1103478676869480486) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195211) (lf 7305658332095684329492) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 112159246352408) (lf 7305631313796454940698) (lf 1204363)) (node (lf 2886000675) (lf 17046683700) (lf 2886000675) (lf 2886000675)) (node (lf 1044945627757707400) (lf 1117015860944044122) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8121147495) (lf 138004683096168) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000834017446539126980612) (lf 1144037459715145824) (lf 1044936280029069354) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 139653010145376) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641470535) (lf 1103463281961631756) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249067233) (lf 972870987127537672) (lf 17249067233) (lf 17249067233))) (node (node (lf 10403094675) (lf 1026930672914726936) (lf 10403094675) (lf 10403094675)) (node (lf 135252279607446) (lf 125351037141044) (lf 135252279607446) (lf 135252279607446)) (node (lf 7181492323) (lf 134704671146006) (lf 7181492323) (lf 7181492323)) (node (lf 3211559) (lf 8560027917512914272268) (lf 3211559) (lf 3211559))) (node (node (lf 1279039888305635348) (lf 837755299711893532) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235375299) (lf 9150503904843137646664) (lf 15235375299) (lf 15235375299)) (node (lf 128108608659657) (lf 1103478677137915946) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490135) (lf 130854232948756) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630683653) (lf 12886040640) (lf 891813892027105312) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 12885639232) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5167996941) (lf 1117018059967381604) (lf 5167996941) (lf 5167996941)) (node (lf 141303956300009) (lf 5682263782215928414216) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 647185) (lf 1035913683047514136) (lf 972886382974910512) (lf 647185)) (node (lf 3288719399) (lf 7084387488397454164012) (lf 3288719399) (lf 3288719399)) (node (lf 50033349713947) (lf 1130525561656688652) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 7453367386077380771848) (lf 3383707) (lf 3383707))) (node (node (lf 29139004465157) (lf 123151745499160) (lf 29139004465157) (lf 29139004465157)) (node (lf 9224218816401005428890) (lf 1117015860944044084) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108474425541) (lf 1130531060154433562) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391797) (lf 7305793435686459179020) (lf 3391797) (lf 3391797))) (node (node (lf 8117414157133615939732) (lf 85767679016988) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907571875973) (lf 1008918473160163404) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307430383788) (lf 1130514568956166192) (lf 130307430383788) (lf 130307430383788)) (node (lf 3424613) (lf 6493947550754970746902) (lf 3424613) (lf 3424613)))) (node (node (node (lf 319495) (lf 16644104312) (lf 8560054952304818077732) (lf 319495)) (node (lf 15503515811) (lf 139651399532616) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 1130485978969063432) (lf 1695823) (lf 1695823)) (node (lf 1007675) (lf 828744803935240200) (lf 1007675) (lf 1007675))) (node (node (lf 1433759) (lf 868376) (lf 15973679288) (lf 1433759)) (node (lf 4362477585) (lf 94565114265644) (lf 4362477585) (lf 4362477585)) (node (lf 69825364418639) (lf 1103478675661520916) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260687) (lf 6051198665889813790732) (lf 3260687) (lf 3260687))) (node (node (lf 10256777031044682629126) (lf 112160655638556) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732696719070832476190) (lf 9371864826031473524794) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 13208400238713586335782) (lf 1103473179177041956) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3473729) (lf 7305604288900155785236) (lf 3473729) (lf 3473729))) (node (node (lf 10805829783) (lf 1144000075715526684) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 123151745466452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974931) (lf 138001863180350) (lf 974931) (lf 974931)) (node (lf 3473779) (lf 7305658333195195957270) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548883) (lf 3408255) (lf 7305793441184017317910) (lf 548883)) (node (lf 123705863938193) (lf 12482723892) (lf 123705863938193) (lf 123705863938193)) (node (lf 119310502125765) (lf 136347495645270) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056371) (lf 134706147934278) (lf 2056371) (lf 2056371))) (node (node (lf 106507) (lf 9060401236) (lf 909828290939273254) (lf 106507)) (node (lf 837765199679471754) (lf 868438) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 598033) (lf 1130514566271811592) (lf 598033) (lf 598033)) (node (lf 69826975096895) (lf 6493992579054663139336) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 11879587985) (lf 102261695397912) (lf 11879587985) (lf 11879587985)) (node (lf 1387172460461703188) (lf 918844280247222324) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123709890961569) (lf 1130491477466808342) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440925) (lf 8559964867118130970636) (lf 3440925) (lf 3440925))) (node (node (lf 102814874558611) (lf 85767678754844) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 105560230543424) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266164902) (lf 101166210834470) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211601) (lf 7305676346494193844244) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 136348502523928) (lf 828753601236353050) (lf 1597587)) (node (lf 11476967587) (lf 12482936890) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 1144039658134208602) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986798679) (lf 6051162634893771505672) (lf 7986798679) (lf 7986798679))) (node (node (lf 112710479126669) (lf 10469212184) (lf 1044953872215113770) (lf 112710479126669)) (node (lf 130304007577765) (lf 139653278580836) (lf 130304007577765) (lf 130304007577765)) (node (lf 65426780905495) (lf 1130488178260787212) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248821441) (lf 7305703361494888349704) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013723795) (lf 5772050456) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 139646433132596) (lf 1531963) (lf 1531963)) (node (lf 15369789635) (lf 138004682424342) (lf 15369789635) (lf 15369789635)) (node (lf 3326247) (lf 7453250294686092181516) (lf 3326247) (lf 3326247))) (node (node (lf 103914654638235) (lf 8412580074508629049372) (lf 103914654638235) (lf 103914654638235)) (node (lf 55530505150531) (lf 1117002666804412488) (lf 55530505150531) (lf 55530505150531)) (node (lf 136355080093924) (lf 1130511270018580522) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473755) (lf 972885281584218132) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074084997) (lf 1106004) (lf 972886381901168672) (lf 11074084997)) (node (lf 125355869642914) (lf 12885770304) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886871749) (lf 1144050653250650218) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303956185273) (lf 828743704423596040) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 81605370723245044590002182) (lf 11543085080) (lf 127555697705022) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 837764094731173932) (lf 4228243495) (lf 4228243495)) (node (lf 12765696388194831515674) (lf 138004682342412) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260681) (lf 972886380290555912) (lf 3260681) (lf 3260681))) (node (node (lf 85771907383428) (lf 1026943867054456856) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685107357) (lf 1144039658134208564) (lf 12685107357) (lf 12685107357)) (node (lf 128108474179749) (lf 1130494776672829472) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522869) (lf 1071965572361142284) (lf 3522869) (lf 3522869))) (node (node (lf 1302559) (lf 85769021194268) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 1117004865827684428) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139654017630382) (lf 1103509463866605616) (lf 139654017630382) (lf 139654017630382)) (node (lf 3457383) (lf 6272613643467817746454) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 109960223064116) (lf 972874287541518372) (lf 1368199)) (node (lf 58827026571307) (lf 125358016593996) (lf 58827026571307) (lf 58827026571307)) (node (lf 5302214727) (lf 1103472077786349576) (lf 5302214727) (lf 5302214727)) (node (lf 2105595) (lf 8559964864919107715080) (lf 2105595) (lf 2105595))) (node (node (lf 1187857) (lf 864785690750451736) (lf 1044943972181000254) (lf 1187857)) (node (lf 864788446912544912) (lf 1116987273641803820) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 140202833862863) (lf 138001058529300) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227925) (lf 828743704692031500) (lf 3227925) (lf 3227925))) (node (node (lf 13745439023113) (lf 123155772080156) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028256) (lf 1144016568389894202) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777095) (lf 137999715647524) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178821) (lf 828750302298767380) (lf 3178821) (lf 3178821))) (node (node (lf 14966579351) (lf 9371954881531346681884) (lf 14966579351) (lf 14966579351)) (node (lf 927851487757353094) (lf 136347495612500) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1007667) (lf 134705744511038) (lf 1007667) (lf 1007667)) (node (lf 3424633) (lf 972870988067061782) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138821) (lf 1105931) (lf 972886381230080022) (lf 1138821)) (node (lf 1008894837821505680) (lf 688180) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 119310502125705) (lf 1117018059967332438) (lf 119310502125705) (lf 119310502125705)) (node (lf 9224480056518695862450) (lf 134706147967050) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1155211) (lf 123154362794070) (lf 130854233096230) (lf 1155211)) (node (lf 24741897609229) (lf 15301640282) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 1130525561388253192) (lf 6107603027) (lf 6107603027)) (node (lf 141304358887647) (lf 8560027915313891016712) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1812111379) (lf 1008911876090232856) (lf 1812111379) (lf 1812111379)) (node (lf 12416508055) (lf 1117002666804314164) (lf 12416508055) (lf 12416508055)) (node (lf 9445746397716005191840) (lf 1130496975025029142) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211553) (lf 972862191302819852) (lf 3211553) (lf 3211553))) (node (node (lf 837756402579759242) (lf 1035913683047710748) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 13356277955) (lf 1008911876761583680) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 1103490771497566246) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375445) (lf 972874286467776532) (lf 3375445) (lf 3375445)))) (node (node (node (lf 872488965) (lf 85770967367708) (lf 8560172040397571784730) (lf 872488965)) (node (lf 12013854883) (lf 125356808634426) (lf 12013854883) (lf 12013854883)) (node (lf 113813212455107) (lf 8486529217773582450784) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114783975) (lf 828739306377019400) (lf 17114783975) (lf 17114783975))) (node (node (lf 112711552835717) (lf 864776894657298456) (lf 118759605272624) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 16643981418) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 136354476007624) (lf 1130494775330652172) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195139) (lf 891813890416492552) (lf 3195139) (lf 3195139))) (node (node (lf 7748434236364146507923) (lf 126450682986520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 126450683002932) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1035953273856082082) (lf 1130496975293464602) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440941) (lf 7305703363693911605260) (lf 3440941) (lf 3440941))) (node (node (lf 88521223348365) (lf 900805693421453340) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 109958277021768) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830516477995) (lf 1103509463463952426) (lf 58830516477995) (lf 58830516477995)) (node (lf 3342687) (lf 8560181044298291658772) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221601413) (lf 15033491552) (lf 1044953871544025120) (lf 13221601413)) (node (lf 125355869642884) (lf 13422461000) (lf 125355869642884) (lf 125355869642884)) (node (lf 121509793800333) (lf 138001997799494) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445854497302812360888) (lf 7453151213295266594824) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1433745) (lf 13422362648) (lf 130855038550084) (lf 1433745)) (node (lf 11745452199) (lf 9371810775139363586092) (lf 11745452199) (lf 11745452199)) (node (lf 1826911) (lf 1130488178797658132) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 8560199052099731406856) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 1144039658134208536) (lf 85771907383428) (lf 85771907383428)) (node (lf 864795044787617948) (lf 1144050653250650164) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9003056068993060733092) (lf 101165808181280) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211583) (lf 5903633724897170210836) (lf 3211583) (lf 3211583))) (node (node (lf 6375612447) (lf 1008892084881113116) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 1008918473831350348) (lf 1630279) (lf 1630279)) (node (lf 1144045712428351662) (lf 14497022069) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3441003) (lf 7305631311597431685142) (lf 3441003) (lf 3441003)))) (node (node (node (lf 40133852274697) (lf 139647037456436) (lf 1044936279626416164) (lf 40133852274697)) (node (lf 58827831894059) (lf 139651667968076) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 1130496974085505032) (lf 14966972619) (lf 14966972619)) (node (lf 2105589) (lf 7305604282303086018568) (lf 2105589) (lf 2105589))) (node (node (lf 139277) (lf 102258474123288) (lf 8560199085085080240196) (lf 139277)) (node (lf 105564995960976) (lf 102260219002932) (lf 105564995960976) (lf 105564995960976)) (node (lf 139653010940062) (lf 1103490770289606676) (lf 139653010940062) (lf 139653010940062)) (node (lf 3277079) (lf 7453151215494289850380) (lf 3277079) (lf 3277079))) (node (node (lf 1261025489527685128) (lf 774704901304713244) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 106115557105825) (lf 1026922976333479994) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608413863) (lf 1130514568150859812) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342661) (lf 8560009907512451268628) (lf 3342661) (lf 3342661))) (node (node (lf 53330676293661) (lf 105564659515436) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177349128326) (lf 136347495645268) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 111830139851395718072385586) (lf 1130514570298343492) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3539321) (lf 7305703369191469744150) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 118759605059606) (lf 155653)) (node (lf 87046201075363972919820304) (lf 11543461932) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7047028807) (lf 1117018059967332436) (lf 7047028807) (lf 7047028807)) (node (lf 2007219) (lf 138004682801220) (lf 2007219) (lf 2007219))) (node (node (lf 9740205143287027277830) (lf 900825483422728203) (lf 8560181053094384680996) (lf 9740205143287027277830)) (node (lf 102816082665643) (lf 15435874388) (lf 102816082665643) (lf 102816082665643)) (node (lf 1071978770998051014) (lf 138001058430984) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007261) (lf 828750301493461000) (lf 2007261) (lf 2007261))) (node (node (lf 270353) (lf 123151745187864) (lf 1044953874094161990) (lf 270353)) (node (lf 3557187603) (lf 1116994970222805044) (lf 3557187603) (lf 3557187603)) (node (lf 6510338081) (lf 1130525562193559572) (lf 6510338081) (lf 6510338081)) (node (lf 3490073) (lf 5903633720499123699724) (lf 3490073) (lf 3490073))) (node (node (lf 50031738707987) (lf 774704904928591900) (lf 50031738707987) (lf 50031738707987)) (node (lf 869298094524989600) (lf 1144016568390074426) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 135805726941351) (lf 138004682539044) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293511) (lf 972867689397911572) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204359) (lf 1138712) (lf 1044953870872936470) (lf 1204359)) (node (lf 1335331) (lf 15435874356) (lf 1335331) (lf 1335331)) (node (lf 128107668906121) (lf 1144050653250650198) (lf 128107668906121) (lf 128107668906121)) (node (lf 2040053) (lf 16846274776) (lf 2040053) (lf 2040053))) (node (node (lf 42334217805837) (lf 136347495645191) (lf 7305703380186586021930) (lf 42334217805837)) (node (lf 97318390292645) (lf 125359358771296) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531287650685304852) (lf 134706147426312) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1153061709118554334) (lf 6494019600652427411464) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 3422773267) (lf 109956800512024) (lf 3422773267) (lf 3422773267)) (node (lf 135252279705766) (lf 1144026463994478644) (lf 135252279705766) (lf 135252279705766)) (node (lf 6913040483) (lf 1103490770423824406) (lf 6913040483) (lf 6913040483)) (node (lf 3227941) (lf 828752500785184780) (lf 3227941) (lf 3227941))) (node (node (lf 18143888236557) (lf 837755298235498524) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 9372062987713613070400) (lf 14161600707) (lf 14161600707)) (node (lf 8121032777) (lf 1103509463195516966) (lf 8121032777) (lf 8121032777)) (node (lf 3539285) (lf 118759605043220) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483134469) (lf 12482723847) (lf 1071950180540301344) (lf 2483134469)) (node (lf 55528894275619) (lf 112163071557696) (lf 55528894275619) (lf 55528894275619)) (node (lf 113263322349706) (lf 1117015860944126048) (lf 113263322349706) (lf 113263322349706)) (node (lf 1693419988264583272) (lf 972854494452875272) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7527046286980976582794) (lf 85767946993688) (lf 7305793455477668479024) (lf 7527046286980976582794)) (node (lf 8707709976289488437388) (lf 94563771777068) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 136354476007624) (lf 1103490769752735756) (lf 136354476007624) (lf 136354476007624)) (node (lf 3350935) (lf 891787497708175368) (lf 3350935) (lf 3350935))) (node (node (lf 46731190542357) (lf 123151745466392) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126003273486450858) (lf 7114276916) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 107598678058756990325784612) (lf 1130512368456482842) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260721) (lf 909828289194442764) (lf 3260721) (lf 3260721))) (node (node (lf 103914386137229) (lf 8412634117704157593628) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840311491) (lf 9150593976835685220424) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676941) (lf 138000520953904) (lf 15906676941) (lf 15906676941)) (node (lf 3514795) (lf 130856380432404) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 1106026) (lf 828755800930730020) (lf 1105927)) (node (lf 1324114368627269638) (lf 126457259802696) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1062970472097464460) (lf 666607519896076296) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1040507) (lf 6051207670890045292552) (lf 1040507) (lf 1040507))) (node (node (lf 1302663) (lf 15033171992) (lf 1044946176573243466) (lf 1302663)) (node (lf 35737416622125) (lf 1144008871808499756) (lf 35737416622125) (lf 35737416622125)) (node (lf 69825498701903) (lf 1103473178103300116) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162383) (lf 5534689831825006821388) (lf 3162383) (lf 3162383))) (node (node (lf 84023517438318590189256710) (lf 102265050841116) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732417495893935505438) (lf 918836584202731578) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 56631493189671) (lf 1130525562998865952) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375425) (lf 8559964871516177481748) (lf 3375425) (lf 3375425))) (node (node (lf 6375596055) (lf 1026906483659063324) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 1144026463994724428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 958547) (lf 15973417077) (lf 958547) (lf 958547)) (node (lf 3457393) (lf 828752501456273430) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286731) (lf 3539325) (lf 891795194289569814) (lf 286731)) (node (lf 123705863954589) (lf 11543593004) (lf 123705863954589) (lf 123705863954589)) (node (lf 4899512329) (lf 125351037190230) (lf 4899512329) (lf 4899512329)) (node (lf 2023603) (lf 1130525565549002822) (lf 2023603) (lf 2023603))) (node (node (lf 109960357789828) (lf 109960223342664) (lf 101166210334758) (lf 109960357789828)) (node (lf 783720904639398026) (lf 737366) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 630857) (lf 1103490769484300296) (lf 630857) (lf 630857)) (node (lf 1810621) (lf 8191075019440519381000) (lf 1810621) (lf 1810621))) (node (node (lf 11879456909) (lf 136347495333912) (lf 130856783642718) (lf 11879456909)) (node (lf 12550824099) (lf 105559156588596) (lf 12550824099) (lf 12550824099)) (node (lf 141302345490649) (lf 138004682407956) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277083) (lf 7231799293808627335180) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897410068490) (lf 900805692213329948) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1153027619828400288) (lf 1116998268757917760) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9076870068535266394278) (lf 1130500274633703462) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342667) (lf 972868788909555732) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335435) (lf 9060384792) (lf 972865490777276442) (lf 1335435)) (node (lf 3422871587) (lf 105565599039546) (lf 3422871587) (lf 3422871587)) (node (lf 1044953874296258696) (lf 1144037459110920282) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8121147479) (lf 5460866824533992112136) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000834017453136398098442) (lf 1117018060974129252) (lf 972885283060613162) (lf 81000834017453136398098442)) (node (lf 130303739125901) (lf 126459138850916) (lf 130303739125901) (lf 130303739125901)) (node (lf 47834326425623) (lf 666609718919331852) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249067201) (lf 8560054936911655288840) (lf 17249067201) (lf 17249067201))) (node (node (lf 12013707411) (lf 112155823800344) (lf 12013707411) (lf 12013707411)) (node (lf 135251876954262) (lf 126450682986548) (lf 135251876954262) (lf 135251876954262)) (node (lf 7181459523) (lf 1130525562327777302) (lf 7181459523) (lf 7181459523)) (node (lf 3227943) (lf 828753600296828940) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305586188) (lf 864776895999770652) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8338874188302428700867) (lf 109957203263560) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835915977) (lf 1130500274902138922) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359067) (lf 118757188419604) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630814725) (lf 13422878792) (lf 1044936279357980704) (lf 4630814725)) (node (lf 125905692565667) (lf 123158187999296) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 1144039658134257764) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905775456473) (lf 5903624711100845686792) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 385055) (lf 85769020735512) (lf 8560181059691454447664) (lf 385055)) (node (lf 4228259887) (lf 7379535393577343860780) (lf 4228259887) (lf 4228259887)) (node (lf 12765696389844703002698) (lf 1103509461450686476) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178761) (lf 972885280778911752) (lf 3178761) (lf 3178761))) (node (node (lf 46732801187861) (lf 7114276888) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126002723126591642) (lf 1144037459110920244) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 125909316706469) (lf 138004682457114) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424565) (lf 8560172032700990390284) (lf 3424565) (lf 3424565))) (node (node (lf 8117414157133615939724) (lf 85767947452444) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907840311429) (lf 1026932871938080844) (lf 125907840311429) (lf 125907840311429)) (node (lf 140203773452495) (lf 134704671359024) (lf 140203773452495) (lf 140203773452495)) (node (lf 3457381) (lf 7305604289999667413014) (lf 3457381) (lf 3457381)))) (node (node (node (lf 581639) (lf 17046757502) (lf 828759099465662500) (lf 581639)) (node (lf 15503581351) (lf 13690896460) (lf 15503581351) (lf 15503581351)) (node (lf 647243) (lf 1130488177992351752) (lf 647243) (lf 647243)) (node (lf 2089211) (lf 7231799291609604079624) (lf 2089211) (lf 2089211))) (node (node (lf 1695903) (lf 16643981336) (lf 130856783380574) (lf 1695903)) (node (lf 11215908654132681342992) (lf 1116987273641672748) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 105784551419033653416149022) (lf 792714906532446228) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 6124985642184786214924) (lf 3293455) (lf 3293455))) (node (node (lf 10671546515) (lf 10469670940) (lf 10671546515) (lf 10671546515)) (node (lf 1581121) (lf 102260353433658) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 1130496975964553252) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522881) (lf 972862191839690772) (lf 3522881) (lf 3522881))) (node (node (lf 14966595743) (lf 8412724189696705167388) (lf 14966595743) (lf 14966595743)) (node (lf 127007083520195) (lf 125351037157460) (lf 127007083520195) (lf 127007083520195)) (node (lf 974899) (lf 138001997414462) (lf 974899) (lf 974899)) (node (lf 3252619) (lf 972868789043773462) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 3506559) (lf 7453367393773962166294) (lf 548899)) (node (lf 123708011454621) (lf 12885426228) (lf 123708011454621) (lf 123708011454621)) (node (lf 128106595147973) (lf 1026943867054456918) (lf 128106595147973) (lf 128106595147973)) (node (lf 1859795) (lf 138004682817606) (lf 1859795) (lf 1859795))) (node (node (lf 221195) (lf 136348502523988) (lf 118759605190694) (lf 221195)) (node (lf 1417261) (lf 16643981398) (lf 1417261) (lf 1417261)) (node (lf 12396644405983100600336) (lf 134704671031304) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1720444884832141406) (lf 828752500516749320) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 792721505079361672) (lf 105558753935384) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1387172460461588500) (lf 109956934729780) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 141302345441441) (lf 1103472078725873686) (lf 141302345441441) (lf 141302345441441)) (node (lf 3490077) (lf 828747003226963980) (lf 3490077) (lf 3490077))) (node (node (lf 102815008776339) (lf 85767947190300) (lf 102815008776339) (lf 102815008776339)) (node (lf 5033730115) (lf 1116998268757950528) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 138001058676774) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 972870987932844052) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597603) (lf 139647037456408) (lf 972868789312208922) (lf 1597603)) (node (lf 12013838499) (lf 12482953274) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 136347495776346) (lf 58829979607107) (lf 58829979607107)) (node (lf 17114800375) (lf 6124949611188743929864) (lf 17114800375) (lf 17114800375))) (node (node (lf 112711552868493) (lf 774704900767711256) (lf 882806693846089776) (lf 112711552868493)) (node (lf 130304007577741) (lf 15435907174) (lf 130304007577741) (lf 130304007577741)) (node (lf 12618104422856248672326) (lf 1130491476795719692) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1157564758855778496) (lf 972874285662470152) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 14161207443) (lf 6040485912) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115755) (lf 6040502324) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789603) (lf 1130491477735243802) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 972870987395973132) (lf 3195179) (lf 3195179))) (node (node (lf 121506840682651) (lf 8486367050803601473564) (lf 121506840682651) (lf 121506840682651)) (node (lf 46734412161093) (lf 1144024264971288648) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108541542600) (lf 1130512369530224682) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490139) (lf 8560172037099036901396) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221568645) (lf 1138772) (lf 8560181050895361425440) (lf 13221568645)) (node (lf 1026915284114751620) (lf 136352327729216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 137997837049864) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303956054201) (lf 666607515802435592) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1187979) (lf 426008) (lf 891820490707484740) (lf 1187979)) (node (lf 11879702699) (lf 837764095804915756) (lf 11879702699) (lf 11879702699)) (node (lf 15101305037) (lf 1103464382010146836) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 8191246156226359771144) (lf 3293449) (lf 3293449))) (node (node (lf 85771907383428) (lf 1035951066443415576) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559213) (lf 1117019159478976564) (lf 12953559213) (lf 12953559213)) (node (lf 130307497435301) (lf 1130496975696117792) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359035) (lf 972888579582279692) (lf 3359035) (lf 3359035))) (node (node (lf 2214846491) (lf 1116978477548601372) (lf 2214846491) (lf 2214846491)) (node (lf 1026930679425286276) (lf 1144026463994560588) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407076245678) (lf 134706147754032) (lf 131407076245678) (lf 131407076245678)) (node (lf 3342697) (lf 828750302432985110) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1630343) (lf 9060384820) (lf 8560081973902582349860) (lf 1630343)) (node (lf 58826892337187) (lf 126457528238156) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989323) (lf 1130493675550572552) (lf 6375989323) (lf 6375989323)) (node (lf 2056429) (lf 5903651732698609958920) (lf 2056429) (lf 2056429))) (node (node (lf 1140957193) (lf 900814488306286616) (lf 127557845188670) (lf 1140957193)) (node (lf 105564995961004) (lf 1144008871808679980) (lf 105564995961004) (lf 105564995961004)) (node (lf 140202833862815) (lf 137998641905684) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162391) (lf 666609714825691148) (lf 3162391) (lf 3162391))) (node (node (lf 18143619768329) (lf 125354795368476) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926222913568) (lf 102260621885498) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777063) (lf 1103489671851704356) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195205) (lf 7231844334202947633172) (lf 3195205) (lf 3195205))) (node (node (lf 1318945) (lf 1144000075715657756) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 139646433149012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811091) (lf 16846274622) (lf 811091) (lf 811091)) (node (lf 3449251) (lf 8560054944608236683286) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 94567060045835) (lf 8191246163922941165590) (lf 1204357)) (node (lf 1008911880453079196) (lf 704564) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 128106595147913) (lf 1144039658134208598) (lf 128106595147913) (lf 128106595147913)) (node (lf 991349) (lf 138004682850378) (lf 991349) (lf 991349))) (node (node (lf 1269899) (lf 123151745466379) (lf 972886382303821862) (lf 1269899)) (node (lf 26941055082509) (lf 15435874394) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 1044909888193232904) (lf 6107619411) (lf 6107619411)) (node (lf 140204310388959) (lf 828753600028393480) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5570207763) (lf 1026926274868150296) (lf 5570207763) (lf 5570207763)) (node (lf 16577405095) (lf 112155823800372) (lf 16577405095) (lf 16577405095)) (node (lf 1153045214564941984) (lf 134702523662358) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244321) (lf 828750301761896460) (lf 3244321) (lf 3244321))) (node (node (lf 837755303000948874) (lf 85769020932124) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 13624713411) (lf 9150593972437638709312) (lf 13624713411) (lf 13624713411)) (node (lf 8121032807) (lf 1130512369261789222) (lf 8121032807) (lf 8121032807)) (node (lf 3391829) (lf 8560081965106489327636) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409359877) (lf 11543863340) (lf 999917874867585050) (lf 1409359877)) (node (lf 15235080355) (lf 12483117114) (lf 15235080355) (lf 15235080355)) (node (lf 927853687049044106) (lf 1026943867457142880) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2089207) (lf 630578718783406088) (lf 2089207) (lf 2089207))) (node (node (lf 112711552966797) (lf 900805692213133336) (lf 1044936280431722544) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 17046683754) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15034163400) (lf 1130496974353940492) (lf 15034163400) (lf 15034163400)) (node (lf 3227907) (lf 118759604944904) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 7114227736) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 136347495612468) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876069) (lf 1130500273828397082) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 972874285930905612) (lf 3457325) (lf 3457325))) (node (node (lf 103914654638229) (lf 9150485866255372320796) (lf 103914654638229) (lf 103914654638229)) (node (lf 97926090784102505085681668) (lf 1117002666804428872) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630370142498865226) (lf 1130531061228175402) (lf 1630370142498865226) (lf 1630370142498865226)) (node (lf 3375457) (lf 1071965572898013204) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074183301) (lf 15301927012) (lf 130856380530720) (lf 11074183301)) (node (lf 1368103) (lf 13422477384) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 1103458883646619656) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445854497302812229816) (lf 972858892499451912) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1695889) (lf 13690830872) (lf 118760544862278) (lf 1695889)) (node (lf 16040452267) (lf 900814489246040108) (lf 16040452267) (lf 16040452267)) (node (lf 53332690034775) (lf 1103469879568367636) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244301) (lf 999917873659625480) (lf 3244301) (lf 3244301))) (node (node (lf 10470203524) (lf 139646433312792) (lf 10470203524) (lf 10470203524)) (node (lf 69823350956091) (lf 864793388808405050) (lf 69823350956091) (lf 69823350956091)) (node (lf 9003074083391570215076) (lf 137999447212064) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244351) (lf 6493929535256949604372) (lf 3244351) (lf 3244351))) (node (node (lf 2080595991) (lf 1035913683047989276) (lf 2080595991) (lf 2080595991)) (node (lf 47833655337027) (lf 9150593979034708475980) (lf 47833655337027) (lf 47833655337027)) (node (lf 860209) (lf 16443441336) (lf 860209) (lf 860209)) (node (lf 3457387) (lf 972865490508840982) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9739988966106397196292) (lf 918836587893719098) (lf 7305793448880598712356) (lf 9739988966106397196292)) (node (lf 90067113590792198824411146) (lf 704596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 1103478674856214536) (lf 16040714443) (lf 16040714443)) (node (lf 2105581) (lf 972862191034384392) (lf 2105581) (lf 2105581))) (node (node (lf 2214731785) (lf 109955995041816) (lf 1044953873959944260) (lf 2214731785)) (node (lf 105564995944592) (lf 102260353220660) (lf 105564995944592) (lf 105564995944592)) (node (lf 1144037465621381278) (lf 1130512368053829652) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293463) (lf 972858892767887372) (lf 3293463) (lf 3293463))) (node (node (lf 1261025489527668744) (lf 7527046286976412385308) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115288670369) (lf 102261695660090) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 134704671260708) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162439) (lf 6272631656766815633428) (lf 3162439) (lf 3162439))) (node (node (lf 35736342700049) (lf 109962706092076) (lf 35736342700049) (lf 35736342700049)) (node (lf 1646665) (lf 123152416637012) (lf 1646665) (lf 1646665)) (node (lf 2023669) (lf 134704671522884) (lf 2023669) (lf 2023669)) (node (lf 3187075) (lf 972874286601994262) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 999900282413105174) (lf 286725)) (node (lf 87046201075363972919787536) (lf 123156845821996) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4899528713) (lf 136347495776340) (lf 4899528713) (lf 4899528713)) (node (lf 2056439) (lf 1130514570432561222) (lf 2056439) (lf 2056439))) (node (node (lf 79174032212100) (lf 105562176667712) (lf 828755801064947750) (lf 79174032212100)) (node (lf 102815948431523) (lf 868436) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302231113) (lf 137997836599304) (lf 5302231113) (lf 5302231113)) (node (lf 2007229) (lf 7231844327605877866504) (lf 2007229) (lf 2007229))) (node (node (lf 401425) (lf 125351036878872) (lf 8560289158177139441734) (lf 401425)) (node (lf 1532083) (lf 1144016568389681204) (lf 1532083) (lf 1532083)) (node (lf 193520556818464) (lf 1103509461987557396) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162395) (lf 6051207673089068548108) (lf 3162395) (lf 3162395))) (node (node (lf 85231410240267290920763402) (lf 9150359765465805717532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620096901296) (lf 900825484630753344) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 131407143297191) (lf 1103475378334548006) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342663) (lf 8560027921910960783380) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335431) (lf 9060122648) (lf 828750302701420570) (lf 1335431)) (node (lf 2617548835) (lf 868404) (lf 2617548835) (lf 2617548835)) (node (lf 1044953874296258756) (lf 1026943867054456922) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2007269) (lf 138004683014238) (lf 2007269) (lf 2007269))) (node (node (lf 80999653353768227677749252) (lf 139647037456474) (lf 972874287944171562) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 126458870415456) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308434414017740820) (lf 138004682309640) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1148555360443678942) (lf 7231889363602151653384) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5570256915) (lf 109957203165208) (lf 5570256915) (lf 5570256915)) (node (lf 135252279705750) (lf 5772050484) (lf 135252279705750) (lf 135252279705750)) (node (lf 7181475939) (lf 1130512368188047382) (lf 7181475939) (lf 7181475939)) (node (lf 3309861) (lf 7305649320498383061004) (lf 3309861) (lf 3309861))) (node (node (lf 15944730714125) (lf 837755298369716252) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 918844280784126024) (lf 15235342531) (lf 15235342531)) (node (lf 13282196222757368004680) (lf 134706147672102) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359063) (lf 999900282278887444) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630618117) (lf 12483387450) (lf 828759099197227040) (lf 4630618117)) (node (lf 55528894341157) (lf 12885590080) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 1144037459111002208) (lf 1679437) (lf 1679437)) (node (lf 206716307161204) (lf 8559919828922833928200) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7527046286980775231620) (lf 1008892084880637976) (lf 972885283463266352) (lf 7527046286980775231620)) (node (lf 1433647) (lf 1116987273641361452) (lf 1433647) (lf 1433647)) (node (lf 52232909905995) (lf 1130512367516958732) (lf 52232909905995) (lf 52232909905995)) (node (lf 3482023) (lf 118756383113224) (lf 3482023) (lf 3482023))) (node (node (lf 46730922074117) (lf 125351037157400) (lf 46730922074117) (lf 46730922074117)) (node (lf 1126003273486450842) (lf 136347495645236) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 13134604253569890156580) (lf 1130514567479771162) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3309873) (lf 118759604977676) (lf 3309873) (lf 3309873))) (node (node (lf 6936696433977169445004) (lf 918820093004709916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125907840344261) (lf 9150611991234194735176) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676909) (lf 1103489672657010736) (lf 15906676909) (lf 15906676909)) (node (lf 3375461) (lf 1071984264595963924) (lf 3375461) (lf 3375461)))) (node (node (node (lf 73735) (lf 868363) (lf 7305676355290286866468) (lf 73735)) (node (lf 10847144907794593103878) (lf 13422641224) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854107422429315212) (lf 1130484879457419272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007723) (lf 6124994647185017716744) (lf 1007723) (lf 1007723))) (node (node (lf 1433735) (lf 15301640216) (lf 122060287705182) (lf 1433735)) (node (lf 4362477615) (lf 1116987273641639980) (lf 4362477615) (lf 4362477615)) (node (lf 52232909938767) (lf 1130494775867523092) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211535) (lf 5682263784414951669772) (lf 3211535) (lf 3211535))) (node (node (lf 10256777027746147745798) (lf 105563585773596) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 96114251527134608856825886) (lf 918836584605384762) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 65427854647335) (lf 1103509462792863776) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408193) (lf 828747003763834900) (lf 3408193) (lf 3408193))) (node (node (lf 6375858207) (lf 1035913683048022044) (lf 6375858207) (lf 6375858207)) (node (lf 98531217785703672605851654) (lf 9372062994310682837068) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007735) (lf 16443621560) (lf 1007735) (lf 1007735)) (node (lf 3482023) (lf 7305649325995941199894) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3359103) (lf 118757322637334) (lf 548875)) (node (lf 123708011454623) (lf 136350985551916) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259970569) (lf 126450683035734) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056419) (lf 1103509465343000646) (lf 2056419) (lf 2056419))) (node (node (lf 109960827576454) (lf 1117002667811340360) (lf 882806693175001126) (lf 109960827576454)) (node (lf 837765199746654346) (lf 15301640278) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 794701) (lf 1130512367248523272) (lf 794701) (lf 794701)) (node (lf 9445858999802391134396) (lf 8560009900915381501960) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10805715081) (lf 139646432870424) (lf 130857454731368) (lf 10805715081)) (node (lf 12550824083) (lf 1026926274868150324) (lf 12550824083) (lf 12550824083)) (node (lf 123710025179297) (lf 1130488178931875862) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293467) (lf 7305586270103599759372) (lf 3293467) (lf 3293467))) (node (node (lf 87421711769747) (lf 918820090991247388) (lf 87421711769747) (lf 87421711769747)) (node (lf 9445602263833815416992) (lf 1008911876090445888) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8781695141208057757862) (lf 101166210785318) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490125) (lf 8560036929110215540756) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 9060401176) (lf 6493992588950267789338) (lf 1597579)) (node (lf 6644097059) (lf 109963645616186) (lf 6644097059) (lf 6644097059)) (node (lf 1044953874296242312) (lf 125351439925338) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8523800679) (lf 5682227753418909384712) (lf 8523800679) (lf 8523800679))) (node (node (lf 81000834017453136196747268) (lf 139647305891946) (lf 972886382572257322) (lf 81000834017453136196747268)) (node (lf 103915728511141) (lf 15301689444) (lf 103915728511141) (lf 103915728511141)) (node (lf 65427317907527) (lf 1130484879725854732) (lf 65427317907527) (lf 65427317907527)) (node (lf 17249018081) (lf 1071950178929688584) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161191059) (lf 112155958018072) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 7114227764) (lf 16711688377) (lf 16711688377)) (node (lf 7181459491) (lf 1103509462121775126) (lf 7181459491) (lf 7181459491)) (node (lf 3260711) (lf 828755799320117260) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397525) (lf 864776896133988380) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 1008916274136907848) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 138001058709546) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391835) (lf 7305793440084505690132) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9463472261) (lf 13422362635) (lf 130854233047072) (lf 9463472261)) (node (lf 125905692565637) (lf 125357211287616) (lf 125905692565637) (lf 125905692565637)) (node (lf 5167947789) (lf 9372063007504822370404) (lf 5167947789) (lf 5167947789)) (node (lf 136905775456441) (lf 6051198663690790535176) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 647199) (lf 1116978477548142616) (lf 1044953872617766960) (lf 647199)) (node (lf 3154468903) (lf 7527109346167288709164) (lf 3154468903) (lf 3154468903)) (node (lf 12765696389844703002650) (lf 1044912087619141644) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211529) (lf 8191237149027105013768) (lf 3211529) (lf 3211529))) (node (node (lf 83417800140907063963435012) (lf 136347495645208) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953559227) (lf 1035953265466703924) (lf 12953559227) (lf 12953559227)) (node (lf 130307766132933) (lf 1103472079396962336) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473717) (lf 972886380558991372) (lf 3473717) (lf 3473717))) (node (node (lf 8117414155484147122316) (lf 1026906483659014172) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026932878649893058) (lf 1117004865827668044) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 140203773452463) (lf 118759067967536) (lf 140203773452463) (lf 140203773452463)) (node (lf 3506533) (lf 8559982887014198624278) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1122439) (lf 94567060389932) (lf 792723698531827748) (lf 1122439)) (node (lf 1035923583015338118) (lf 13690945612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 647239) (lf 1103469878763061256) (lf 647239) (lf 647239)) (node (lf 2056379) (lf 7305586267904576503816) (lf 2056379) (lf 2056379))) (node (node (lf 1695919) (lf 17046683672) (lf 130857454469224) (lf 1695919)) (node (lf 106114751783085) (lf 1008900881645305900) (lf 106114751783085) (lf 106114751783085)) (node (lf 105785658228184424664121374) (lf 134702523645972) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326223) (lf 6272559594774731063308) (lf 3326223) (lf 3326223))) (node (node (lf 86871553228934) (lf 10469687324) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356162593) (lf 102261695610938) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643271) (lf 1103478676735262756) (lf 128108608643271) (lf 128108608643271)) (node (lf 3547567) (lf 6051252713483388846100) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 8486511165991677591580) (lf 10671579287) (lf 10671579287)) (node (lf 127007486189767) (lf 126450683002964) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007715) (lf 138002265882686) (lf 1007715) (lf 1007715)) (node (lf 3375481) (lf 6494019608349008805910) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 8560172038198548529174) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 13422362676) (lf 123708011454609) (lf 123708011454609)) (node (lf 110514274869385) (lf 123152416637014) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859763) (lf 1130525565817438282) (lf 1859763) (lf 1859763))) (node (node (lf 352267) (lf 139647037456468) (lf 999900283486847014) (lf 352267)) (node (lf 26941055131685) (lf 17046683734) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 118756383612936) (lf 1728595) (lf 1728595)) (node (lf 1720444884832141374) (lf 7231862342004387381256) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1204243) (lf 105558888153112) (lf 1204243) (lf 1204243)) (node (lf 12416606375) (lf 109957203165236) (lf 12416606375) (lf 12416606375)) (node (lf 1153045214564942040) (lf 1130493676490096662) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522845) (lf 7231817308207136849932) (lf 3522845) (lf 3522845))) (node (node (lf 6862900449933387776138) (lf 1008892084880834588) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 8412724209487914467392) (lf 5033746499) (lf 5033746499)) (node (lf 1908841) (lf 137999849865254) (lf 1908841) (lf 1908841)) (node (lf 3260753) (lf 8560054943508725055508) (lf 3260753) (lf 3260753)))) (node (node (node (lf 7158066364012550996100) (lf 85770967089180) (lf 972874286870429722) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 12482986042) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 139646433312858) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130791) (lf 6272523563778688778248) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293049477) (lf 85765396856856) (lf 891813893100847152) (lf 95118293049477)) (node (lf 103915460010125) (lf 136354877866086) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104422856248672278) (lf 1103472078054785036) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162371) (lf 8560081958509419560968) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 123151745450008) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 123151745466420) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 1130493676758532122) (lf 15504007363) (lf 15504007363)) (node (lf 3260715) (lf 8560054939110678544396) (lf 3260715) (lf 3260715))) (node (node (lf 86322065875085) (lf 9371810766343270563868) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 109957203279944) (lf 55530505183301) (lf 55530505183301)) (node (lf 136355080093896) (lf 1130514568553513002) (lf 136355080093896) (lf 136355080093896)) (node (lf 3277151) (lf 972886381095862292) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000375941) (lf 1106006) (lf 1071965573703319584) (lf 10000375941)) (node (lf 125355399856260) (lf 139650862661696) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793849485) (lf 134701986570288) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835801273) (lf 7231790284410349322248) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1187975) (lf 12482723864) (lf 909834889216999492) (lf 1187975)) (node (lf 11879702695) (lf 864785692495446060) (lf 11879702695) (lf 11879702695)) (node (lf 15101304989) (lf 1130485979774369812) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 8560181037701221892104) (lf 3326217) (lf 3326217))) (node (node (lf 10470203538) (lf 1144037459110920216) (lf 10470203538) (lf 10470203538)) (node (lf 12953559197) (lf 136347495776308) (lf 12953559197) (lf 12953559197)) (node (lf 9003074085041039229124) (lf 1130500274231050272) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391803) (lf 1044953870201847820) (lf 3391803) (lf 3391803))) (node (node (lf 2214846487) (lf 1144000075715477532) (lf 2214846487) (lf 2214846487)) (node (lf 1026932878448541828) (lf 1008918473160212556) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139654017433774) (lf 138004682637360) (lf 139654017433774) (lf 139654017433774)) (node (lf 3359083) (lf 720658407912374294) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1122313) (lf 9060401204) (lf 891813892295540772) (lf 1122313)) (node (lf 58827831877675) (lf 13691076684) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 1103473177297993736) (lf 6375989319) (lf 6375989319)) (node (lf 2056413) (lf 6493947543058389352456) (lf 2056413) (lf 2056413))) (node (node (lf 2214731789) (lf 94563637493784) (lf 972886384317087812) (lf 2214731789)) (node (lf 97318457409680) (lf 9372062976718496792620) (lf 97318457409680) (lf 97318457409680)) (node (lf 139653010940110) (lf 1103489670777962516) (lf 139653010940110) (lf 139653010940110)) (node (lf 3211543) (lf 7231790286609372577804) (lf 3211543) (lf 3211543))) (node (node (lf 18143619751945) (lf 136349911810076) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115557171377) (lf 1144016568389910586) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805324288199) (lf 1103490771363348516) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227973) (lf 7305631310497920057364) (lf 3227973) (lf 3227973))) (node (node (lf 35736342732825) (lf 11543150636) (lf 35736342732825) (lf 35736342732825)) (node (lf 1035937878814244998) (lf 123151745499220) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811059) (lf 1103490773510832196) (lf 811059) (lf 811059)) (node (lf 3473785) (lf 1071950179869212694) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 9060401163) (lf 8560181045397803286550) (lf 1335429)) (node (lf 8265006124671624773776) (lf 737332) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128107668906181) (lf 1144040757645852758) (lf 128107668906181) (lf 128107668906181)) (node (lf 958565) (lf 134705745428584) (lf 958565) (lf 958565))) (node (node (lf 1400971) (lf 125353386082390) (lf 8560181054193896308774) (lf 1400971)) (node (lf 1351106279510458404) (lf 868442) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14161559698) (lf 1103509461182251016) (lf 14161559698) (lf 14161559698)) (node (lf 9445881521099734106334) (lf 7305658325498614562824) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1812127763) (lf 1035933474257109016) (lf 1812127763) (lf 1812127763)) (node (lf 16577405079) (lf 112155958018100) (lf 16577405079) (lf 16577405079)) (node (lf 1153045214564909216) (lf 101165137092630) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3277089) (lf 7231844329804901122060) (lf 3277089) (lf 3277089))) (node (node (lf 837756402512576650) (lf 1116978477548339228) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161584323) (lf 9371954901322555981888) (lf 14161584323) (lf 14161584323)) (node (lf 7047274569) (lf 1103492970520854566) (lf 7047274569) (lf 7047274569)) (node (lf 3424597) (lf 1071953478269927444) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483101701) (lf 1105972) (lf 1044953871141371930) (lf 2483101701)) (node (lf 12013887651) (lf 136351925076026) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 9150612004428334268512) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023655) (lf 7231754255613330292744) (lf 2023655) (lf 2023655))) (node (node (lf 6346382602072256233604) (lf 918820090991050776) (lf 130854233178160) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 139654620758136) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16644833497) (lf 1103478675124649996) (lf 16644833497) (lf 16644833497)) (node (lf 3252619) (lf 999900281473581064) (lf 3252619) (lf 3252619))) (node (node (lf 46730922074131) (lf 136347495596056) (lf 46730922074131) (lf 46730922074131)) (node (lf 11585104749883086422042) (lf 139646433148980) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 57731139018789) (lf 138001058578458) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 8560081960708442816524) (lf 3522861) (lf 3522861))) (node (node (lf 121506840682645) (lf 918820091528314908) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681079912863791333380) (lf 1008916274136957000) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630370142498865194) (lf 138004682588202) (lf 1630370142498865194) (lf 1630370142498865194)) (node (lf 3408225) (lf 972888580119150612) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221666949) (lf 15301959780) (lf 6494001601647080685604) (lf 13221666949)) (node (lf 1324083581831888902) (lf 13422510152) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1062970472097464516) (lf 1130480481410842632) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9187586568371679461560) (lf 8191020976244990836744) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1302667) (lf 688152) (lf 999907981276201030) (lf 1302667)) (node (lf 16040452263) (lf 918828888023990316) (lf 16040452263) (lf 16040452263)) (node (lf 69825498701915) (lf 720657312494387220) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260685) (lf 1044953869933412360) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 1144050653250650136) (lf 1237015) (lf 1237015)) (node (lf 69823350956079) (lf 864793389076840506) (lf 69823350956079) (lf 69823350956079)) (node (lf 9003074085041038983332) (lf 1130512368859136032) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277119) (lf 828744804740546580) (lf 3277119) (lf 3277119))) (node (node (lf 4228112411) (lf 85769021210652) (lf 4228112411) (lf 4228112411)) (node (lf 47834058006599) (lf 9371954907919625748556) (lf 47834058006599) (lf 47834058006599)) (node (lf 24696913968) (lf 14497022075) (lf 24696913968) (lf 24696913968)) (node (lf 3539307) (lf 8560009908611962896406) (lf 3539307) (lf 3539307)))) (node (node (node (lf 79791760533807327459983364) (lf 102263910252602) (lf 972885282657959972) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 737364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 1130500272620437512) (lf 14966972615) (lf 14966972615)) (node (lf 2105565) (lf 8559982879317617229832) (lf 2105565) (lf 2105565))) (node (node (lf 3288473609) (lf 5637570584) (lf 130856380825668) (lf 3288473609)) (node (lf 1466419) (lf 102260621656116) (lf 1466419) (lf 1466419)) (node (lf 1144037465621381278) (lf 1130514567077117972) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326231) (lf 8191020978444014092300) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 774704903452196892) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 1116994970223067194) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526567) (lf 1130525563267301412) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211591) (lf 6493992585651732906004) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293657) (lf 112161729380396) (lf 53330676293657) (lf 53330676293657)) (node (lf 4899528773) (lf 1117015860944044116) (lf 4899528773) (lf 4899528773)) (node (lf 2056437) (lf 1130525565414785092) (lf 2056437) (lf 2056437)) (node (lf 3219847) (lf 8560081966206000955414) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p36132 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5245434a939a42096c69f47ab8f561f1440a46998cde28f454f866d157a198c549863109d21a6440988050eae4a523cec8050f392bd6402875715e94aae311830106252bd63378a3d0cc64a5256cc66d0cde2b5457a835d15b14aa6309860706591d963b28754a54f08541c552a5a4864a8e2b085d0a54318c42718698a53f0c04188529d813a19bc148828f006203ac8e3425b83de096a94cc09d0cde4a6294dc09d0cde00ec01e8cc319ea4a6609581b70339487e085921ea52f05d40b98ce1242232ba94ac33d0602289a949c053250513ee27d8c6ca52319b424185d6a51f047c935528d872e005a945c47708ea49b2944c109249d4a1e33685d6a50b08c412851d781b2037c8eb4cdba50a336c65781a31965336e0d481a519b54a166708d35034e32d2941c06f0cda021c06e85d6a50319b493ac0ed0bad32e693a8cb9197946060299180a4ff36dc8bf8db4a4fb1fb4396527b9a3633a463d927982e6058a93bc0ff01f2317a93ac29d053235b2939c71d0da31fb43685271992645fc647526180d64982937c06902c549b66d0917f1b3949ae03480d3245205aa934c66d096214046d15267820e034a932c8110ea9498e08180ff18e132e614b8cb8a4c300f403e525f8ffe1b6a896c5fb0ce244b43f4525d8d961a628f7c5430bf647bc3e3525b80b202fa92cc7ff0e69489e913872c871f08541c7525780d6490a92ac47f247d494e0ea81a501a602a4928c6e50ffa1b62927c09b009e02fa362c6790cee013c02881ce8d871e1c06986c50ddd1ae639487310d721b0c36687852445493637480d2a447488c040524b81a60f9c37492498fda1e02923c2ab051d4916035806d1b39490e1158260a4830e5c25883eaa47f19b4280523d80620a4a91dd2111aad096e04e825aa47345fc70652378df2058a91acd4522fe351a919c07d000a058a918c051010d48be91480d2a45b4894069522b8fda1be2914c6f9244f1fb437452258dd645b40b147478d861d1a911c00907cd488604a80971a75487e04d81bb23ad1bd63fe86f4a43b01cc043521b80d200fc07e8175243301f490bc0d323bb4774366470d8fc21c3290ac36d040147b68f680d2a3e347c4394521383ba058a908c1b123f9483e3fe8728a41b1ffc384520b858a08cc1495209888e19b48bf84551c2a38141c983ff0d7e389c903c47b0a011df63fe877c8d7f11bc03681e101a61b9437486b90d7e1e443c0849509ba0f92902c70924071ffc37352018e32080a8f6d1ed0dd947fe8ee8718a3fb19bc8fdc09d033547668ec81a50136334a8fcc109010d47de37d87e10e5d47d60b1807d23e71bd48f8c7fd0d9947be40887e8a2c302848b051ed84be47ae3618730a3d3013c04351e7900a1f628efc73101a61b0c376425b8cde477a129c253003e096a8f2c4210119478e115825ea3c3140471351df8262067a3a0c2ed01a61d048eec7fd0dc9476e08382ed0e821ae437280d308da11bc8e951d98342068c0d28d0d19a6475e02b80bea3ab11dc23a91d39c2a45fc70e408d80de02323f2c5df0d8f1b1c3f251d18c521a5c8e7d11b0c85473603a839b07ed472e010803504a1203e34b86cb901e1b2c400c8010ce147260878086a38f19bc8e2c09d033d470e23f8500847b08ec11e861aa32b0d5c26c9194a38312943d186470d931b243fc51bf83f2141a8dec0b308d146ee3f891b9900a1d2a8dbc621093212928dac0ef09fd46ce31c86250d620cbc32e51b1a352141a8d7c237006d46b60ff85068ecb1b2c3b247c18a0e188424c87c10f3e12928d5c1ff06e546a63ce88050f7d469e3328698a2cb0c4c3a6c67122ca1d328d2c61d0c8d1e7e3fa879ea34719b431a86a08e0b1b2438251a18f361eb640887aca33f085429047a790221e9a8cec66f068e0d24186828ca3371c4c8ccc7f50e9914ee01880330a75465e12082dd0519465610880b3039944d630786012269464e1ab868ea3230b6c146518f8fe61fd43e0518d8d52196a8c5c6210932128a8c4c01d00660f428c3c47f22a9461603791838222021a8c0c06f084a023221ec3a3087945fe0508479074611128bec4051da50d2e337834aa2f7036406e84f8a2f307cc27c51778cda1ab48bac3550d1d45ce06e80ed043545c603a83f2a2df1e0c8b6c7e10df545ae1fa856f8ade15dc30d51698c3e15248b3c6710f9645963fa8806846f08d411b861aa2c701d423c83f2a2c311ec222515f80ea196431b83faa2bb195c262515b821e07ac10c5159825e127a8abc4d508c945560f684f8a2a718dc32f51518066056a8a7c10f229b01bc0434089821e01bc2108088a29704a40aa422389aa11a210ec22301b20872330c6250cc1452631286350cb9451e17d80eb043d451603781110115450e037842301154506089913f86fa0bea89ec7fd0f2144ee16c85d8887b028423c843c89f7324c2648c9a89ef13ec07684f6a27319c41b88803100a1d9a89bc4d906b21a3a301c6110c0644d61ab913389b21a3a898c66908661334897c6710f5a44b64088800a2570b74147512984720a2a893c66908661702892c61d0c8a150c3f887c9900a1f22891c4d50d1d448630c860b03de0c9a88fc6690866134a88ec12f0272072a88dc7ef2233204440751178c3a18b4323511582720662889c66909ba1274266511185d20a7a321c61d0c85) (ReplayFast.packedGroup 6 0x4cc699082cd1b611fce07680eb0cda175c3f9532f8456477a91ac47508ee48d2996c33716f11fce3f993259b520b4c6fa47f382021fcc0f5932504e6074c07580df00ce19bc6d48d4d1ad237d471391d5012a034c37487ed0e5a4cb46df8293044a097a996c2731a9a02540e9806723aa034c37387ff0e6a1c2407680d901be0cdc115827d052a47640c3818b0026132470e917f0882111470a8447073a381420186bea47348e470b532b80ce02548f65329895e12ac89653278526089413052db866e0daa8efd1df04c11fce96d80ed01d619b43f953258c26181c991c1f306594c7e07585d6a63b08ac19b9311852a09f25aec4e916b94c3e02e81529aa3019c6a852db82be4aa295ec33706c948be07680eb250d1d0e3688742a447047c04a8187242b19b438487ff0e364a541014d51807e01f2689c17501fa0b2c8fa4ce18ac2176a44ecdbf25be3612139c6130c0e096c1968d1303d207c407680eb0cda4b8498e889d244609ca44ec6770ce6025c04c8d5524fe12c428e8505113909ce13992e101da03ac33685d71b7d09ce68981e904b6074c06f80670cde040413992bd02ea357490a8ce105a200ec09580d3033a1b940d087fd0db2029c14a829b263e3542139c1011a26074c0338273000a4a6c0b182d1245d09ce080931d1a26074c07680eb01ca037c033866f04e606740188033022e11140b186fb0fc21bac3c180d305a209bc6f78df50ac2161c9208dec84e707a403b8273262209cc99081a1263a344c0bf833f03d2074c03380d30dca1ba4375930f0ffa1fb43f092db0e321be43af829904ee05a46ab8dc50406138c1b5532185a20b246e2427383424c740e980ed01d6019c336827302024c3c06982d10bae37d2987cd1303d2074c033866d0dca1ba437587fd0fda1f8438c86f902c605a408c9215261e080c2718950a42b32d494c8ce084e70684970817f067e07a40e98067014603d496d829504e60a6c06986e50ffa1c6490a931f84624b1412852db81ea4c7468981d301da039403380a725b61b7436d83fd0fda1ffc37c86e702d2034c25882d11bda37d42c383f8a63b07c407680eb0cda175c713531b81da03ac33684731c1a389c98cc5870bb54c4e01d803d19764a64673530780ce0104207807ea447175c8ea4d1384b607c469693071a464c4c68c92e11a360b440f48d1301fa074c033809701a61ba43f687810dca1ff436692231a654c562b0826ea44703b407580670cda176c2c393150ac2349c698840924454c5e1b682faa62b03b4075866d0aea176a989c25b0c26181c12e832ca62303f49318d56a3eb019c91987b90e62097c008800723e948ce03386d50dfa48ca913d22704c94c3e38f86fb03a6037c033866f02ea058c0b4811709ba06740d08202a61b1f843af51ff81a647fc103530b81d60bea984c36d052a0bca983c47508ee34a48bf8d26a42b074c06c80eb0cf219d41618d51242a0bca982c11f03ba025c19b818725ae48ac3855203802e034c90186ba8e731ee439c530382524c0297fd2ff1a994b7e11992dea60301c40f9816ea5ff0cdc6df52fd828a050c57d52ed83be025497652f780e204a497b47778fda1dda97dc23305814be603892f783d605ba97ac7630f0d4bce04d866f054e0a3a978c12902b14bbe16c85d6a5db0d940c392eb8ec21ee43875251a4a2034a974c05905564b9e1198250a5cb1b9c0695205866e034c9028186a27b034c89e8494a5c70df4198513da27a1b92970c09f12794b7e337809f054a0a4295ec17325794b7619b8186a5b7019c07a80a700fe4b6636886dca5af047c0b152d5866e09f2969c49d09ba133a968c4dd18814b3e089825b0c26181c4e9832ca59b175c6eb52bb81d64aea965c09704f91d5630e8754a593471c963c12b03a14b1604e86790cee19bc00e805d00b206740cf81e903a14b0e1ae8370a58319e433a866f058a0b0c95fc2d5052524f6337893c8eaf20143ab529780ce03f40eb820102c648ac38e419b8cf20274337819b0cee471c09581d10146096c94b8cd7257b05dc68952bb81b20bea95cc06f00a2472295bc06f00a2460a95ac10d23b94ace08982faa5631e64957c7630dc50fce1cd83f2a55b01740ac46e18e721ee4370525b821a0ac417949d385ae0bea4cec09b021a0ac492d493d84720b6c149490b927a242c5978145133924f649e81430292274a49ec93d029a233294ac50309ed477615882f68c8b19148e0c6710fe220144014d21880e2bd606991dd00fd28f600e804f03a20672434c0d901ca48c23f9c5d71a651ebe30e849b23811b2636487a28eab18a432246999026191e40287ae867f19bc34c8a3d067e294c3368abd06ba07d41b98af50ecd0cfe3aa815f0d3207d43378a9f0cda2af443486130c0e0c9c197837d1576289c30e8629067e07a40cd82151552137c283918f0c8d1d2e3fa87f2867f19bc51e83010cda2af4314861d0cf2198c33a8d3d0c8e1fc4402874b0eae0c4419f8243052e09c415e8a0c8ddb1bb406947558eaa289a549cd4104b6348a3aac66f147a0c0431187551a420c4a3aaca930cda2af43378a3d0602198c3a488110eaa0cf41ae8a530ea61dbc3fd8623065e2aec31486468d3319bc51e866d157a19e4339869906ba294c1c4832f1576289c30e86290602348418987530ede1fec3234d2191d6)) (q (ReplayFast.packedGroup 6 0x4b749978d9c8d7f019c3368da1020211c41158185a546477a0c1c02305ba039c26481e10309008e9b3866d26d2060c16892cd09920784011809500ce19b468b811f020211c406986e50dce1ba43fe87ff0fda1e4438487350f02061c2eb84710202038c07480dd0902381c203928d16d609f20c1c4c903c202540c186bf014211f40148444a62b0a6499a52cd80e2008c33686bf05a24da433685d7012a132408081e100ce11c406986e90fda1e0437387ff0e6a1c2437287fd0f2201c413980e301ba12047038407251a09f45b58187022e05ba946c067044a005411583e7262a36825b5c1a10cee19d414a8b6b017e031402d845e96d711c433b866d0cea19bc2328cc9014a2dac26f84948d7f13240f0809503064d940c2d2cd24fd060e3378db708e2027c49e8293243608949b04023830606149468023012a4d04050847d088211142238391268e0b1c35f935ea68f4d449a0d3590047132433783372682009c011802901ce03a41499346a51b37c404a866f066e36e404f893d05ba4d941498da31c2e089411982d31afe00fc033866d020211b48ef80d30ac21b9c2ed87ff09021aec9468e0ca6d311f42eb5367899237bc9a8c47d250d4d062648183012a19bc19b934126a2027c49e82dd052608949b093658cde4d8e04f82dd052600d423e8444a6c3019c3368e071b421204080847105a6176c9a5c56123bd4d0619b8183259b11dc264809504e619dc33a92cd2437019c3378db7013e24f416e810124354cee336931b85ba175a966c0a108fa11042228447006a0e441ce8469259a4b7604a86bf8202101c35f52cd8cde0b1c16680f1052604346d6521b8526101c6d0823305a635ec6bcc0d3007e33e637486d1010109ce08082729963389c2588d328fe712c45ba42738fe609cc07680eb19f232c46a29319269532c667c82730fe64b8491081d301da03ac0338cb1243607ac0f68d792636034c37387ff0e124b5c98c8dbf1a664b346fa52d79a4e36d46f692cd823e0cdc0c6521ba45e486c0f98cb104e61fcc970922103a6019c9668d331bea047c19b818d0e164cec6b452cda45e1fcc911d2e11b7d486e3f9921b01d603b467c8d78a43748bc3f98cf9263632c413992e12442074c03380d30dce1ffc39a87092442074c90d818b1b7e0cdc6fa521b83a603646df92159ad237d48ec8337052a0634008827c8ddf1bbc0694cb199f232c40f693609a2f34b42648d28996333e43f981d301da03ac9b181f31962486c68b93191bea0cdc69992231ad1345e0f98cf904e61fcc970922103a6357c6938d1702ea485290dd2e11b6a4c646df4d799af20b446f693191be935e69708db11b6a4c649a44d179a4e36d46f6811f25b932c6658922f19f211b48e94cb1a6c607cc3f992e11af232c466bd3491be932c69b181f31af209cc3f992e12442074c03380d30dce1ba43ff87ed0e6a1be46b48181034207cc96682730fe64b8491081d300ce068c0d292d719ae32c44ce8d169af3068467c92cd04e61fcc970922103a603b407593191abe349c6da8ded034a0b44663899d243635e298dc0ed01d64a1c8ea8e0d26364d029b1ccf926c348bc71384c923a54d7e6f68df122fe4d662648deea6a349fc2648db899f333e49178df49adb488497f818d023e34ca67cc0eb259a35b467c81eb0c26181c8a083269adb48bc9a54cf98fe64b849178dbf19f209cc3f992e1244211bc0e98067245e4d2406986e70ffe1cd438492cd01b203ac19b8187002209f414a82f699f309cc3f992e1244211bc0e98067245e4d2406986e70ffe1cd438492cd01b203ac07280df03424d646b68cdb26a60cdc9a8818d0022046c13e8cf9052a016c05f53539aaa068c6744d6da6b209cc3f992e1244211bc0e98067245e4d2406986e70ffe1cd43848d6d066e0634008827d052a4d4a6b6c1a104e61fcc970922108de074c033922f2692034c37287fd0f221b3496680d901be355420381a5197a267402b80c11ada111c01f849503f201fa9acc7f325c209cc910922f269211bc0e9806701a6060496686eb0fc21d7c9ac5311888e12528ebc17302c9345e68d8cb11a2e475c1149310a6bb019c0ba8164a6b31fcc970934903a603640759358a6b7100c0405359a62e0d929abc0d926ab03ac17b535384e61fcc970922108de074c033922f2692034c37587e10ebe4b3406c80eb05e60db41b2535180ce034c37587e10ebe1ba43f687810dce1ffc39a840307260f9c2b0826f044a4c2613e930906c94d3e00f826ea69b34b46828ccb023e069c0c3534b84e635329a4c2d11b7d488e0ba9222a68f11146db533d8da21e52966d33d01da03ac33692cca63319b498c443585a20cdc0098015031a10d4141533d81da03ac33685d726794d1606986eb0fc21d7c1b2533d8fe64b84998933d04e648840e980ed01be019c6fa8d4d1ad24bfc0f581ed1a66389c08f91d501a61b9c37487ff0fda1c243c0818d099238748bf84451c2a0e441ce84b107ca100c702534381a61bac3f0875f06d54d068bf8e16a67f12c4935533d81da03ac33685d7267a0dbc6fa533d8fe603b433680eb0bae4b849988df50fe64b8413992ff1a9a074c0338de906360d94699875d267705d408f87ed246d4a5e0ba9296a5af05d496b53399c2a11cc70e53378dca034a99ac36f066e2b2a999c31b1bb1) (q (ReplayFast.packedGroup 6 0x478a092c127024a44b23c3ccc70f0e09cc33693610a0148e63ff878a998f331c235846f08da4bbc8e94cc78f0e09cc3368cc70a0135b604f82d501e111060508440998f1e1c2419325090603a404a81df00ce034c37387ff0e12008c1398cc7066e063408b811f02de34ca663c09503be019c44e80d28f0f1e1c6638de91ada4bbc6fa4de988e211b491c4d6d998e4bbc992809503be019c06986e70ffe1c240ef8023012a227419b818b034209cc6588de9022635b2712c06701a61b943fe86cd0102001c8ef4df98226086a663c787198e37b42408df4998f11ac3c38023012a019c0ef8cc7264a034c37387ff0e6a1c240ef809523a6227421a86e70ffe1e2c38481df08d603740718023012a474c44e8437066e111c224844b0316381466981a100b603026b6c37d0431331e0ef846b01de038c04a866f08fa12047038d9d05a6034c37286e70ffa1ffc36c87090e6a1e2c6b68437001210d46da9209051e331c14a80aa9adb0b4c06e80e3012a111c224844b1bf2331c904805b1b6a4c7406147878f0e4bbc6fa878725de4c942378023012a05fc139806703be034c37387ff0e124abc0898e2501421114014803301e20b540b78d6c9c4b1ba43f6878108de008c98892cd0dce1ffc3c58407012a19bc70e8da9113a10dc2b183371c4a11247158b63083e3812988c3971c394abe9778cb18ce619dc28e80230cde389c6b4889d0a0a4cb23c3c7871be2365c0f08df501de11bc011809500ce19b423e8def072e32c45b5928c99631dfc3c087ff0fda1e2c374843701a6112c167935f19851e1e203846f07b60254139806703be1e1c992848501a61b9437387fd0ffe1e44384936f19624d4c07480e302de4abc019850326214d4e074802304e64d4a9b7c6e90fda1e0437387ff0e12077c203846f0046025403383e50026063419b889c8f0f077c07780e901c611bc04a827300ce19bc3c3936f01a60b441698da31b1212c41498d19006205ba957c0dd0c26181c110921b86fa0c923c3c47d03be03bc071840708de0254033866f26e2034c16882d3243636241cb9209051e0f9465d82950f0e112c957932ea6e3019c37386e90ffe1fb4384878105020f929b7c47d01de11bc33686e70dd21ffc3f687090f020a045b592cca6db03a49a9c16f03be03bc07180950cde00c408b8129052606340c4833726a50a060ef8023012a004c1cb818d066e486a011c0230cda09cc1408500a6d7034c37286e90ffa1fb4366878100fe00241f2536781421112140c28100464d862418df4a6bf48246d8428182020a029adc07305ae03c2140c0230cda09cc9038280a6b3103424a5351814211141ce8029088219d416b80f1021a088a140c02304e619b4140846b0a014c6616f9318a5df19b497742818502008c139866d2672140249ec66d12794d3e16b9286a697019c9a5528f83be0254947533988fe120c70a47d981ba03bc17b4281804619b43ec82811c3a4a56241893d85be175a140c02304e619b499c82808fb324f4168809503be019c06986e90fda1cb437387ff0e6a0cdc01184db0cc619b433793511b4208ac14192430a5616f42b387d9100a204c34a8a40850301cc49e82d1012a077c03380d30dd21fb43c086e70ffe1cd437287fd0f220cdc01182730cda19bc94692950ac2111c219844b269e220c1408501052a037424180c319a54d4649e82d1012a077c03380d30dce1ffc39a86e50ffa1e4419b802304e619b494a84330506140411584831b514a563368407252a125249ec023127a19b41399206a67303bc280493d80464cd4139893d24aa4ce249ecdbf013e24f499281df012a09cc033866d01a61b943fe86cd248e470c70a5247880e027c13980670cda19bc040803b007e14046698d8501de491a44ec6e90fda1cb46df809f127a36a49928067113a089c12f534788de11b47035341859a0b4c6c6532780ce19bc6ce8db5013e0b7499353358cda09cc6ff52f38cda37fe24185008047008c6ff8e26a4130b549794dff804648246ff8df503c2025419b810126694c469888442a66b0b448ea806701a61b9437486eb0ffa1fb43f087910f021d7c8bf8e1523aa0dac0338407014213a426f83e5092a0e442238442a413482407782c70202008c6ff917f014211141ce91d503c2025403380d30dca1ff4366922380ce3854702804126b5482601181012446008c9928dff23aa078404a806701a61b943fe86d924114cbe01d80aaa413028404a82730cde36fc1478293052a00d411984431b0a111c904803f0156334a913d22701a54b7606e82fa9bff13240118e1c8d7f019c8f1402380461afc050917f08fa1114706839d1bfe0104201809500ce04042379287058e37c40ef8cf88d7f008c70b809500ce19b4080846d0d7e03bc16382df05ba368c6f88db90456077c0c246bf8cda1afc2eb528d88da019c1cb928ca59b019c946c40707cd1afe0118e171be2008c2408e0d080e0e5c071846d02020254033866d03be1afc6dc82d11aff034c37487ed0f020f9c5b5c5610ba51afe033866f127a0a4c6d1823305a635e46bf418381fe03d4660402380460b1c07780e10992060c9af8def08821114223839125b9060e01182df058e03bc07084c903c2025433681830d7e45fc2208445088e0e449518b6a99f333e40694b6b83c20254033810108e2) (ReplayFast.packedGroup 6 0x9cc3378b7504b6067c018812b05264d24670826f0ac2066c23d8cd715eb101c080846b01de038c03383f318b634a467f8097007a05cc57a419b8c26181c3618b7504b63384074866f01c609cc0cf803101de09bc193856105264d24203810108d6008c033887f1b7e025c06986e50dd21ff43f686cd0f020f9c0049141033601fa670c25b2551335e0f18d32996335a49088cd296eb008c6a646c3804609cc33c86770cde0b6408086c31a8202748fe819f004a04ac670802315263504337809d04e6067c0958cf502e64a6c033846b08fa120c2408def1be237b41cb8cd68d8719b416c85d70d86008c241887f090211ac071810105b209cc033866f16ea351404b82d104b6067c0698d27022e04ac3748cfd0fda05cc91b46c38046120c43f847d08d6038c08082d904e619bc3618c5b1a8e385c04b82d11a451b0e36192e10046120c43f846b01d2038c08082d904e6019c3378cb104b6067c0188117025609bc2b0928d07e61e0c16887e11b72346c67486fb0962475a658c6c325c2008c241887f08d6040416c8d3b05a21e1a361c023090621fc23e846b01c6040416c82730cde1b0c6d08c5b1a8e385c16980971a451b0e011848310fe11ac07182d904e619bc361819f00620a4c65882d11b7b0b4c6c44cb1820232c2361c023090621fc235810105b219b469c82d30d85367604e91fd033e00940958ce199c203c2691c25b033e34a408b933e99c3043408981d099af101c258807f07ca331e3be86cc99630b643c34b75804609cc3378d4516ea36d262dc02304e619bc6a38db716eb48f40cf487f83c6079c696825b1a911e1e33686c396d60fce03380990d864a32011c10100450d8e1b78b5e850314046f8412588d64cea011c02308de11b46f4933523a5008e092802306c609cc3368b75024a4c9404a806701a61b943fe86cd0502385403a83631b521e1c04083fd081a0fcc7024787800e4caa1b1c12506c6008e9708cd71bea077c04a806701a61b9c3ff878b0e6a1c2437287fd0d9a4b840114363824a0a0470a847f1b5e04949928df5024a03bc071866f06c60a4c112932b1b510d8e04a806701a61b9c3ff878b0e6a1c2437287fd0d9a008e0928281004605fc8e98dbf25fe10d443f848d086d049614083630046025403386630cda19bc658878725c224f4998848308fa12046d78c5b1c0e38346f681251b691e1e14082730cda33845ba82811962338404a866d198e365c99d82cb0f0e36c2663c09500ce0a0465882cd01a61b9c3ff878b0e121b943fe86cd19c2008c33685d1198e0cdc43f818d00260044246934b086e49b2663c66d050233842e885610bae0b7404a806701a61ba43f6872d264e331c2b984111b79338604a80670cda03bc24184811b5e36746f682d301a61ba43f6872d16d636740339243264d32c61b180950cda37146e481df09024cec98c8dad1b1a4d043c3c22b09fb4d2c2e8428189fa09cc3368b7505021e1c9708cb08f0f0a0404a8067264a1e1c6bc80d28f0f4c9420386e50dd21ff43f686cd0e5a019c6d48081000e097a140c4fd127a09cc3368b75080e0d8c04a806705024c8406986e50dce1ba43fe87ff0fda1b34384872d10fe0cdc8f18d9685030d8c3c3828126820b2c6cb428189fa101c04a80670cda034c663936505ba33841404cc7812a19b46c492a31c491e1e1b18dc51b5a4d9416e8cc689fb1e1c6bc84fd25c21e1c658ccd71a4521fe011809500ce063400280808f0f120c6d7847d01de0d8c04a80670cda21fc23e84fd25c203bc1b1809500ce19b46d88dad059a1e1a27ec4fd196235e60ef8df4996313f49928cb104e2348e203809500ce034c37387ff0e121b943fe86cd004605fc04080051bea4bfc0c64cb18cea19e41b180ef01c619bc27e8dbf051e0a4c11982c5006a0f6c04a806701a61b943fe86cd1962491c2424cb187b6110c22a922289fb120c6d7847d01de038c2038363012a019c3378cb109fa0a4c1198cc71b2e37146b982cb1af1331e1b1809500ce19b49a08786996311f40778363012a019c336887fa6421e1e66380d289fb03bc1b180950cda36b46d88d89059a2dac712436384e61e1c1b1846b0cda11bc2368de923a613f498c93511c0d049619b812486c709cc336836310fe2dd62808dae90ff0d8c43f8b7504e619b48f0487f8f0e4b8404a80671a46335c0698df506c61e1c16b92e100e6008c0bf82730cde32c408980f125fe21fa658c4db1961348e1b18b75a69e1e1a44ec66d0cde2e045bc84e316e90d8e3c3836303be07749998d2286c70d8c6fa878725c20d8c66b809500ce034c37587e10ebe1b9c3ff87350e12037416b8023113a0cdc0c680112611376602f815486c71e1c9708023012a019c331866d0cde120c23e84811b5e0d8c6f68c5b1b6a3834703833705a204965be8b8101a616ec34986e70ffe1c24092818c9b5f077c0f08df086c7025403392af01a60d8c6d782d11bb136be3c392e106c636ba13dc6770ce607d4282851d04f54abe23e92ae86c711f424180dd0f0e0b5c970809500ce0d8c95780d3227e35741688d5486c71e1c9708023012a019c33b867303ea147495780d304f614146f882d11b7109ee336866f16f230b4614827b06c636c2957c78705ae19b4663cb6b05031ba43f687810dce1ffc384928d259a0a046f74127859e)))) (q (q (ReplayFast.packedGroup 6 0x36ba0c2c6130c0e061419642678d260cd42634185850206146a6826715252bd66f88d5d0cee19cc28e850518510a0e33b867305052a4e394807115262bd43c3c78722b52bd6309860724352a4e6fa8e1d0cda140444ec6770ce6389c26482838a3a2272133c1850e521cc40c28e1d030a48841408729152649541338df5248a11ac06e8337050635a408280d30dce1ffc3848735242a062a141c337248a11ac06e80711b5235a4115810501a61b9c3ff87090e6a09f41418295086647640c380050236494c6868cd300ae47e2549ce1d0ce619dc28e8e27099237d444ec66f066e2de42828d688e53008c65341858e5206123c3c6c523911cc6038816f003a4722394c11305b2184c303913f0649061613387291a6a04140c292ee8e534bbc14082670906061437d87310e5204146b24731820a3582394c3370ce619dc28e84c911391bee0828d5c8df3008c0828c7085030a046df409180aa0242140c02318f6044403882d905021afe078802b02dd0a066db846d1b1201ac0118c7b04ce488424184810502034c07d8cbd088b013c8fc42819b6e36d41cb8d3b1b721324236802318f6488437387ff0f1610dc224844b1b6632f402a91f884cf099c16882cf1b2d099e6de8db0830b1204922848308d6488406986e90dd61fb43f0872d0ebe061413380dd04e70b6417d426786da12049228273257a099c69c4273890249146cb826785b219b4115819b96d6099a0c2c6e70ffe1c246d88db71a7636e4264936c8307120c9774023804609cc33781851a8202740cf8033030637bc222847d1be9060e011818515263504337809d04e6067c0958cf502e6045c0cd818301320a046cb92e118b637d424286bf03ca37c4372c48312791afe03386f901a512162358473263237b2140c099004606145498d410cde0274139819f025633d40b991fd0342066c0c1929b24c21b3c3ff86db0502075c6ae92111986112c0544281833606146e2802315263504337809d04e6067c0958cf502e6060c93086cd0ffa1b94165809900ce19b4069846b08ea0a020c2c19b004609cc3368185090a4b8462d86c30d7e10c48e980a104e619bc37d8b75033e060c019812b088a11ac0338dbf1a66343404b803d02e6348237dc25b16e91b0e23e893c8d7f481c43f4485833606143098607090a4d045ba917f004609cc033866d08fa4d949b38033073a471c6a18d3d1a8a34e469d8041080603fc04086cd0ffa1ca49524185830a2dd412d8cd7030a1afc9708b750cde0274139819f0256045c0cd818304b64d24033866d0d8634a467f8db702e6025c37c80d308d647542808e168df3019c91246c3830a1afc9708b750cde0274139819f0256066c0c1825b2692019c33680990d86034c235847523c11b0e69986e50ffa1b340338d0d007a05cc03e46bf9b920616361893d0d861be436182730cda14040c244fd93f627e41ae8a10830b066c36184fd013a096c13981830cde067c095928705ba4d0403381851b124c4c68c8ce71b46025c0b9928b243106160cd86c3030a13f404e825b04e6060c337819f004a04ac94382dd00664d0435f86fb07f61cc43c346fb9a4e1bec67e47318456025c03385612696490c23a87311a5a34143dc817324651afe67486fb1a3513f69a0802304e619b46a38d390a02008c99d8d3b0456026469e80ff0cda21fc6a4923509f9131e263912c830b1b0c49e86c3030a096c37c819b030619bc04e8273033e04ac9a0928705ba1afc6d087879a5233fc37dc17323e91be601182730cda140443f418384e603f407f923b03051afe2398099268219bc04e8273033e04ac08b825b00ce034c37286e90ffa1fb436686f90e5a1bec35f8d1919ce49a48eb46fb8cde0274139819f0256096c6748d1b0f0e36220c2c6c30046351c49e819b004634f4139866d0a02008c69c928705ba34ec115847301320b3407f80670cda21fc0c246c38336008c13980670cde038c077846b09061204080887f0d86096c0cf8031022e04ac1498c5b0df6381c6938cfd013237a237dc19b0cde03bc07182730d86067c018829318b604ac12d8023090621fc07486fb04de158457a4c5ba6424cc46d646fb8cde03bc071827303361b0c0cf8031052604ac08b825b0046120c43f810108d6019c9a08c5b012e034c37287fd0d9a1bec6d08d2919fe1e1e0b992608df711ac0cd93410046120c43f810101de1e1a361c023090621fc080848108d603bc69e8d471a8a0b343c3419b8d8637d4361827303361bec16b8d9d16e91bee3619325033609cc3368b751b3a140416a802310fe19bc04e8273033e04ac08b825b00ce36fc7138d23012e475437d87e10dd6034c07e80f5196137263098607090a2dd26cec6790cee19bc6ce448584b60cb20cdc46b01de03a407186c3004609cc033866f0202066c99c887f1b924b849a48b7504b6067c0188117025609bc70292e12692008c43f810108d6019c242857b1b7e025c06986e50ffa1b3408080671a663434715803d02e6104403f4dc98046066c99c887f0d864c94080846b01de038c13980670cde2dd412d819f0062045c09582931b923816218917f24fe349c67e80971bd305cc9164dc988d6019c62d809701a61ba43f686f91a47019c69992791a19316e23580ef01c6019c03b8c5b0132034c914927a833703bc07480e30d86) (ReplayFast.packedGroup 6 0x120498c44458cf2066c08882d725c201cc33a82f704fb47a4161419b80a646120c1c02318f60cdc2634125824a066c0c18cbb1a99060e0cd81251a8e02640c18d411a724d0413e8d3d004631b433c866d0cea19bc6588ad31a6e34ec15e829709f909f66a0887f1a7a01ac6a49235004631b4037836d196234dc5ba84451965066e092819b04fa353219fc09f2255066e0c181251a8219cc33c838b1a7a34d41b78d491a6a008c636806f1a8e0cfc33b86730cea14742828b8f08662e242228464824b060c0928def033637d465a8cbb83da4bca65acdf10992008c6438cb115a637146b986790cea36c415e82971409066e09281831bde37d46cb827d033530b60378053011509f6241866d263e48fa0cdcd5d03aa02546e2810300d60b2c6f8847501a61bac3f087b7099219cc62c86770cc619b428e8505185a13b4318880e824b049470e8183024a066c9a081df012a375c6d4806b08da041c06986e70ffe1c2439a827d00462b4c653427d8046329c08781df012a36fc97f822b04fa0a5414c8cd3249e487c0d08ce71a19132e265912c95a7043c037809f0cde32c4569808696eb0a7407c874095a7007c02792c10521066e0928e1d0336184c3039323030604945698dd696d719bc5af84c91c4d066e092819b1c39081628282048337060c092819b1bae2b4c6b493411b520dbc0ef80950cda1404035809f0cde03bc147829523b52b4e0c1812515a62d9c3944ad38ce619e41c58677039a35a41b78e2719a613240d289b0959b027c33c86750cde482c147419b830604949a081df012a0b846eb8ad30e5201bc0cd809b021203c423f92451b7e0cdc67e86e70ffe1cd4566822b1b512b36084804f013619dc33a827d052a030c22f91430bba38aa0cdc183024a19cc33c838b1bae19d433782c11b7e2b340c181251bae36fc115806b2682077c04a81850ffe1b9c66b4185866e025439a827d0532334a092c125030a0b7494041258cea19e40c18185013e0b74337828f052608cc162819b0216009c00f934103be025409280f1090249145ba91f905ba008c3368c79020e2dac9134b75804647e463f419b830a19bc16e809f051e0a540c1934103be02540cd8da11b963584035836f020604943a0419b8306061416e866d24ea19d433c809f05ba19bc147829304660b141128027052a4d040ef8095004604940cd848301e2042465a8c7e833719cc33c838b2682077c04a867716c232d408480f109021474922819b1aa62dd46d1419b812a077c9a08cd70dd21fb4396866d033532d60118c7918e2498c035836f0e812d8633b866d0ce619bc6ab8dd1099214742828b8f16f20d7461641858cda0614567c0ed263d2b366a99315197506160c1934103be02540118185192636846db806b04560cdc5b08d05090f36dc6e58023192619e433b86750cde0b04664829901f209f439a87ff0dce034c232846f159e381c243844f159a105c6fd4b619b6e0cdc6e586790cda19cc1c58d6106de37fc5aec66f16be19b45b08b5d1c2d2b7e37580d295a719cc33c818307160d8c5b3889d8cf219dc33a866f0582073444e833715be2b4c2648d65262a332a569c66f16be2b4c1b7829919692b7e3378d57198237440d284c9135122766d68cbd1aaa36e40d2836f099226c21b1c0230cde31ec63f8c7109f60cdc1b141858306061444e8d89066e2b7c67f8d05809e453a67fcd8d1b1219e433b86750cde0b042328cbb08960a645674adf913a362419b81831b1a19e433686730cde0e2c6a9836f16be13246ff8da2913b060c0c2889d25e62b7a67ec46d24cd2b7e5b38ade99cf046c0c34b67809e01bc8fc4adf8cf219dc33a82c108ca2b7c19b8b670cf219d4160866f1982332c2648ce715a52d9e337844b159e2d9c14c84c91ba12b7e33c8675058236b465e8db90992112c56f8ce7997232c6029914e913b060c0c293410cf219b4339838b113a37fc084806b03be025463a83370456335c37387ff0e121cd413e8295249e32c40d0818b030e047c68b4cd788da034c08381051aad32c6084806f0cf219dc92781cb025205ba63ac6730cee14746d68d551b722dd61b784c90a0a2e3a44ec6730cf2060c1c586770cda19d423281cd1bfe19e433a82c10cee19cc337851d16ea0cdc44e84c913522d9c5bc8b5f15a602940fd8cb496eb19cc33b851d1b5a32f46aa8db908960dbc2828b88830b4d040ef8095004631e463d8c7f00d6041c23683370456034c37387ff0e121cd413e829505320a5c62f8c75013601640c2921f0216319c05f811b0342061a0c2c3370cda37fc2634183830606149178d4c952701ac982428389920a0a44ec66f199635940d2844b1345131e33986770a3a008c33784fb193631c42828b78830b060c07692ef1bea060c0c280ed25de38720c2c6070c260cb40c180ed25de03ac06f866f03d607cc394889d098e36fa0c1c1830e52061404f866f05aa131e14981110d25060e3378185013e0b541498023098e03740c1869318d9060e0c284c709020374337809f05aa0a4c01181830d26321a263c2d5250d060e04a8183030a027c16a866f051e0a54149920925be4914977934701ba1a4c01184c719251a4e013801f010d131e0118c7918ea317c1698045089603ec140d251015506160c281831af235320c1c2811a82060c43f42818306)) (q (ReplayFast.packedGroup 6 0x9be039826e8527027c149428b813e0a2a146c09f05190a3e04f828e90d3027c8944291813e0a42353c66d0d4d1a9633686a48d4319b435043478cde0d1a34fc66d0d3d1a8e33686a28cb3189432c43f580ea0fd2047c06f011d030604d80c0817f026c05f40c5813603120b7c07102dd155e31385568abf189c2af455b8c4e156a2aec6270ab9022e037808a8cb7189432d465f8c4a197a32ec6250cb90d36337834c869319bc1a443458cde0d12422c09d2229066604e8198832f02740cb419d813a06721fbc07507ed0fe603a83f88fe710c40434487813e121a3dbc02324e11e361d191628f17014c8a2408980aa02223c3c02319351e060118c988ec3008c649475f8046323a39ec02319151cde0118c7e8e6b008c63d472d804631e2384c02318e11c1e0118c6a8df7008c63346f9804631b2375c023190d1ba60118ca28dcf1aac34746e58b8a1a3a36dc0950236068c0c346638fce1cf20e4c0ff24c1071e0e4868d038d13b62e4845e89cf13a42739342898f06ec02b815c87f707b4287821a871b143c10e438580ea0fea1b5c50f03da13fa13ec7b90ec109ee16981df066e478c1b5872d0fda1d72133c38d0d020e120cfc1e323e906163b1878c83071b64092c7fd0e0d034e04980f9053a0114053408784f6049404e80230cde021c0f4819f004a00748e48c93190e02640f491fd035e0684908825b004631fc635927718be319c166806903c6010c06980a70db61ffc3738cfc81a7008c14a8299253a31ea043c1250046034c0438c8681a7049401180d3010e324a069c27b04fa4b8462d86730cf20e2c09280d3010f131c04340d38132096c0118c7f24c631ac638806903c60dbc0c18c67023205c406981f1193611d491640d38046096c6358069013219b48fe81a104021c7c3f086eb01a611ac23a85011935060e0118c7b18fe315433c86630cda19d433792990256317c16091c705322b6456b81f115b62b2c2dd82671935021e0c2806f0cf219dc04391f901b2060a263c12b10d2471a0b1c11902e2058a13dc12504b6184c303827b064e0df4967427b84fa049413d8023190e0614039918285070b0c08682fa84f709f4039812504f604440c2808684f709f409280231926329c0118c7103b2026416b92e100e60274336866f098e0a0c13d85610bb609bc0768031033d121e33792be888b008c642427d99c204920c2c051013a19e433b866f1479060e0e891fc824b04940c18d471a9a131c6a2806d08e6061413e8d3d1a8234fc0118c6d021e4b8469d82d1244201cc65880871a6e00e40278055052e0c6c6598d431a1e03e422681e3050109f66a08d351a7a0dbc339867907160b7c0118c6d252634f49708d3b0cf219d469b82bd052e27ea0c2c1831a8e04949708d4d098e35141cb847305be350469d82d1004631b4910807302220a0c6a58405030a34d48f484ec830b01b433681d9020a35fa0c1c185024a060c13e8dc50046321c08792e11b6237bc03986790cee19d465880871ae60af4028804f0d8a015414b8cf519861b946f5427d8046321c08792e100e619e433a827c830b060c09280730c26181c37d8185088a1e1c1934445821e19dc339808f010e1b1410e8219066212e421ac1ed0a2d06160c186fb021e1ba409292e1088a316c0ef807306da32c4043804f086a4af43ad87ff1bae36141148184886b1bec09280730306043c33984450cf20e1c043804f00a2007c04783fd25c232c41b686e9066e316c0ef922105be131c13786f90ac20c6c94892bd0eba1d843af87ed0f721f843c0870f0e6e4d3421a8d7b0452121a21ac1df086a11d426483e725ad1bee3748337024a008c3948c850046131c64782df0cde0c6c9488c6b09f61fcc64d46e983060494970844500e6008c63d810f1b6e36b433c86770cea32c404382bd00a2013c362805519d232f465c8db30dcb119c0d3844d12f911160c1812525c201cc33c867502261b9413ec44504fa044c16b82f68dcb044c16b833905f513b608982d725c219e433a8445110112160f580f0888b01cc02991c88673008c1be8c8485070b5c33685750ba5060e1418def024a4b8491081831bea12146ae81d51b8a040c9708c5b098e37b403680d30dd61f843db8db118b219cc33b86630cde24f4241851d1be213242828af516f213b42dd833926510a0e339867903060e2c09292e10506372c6b08db706de0cdc5ae86e51c390d8e118825684ab08c412a4283824a060c339867907160d8c97084451b7e0cdc3748283243a19b406c80dd0a010a0e63a8283066e37446b2836f16d51ba633b86750cde014402786c500aa336c23389a9135610cc4d14445824a131c16f81830ce619e41c5836303be4b8462d92210cda24f406e8483113a31d443f8b61009e335c37386e90ffe1fb438487350f0210d42e992e1098e21fc03985610aea11141fe808a888b11b41f385dd1c210d8e97083630dca1ca20c1c183024a111439441838306049416b92908df319bc422427b804631ec37c8c8f19460b44236806d072e10149254183824a4b849108daf030637bc6f884c91bea37c423a8023190e04446ae92e100e6131c37d8ded04f601b41cb80d30dce1ffc3c58437089237ac02a808691030b0c17b4183824a4b84222818290ff19cc33b851d0cde01b46da8e0d1abe0cdc2828880898f) (q (ReplayFast.packedGroup 6 0xb24114829704fd465607780dd04de007c04547db88f21f6a8c8c5bf231b09c41a251878bd21a528c1c2b505fb043406142f585fa036c17a516fa3321da28b5c389037e1a3a8b1c3070689457e26c80bd03a1456e51485a11445454e3cd9149a2321a528a3c5250a8545163dd87c6a28714948f7513589c62b2c283815d8f8620520abc15d003a055a896c6210fd144ae24185d88fb70e8c1fa43d98a821f2c3ed43cf879e00841ec47df8fbe1cfc88851298f46200a88ac4df0a0d38ae2fb85409c4f1e743e485410bea128a70ec7e90faa170a70bc6150ab2155c030839f07a1385610a83889c2314d401b44d189be1342706c79f0949381e29a8533006d38161a8868e9bff084c10680f09bf71f543f44df58ce2179c8d24df184660a326f7c4830ba937ae8e091a48f6337ac3d84ded83ea0e226f5c74b234937a629385c29baf126c2694dd180d61e1492491eb249a00341304dcb8136042c0784dc9803a09426e2c4d9232a0d5c078809b039936fe345868d08bd36f61cd841322e117ee2b587d30bf536e602d80c09b6f11049b3839d044536d602e82569b67497c3bf4db1872e10246d6c3e7198e0202402c069096220148b7816a9b47010c03480f71b46058c6d4c6f50db1368e0d480a69b430b341b783649b3b189c12b4d97808203fc20780809b1b0b341b793449b13135c0e84d7f8082100c1f38d7b998e01fa6bcc04f018135ce2e484668a3f037406d85d68a33147c33f85189ad304446b2c055228535860f1926e9abf04ac0f481af032d357607d8047089e02aa6abc053084a022a6aac6cd0101354e02b81589a9b145434747f580de1fd26a5c03f010135262be85830c35351e98582189a8b0c6418f83a7874e0e9430d4d43812e0b449024d41a3e2098269fc3a107a134f61c1837b0d1d34ee1138c9b1aa134e620d808a9a6f10541fa4d3588e21e221bbc3770d1d34ce01d840d089e01fc696d2d9015134a600e914c9a4f0b6417b448580e21212691c33703be061a690c39307c9346e03083d09a3305bc01991708e37080c054925f0e35345e1d083d49a2711fc1c24d0f88fe0fe2686d273040533fe1cd8cfd88fe45c267ac03102b133a6180833a99cf080c38e922b02c5338622780a899b70f542e2915698f731ec36e4cd7806a095a669c573070932162a98c8485730ae415b868e99970e6c8b84cc38f121bbc36692f51985332632b84c09987020400483e4998312c40b54cbd8f12480265dc39b070932e62b08384996b0ccc0c34cb3810247c40934ca78da20202651c48107360fd264dc6cd1933483c12f4c9380a64532647d1eb04bd322e2b18c8787260f9a15fc48101e10aee15f868b057532161cd841507a931fe0e080be98f749f412f4c79878e171489a855698eb154c1ea4c7186da4a5a56dc6f515b531b61cd83d498d719c43b6837287430e841cf861a98cf016415c845d0185317e0f0878898b701f48f98ada98b31aa48a446cb8d961a5262ac05122992e26094816e96f305d456d4b758cae16da195c05725e10c8e191860d06552dae01091508503024c1404b6180d6477a5aec06b244d2046332925c901b01d48b543f388e60fca35cc06d0d7109ee035827a9017025c96a480982024d62403c2d3251d201623a92408fff18948af47fd8226451a0b1c1d702c51fd608891e88fdb075c9ae47eb83ae344a3f3c46f259913ee049932e8047008c27d47e180ba09423eec66523a10206033808080fb019c03e408380ce020a03fc06700fd021603380848b83199c2e045c38cce170a2dfc6670b7d16f633385bc89a319a426844cd8cd213322a2c61f0a89151e30f8546830f02540c3425f80d6097a055c093015502be04980ae84ff025c13f4189812a06220c6c09503190f9e03683e6814f024c0534439813210e21f2c06d07c90fae03683ea87d301b41f4418b812a062a131c06b04c50986035826084cb01ac132416b80d205aa0b2c06902c9059e034816682d301a40b44437813210da054c093015102b604980ac8627188c18943158c460c52254c6210951129e31084a6894b188425243118c460c4234ac6650d290cee335833a89a719a426944cf8cd2133a19ec66b0679192630e86488947188425146978cca1a5a2a4c61f0a91150630f85408a87187c2a147d780e248c2381c7f50e051f2e3fa87ca8f8b20143f546bd8fda1af2392c7ed0e491bce3f686f28f131ff499b46b78ffa1ada3b7c7fd0f111db63b7876c8eb31dbc3ac47538ede1d4a39fc76f0e7d1c5e3b787168f871f143e147b58f8a1ed23d1c7c50f451e3e3e2878e8e2b1f1438a47d58fce1f723e9c7e70fa51f363f387cc8d832044360439990220e623e8c8110fad1eee40887d08ec71d8c3ea47b98ec61eea3ccc7630f311dee3b1877a8e4f1ee4393471f8fc21c7a35dc7ff0d751dd63ff87748e471ffc3914671901a19c2401c80b0ce11fae40186708fd320243384771900e19c22fdc7eb0bf51b063f485fa87331dc41cc40178d82005a35ec6bd002d1aee35d80168d6f1adc00b4af5866e077c1688364824f01ac0934adb823e01a490946db83aa1b6a56cc623253d2b4e33492d2959719949504a3d813e465a4d1c09f23212276312918c9103143c8c3487f8c4a454a063c09b018d030e04d80c28ab3189c2ac443f814210fa221c0a10885) (ReplayFast.packedGroup 6 0x163e2c986090b1d40ae07280d704413f5e8008175209131d6014801918e93c862a993409e333c6481581a71e413c660d481a31e313f4637a926e9d1b01d40388fdb02e63dda741c5c9017a11a273ac397086d392e3f891b9062138c67188e4d1c5a06947254e319d0638c40d38e749d0706a40d18e2e9b5b4dcc75d46b99046414c35c865726ea039406b8025003208840ac91f6913701d40378e61080a396235cc6b91046226c741817302ea414c03a806f097a10ac1d7885b10a612648d884a691373a0c41186b902e605d49b2807500de222444d842b11260ebc28391a90951212600a80071b591ae6741810126ca03949ba80d71046088403a807300e221247ef8fdb1fa211bc2b186b904ca0b4c7eb4e8381ca4dd406b822100de4db4746935f00de3a3c03a8e8900e63a0c2b18071270221829b6d37526d94d969ba882300ea01cc038936526be4dec9c0c5910c2e0cb29bfc07500e201bc73984051cdd4dee07280d7044201d442b886110920f849bd937d80ea01bc74784051d114dee2089054913b18d444e5379808201fc9bbc3bf0eea1b3a7d7c07526ee101c2068faea6ef01d40378e5907fe395a8fbc07100de47da9bac07120a64b3432b807306454dce203840d21a936ce6d980a8a6e300a400c854f07a94dbe2e39176a59b18e419792cca6cb01d40379365220e104476a5365880e101477152bd8b8e1a3a829d1b326ca039406b822100ea01c441188491fba4af4829536d9092208a9b2d1b301ca035c110936f26da039406b822126c94dbe9b6807500e2101c80d817520a54db62488830a57b01d40378857109a12b421684290b5e16b42cb83af10ba218429285410f9e4af44294d7f872635fa9b2c06f10923a2a9afc0e901ca4d7a9b0c06f1db94d7e31a84fea3ef3d7c8fb8e5300e201bc9aec1711cd547de0388f5f00de3a127afd1f702ea05dc7af51f79ee63f560b98fd482d709848fb816aa6b3009400c8158a00f0cbc1104fa781ca035c11083570435212642d81ff10913afe75f900702e63e9a8a4d1490f794d4e1b888178eda205a8afc35922bd4d46347934f89b20f429a6c0e701ae0bea41bc34f0715209e41b8826a697052499d9349a4fe4aaa9a3c07300e20c1c196534580ea01cc9a1c5310b214d0600c802704ad4cfe039807106454cee0a491b6a4e31a1c9385339884a023a99bc6d30f06101c1f2800900fd36860ec8da0a66b0b2c5b053338d720982998c293051a4cbe183932d86a20d1a991c1ef02dd060e07d81e1034e132467081832645329e24a8ca70f294c660279318a3cb01548f2532b89020fd2994c0ed01ba0882993c455264b0e7421f53238236069c0c451e98c7a1a82387c33705321c3c0c38005002247a2387c70f0e1a1ce436f880b000e029a899c35322654c86264818ca3d30b248f4531f821606c405f531d8756186a98cc10901154c566ff92fe939f1fa43ea85bc8f671f543d94875869e458a41cc83910ea23240a489ce90eb050c0a689389073241c4cc81451655209e410882d029a209a41bc875106e052441c4875828a050c43a46bf80e21afa989c07304de00b407853118cde0d3c347530b8c56190a8bac6b322e94c26028808ca60f149c2a053058bd617b494352ff89ae1472979c63d24ed4a9e345867d254d4b0629892c09c5746643e58e2b06250f6629383d90b794bbe26f84cca5bf0d642e480bd05814b5e1e183cb006d4b5602d80c6a5a70b8c2ef529f8c464a7a967c637259b1ac432d4d419a82020266dc0a1013600bc00d8cdb08c14b062d585569e5f0a747974f0d8896112478652bf859e1e228f1d1e30a0d4af63d184a2a55f026c015801b013a05640e752a989b21192352c4f90d493d9e7b98f67034a3bca952c3130ea61fec8d252a38136027c16082bb0b8e498a3a7c7cd0e9d4a6e1ab809b013a4a6a950d19915b14a7e3a68ad8a537135c10a81cca52710cc2de529182920c4c93f928aa51f10cc266528b89361292943c4a525030c4c93fc7530f4949ee04d802b003602740ac81c6a4f3006c0168250a4ef1ab4351527586aa026c00d809f005a45dc938cd9d05851f963f287e8a4db1fa43e68540a4d31f542df52678582038406a82fa9b6311cc6d85263803600b412b52619bf616fa19dc66b067549761809164a4ab137c26746c98d921292929c0e101aa0bda706ce0d0ee1494689484a2a49f187432187f10f921f142f78542a497069c791524785b608e41375243a60e49068f9926ea47f0b5c917523d80b6030a91dca8314da0edc52d52378bd217d425a433b84ee2004932833aa46b08fc120861aa467191c3df8506a463025c16486eca45f08c41374d37873634da914c11305e70df4179522785a6079c9265225844e0922911c057021a0a9c0615221822648760f680f0a43710347d0521589020fe2909c2d505ed4846119828aa1830df486043e3823e077403492e5249a49ac35d927d07c60982892c5272249482e24d84ce8a8f149c2a3520980c2345a903c44b08923bda902c2e9227148062ef86c70fed35ee6bd83e48d331a6426751fd807647e622580a8a3df132421b51e98532029c37092caa3c71f0c40151e18232047c77351db826e47128ecc6bb0d9d475e2a98256a3ab018401b51d3821e022a8e8c537239318fc30d51978aba17142e380c684ff))))) (q (q (q (ReplayFast.packedGroup 6 0xbe640f926a85e701bc03a8ed300de01d4117812100e239bc75d8c8d0ebe0ff401480190f8e05c40b08e890a2614542878ed50fba20ec34782f30b92171c1e985b909250bce238807300ea01bc74f80e701ae0bcc2a882cb05a63acc86082f88aa321bc039807500de3a7c0738065004e493493e81270aa121be073807500de009c04b855085e7039c06b807500de041c1798eb28fbb01bc03a850f1daa11c428a851300e63a7c646875f07fa039c07280d700ca00a400c80270cae124c2b283d10d1e111c1bc8219034207041a983591c820a2c049804301f602a475492bf0db11f1e0378075045e01c473787c70a1e3b540f284710fb920ee1bc83308fbb20640378075024201c4737811900e63a7c75d80e700ca450475982cb020e48b23e3c06f00ea08bc2818ebb02423a2408287dd0f8d20ae246882a8f8f01bc03a8c8d0ebe0ff426087c70cae1abc26a8493105b159434741838096060a3eec06f00ea01c473781d700ca339c03a806f0352390407280d700ea01bc01280190342068c72f80be8e3706a438d47c7905a0ff403a806f0052006441583d1076a3b22117c06f00ea048475d806f00ea01c473783fd01ca035c76984c30d7208bc8038e88845f05c428288308243393c117807500de20ec1178e4f0242124e03a806f056e3b242058ed6856f10140adc3ff1da1048691b84931c9e08bc91b812101ce01d4038806f00ca009c728815b26be0adc7648e891cde39640f284c708e2390402380fb089e450475982cb05020a5414c8551851a3aa215bc7dd10de0ff4038806f10ee0ffc72b8e6d1d0e07942588d4d1d5a101426382b71da238fc07d87c7008a3a5c2a885b882b7393c117807500de056c41dcebb08030ffc75c415b9c9e01d4037815b26b239620adc12109b607d411787dd0802056a3eec0250032135c0a98fae82b704841178e4f03fa12c40ad41fd80e201bc1ff8e6c82b708bc727923710de048443b8e5102b61a3c7d786ab0d66195423b88a3114216944488223110e039c06b806f105e07dc0fe883b1d0606dc3ee82f91136201c73b4891891a224243bc4db01d20394038806f005200943839367238e12c4011889890df01bc012801902b2318a200c67d0d12147215bc06f004a006431286570d5e398476886e9112605541dc83b509ae227c372889082b701c40378401056e3924739815b0cae414a200c06f08024d6472b42b78962039c037802710de0adc43b8e611c8e056c7c58c6506a63adc1458e5490ef1a3434386790d160064013865704a245d419842b78032009c15b825090df12c434583fd21aa1a2c0378e611d36157c632886f10ee091c44f4e519c9e01cc03793591ca1393e2068e4e9a9b3ab46a651b182ea3436686807ca1ab195c8fb4e5b853a02aa727c407045e48dc1fe841100ea435466490f88a8b14c42ab422f87fa00a400c83d1004a00640ac822e89e346c41bf449387fa45721bfd34d06ef0dfc1bb422f82424e0c23b935f246e0ff4038806f080e10147248e6109621514117850322b908be03784f10aa6393c249822e89e3024c04c8e2d08aa396a117c06f00e63944113822f00e239240f28065249a1bbc93e87b909e2098434880e901ce01bc2b085d91cc515169c1840726be10140378e61246e195c2a25383a6be48dc9ac807500de39642088fbb26f7195c9bac3fd09814dc61a98198a6db1d4c18a53659ca6101c7d1535fa6be00640378025080e0564729535f80ea4d647d151bb8c8646ec189534781d200a492bd367010d48de9ac8075246e101c7db523780de39728efc22b16c13196012801918c9152612383150e9e15227dcc22704bd3e4e16792569f170abc3f0415b804a00640ad4f83a5b201f27b0c07500e2406a756c025003206f40a94ea78052006426a83d09cbf39ec1a881969cab3ab414c886e98cb0d640ad4c618c6a1962456c0e700de009c14a828b115a38cc14b8e36915b0a6414e8e909137221c174886e8fe700a400c862707a91f1e237806f00ca1f1c7538097059e1e2436c85b901d2035c0378029003217142e38551018610fc74b8e3f1d960a6c22580aa8f8f039c013828d0b8e16e23b0c7f30ec11b0618383468ad318f49a34567a46e15a2090d35902411596014801907aa17141e8454587fa16e2259c5ed062512b603a807321390d0620891048243124442d812100ea01bc72c84111f763edc0808faf19f63ee40388f6100e63e2c37d849107fa035c01480190a1e14242868f7703ae05d463a937107aa3e0c347853d007e089c6a886cf0da61c8c38f824b0406081c14a81a106da0d6c05f8ef9034a0a6c7b583411f2508b61fe8123805200641e84121880e01bc72f83fd02421ae42618e5c824301bc0398e5100e2392472980e900ca4d7c72681d71cba3ebc44d846f080a0ffc082865702420f8425684b3024608bc1168093013238b49938e5a845f01bc0398e5105a63952116c1d723bd048e0378e5d1ca6195c63280731ca23184113822f0246393c3e387ef0aa6151432188ac824708bc11686c0824301bc63280731ca201c47248c6100ca207c450936d05a6493493592490026048409183eb0ace15949b2536d80de39529b2c6430d821fba9afc50f1cb94d062988558a3ef16e42db85310ab946c607380d70b72171c17b505386ae0cc22c9c2d323e9) (ReplayFast.packedGroup 6 0x159631491cf0d2914461ca8449086d13c62b9932a895b08e44d14489821e4ce2229c04d081614fc1df42b792c225d4123896283fb174407785d2833f016c05f417b843645d410c412182224ce208ec08f011a0374013c02122e1005e0cf8017004e101c038806f1ce1009e00b933f033e0ff4013840722ba4dfa032c4d903a1012636e87250495009e00b81fd00e201bc9bf819f004e01247908e64809301c400b806f03fa0ff499f8707033e009c3f98ea726fe195c09084f11cd2041c202846f00e6399c0328049044e208c435881b10ae0b2c1f083dd0c5a4cd413086430e561fbc3fc86bb0f4e1c1408e817b03b612da0fec407033d009e20381fc802f067c2038017004e4cfc0cf82b726e90f8e0d880c0856f01bc32b82b686ef190426042f38936128a116c6952236469200bc121045a05c441583fd024208b40b8849110623a9c40c810503ae067c20284070fe64cfc073807300de111c1bc82f30dd2391c751845508ba3b6c1f18eb7002e0ddc024925b1d350f8e0b882cb0911005e0cf839700de101c2028ca1193a01cc751812102e2075c082849106f2391c374881902324cfc07380651d6e0ddc92d88291d36089c00b916d1ac244e21bcc0430e350bce013937b267d08b60cf840508de101c1fe8027267e12b411682f322ba4df2179c0e501ae00a400c902b04363e9c2b283d106fa4d1c3f9807300de1364347845d08a6171471a8e471c7238f472186570b62041c16581e3013215845ae422d895a067c202840707fa1fcc013933f024201bc75387c7268e145411683791c8e221c22e821505e50de63f986571e420de42a785b886f3195c9a3846f01ca035c039806f0d1e14441bc821905e60d641a981b31c6a38cc71c88ad1c5e01241138107059620741f147c7880e0ff4664937c895b067c01384ad267d15961c0902a8a230ddc19844ad880e00a407480a326ce0ff42b2802900320f4407280d7095a455c26c84c50436195c9be44ad805200641e8856508c9122608281d708de046440f43df84a215721bfd2cb0e7248c217cc49f0c35009e013812102e6208a091c1a903463c6a013c19f004e048c1ef882e8247009c037812102463a2c40c81d70232019417c810524590be6039806f1d420b4c7634123804e4cfc0cf812107fa01bc1ff846f1d9a0dfc17c812303c63b1a091c11900de019491680930132391476c845502450be603780e7020e0be21bfc07300de3a8407382cb05f3450475a402780de067c01383ff1d99009e037812102e23a2c64a8781267e0ff407280d700520064013821b04423e9c1c0935107fa1592117c60b0c320cb2013c3fd02424cfc03781711d1632543c08ea7004e0e041bc882c804f0ff4753819f00de04840b88e8b01ca035c10c80270aca067c037846f192a01cc75087810242046499f868f06fe144475a8edd0596041c0f284b105f1009e237807300de3a840738027038206cc1ac83531c8a39f41458093008603ec75582cf04560f8a0e4c1e5096205920cfc075045e067c9b9822f00ea067c0e4841121c10726090807100ea067c801822f02e60064013810103921b346a891d720ed07260cf822f024201c403a900302e604640e484890f8e143c86f81e51fa1122603a90dd033f072403a87dd033e432c0cf8821024208bc03a80ff1ec205cc24484ad05963c8469d9082891301d41a0419f87fa20843f98121045e07243ee807500de1d7c038819f1e42208c0b9807b1ff63f9c806886f1e1e221c24481b102363f32437c07100ea01cc0b98feb007a035c0328093053a21bc0d0814307f6489480e872508e2489a437c227059631ec437448980e201d40398feb05960ff4037875f0fe6019444381b110ee3f34386809503be122456f488781ca035c00c8219043602fc060851308ba45d243bc07100ea01cc7f582cb00de1d7c07480e700ca009c0d081b11f9a02540ef8d23030e3fc419993270516406414a82ad08da1d041b682f290df0a74053419f8fba21bc0b9886f00ea01cc208909f219a43cc1658101033d21be03a80710822407a410c22f00ea209c117807526f6208241dc2e906e9209e206841121f1208620690f68fbb0df49a642f381ca035c81582190a261454104c1c10d1d0726090822f039204f4746882283930484117803d07fa01d4039807101fa05dc17987dd1042075c7f58ffb081a104424881c92026407c36786d30e461c7c104807100ea01cc7f58029003231d41ea8fe70a7a089c174824a904308bc090817701fa00f42488d0c8fbb0bcc11780fd024200f403a8071092220843ee900290430ff4090822f05e610342088821104e01d4037875f00e200a400c8d252026406c80f8657269e13c2413c11918e24d32410c2f3045e04840bb8820903f019491647dd83ae46c23e3c49110b5124e92f80a685e704840d08826845f01d403781211d760bcc2498e89045e140c037807500e239bc0eb811902e20594915871d01ca009408282030342068c0cc8e7a8aa306a407b80a8892701d40378ed300e239bc08c8551205601bc03a80711cde3b140f180731d3e0df475982cb0926041c244926b100e024c73d81b11c81154603a806f1da601c4737850f1daa07943ee811909260854198449380e601d40378e9f00e239bc07280d707f6086476a837d03ca3acc165810708e2)) (q (ReplayFast.packedGroup 6 0xc3c01b53cb813a026c0e753c985a634ea9dfc349068e027c30693bea2cb188c8b24c7b98f649da9e3c1cb039e042c11053c58cd2199c61a53c38cd2199c5c94df58ff637d29e0c2d505194efe356919d06924ef616e86a0a7770c1c31e93890659387633783071c3a18f451ec345147a186a9dcc6191c3a0d1416e86190c161a8c1a2867d1e1d4ede21984d0a76b189c337830d0a6a186a9d9c4e30c621a528c8c52b23214c2e138930a8cbf16a432f53b184220e2a9a9d3530d2d4dfe183937ea24f10cc89385bd04e217d41a4817f223d1d5690087549d1b04f474653af8b2216349d6c48122e143062e290c0a5df189c2e2913289a3199c40087ad0fd21f5426892ef02fe17d42e1827106914eae11b8250a75305fc26953a78c724e96183939b86a64e6a9d1c6650cd230da9d0c17f0d814e7e1238e4b9c96493a991c66926454e763e2876706e94e6e1a383450322064c256937e8ba318ec2e8525da4ba21d29ccc4e3237d4e5e14e8314a72b0e74221481d8d5220729c9c17f244d4a9631691ce9d473a8c2f385f325494e460fc81aa8e27188c3898717233219c42f98312981b137c606538f848e281a9c6c63f0a72186a9c5c247141d4e2625683449d47187475153878c3a37aa9c2c2471409191630e86449d47473c3b885ed1d45392e2f68e4aa70705fc1a34f0f9e1e0a329bfc16f06592b8624e8ae0a227444c5f9537d860e0d32727c2e31c9d4dee24e8bf2a6eb444c593536d848e27ea8dec4d923794dae1dd8fcca6bf18843e25167a2ce4c1a9a8c14909493c3e29a8f0ea69f0eec92853378772128a899c66f22654cce17f918ca647126c9284e278776389a990c4e918294c760a49052a61705fc1a452db80620a32965c24723454afe08580be921f051448752858bfa18042c54de984e237a2815c499205538462af8559079a38423a7c74f06294a060758218a4a31884928525b8c42496c4015271829222f292ec4ad113d496e3d1933aa4974a0499d4e4f83ea0dd2482c1fb03ee241240ec6350d3d1e3e3148665239d11461dd862110061dc4727878f0f96114414d881ca46f0ea498e5231a6da19c2913c34f0d8148960a69052a3e707ec635459b8b364c2a829d30520a531ee3068c7aa3af1d443a987a30ce217c425351d18c7a1a8a8e7c6231bd51f0627187c0a38f19bc18391d0a383138c8f151b1884e015421651a38cce149c7acd1670a85273e3338527139d3d067a085dd1eb138163378e04a3430df48a68444a31f07ec0fb8952923b24744d94e2b828638aa606c4e3181945f63548e54911b005c446515da3ee157a8a3c2d50525446e0188033052603bc9b347dd81d603b43ee50f3806600840ac50df8c4a1abc34747af82921eba60ec62d18390eae1d593669c3b18f43534a598cd6188c92e45e58f461f3a2f1ca590bc617942e187b309a529664008e1d0f5a296286ac3ab073a155a120c241046615623eec293006a4d9a3d8c6290f621f72860c3c72581427e0f781310331414e8d28e518fe246e43ce8e50a05b17e4252502ba4fe1292725ce4b0c9140762d085de9fd7314c61a86651fd540662d08e40a0271fc432444b38f8a1dc43f891990966190a806c5250b3249b2801ce65094915162d485449fe344a42534feba25e1f727f3c62f0d292fa626f84e317d13f560a6814911a11f7624d92ee86830d043ee4fcd8936375c8d084a2917705340a488ba9f5f1eb43de4fa78042095a7c5c1e907153d8617882c49e4303ac1104f1ba31e1922787c2330ab93b1625c85169d670f1c2ae4ead80c211a2754c3c908d13a9e1e6824f0ab93a8e8cc83129d3f18743108b309d3707a40784e97879a11a2746c24306293a0e0a4814d118d38763338e1c9cf719943e287f10ea921ce00b88729cef0b5417d491d83f22472734c14d1ccf12a4732d27f062922de0ff88b69cbf08e416d82929cb716542d94e558c6a1a8a727c6671c9d394625285f90625393e2938e1c9c931994723c6291bd539068e086488acb138c2b24e3d8c5a37aa581c66b0cce2c0a71ac6650cce2d62653c101194d1c3e166870e9a87077c6a1437981ee0de2717c68324e137ee08093369af301ac913480583ca20126a8c2d125b50fce08083f29123185c4484d4d808a396a699c1771fa9336e26a8cda9a4b07849904ce181f63382686c0fb1a65202e168880a8a2311b42884ce783e206622a8c0430aa1332626c8e8299430b648a04c9d82624c8a63fc599228d058e034816289f703d427d4c7b869e0d1a0cec66f033a00cc8fd8c7581da495a638c6ad23d131863548c6098cb07c44224c518d52468a434c2db10d129662fa84d290cf120c16e80f0908311fc6de45c19082170443349a3842a4bfa2e0c099012e170433386231bf522b639d91990e7e188c18885f30ce1227e1838324913700c400e825691274dac001800f1af522461a3834d06a228f2443c10b18fd2126424826290ef185c2c8486f82ea164a418c0ff104120b68f9807e9057014c942482988fa0b742ea482190924cca40fc6ab0d4520761dd85468247048c925902c903318cc316863118a11c962d187248fe7101c41347ef8c7e14c42c54341868245f23eecedf0683101c1a047c794c61c962d28ab08e370eec1dc8a588e0b089c169825e8ba704246bc45d18c360e842d8c539006d) (q (ReplayFast.packedGroup 6 0x16849658a2a89970c3c545445188a24e9c144830f165e313c61f8c0518960d4c2df8c3088a30c1c22893bb274e132c622830f0c3e2cbc1a988010fa246446218875244e18fc256819126fd11469d384cb15e22d2c1238c45061e2ffc30f8b2f06a62e7461584510ce2200426c873f0f5a50641388dd70695132e2658bff274e187c1878b2f09a22afc61a88010f5a4e4c4394abfa74e2cbc43a827112bf187c93444d18c3e2cbc5ad8c390ee21e7c5e5895e89974e9c30f830f165e0d4c55f8af715e62bb429384d109962b9a55fc30706a64e9c5ff830f157e187c59788010f5a19c439f93d902fe21cc5a38b95231a506612391109baf05fc2a38dd697ff4e9c603852717fe0c3c605861f165e0d4c5fd84d109962fca60ac61d1c7a3052a0bd2b1092950561389260a8271dbc36c51a38c3e1f1440091a30fc61f442ef829727fd0dfe164837e97bb187c80c4451988a30ac578845117b949fe93f84a6a823449c3a4540fa76203c2228c66708a150361839389113d502e333861f0a8e273a9ddc353277539563548e5527ea13e23e5c7cb18fd50261238a10a61705fc0e544cb90021eb43188ad3099605fc17f834688a310cc22851878bd6133a2dfc4df0c421f142df8813230d40b60a4877122ca1e7c81645bf90021eb43e88873261616faa03c1492461151e21882e90c3e19c439f82a301461fa43e68547075e1182a02c7c528071d9c41d54018c6245268a485069287137c2718942a7ff149c2df51678cce459a9fec6690cce2baa9fdc6690cce30ba9fcc10f03a14fde16e8c50a4d31fa42939268a2df45bc18953f58d5231442418e5499eb007c67a53f388f613e23d9c7b30b790afe03a82bea7e3129c2f293069f9b043c0474de988660eec1798fcd0f4205fc3ea8de906954f6e1dd93daa7df137428353ed874e0e129f5c61f23454fa60e58d530399399e0a48e66a7cb155c0308250947b19bc51e53dd8b5e12f29e5c5af18c14ee633388028ed71b1c3b546a581de0b7435253b7890613e2352c6ad0d494e8e1748a46a74305c428353758c3a3922925c2e91495482e23d8440a3930ba43f251278f5a133a88fc491174d3f9e2718fe6a2274ed402d81ce9fd70ed49284e9fa5ae155a70ec2e90bbd37ae1d79250988f00c401a849e85134e9c1444bfd8796156a5efc14924952f5650382e914992cd606e84fe965f19943338c52854311ec21f428985423a7c1448b2f168d1f4e3fb87d30ad52cbe5a28e3d16690a261508b2f16620a245918b4b1d3e126c5ab93dd22612cbe14482a11d3e2ff45ef8b45165e2f5458e843310061ed49ba4b2f97aa2cba5fec2a11d3e2f7c5fe830706a60a241508e9f188e2d1440187b52795311e58e93b716652ff67248b5897bf2d1471e8b369797052494542a185120a845508bdf1796188c5ea4bdf9796188c9e2880310021f443da835317be2ff49d1817f18470c1c9ec4bfda24e2f725efd323188a2f8c2248fea97974f1431188030f6a2ffc6038bcf0866444a150c2a10c460d4c8b18271153e199c4008deb0fa217a42df4b9b84664f02150c28917960a843118bd517352f6e298855a97ab19a41a986270d8205fc40193230f6a0ebc90584db277238725cdcb9b060e126c334862310061ed49ec817f10e62b4c88f8c2297370c1c334862310061ed49ec817f10e62b4c5ea42a197be0a8424d86690c460d4c40187b514e24e8488f42a18cd2188c5ed88030fd21ed433182a095df136c35142a195de0d4c360916302fe06440c982711bae2ff45cd82e908960a825efc3070cd2188c40187b5188e126c5ef911f02fe4f625efc78f17bd311e3c78c4697974f945e586690c460d4c360916302fe09c440187b515a647245f853e5979619a431188030f6a0d4c360817f15a62f225e5c3530d82458c0bf8271179544be897920aa7970d4c9c188731bae2c942198b58a76b072c0e7810b01854e8e4398dd717ce10cc6295255803e00d41e84bfd90ea12b431e937e979717445e58bf717fa472621985e29e1f189c29891c88f6310cc3d84e978cce4e8a6facdf50ea60c442f985ed1bd521ce24d92548ba319a43338bf88ad313642e280b91d2d0a2626c85c50c4e19bc14483c5078e0f342b48f0f22b24a94439830d279a4ed401882410ba216da952c09b01421192787c289078e3c3c439c88d10e6005c3338889254a223a787c35309b24f2c2b48289079a0f149e6863d1e1d4f6e24c9250a76b0d4c35a4f0f8062127c9da46b5861a0d122b4c5c50ad20a241e383cd078a0d4c183922710ea0f7c0c88193095a4dfc31f86b50b6e090235ad3db279915a635a92ee87bf02741a342898b8a3c3c1ef856909b217141a9846927ca026c05c860d05120d129f2c4d90b8a11a49f2809b01724ed49e64f0f8b8a0f7c78753e782de0c8a787d2ef0d6a13642e28469013602e443a82899e1e039c14493cca7cb0d4c30c93bb093d0f7e01a80210a660f7a9f1c48f09222c4a9f0c44108f611f440e53df8a5616fa5a2c6690cce2d129eec4dd16792d269ee8b4909ba2cfa9eec4e309be2cd29edc0e705194f661a98346a7af169450b4e418c3a39029eac3470692027c18653d3813a027c1a453d1890645529e7c0d501be088493d53cd86a60c3401b93bb83260d1a187c3530d82064c1a986c1277606440b7430d861a) (ReplayFast.packedGroup 6 0x13e200cc4ff1046006427f917d097d006697980e501ae01c40378025003208840ac8c208d731ddc1df44ff89fe1ae432084be8d73215c42d883310f221ec27186b89067225442d86b909c621b2417c46f22d513fe07480e509fe216c9ac882f00e201bc7d2939321cd20be4178835113208b2417c83526b203a407284ff00e201bc41988a1105e308407280d7200d20ce42d807109c61ae49b090231f8205cc4194835a6b221ec45180e501ae01c403788351842088419788971161229e40b8c148eaf1d5c19ec3010679225e88b87f10f3a4cec44b44b5893212d2100c0fd040249cc03f489590b64e0c07480e509fe225401280191066056425f81491f81226642d88a709c6137c44c5393906a138c41753839162138c450538182e605c474751d9a3b20202364c6c90c854dee03a807300e218fc9c0522d8b0e2fca762c4d51d8937ee2378dfa9aa3077c6a8516f8d5a45ba5adc0bd16b52d5e26a8b5693471acc4d14ea78b923a9a6a6c0f91a993d7e2e38f5e970319945c04c1f8cde307a8b5c069245936361ab916a88c707646c6446188c61a242304d7b881a010403f47ed82ea37ec203916d0fda004c0028d7aa6bb014c8d753538f8a1dc43b39199272e0dd29a7c2f105de03c29a3c05f23120552975d18917b14b2e028808aa59318ec2e786a0a54f017c1e8519ba3364aaa934c6a105ba1cfc1a481370331479e1c391b185b248828d1c6ab0d420b64953516f869e0e22802d16f18293e967d28ebd02e640128c8c2c505860bbc1494f6181623d828c6c055011945861ae9352a24f0424061470f81f21c3a83dc55f0ab214cc1e850658c2e18241934fdda41a1b3a7d6c5850c3536261ab82151b11146e26d851a9ec718fc2c84f5f8a6a09342ac424184820a4a797c0db1e413a2e0f491c49cf707440e6812b25592cbe0768441010d206640c8b2e863f0c7c30d429f84ee0a7a724d07b1e920a6c8554e479ebe3a149ae8e5299c30c046704e3d83e2071a6f4ca1b142e0ed450c4b818cd219ac5c04dd78d0207426e4d0a31e5e419261bc0a1186d35ce6b990a71e7a0a6c8394d739ae60a5c14e8f349ae73ca414c906899c30d7419e4c758d1e4b240e64c5380c2155a622c04719c1310e1198290846b185c11a93e4987f00c46e44c39a68e07340e8809d183e04ac02f8087186f0e7401b4c2f8c3a39ea612c4430a660e742ae4c2198423de472e81751ec5059608c81649843308473881771fb930860b881731d15307e01a803118ea471260ec11b1a464bac6a84c1586ba0dca4a5c94b1f59302e31f8bff0c35302601e807e980704d430d4bff86120c2c01b4bf7802e21325f9c2df04dd2e3685990f5066e40fa116c629045925465c693c691572fa44a848a79156229c26e88a297d702f49544be78c320c924a5c94b201d2f8e0bb8eb092a32fac2748bf6929705cc76349439286252c27489449293254426e8948912701b44494bd980be05625e9c63917392f2e26b90de974b04b4097861a8f8305243e04b9d86160c925c6c1ed03952d6e26c8d7296970d745094b2f8c56307a58dc2d90d412bde23f842c95e7455c6db843b22c12bc621691b12299170e13884310b852bb628b852109e637fa573c5a316352b8629385bc861f12645464029861e00a474b8bdc8fbf18b432244518cca199c60443df87762bca014c30700510d2e1238a00805300a41a583df165e0d4c3ef8ae115e22cbc30f84511bd22d2a228cbe708a22f4a3efcb2f0c3e0d4c5f98c0b08a22fea1a5c029274e0d2c14486b3042a2cbc9dd861f09ae0d4c5508af11346136c9f4817f0a8f449c40044d38c6212dc34a434b965e187c1a9834b1842314c2288c348697134c597828909ae0d4c54487df15e2151c318834a8a8f2b9c2a38b8c8fbf0d4c5ca8aed168e091c1a282710fbe4ffa2a3d40b24a214fc8d144d3984a302c24c8af7174a2cbc30f828909ae30e49dc87b527b205fc2698547048e2d6a5acc8170d2d1a6631b86af097216fe2d68658869713a434c869502fe204c2df834a8d3318c4274849d0d321a525abc6af097214825aac35303220d1a579c3b9175500a6579802907be2bc4334861f06a62d2c293941522c52d2e603934f17c52bce01483df278a2fec570cc1327b62f621efc3530512135c33785cb21bd00a631e8029274e19a430f88010f5a2bc414486ab07bd253e24d8ae0805300a49d38873a78a2fec609925b129d00a64398669005218d431d8b57158e132c5aa402990e60a24355861f00522d5c57893b90f6a0f7e9ec817f15de133a014c2890d564eec1a983df0c4a00a2578c49b26f521ce14486ab27760d4c1ef8b470c4a18d4014c347005228f435044cb8b32468a014c1910d560d4c337860b093e00a41d083a909961cfe9de834489971aac26b8461036202cc97f84f301e11146274873e8513132c1448451187a199c9d38c15187d114614493a709961144625830f189a18a4601835318321264271830710e630ba228c30f08a2199c265828915e2473c3c78c1c95e318747238b528f57187471e45b18a6e16c239fc49d10061ed439f44b78f5612da439c87323492afe24d88738fe2191c39fd383099d16fe13891e727fd132e228861f1c92132a268c63d2819132e228861d061e132c74b84d1186e2d643b8879f17962572268ca110c3a)))) (q (q (ReplayFast.packedGroup 6 0x323e237947f191e0e5ca4283e70ac63c027dcc2cb1f7144fea3f8ef1020e00fc04086cd0efa11ac781848308fa3bfc77d809910b612c47728c9d1dce3bd40ef946a93a7043c716947f007e52020cbc23904620aec237806d052a44fc774810513a60d54161867d0d12074411c8eef012e08ec11280311dea0d141c4947d05a2065c97294631dcd274e11c823113a60aea647cc8f0f0912262448efca9134acca43c37d1de5521642d94851dca1cc60f58730a90b12c477e8eff084a143c25e5483a27e51caa40c101010144fe7798f0305b2043c89f547f880e0ffc7168efd01123bdaa3ec1e328f70c6c772547986363bca1d4c47b0751477e20b80908fd7025c8ef42658ac20b2c6a08caf1956389423784711df23c0c77f94751dd23bd43f58ee503e609943c64d41800600346a0457d813211b4712426587da211c2be856100ea099490786cd010200e40b78135181551de2ee8f00a8eb01d42b98f01108e46c4a39c5dd1de151c69238eee9ecf10542784f0786b202c40e84cb787fe101c7664b7d8cce2df2294c5291ecd25ee545835d146525066ba844f196d23de47b829b052e3c2a47bcf0705323f8a478c90f128122d645a88f112fe05244bd48f18286051456148b591ee22d40a688f096fb19a43358b7ca8df136422f4fd79fae3ae2a36c44f08923beaa35c2cd10f551a60ba816899233224a138c90a8cb1204a3254678c4e0d8aa32d22d0b0e00d41c25463a4b2202a6eec4bf1bb9518603083d6a84f016c313839d284d517e312833119dd517646a88df029a22caa2dc48107095166923923f05853f5631283311901252602d894893a30e741ea499b80260f92465c8cb13a205244cd49a183e247ea487cfd5121e2682a2bd457149b29340ff81f912cd293652681f712e5515e47288d903f622ca9b6ca1526da293aa2ac35702ad20ce223883282b7101c0ad545382220242a28c111011d3f761ea80351fb9513e00f803507a94bc602f92f0a89b175c3f7544b8cce1eaa457c6650cce22ba441c66b0cce220aa24c0a5029a06b29f2c14d22c944de0fb8f6d90061c540d544a589360514252412382463db23d9c1431d45133621987b3099940168db8f198c4244a2752c29b05323dfa4e7c61f139d21662e4913690ab0c0480248278b2e10244134847813a027c9be88471086209442c934b10a93a4e0fd939c9c7309dc7524e379e324f92719ce371d2638cc14b8e389d270a6414d8e9290ef183443b54479dd614fc77b5445813e02747485443813e02741a883489d230d3c1a44e379c6e3a4414e8ea49c23171470854418b8a155aa07c359281d1b9e33686e6a87f11a423283af08620f62a1ec667270d2d661ae8b59182950d63139434a87750ec64f542f880e1034a178e0ea877101c7075439820235faa1bd35b0b19059e08c816684c7089c1314cd780c2335c1ea538fa71e2a92a1ac2b104a550ce2fb8310a863189c31285b8a81f4d3ca07542f9c0201844a4542d844e50ae1658260a8531df43b9542788aa0f5aa12c52524d927560808d7a9293189c636493393aa05244cf49019202230c0a689329287250c4a48956a7eb18fc19650d5a1aa10fa63dc1ed03d231ea8b7d3f522fa31441a786ad22dd479e1a18c65147945be8f3916e87530ea49b354238b8e15628d8c483236150860f88346a83f019c034806d1cdd506e344868b03994a3e1188db4896f12643188acb09c612da92bc4d70331449e0279126a04f495c1ce80869e2b127494748ff8c42188c47f4529a836409c78a43b3853a0054004872b24be1c8c6a6824b0a520ecc936541d8b8a157aa0dc1a91e290996169826497cf182c5f3541986fa09ca9bbc041072a11349bb941581ea02028c3c1fd0baa120c351502985ba0a4a34ac4df22321eb48c386949e3f16848b34f179e2e069c0d18f1e9e2f3c5c0d49028a7cb4f9477c540b8042022a7b6cefd1eda06947bc4f699ed206947ba53e59eee06947b54f159e3a068c78a5027834e409a55bd3e51562166455b538b95624e2c51453e58b42167455653ab80a64eaa024c045053a01246a647458e3e1d129edc26f063a08f29e3c03b014d4f161ab81cca77b48d414553bb880e3eea9dcc2390aea09ba3a1c74305d94e9e32085b8a3ff0b348ff5397833a1be29c9c39708e60f9a9c1c03b00fd4d866b68874a6b305c47795273812e0b2414b8740a49f015404584210a4146763bd86e2a22f014c12b825113df171c2ab49b593de232c0ff89b4a057043c0f58220a00f1abc2904dd18a6216a42ac49d38222274a5cfd3c703d6072a5b0c05102b126de0878220935f11e41d18384801f37441f3800f002a2d8248bc91703fe07ec4614917922e07e44d74921a00e2e7c49081f9136d401e80389f303ee255a803c1ff03f62342150c39d0541139627286949fbb018412c4da98cfa151269bc26b04a133e631c865a99831684458c61f249e17a42f38f5889d713ac56f48a380c230da450c6af0972196244cd1e309b645f2418c2cb1061225e1a983470c0a0d2404f91330b924672104c1c3041122562e482f490f7019c67c483d813e026c15d883c90f315ec69b486d83123f7403f44538892114a42dc473072e0f9242bc13119cd20d60f28cc0906715446d481628eaf1d5c3b344ffa0564aaa072c0ff0101006600c80e501d2) (q (ReplayFast.packedGroup 6 0x32ac2b08d4928d23be2692c1311dce077c77a472f9df615844d745db9dea04c47738133022e00c4781872f0e1a176c241847d1a4a3bfa2edcf0308a604c477394791dda04d40998031195e32ac2ed85611a923be4a4a946983be0c3401987eb261b11cc9b38efa8bb73c0c0988ee702661cbc986803128d2176c77786911aa1349677d8d25066e5252a49d45b1df11cbe0998f0302623b9c0ef8095061a51e4776806b08a62b7c235872f006217542b09492a92b51a47775493a8d23e4c777546985264cb414645898b02162430d4d6586660a4a186c30d1e052de62038d651c5920164028ee4861b0b1c018830d05263bbc1688ef4861b00ac163802516f200cc00e8031195e32ac1869469291f09bc7d6c57f1f5951a61638031027251a2a38d32d095a0d32a34d33126f9506601a945b1e054ee620c8efca69b16cc55b8f008fcf0b6407882fb09064bca213c1e30da201a4229946b1dde1b343be800b00261e2416982cd1dda3bc42138e2d248e15842c387e71df1109e11c92470aea109a6bdc1e300d2114c0ba922d1af61b34368877d0dea49bc0098f0328ca3be423787e728d61584a384d7b88a632bc6558d7b1dee0e8403f83fd080e104477c8f010af60fda916c1e30012001401f926f1dd61bfc91f92f50ac21f9ca478ef89c4b3bd46b0c1e31dca077c9dc4b75802205ba18fc30b026a0c7a437c573135d20b6240801105b2211ca3e475d8ac2158c780842516e912260f38ef487eb1584781848305b217520b4c2d300e23b940f18ef319424d34774836d02ea0da43ae930d2456122456f401187ea05a40088ef901da1034a0c8efc82d3114c0b484711dfe20b44378e2c905b05a42368efb00223be477e87db88361e320b4c16907eb38b40088ef928d23bf20b4c7db1dd2114c0b480950006002c77381ef1dca3bd40ba882d1ac105a622983f502d23bb40e988211c491f6e22983f502d23bb40e9826103d238b47738ef5012a0b4c71244538202041422943f58ac2004477c83f51c5a1f6c403c41b1df91f6e0088ef901da0fe21fac56100223be40e980ed245a201c1fa87db07363bec77b8099008221ea916c16916f33bb4410c2d31de9201e2b08efd00223be40e984131dee010443d8099245900460b48eed00d6074c07680eb08de004477281ef03e607ac77a8ee71dfe3ba416980950a0a041456f8789261a1e444038e2d080e1254a498efd1e0620842b085630bb23c04348841f1dee51b44148b78a92705a477680111dca3bd416981eb1dd204144038e2d080e11bc4108f0300223b940b48eed03e603b407585610ac61764780917d0b6d201e4039492a3c30ffc690480788de004477281ef1dce02540e981691dda01ac0f58ee9020a3bd4169924d2492322c77e401188de05a4776806b03a63bf44038ee9020a00442588eff03e23bd477391e105a60254926916b249205d4716949319170ff421284211e02322c77b40119dea201c774846f020a1fb47168efd02d23bb406c82d30022158c99c8f00900f11bc0b48eed04c207a40f68e2d1dce3bfc77a81010962201aa49c0d9011d50666de8ef6a4b348d4149486f82d23bb40e981f303da3b9477a886f1dd148b64d78efa9127040c07f84539dd209847164169a8f205a211dc57b04dd05a67818ee501d608ec1378169245a15d477c84531c5a05d47748ef303d207b477391e11dfe3bd4449883488a73c0421394728477036400f914d0476114c772423b846208e4777823b01b23ba40f48ee7069a3bd4779833728324962a48c411020211c443d52599dde3bac77882bb052e27e2449c6f70dfe496497a8893044a08c411c8eeb1dde202c14a829724523bc2449c26f245a15842ba8ef91e0211dc20483e888a738b40ba8f0308a6224aa34c0ed01b2511e20d80270115316e17b8ef082d303ac13785751e0248b477c856103a6036477e8c5b1c5a1024a238eff08ee51e477284b102d20fa2a23c1f303da3b942298ee898b73c048a691e500a62f6ca2388e69127224c78043e989620fa25bccd511ddd224e07680eb0aea1752229cf031c5a03f40e980ed11263bac01f8c5b00fa3b9c36686cf03e21bd43ba8eff28d249bc25880131df23bf42c38dbd135e3bdc2298efa91273c0c71680fd1dea524477c84091126021477f86cd03e21bd45bc8ee6a92303ac2c3922e912703f40e980d901d61024258847711260b341688ef11dde0a9417b4849820221ea349c4090ac62122213c11105ae09bc8a68f01004200e40298055288e3bdc780840b0222023c213841b1df211bc1c986930efe1dd41df8447088651b2213c427291f161c781548d880e5202a45c11309095216190861b074204d424f5483872e0f9a244c00b24dd098624494831e0105ae1ca84528023078c034816b249a49ac93e801104c105ae005800d02d5300e0998c02a3e347c404041698f0645b40b4547d80de0444078547583b20b343c4546b812e0b44926546388de11b42388ef91df63bfc7819475135d47561d091d48d270f9c2b085631e063bb43498bf28243048477e5317a62e081a9dccc9d1dcd4cd616382c905963bbc77693b91e0535961ff8ef700aa0ff40464c8f844e0b2c237806d020e0374241847d1dfe3bec04c8c8f1dd2076c28293350f12158c3c88f0128c60ffc6b28ef6a8c711bc24a8d65240d) (ReplayFast.packedGroup 6 0x11bc22980cb024238b40338f0305b203c415f8eef26361a440b48ef4857f11bc0908e2d08a6019c77a8e2528d649f47c9423d9df203bc17d846b01960484716823d1dda521c77480fd1e06120c23e82bf1dfe3bec92480991af23bd215fc1211c5a11f41c6423d81de0484716948906c9032e0658d271e05032e0028f01066a032c9dc8ef881970cd411e8eed0ac20fd47818eff01960afc9a640cb88de0ff42298295000a3c040908e2d004a004429e82631dd6154c1528ef71dde0e4c04b8ef51af2492406583e4866b00142b08f010b6e0fd478182bfa2fa07f2131c227007e520412587270da908f62b080111e060b5c98980e300e61f9c0fe4005824238b442380050ac208f4776857d247e114c775803f04c63be42048f03010211f424186cd1df63bfc3be885b1de612c4a3d426385ae04842ed8e2c847b001442380110ac63c0c77c82d9057d0016002823d10c10986131803f23e108f6002859726f5065e11e826e800b3c0c42381211c5a004416c80f108a611ac240847d1df23bec946878523d600146d8803f1dd648fc0cb8eec800b211c0908e2d08fa3bec2408ef9251a4bd436b878523d6120c77f846b0822114c16c81971dda1614002947900fe3b947799141101900160908e2d004a32bc6558005008200fc77b8eeb046247541908804832f04843498e2c824304842b08705066a0984778412182423c042fd84f11df2048478081971dda158ca39826189e23be478181211e02211c1308ee900de004416c84af01e23bec229846f080a120c1cb8eff07ce14149248795092a481c39cc0552299065e2788ef91e060484780801105be2fcc38281970bba316a382c1211e0217ee088947289e33c0c4168ef1066b51dc090cf0302423be420e84f100420232090c1211de24cd422982611dd204dc77281d700d211bc77e84250bf64d648c68ef707fe213c9269249066a12ac3ae8eec8bf73bf421288db1dfa10941ff918d1ded16ee20e857b232a0fe2257c47d05b251f2255c46f07fe321a19ac46f011e479404680db1dee007c1ff839304de15841f3400f9df23bb40078eeb066a3c0a007c2cb00da114c23580dd1e0611f42418efb1dfe02645bc8489001e1bb43c4856323d61b347808efd22d6355c716433585960b8c23e8efb09063bfc5bc809908a611ac6478e2d007e44fc43d81db1dd109fe781847d1df6120c77f8b79072e0264112806d08a611ac6548cad04ba08c411c8eeb1dde0b2414b84890dda49341bf85dd0e72492413f83e507ce16ec25784ab0bf60cd477a45db900e176a377d4190475176e1b4801126250e1623f8385006a2fcc781457d80224d6c1b4c11306cb3ba4779831b063a0c5c7728d7b1de90c3616586d124fa097a132c2cb112615842be82651df5032e25880ca85b70b7c2ba9312830f0e6c7b34137804a2dd2065c16f1dc9009601980cb1df20094235930c804b04dc0128ee8826f032c77c947f1e06098471685db1dca0c34034813708a6061c57a8cc2804b3c0c0c38453026e009477680cb1df2176c7728069061a00740eb87ed249a38b49248364826f114c2ed8ee515ea3bd40658ef90bb63b9477e80251dda01a41868f03030e4934368927d05b6158c1f08f010e0a45ac09b8eea85b70c340128b5d1dd904de8c08e2c804b1bbc77f802505b63bbc04b830d05ae3bc444985db1dca01a477a81e30dda09f40778011026e3ba41b781e30a021a441b44137804a03bc3778eff1dfa143c8aa40259e0600947738139026e00c46578cab291d2bd60f18ef4905f11ec8aa46ef9e06176c77281e501963be4258830d022e114c93581878066061a1b2cefd191602320c3c0991df611f49b34025830e3c0c2ed8ee503ba02540658ef9061a045c012802b00220b64229836501e251f40898e2d1dd205d441743659e06176c77281dd012a032c77c8069061a11ac23e84830dde3bec77f92f5072e12c45bc83e4830f3bc477a8d25112600c41b28af5030e35947774d2591263c0c0658ef9006603bc16e8ef51dde4c3457a438da51a3bea1b2c0cb08de3be20c3c0cb1df2176c772809503ba045c186926b1dfa12c477f80690dda09f4972920d08c60d940c38ee906da06841c64af581963be42ed8ee5012a077408b830d24d63bf42588eff00d21bb413e92e5241a348c19b8af50342118c1b6838d1dd132e609b81390b1120360ba8ee88197032c403c4811e05032e0199171197245b436988071c5a032c776880d1de23bf420984191a4a3bda43cc8791e01203601882d728d1032e4038e2d197245b436986fd23d60ff4186825f29263bc4065880ca9270ff4186916b800e020212fc0e5000f001c12f4cb99dea176c772811703c649bc4038e2d1dfa05d420c8ee91e02518ca39880d8bb63b94034830d0066203416b82d51dda3bd477781e3012e32e4229924c901b176c772830d022e00cc012802b002232bc65580f128fa03cc0898e2d1dd205d40eb926f22d645b404a80030da63b9c03f813702720ff4208880d1e0151a6781858704dd32e693e8cb91f2534966cb8f008bb700cc78194692926176c78182df1dda349416e81271ddd34962ed8f0305be3bb403581311dce0b6477888931a4a03bc04a830d006649f4986924ca8d3176c78182df1dda0b7477782d91de2224c77a80ef02623b9c09a8133195e))) (q (ReplayFast.packedGroup 6 0x385678d91be9c1b0a242e491329baf14f42d94cbb885e32ec2164db38b5a4b3a6d8c53126864a542c54d97865e0afa6bdc47b21e64d9a6bcc63106ba4b0c40b91a69acb135437345478302151a6b0d2010c85355e26b919e9a8304f4985438d8c420e32364c1450d9134e62e48e049a6b189c95e4d278b524b32391c3cf07aa016c8ab43b3a09e402c0ba8ec28493089c035829d008a024c39583b324be1c8c35d80d304920c140a091649763187c3108bb09a4b14e41494a6580be0f5247bca6511ee3c22661c113044132be5ec855a8e9f1d3c63f4cada0863fa40ba8e9c9957153c2da4ca98c4238325bacb7524ed0e1e356834f070d326e02383bd233a02a2647c6230fd219c43e68753191d326612387c92372323ea1985429917188ca034c878c4640b262dc0d10b19303e1ae8aca97fb199492d47ed88de1fb25f5c1d704052de60a1814913591eee31d84f30b9a1a7a3d3c3c72839159e31987a70f76159a5bac6ad07120e1c8d886a0895f11ec2574b5d88963b2a43ccf0d20291c6e38d887914e52bd602f90f307a9299605188f71fc20a747f749d381f600ec6d9928c9277028c14c8dc892130e9c8b848cb81b64a02449c031006a495470883d490f348ec38d83b514c51c6e38d923a90c711bc6a1484f9196213c0a2814d1211213e49d8143165920d608580c4905f1acc988482d8c761a8a410c47523dd206e02e8059039d203613b93de900f1dc42f78540900b0eec9f847eb825606623dec12b0f0b07a40cc475d874e0fda397c4df22911c9e26f9233099d1c1626f86950f7a141a377c6ef0b32167c53146ef94ca168c55646ed80a6023236fce070ab51a4e92b86e68bf7188c89c45dba44e21d409892470659164e1dd85408afb14c42d58bfc89e311a423284af873a4d9a244c4ad27e9114e9b88344886f179c72044278c5a18ac60743f58c5a2a321c6c1451c190e161c289cd02862ca21c2c145029226521b4c0a108f64872008c0111e7e3cac14b8f3686cb19f43458386866b07c49f9430d83e2471216dc30723b50b3e3058619064d0afe35983571c2909fe65b840d1da5099631c823b993a0c9a11cc073001d079e0a69349095106262e3855c830b12641dd84a2826f172414441218cd2188489740d78b922faa068c6170c120c92067c47103ce1e22065c1571c8d01f622a939480e30d5c1c5402580a234e2004c47101f6112c26481890e221c340c286df086e00240544011802242a414d907480230a7414c906a801b19fc6eb400b820a34d2003c10d054e484a002c00b1dea00140088eed026e3b940908e2d001a3ba40ba800701a20334079922d1e0601f436684271fa100464108006801b0014089800b9de2001c1668ef4800f001c06781371dca001407981211c5a002c776800d02263ba40ba91f4801b001c002812128c60452005c46f1df211c477f8f030b0e0e12003cef5000e3bb403880cb1dee009404b8eef0472026477d800501ae228c775800b000604dc77280dd0242003408a8efd00221b3437a8dbd1df220d477f81698a1e20ba008c1211c5a001407980dd0102274c00840cb80e2002c00181371dca078c00280f3024238b40658ef102263ba42068175248201fa065c071012e3bbc0b4877d28ee08e400280db248e08ec0654169824238b43668d971e0205a49234071826e3b940f1800501e6048471680670f121b34038823d1ded032e77c8561095501c609b8ee503c604847168067000a03cc3c486cd01ba035c06a8025195e32ac00681151de60c5c18e800f1dd600fc4e9887b00233be42088878801f08c48ea400d800a04841b48e2c800f04dc7728ef503c6001407981211c5a164c09b8ee51dea078c00280f301ba04847168efd02ea3ba40898ef1001e3bdc6de8ef9080e001c001800d19360392007c041047a103443d86cd001a3262002ce2500e2003c77c800501963bb416581211c5a224c0088ef70082103443d8d4101321cba008c27f1dde027c038800f1df201d400280cb1dda0b2c0908e2d1126019c008839b04ca493404c8efb08f203c416e8f0284cb003c77c826522e2003c4038ef884ff01c40078ef9000a032c77682cb024238b44498067012e1fac92685610da208f477b839b04ca4cac7814265824238b400280cb1dda0ff4186423d80821034a4040719dfa01c42388efe80e3003c77c88411dee048471680cf001e3be400280cb1dda11b42068efb04ca26ba007c3db000a032c77682cb024238b44498011001e101c2378f03047a3bbc04f82dd01e201c47728af51036001e033924d10f649f4003423d9dea032c776822b012e11bc0908e2d000a0b2c44980671ac247b2065c0cb05be3c0a065c00505c6032ca398f008197032c0b4c5751e05032e0658ef9000a0044137827f2625032e2bd86ee800b04847168ef1000a3c040b480cb1dda0b5c2bd85da81973bc40b480750022032c4038d6c8197114c778816900ea032c0028f01024238b403380111dde025c1678f9323d60afc11e80f108d611fc37684891dfd08f611e8862857f0b64781423d8ae63c0a0b4c23d1df2032c00881691df60afc777809f1ada4d6c77680711dca04847168af510420fca15fcef90196048471681691df64a343c291eb057e3e4c77642bf847a0014780801105b63c0a0b4c23d002202849ad8eed1df2) (q (ReplayFast.packedGroup 6 0x2d023e3c9110b421f1a488c72514d121e614b8f2490c70f541e885c5268120ce87e83ff220920ae82685dd208d1d6e00786ec8b77113c02383ff072612aca1483be85b70b6c22991c48b0b0d441a2458188664daa295c46d0896125495880aa88c7077c6a883370eb648340c543e9926a13e21b1ce5f0581095635592c882c70fb465c80368277185409d415f9e1a21e42278f10801f014c8a680db245e003c118815f0aea15fc88b415f82c616ec0af416380a6453406d922f0462464412b415f80a6453406d922f001e08c42c0911681c71724111400f80a6519c118806f0846105c423914d01b648bc31f893d04aa003c0b1842301c6211c029914d01b648bc1f4815f0c7e519c0378231127a105c0cd8255001e045c0798b67196210842c28fad02724cc480783631e0a3d6c7ed8fc91fa601b423781a71a850d8e2ee8f0b0a563fec7e58f5d1fde06a4431415f8842108c071819b02be17748614255a29a036c30792830b15058e5d2853104ad057e03780530462211c49e914d01b648bc31f80dd28ce409c007815f174a14c4947415f80de014c1189467108e453406d80dd245e18fc49e90270742057c007842116ce066c658836302c604e4998416380d2211ca338c0b1f5a3c3c692825506660a540b1809320ba368c2318f9e82c7001479181630dfa3cf413e8da086c7014c8a680db245e519c31f806f0462211c49e80dd204e0e845b38cb10842105c23783631c42110c82b8f5310663ef21b1c46d08de440a0afc053229a036c917863f0846211c0378231127a10840cd8b6702be0c9c1b1855510560b043408355122124f618591a6926b140435586a08fc327243d589c08b0b08c43f782568a5701a40368ffa812f025c04c90b08927177486843e980a6453406e863f28ce08c40378321204e003c09a91ae863b283c1748a5481c7014c11882570a5608c45f9857f0ac216140cd8f4907fa105c18e83e91b6a11bc029946700de0f1c07192e10fc252147b290211ffe3f3ca4181070efe497c2498f130556449a249c043034e47e2071c3c3046214ac5f9856103363d241fe8417063a0fa46da846f126a027404d80e3127a34c47b290211ffe3fd47e78f132906041c0218299034e124c3bf4d3180a600ac1188bf328ce0c8424f8fac926b0f0c295823117e615fc0cd8f49082e0fa46da805328ce01bc96b8935026a021c605493597e615fc2b0846f00da0ff469890211ffe3fd43f080992906041c1648fcf249249340ef90108a57014c11889350a553d26710839d0462014c49a826f01de095c1e3843e9c4346541e383629b6b407c18d90e08a5714ac13743e987d21084658905a8fc30f0c04e92d70272302a1f4c31d0842105c1fe805328ce01bc3f092e1248e24d42bf8fc302c61bfc97a91050ac2027c71083e9073a302c1d4910a8fc3066c41584210fc248bc31f831d00a60d8c2aa8db52299388623791089b6b0a5408482c10d020d5432c83311e92368c7d449358c7e105c02987ef126a162c12a85c90a6e0f5a3f0c0530a57036c8a6431d884246fc0158033025e014ca33823100de45348748e2101b636d43f0922f063a171c29551bf80a646fc8a65109a90644228dfc053046201bc06a91a6a35f3c3c12b51a7a5ae095a49ac93506c5467e029825686c7014c1b149358fde105c960452ba68214c449a4435886a1482266c52b0999467635585169bb34c3c6ec855ca337016412b445388a60d328cac47d264946462d587ee90cf027c4334c5f812a317a5a6c03f194d20c62038830966f2d342748b36a2d74c8462045bd889216f28b3c34f06894526980832ca28350245154ea59d4a001289fc6a123621a8a89cc09705924932899c6ad00e144be2e48468a15324242ca475782fe1d5a835c61f22cd13c6346868b09e140b60a4890c896718742594c2d821e30b280ac5ab2681402e3df81ff15de141a3abc75706e5275e04d82ba921f09bc92382d7057523c648788f113ae050c5994c858056054a49acba51da5240e0c09411255523ee0308c848e1f069c387474582060bb43a28206870b0e1449a814d120522e697e88b911f540061fe8080927f06040a1919b0355146e0fa851a9267042c10c490da6924a2a467c8cf126605140a18b30919f24fc467814d121904ee09d85b09fc319ac7204fdfa0123f9429f900095cf16845734e4b8b42392a7e8c143071a17e48b24f679ef64e047ef4f618c42188c5854f3f8c42188c50d4f3783ee215274fc61706163a7a488c659066122e648889a5029222e2488c14d02862442795c29305753c6e16982d1210d3c260d18c149e07185c30686130c3248d472f90290b193c0630686a097af12442468bd68bb70c2c2ed43e988ee0fa20adc40502b53bfe1ab93b09dfb03fc0424efb86ae3d8261cc66f187100a629e80288d4b03ac352470f83be1c3a73ac4731ce93be623791e09def03d49c14ef58076505240cc64110313b163578ec48f771aac3dd47bd835e1ef2779c06f26b9178e33485e29de30d548c84df58c4637d2777c62123ad118e0818462983b077c60e4c398cf230e2265c6670995206631488189ddb0d3c9df4eeb86124e32774c78d08c93b9e0858db89dcb18743118b4687c7042c1f14ed380ba46ba716c299278d32de16e8df084ff32dc13f90f69c4b13542e283c708bd) (ReplayFast.packedGroup 6 0x3bc06e80ed095a016c17b816f1ae63e944ff848f11f1404613685d6a01f14c431f93af22e209b4a2648d1a6ea2342520d3751ae6494457249798a3e1fba468ca2b151625e40f38a40918f211c2cb8ba9186e155a3d8c21d0a6218fc31387811e1e2e9409a81391842048c46888bf119a230446387b11189403627b8fa51286439a7a4c4170eb64d0a71ace351e913fee4d7846092ab26d40fb81fb12a93fd6376918d0abd3fc631e9163095a3cf27f7c63d09ea1a8a7edd2d5224e10ba7e9c14d1951309e8b58c269f9f4e1450f4b3581b22cd27e5c3071f93489c43a909f09113ef631f8325064e09b40b686be801f003c2154f9fa2b230844a14f5b860e3d6a7aec39b27593d6e11d94709ea70af48cd82c0912332744484f498f562cfa3d7c5a10f5d3d16979848318e13d0e24182d901e13cf6355830723a20cb427a8c9d02de0d34018933098b718fc16c8c5a8f5f2a3c3168a830c82239c8ad87af15353c963608c9d06593c8e1358f629e27120c6b645cf8b9e17340784f1189c61874365480f8cca203a626c6650cce3132194c12906512e9e271822c93a3035c664806113a122264448ba69023126c93f92aa8a3731ac28d88109e1b13542904f0586b23b4e05e84d903993a7e359821500e1223e26c888e9d1748d41484e77860e07cc0f894710659399684f832c9c9f187c9364e43869e18f49798c7123ce21d271fd1870d41389e06e80ed0431381e3568e069b97372c22584491e85372e86b844f1e89208e4118449089e390a601c2d907152f1e8e28baf89ea207a42ec85d039d2eae35193d10d412e7e8af8e4f1ddd1a9e19f86a691170d64445428385060af258ccc9d173d2bb630a86192151223614e89fc899f03ac601406580ca133c4469445065e372a4dec8fd24e101960328a5a937318f491392f30bb613d40cc4065911a133c4de8aed00ca26e209bc499071901961a786ad1c1a04dc30285fd22ce2d5493b86a1002e084405991bd15ea0192576c9bd17562ebc58c49bd978e22342678aed137316e43e384c102ae22f447e8fc2917b26f44c689b9137622f431687ae95db00a410a9133288a0bbc260886789ae2bb2062c10d0189005e00b8866926b005c49a4163802e058a09dc0170275384600b8ed29c0f005c89f4dff802e3a7a6e5c01722dd2dd600b8b748dbf005c36f4369802e0da2449c017112516c600b85b09b8b005c8ea48a3802e228a3f3c0170fcd35b600b940e9817005c6054c37802e381a5ffc01726c11ad600b86b4978b005c9a74bc1802e46c25ddc017186d2ee600b8bfe976f005c9ea4bb1802e38425d4c01725ad2c5600b8d6c9627005c9104ae7802e372a530c0171bfd1c5600b8dc481e3005c0784037802e00da267ca5b1486133c38a8ae70d522ec44b48a6103f6219456ed1e309b64742531c17f265d1ed6732933a8e2b133c57386a90c4a22345d887b509aa34e443288030f461c5453188db10ca07dc0a281ad236e2c549a98adc94c7219445e89b924b626323dac7b5177123f60a6814511f91ed65d8886510061e8c3da83bb14c61e8452f4a63a3162eea267cae7099e189444686a91c1a298c3da83bb091e4c8c5df44cf95ce22345dc8bb1099d1ed64328ba91626496c49144cf90ca200c3da862509ae1aa46fd835310ca45f426d8bb709321b048b1817f04e2133c4af8bc0977b0eec4914bb797522eec3d08bb697572eac2478bc495cf2ec45e38bbd14d218b443291cf15ce19125dec86517792bb600b86ab15d937ee69c8028977b40645de4bc7978e2c6658c931d1255223652d888d145d300e00b80ed26292ee64328bb91256496c58c4bf78b9245da1b8c37104e20b8c96f4bb390ca39025d7c86517b92d7692885eb270d2b8681486a0911f0d6405e8b5b039e10c49d4488d942e29749a588da910f016c443488b8b9202f416143d988660f62444c48f175d1e8621983bb05e61e843ea8ae090d7389c80947e3a20243ec264903a8bcb1f8c70e43df97660f7c5e341858b2617940c2476b90761dac70e48658cce299a430c0172799217674581d09017171411146e183d206bc10c4229808a0a6c11480a70dc2202a429c1131ced2136601816e90472d7471f40179046005c197933e907f0e4c1de482390d620fc411931d10a50e3e3598357071d0f968b68dfa81d305d40b88c6281cf12e48d940758bca1502039d20f0d9a0392037c46f07c9006624c84a6802f005c42680191e0a01bc25c886a80df01bc00b885d10c23c1443585ad109901be42e801700ea01cc037886501ce18ec9a280e9085a2224446888b0c5a168489290a11dbe358407f826081d321940738c6100de01d400b842d111d039e073807500e6163c07485d690cb218442ecf0d17ee3c4442e859710ca187c03a806f0cce10a41d794249e233c1400b8f0d109a16bc4354f0d97ee01d4037842c9e1718e44504f05a67e19041984eef86b202f42e482c49d370d642e38bca9c43032403f4db583b6080a3e9c5250fa5368630f900c8fe7186c1a193bc82b71fcc0ad8ed69aa3491c44f4d31a0da195c8394cb9878e51025a4ceef062617cc2fc8ff0968304e49da4b378a6a08c42ac4a55889613ea4f9c06509b21a2c23449e3a71e28824e4c9e313b613a44f949c18ba64a2426a84ec927b1a040e54935813a3a6a488cb49166e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d47164893805a224a6abc3fd1c39081608282048fdb03f43f64bb1863e2ec261cc6b31aad1b1633b8c38890f1aac7f7431f8a660c7a027c04f0d8906fe0df815680a319e433a82c5090e0b0a027c01d033a19e433b866f009e014442e4f338c464d4a2a3c66b0a8d3c46333926084cb0cbc13248078c3e201a76ec067243138f603391d89c6b03ac934495f8cce257a49dc2e31275274e22589d29127007c449425f8596097a081c10328e9002e0ed800a801307840044e1d882250ba102c1db040926ce335929e8d6b4f4c35a45c39116170c5ad4997936623240ff89ec916f22dc4cb4db18176017c2344ccf96fa39024fac9131c81163e814858e925b0ee41db892c92bb02e403146c98be2199c22889f50d922572657cb811c81309e32187f70d8e38725b4c4bf21d1244e0b1866b0bce17c433389ab16de1b2448940a58cd6199c3018ccf135602945b44c0d842a135c6c4812b27892d0634486750c362e945a0488f875e223a5dbc5310882003c23e858e96bb0d4c0e842fd85620bf259bd11d093d2b5624e84e90a8d2b3e9d18a0095731ab44164ab5981a309a0cac3510066007435a8bb7050a06540784aa79c7a13e2413c827080a102c7644a67886609dc0528f32945f2cdc12849fd8fde2d7245ec15700091fbe2f884a28f5f48144fb46038cd6199c56a45a59c4e14622cec3591a690d8ea2d8d130d3d0c7e1e2944084db491c1364235987e472c128849f046d058e1b185a50486058c31e866d0f5e189c32088470b2e14c411a86ab0f7609547f780f1109a0c7c45e8557075e16742e6833106463d6c53345cd978a085c1aa838a8b3b30fc8e5849f18150c7e2d287af049e165c29880610aae1a2c0b182350d563fbc00e8255003e0a3416d86c1145d08d63d785310b4a058c31e866d0c4e19044238597097e16742e688bd0aae0c7c19882351ebe180c78787b11b89180e2d282430f5e211c2cb8dff0fdd08d612882350f1d0c7e2cb8531108e22f42ab863d0cda189c7a292f318e2180c7af835516ea2a9c4638dff063e4fd4a3289fc954f189c69f83171251180e61f8251046a180a45ec63d0cfa171c3518c3f239609445dc860384d645222e6c4bf0a6218f43368627108e165c86085c528821bb449483c504d6302c1288037148204e409a82cf06621ab47a292f30c062fdc8b8915508b60d040918c21117a24922cec7af0a6215840b1863d0b2e008402c824f00c2014c2ab867d0d161a8496485cd1be2458c21787af0a7a45c42ce90ad1e6a16ec8574a6796fa37d4533405d80b201740e84a2f848618746fa8a2716064e1c2f4862d24c22bf413b8ac48f6703ac42645a586c61ebc3138531108e16942be81630cda165c5ed83c318160ebc9a085c50d161a24a11849f22b204e488986c116fa28bc5be87b314cf2d7450d47b396ba1ecc9c3862d139528be3d588e093fb12fc27c80d915e124a6298934307364eba2d2c7af0b2e4d042e28bdb24aa4f5c33e85312846058c964828d0b2e1ebc298942326821a2c8b1859d0b8a2f6c32084c125d63e5449481490b4a296a4bcc63d1c7e1a8416f832c91eb135c359919291a3171c8ba459d8b4a27f45338277145d147e9568cae82c7058c1b1c3630cce16743d58a9082c7147c0b147b1826a0c9a1c0ca5b14be40b451741638f5e14c431f81630c4e1904423859726822f6ca118675075e1ec419883810afa0f0c5dc897911ea083c42693f5095a21d44684a41825e2f624bcc21511e91ec63d7859717b60ebc9a085c50d161a2433a85312846189c42383810afa0f0c6058bb90f622ea48ac813922260d1c46848f5a6821a2433e8bdb0a4223d428e49298b4a236a47cc6890cfa14823d8c63f0f1f09ac1924381a7ae16943c78a6a82c7058c40c859d15722a9c54886651e210d8e2ce8ab48643036c6dc426d84de0b5c15e416386421ebc2cb89290796058c8a6841712f1058e3d786270a620c84423892907960f0c5dc8641097e1e042cb81630c7e163431f8acf109a4fd20b1c7af0c4e0c8449483cb108e14c41e18641097e1e046058597085a430431f826b006e058c08b8ba5026a09b42e3900d06620db41aa922711f20df41c0836304123b9a136c7af0642190425f8597085a430431f85310c4e24a41e5884707862ee4135826d051a3a5c3c08c0b006e04d45d2811702c6125c1d78c3f0ab21a2434591131fb61ec41b688f9201a48a452049298b2e1ebc298855b0a3f090c6fa93751c69003e007855a86431ebc2cb85310a3e171c2ab863f0c4e190425d8ff50f0236c41e290f307360e849a18341062e0c847d289239246123c4944db18c8212ec2cb87af0a3e171c7fa87810a62508c12785571ebe18fc3138847275e00dc1e88c0b022e2e9409a8139201a0cc41b68355244e23e41c0837d0d1e116c1b148f989ee3e7c82c903d1f82408c76e81a3252d23d64208db08a3f147c12187ef9bea4f5a28fc64109861ebc298863f0c4e165c2ac8bdb0cea147c19887ef07360e8418b93428fdf1ebc2cb8bdb075e14c42ac86750c7e403c9d7886301de0374256831700b60bdc43a8f0f1702125c520451f8b2e2f6c29885590b8a462431f92eb231a23e43f793430682147c567826d095a0bdc91e816f1ae63e9447a48f98b2e2f6c29885590b8a462431f92eb231a0e6c80793af10c6) (ReplayFast.packedGroup 6 0x18c63882d90c820e7c979917b05ed0e7e356839e8a03489c0c88500898b058c6578641014a018c2ed85c722ba1b141d782e302c619bc18384c51e1e125c32487f10f3a128c444848d0eaa2f42262c1fd0b6e131488746c58b8e189c10a88f50d8a01f603e80868bb702940b188350c82176c052439f89ae08541cf40a580c6029429888710b8e0d5417882ef031236e4161809f24aa220c1498c7125e61f9c18394209107058c74b8e4090e3018c0528fcb05c6058c489895e90332e946ec40a580c6190405285c706aa0bbc40c85b705865164a1182410c2e18247329226873f130429043218d5a18f463882d9230d031631e8e3e814b018c19080c502c619042db80a51c810c86031864110ea4f0492a85351e29018e31380630a620c841ab88710b8e0af41628189016e18fc92a83d1073e0e6c8e38e5f20521652438c0630642190430e8aed0d5a31c49798f4522063a7c0388eff09b6131414481f50416005c57380f11ae6220c8f1887095db0c840b18e9f106b0a24657432180c614c431388350b8e0d5415e82c50312016c92a83d106420e7c8e3483580c620be7e589f4851f18fc256828f067e3a2c0778aec9047309404348198b6e457402d907a8dbf20643224615973a4c0419140639766190403185db898230e2031c641104620bc0ab80630b8e1a2433a86b302c6189c2db8f150c2a182474584c11f86445c6b988b480c71a2c2e386b327a60e2c41a82170b6e3c54047860900c6176c36f482f90463fbc2af48239d3e462492a86270c82208c2e38355057a45dc1904823a68e49540b1864125aa208c2a790b1052220ba858d1cd137213048c683412161208e0b1864124aa189c8c4882305224b549a385b7105f004426088b51f85208e183834f105e489c4119256a2ef45dc4174b758c7a2dd28c7c41f0a4145de913925703e207a42608518a2df0f2c1e18860a2d72aa42478a7696072c0c3224e51829a4c147288642a2cf17c47205159829a12ca8a8c98d144d453e2d58bda9c1704441624bb382c641445d94c7b8d5a0e2c8b98c7b15cd2f9630e87c5185e199c5f24c9790ca325c2038e0aa29313d40784745859a0dbc3a251478d1a0b125dac9fd17351fbe2518c2f17690a0e3f787c484d3491c1348282a27f399499643219de20c841494bb597a212345da50e7a48e0d12406c8eb11a623a440688d69e2b16dc2ad4c4b8b8a439a618c15b085601925f0cc1b1862312c78a8be0a24b2d9c230505ba3ca4492353c33f051e1a9c075905aa26718f40758e3e93eb058c4fa51258d1a1a2c5b38468a23b2d9c0cd82c0a22f20d4290405580aa453c290510b897e2bc2884c48f11b9281e4ff848f140d44161e28fda9037206c9da486b946628ec4358a3085fb016417e51038d5a4b22880d101139612744e6413b8c2e04ea4afc61d0fc909de13b895e861f126c1875101893612644ec50fd8776509287dc2e913f143de356838aa1cf0be42ae47cb8f961dc25e7c01f017d2bde57b8cba8bc7035404543df979e0f7a219c4330bc53da631e832726021a8a78bcf171ed2001286bc4c5184143468fd81f10d4539b60b88e6c924742bc4914f7d807e52327abcea51ef90be61d082f89ce7058c720456b8a4a15aa0d5c1f703552ef69dd8e60904703ac14683448b1f397c2c7415f9f62208c0b9815e91ef23dc0b98e3292573d5c7398e60924b24945de892aa19f10d410c8520a077217406180d92389301e994836a96e3301c81d8b70a187036c06e85d88d97199436548339066102c20290f6979f2f3c8618c0490d7168443550c3876a0ee45f04bcf876e0ee45e74f598d5e1972619c61f1eb1247e4aa891e88774b4461943ad88760eb2850d2590575415633b8675010e409c8504f678b721f1c3744edb89923b6a7b2c40720a93d5e7b3817702ea3d92387d0cf207e42cc87a8fc30e1e3d5a7d8d46d240e3ec2854c03307a94146248848d14e1405e8288ed102ea405a76fd0a90816103476f4e73a70239ca858ca69185e29aa857c491091a24c2856d0ad1d390f4e03083d28ac7426c2b190e2a15b101c84850a9a1fa10447664e999d32101c8414fed9f1a05cc7f65077880e41da7eec5531fb9428623484408aef15dc484505d81b603ac10d4b9b985e2a2a152c2a51735416e07783e8a0b34d5410d4827807a00ec002415b904e056a627cc1b186213a46274dad9d86103486d4401880236b2249c493221d415e68792151039411e2d492cea07b17240bd503b84ee2b8a200d373080140b602f915114c9150631087e90f9a0ee42a085f524a1408e21a893291473bbc96f8cc901ae08cc04f8061073a228c430911a9eab11242278f549e13338478492aa900f190c3f8874b0f92201a810c09f0136499a447c3b510c90bce94582f3027a223a80cc09f01360b0a809d3191d39403e0109366a01b0ebc0714ae18c1a2b827f7c6410b6d35a698c8d6905893f6e2e291f728393e7e2128419083e3ac485b943921693d6e2a98cc89e6b457c429ceef10a6222a78fc2c3228e0b125cbc8391ee52de6760900902e63ea24dec08f26324c249fc48bb91762de448a499799922eec06b498d8cce390247ec8fd137a2632482c8cb15cd22de48288b6923b265c8c7891d172d3c0e30f8f1e832b00ac0ca4c5b85ae316a6fdc4d91bf538b63028f029c3b)) (q (ReplayFast.packedGroup 6 0x38da5dacbf318a10c3e18792508f57137c3d54bb39ebe00dc1278bb087e316bc96643ad87e20eb25cdcb9b22292e760f48cc2973746a49454b6f8c4a2dba3d8c7b10c35244e4898cc896df19b4354885882bb4e640ae8fe696d318e4357865a96ab0a6c8524b0f8c424722483cb0f03fe241a59dc1f713b508ee183823b068d2cde60f93e8964313642e28c748dcb13643724b038c42188c5954ae397761192569cad31f5e4fba4c3cae3029a261a393c49b0e4d2bb61238c8a95c319945214aa5a36e46a49cc4a43a4a217d47274a4186aa2dd251ac62f0c622a42503c6651bda47024feca470772290a4fac325245e0c9c075816e93e3289c1238a0c800b0014752829d1f21277e46e83bb11bd277633291c092bf257c46949d780620c247b4453b909a14ec0b74265860e09949134443a46e110a4e3cf4509f24bca4e2c61f21f926e631884e90d9526ae1238c32934f0c1c1a8873f1c7d17be319898c80eb17bc2f88865266e168c03a498d89c61b2a4afc24711a9255630f9142925b172415980a481c7349472f8f62817702ec1e480e2924b027c4eb40b989b202e47564913817a0d6426c915f111e073245cc4d901723aa22cac59508321632448c6ad06ae2d5439f92771e261a82447c12b17b122265ec846891074da406b4871883e3322435c12927d120d601a8fa69063090c660433da556350419e482f857239ea267c1f1099d1fce12980c48fbf187c3b843d581760f523d5c4e313b119160198198814b191403187ab138a029459046458fe6058c3ef86448fe71eac03193fa8c8b058c3d580630c3a306433388010c8a1f442f487f28fc30eec25347ab905e058c32087ab1062271c33387e0906312cc0a68a6c8f57289c33387ab163d20be0b187ef07762a1c3338e72900f058c8a847f3a5260fd23f7c61d100e17a42f3926c8f6b19943b846c5925a2492259c4b30bce17cc8dd469382921ed2301c23f15c1146e332851a8bd716ac5db45db86163ef22e6c0d50b99151e94e87f28a67108c7a4450186da2552251ce43244d1276237883088a3068445c4269861237fa062c0c502c619243fb86c725a50316062816304d21ab497980711e8a3a7c8aa4269818a018c134849d09a2114432285e9094645aa268cf4525e631c431e83550d5a19b4a218875060e489c73b828518ca2f1463d9187058a1a0c262cfad0d91127606292f309b631c47a282690d5a121c24e8b7d0c8a18742f5862d07ea25bc2a38a3489473d1497983550d5a18744af8f1105c609c41c582bb03da4174573449da88621d42e6801688a319ac435432183a613e2134c063064209a4228939f140d114645889e3091e2862134c0c5064209a48a8939f1406180c3ef432180c60c84552848f14e50c8603180c50c3a4bcc26d8269147625d45478a9b093a151a134c3071f9226e2062c163018a30bc53d8a8b157a0eec78140c5985e018c55940a5a44a2f32031c0a50a6203140c483af02c60c840528531018a06242e390152312508c31f806302c6189c337830706a23c3c69f83a11ad2016c16182c5050a0bec06c80dd04d21b04349864122e212ec64b8e4084d3125c1d786490fe21e742518b9a818b1904031833102c602941349015018a1a2c268914f075e0c82134c1630c82018c19884c11bbe3902062c0a5018a453c0b183af0c921fc43ce8bb4818b058c0628268873f0d4c8b143218a660e7a134c6490fe21e748b387ee814b02942ed83590b8e018c32083210c7a11440c482690c2e0cc419244518c82018c2628163014a176c1ac84510d8a20ba1cfc39f1c810c8628085db00c619044418331064120be1988b688bb7131405281630bb51b7e8bd8016898b220c355848702c6189c2628cce8d930c1c79246c58b8e0a541fe853d083e108c19890791d7a098c84a826984d209b2295c0fb0a55114603181630c82130422844c58c7a19b418391e912f2224442644518b6e0cc487443218c7a0d446a8916285071e7414140a582c602942e88320873f19ac3338b6e814b02941cf8163098a11443168b031c82394433586671355131631e835122c60a1471f86ab098a512c5138e5113e2123c4e344c5931a1312228cfe108a114ce32487f10f3a27f2262ca271ca2277a228c9a71ca22bf21c2c38511890e7e03181630642179c9e18c2727f90c86322862d0c562cec4ee915917dd031672085e70c861fc43228be5111e1142031c063073e0314298914f0b5615f480a942306420a243448675078618fc29883570c4e4abc6058bb914822d0481d9112864340543448675229e0f0c2be853106ae189c10a929b166e302a062c321098a0bbc29986ad018914ce2808321073e0d5c03193d310ea489c0c88287248e064c8b781890c124dfa262c3210b8e0e7c1ab8627058a131433686ad04120e2a262c063073e0c842e38357057a4a8c16280b7098a14060b18cae898b0a1c430916f0a660622190c6c506421b141cf8163106a1f64262850113451b161cf81631d3e176e1448cce898b2e0436f4437a5e63d1489984f8873f018c1cf85310b56508c417439f814a31c47a285d505ba21d44fa40a582c610dc7208c2f0d91018e03184c50d5a4bcc052866d0c4e19041cf85db0b8e0bc48ae808f24aa462497586c51de2082498090d712451b167a2922703222ffa2edc0a5098a) (q (ReplayFast.packedGroup 6 0x42b484883ff231a423a39dc60f25c91cd606e844708964c9484947219a9a460483046eb8aa6335a372ccad02ee4c0c7c446c39dee184665681770c21192e656861197123e22307c1d503ae182e8198609993a3fa2303c93703f623022dbc61f100116966848d070d1d15a605e943e8a4718943548e0c8a0316642f2445b8c4e1b9214fc29f25421cea218c6b10b5e31e21f4c1fd21dd0d0e32b90ca861f05dc69d426d84a60bd483a424b8c6e1962120c8fd044d049e093812b283a0ebc48582270cce0c3a113c96d1436050c46f41278256055ca118523283a171c9a08ff51ebe01f414a86270a7a049c1aa868f18724064120826d08b62ec417882c31de209c479f82270686092c4b4849112e5092e12581f91e2223aa125cf111551089e8b98194824f04ac0ab94230c2e50742e393411fea01f414a86270a7a049c1a890e7187209043fe94570685049e2e39341283a04ac0ab83af1fea0fa42e393411ebe14f47c38e61007e0a542188f8f044e092c390920f024e3f1c8148f9688632fcc7e343e99e7e2df41f48a850b3e296a1f4d12909510f16280891e86873dbc7b88e4d1ef61044131431f802e0fa2120c68f08b60b1203ec60f1d4e04ac2e3807d063e508c2ab83c70482267498c87370bba1ba2120c6790482022ca2980db159a0b02120c08726ce062623e872880fb19dc2e3807d0312154c1558468831319bc03e86790c26183c30386110b8e20bc1e38d690ec24d8c394407d8c1e3a9c33c812b0b8e0624161807d232d062633b85c70aa611a405a812b133a171c33b85530c1e3a9c14a845f031245348bf924508624e5c39a87370f6e041c396846f04561bac19b81df06fd0626361875b0e5104ae3138359017a16940958859164203b482a412b8b4a457c1ac8ed302560624445824f10a506262db86730b4a457c1ac8ed30256027431381891e260f145ad923706861f748ed41898b4a457c1ac8ed3025602741208eef0ad230dc0c483c5006e0a1c44445b78ce616948af83591da604ac04e86270c16182475388831762062432583c7078a302c2db4889a5764712441c8830b4a457c1ac8ed30256027478983c516b622243ee91c4911316948af83591da604ac56588838c123a9c2d2915f06b23b4c095888b10a709344cb45a5817a171c9548883111211f40778cc90482214c2a985a525be2b3474d83311849214e12088529113171c6db488381ae220c18f824126524d9a441c2411eb6214a120c2411eb6136405e8eef1106457c1ac8ed3025602f426c85c71111220e1ac85c70c4e34f430886070c1e184c0288c1f105e00c45ec81ce8483220c05e85c71ebe0c7c5d98241003a218477848838142035a120c31f06b22ecc120915f02563b4a120c4d90c4e2fdc2e38cb104824b7c1778d3d11061ca2120c31f049e3d7c2e3824101de4d9c06b424190c209023abc5f10be64a1a2fdc62318d617ec33881f505c61d4c8af8e8d1ddd0dc63ab813d25561d248dc92650ece0dc4674475789b202f41ac915f039e07d43ab433d83ea0cf25a4c621169122e62e488b9132d2cde31186671e2217dc8b2482f8c4e157433a861a80bb226c02e882f166e095a417c82f04a52bde86090d491ef45f4357851709ae14648d98e271196175a410cbad162e05344dd444d872a1134410941301511f4e80f8657203518ae25c8af71d89166e31587d30b35001647b80051ead3a26747840508223a227c5c4830a393da6129938b1b013d9602e82509eb34d5c7c54f498c8244140314f2586ae189c33686ad0dc9197e31b865e95970a1c2b489968cb718dc32d47c183fe1f0240bd1ab102e2b2a790c14920163c568dc879d1e29229e4538c0e9e2b0c4c2fc935099330c1c87386c88bcb32642f24d3f8c7e189c33783071a7d34de31f8531063e51041e693af1a6e218a5e6cbcd149d09563dd848704aa03c22f1c01b0bc53c263b687530eb23c22789c24f049a00da781c639066133c633288f119e1209e413807e9d1f3d947474d7989c635e275cc0fd01093ace16f93db062e3eb2756c06d013211cc9264dd787fe1b743bb9249072612ac1df85611bad0926113824928553aa62558599077d26d64da81d09733278c0ff936c936b07340958b608847108c8c64501936a14040fc8b989d4b16a4a114e8b83fe22622e1c61f20d64fac3f483af04861f542e1481589323faa269c4e309324ecc2698813102a1e743e193a1236d39962e28eb29cbf1e348e6845e9c87090c4d94c398c4e30e271bc623246136fe2308dbf09da072c05f4e318ae6485255ac1fd209d266e2368449101111de37a877d096211dc4cd81c8846f311c11b443b956a10ea705c1ed22f937fe99490c31e4217621b1c3a706c537b6214851708fe4fb26ecc9171289354615982f49a833e5475581731fe5349650182e91491169607792dc87f3343c2d283f89987023c0879006973b07445ce81ce9983330c07592b2995f007485449fd93fa293a581c61f160531ee5b38e0b011d30e62e29122986738c42038e3696d70fe41fb80dd28150ca631c8f5882a72dac0a98bb906511a7e68792150d3d30be74a853f1d710036340867f001a073c0f489b6984f18f430a92f2984b42fc2ee90ee97df424423b909697cb3e841ff8fa28cb716a432d4bcd85d228225ddc8d305d223625dbcf1707fe) (ReplayFast.packedGroup 6 0x506c111844d087e424a022c07703ea1842005c07703ea3274656400380ee07d484a864b212e05dc7c48cad025203f46c88d950c32183430b800b1e5a00ec1838309211a2f6484780ab015a42445f787b310a6425c0ed80fd034a423484b8067008a037c8438f1b0005037e814909a815b04a46c88d9502de327406f9033034a113484983a3135e1e34708859520c240a41149086815704a45ec840d211d0116361908d0076024c03380011a421dfc924925f249a029c166829505ee422a005c07703ea05dc7c4832b1959000e19b809509ce0cdc04a818b08c61c34275400181aa000c30680ab2086000479681091d3a002c0d0804502ee3e2402b8152808b000479681091d3a04348458577212e02ac82181db0a0a1d8407980ad210e011414a8745211902b603381db08e244e43688eb8808b000479681091d3a019c086908b0aee425c055904303b6141423880030c2e183430c80f301b636442a39033211a02541b791fe801700041b58f2c800315dc84b80ab20861414238876101e6024c14584950f261e443cb925f0e3e040c10280a90002011401d800b20c23a740cd908b05ca02b2081c23f1f1202ac82180d903420694081428b889e1cd4847423f8aee425c05590430a0a11c43b080f3008606a4372908f0e6a505c05440ab8aee425c00180dd01b2036c57381131e5a422c3de8f890fba1c2c055829505320e1c843903303c208fc14581a7023632d2055c7dd0dba036406d80dd15ce3cb40878e9d007603cc6ae8a550156423c15590928fbb1ef47c480d901b603745738f2d021e3a7400187610da23bdc0b981331fd11ef62bb90970f7a40cc0f080d901b603745738f2d0126043c74e803b0226422c2bb909708e21d843fe88488e434b646ae413382664be21f9c3f321291b96227941718890dae2bb909708e203cc084810d02163a74845904300ce0dac846836f059a0814441871886d715dc84b810b2086141408480f31fd232b45f5871d0da20daa2bbc0030c1a18522b5d095083642421f9c42126110e1e00186170c1a186406d8d91052a0a642a3908686d73a743b08eb884cf11b4849400380064252081c7eb2065000e2bb909104ce3cb4001836b211e01b4237844f211a043c82181112116024c08186d90bba1c8484c436ba3ca000e1338f2d0aee4244001876101ba036c06a8e9d07e6410c589908b0dca1f74442836b107e423a1b5c24301aa037406d90431626422c3ee859700761d841c9836b0dba49243bb8ef909560efc319856b228a31fa1b5c0d501ba036c589908b0a1e00ec07984fb01520a5414c81a1210e0874908838706d52216845906111124b646a6483f883e154c032836a8dcb111c1338f2d089e423c442800287e73cb474e846f0ec203cc6c981f507e6192c36e87950dca423c41f8495088e2216225886f8542424a41fc50322f51b9677b86cf0eea1b343be803b089e3be42a89005107d099e0018761021204340858e9d2116192c77e86cd000615dc084810b0c961b948479043021a422c848846f00da1d842ee9099083e42341b7810304ce2212372c1091d3a424423780f301ba036c6bf85610baa426a325d0430dca3a722c1c5dd211515de6ca8d9101ba000c2bb908b2136160c9f6869d2275160e2c183248aef000c6ca8d9101ba1f7420c85771a1d000e32580028fbb177484c464ba12e123c06c80db01ba14148218ae71e5a044c845864b052a0a743dbc29920c2421c65b909a8c97036406d80dd0a0a410c5738f2d021e3a743b084fb0dba14ae3688ef48007425c295909100063cb43259043021e1edc3ee90928f6f043c74e803b08e21d8465380dd088e113c3db482fa5ee3fa2325c09300da11c43b080f301ba192c0058791092a111c225844f0f6e424a325c82f1d3a0444325482fa13611c43b080f307e61e5424a84470896113c8499195211d0fce03b81f50ec203641f946c397b2423a1f9c6d10d850aae2239324800714ac84890970006426c84b90930216410c0ed810d2116042474e80dd01b60aac84382c9105e0fca155d09302123a7406d886f11120aac6f848899d3a3df4830486f81ba036c366877d251a20be2b085d4800711c43b080f301ba000c24a844708811ede992908e8007042c82181091d3a01b4238876101e61e44001810d0c971ff4845452ba12e14ac325917f2125192e238876101b21edc3ca87930da2497c3fe908b021a044c0888f2d20863a7422585510c963bda3fec2cd21191ede3b080f3092a112c2248f2d211e0434417908a8a57425c2958f2d021204340858e9d21161ff42ee87b72136426484981871336423a3fece9d00ce410c238876101e61e44001c00318be214c656400380ce1e543c886d10016000c03f47b78bba426c43790988a57425c238876101e60374049852b1fd201a40f287890f6d14ae84b847101e614ac821810f1d3a019c3fe888398be214e64e9032905f177484d818721311ff601d876101e635523eece9d007611c43b0844b194d14ae049909708e21d8406d81f50fba002c03380011d3a044484587fd212614ac14a829d053241846f890868ffb019c74e878d135e106c20e8519213221fc0b188a88fbb1d8407980dd0f6f1e4424a844f211e36f484a4761a12a03743b087dd2132102c3db47dd8ec20ff4718909a8f6f36f4847476187fa)))) (q (q (ReplayFast.packedGroup 6 0x148497f8841215904ce01281a1035e40cc41780f71d3a03d400186d90d9a47f477b909307fa1e3485640f780062b6a012c00907e6423a004c02501ea03dc0048e9c804b06840248503000242540998025259642441fe846f0dc904ce0d080031a1a3a72097cef701ea34b2041ce9d0006020a024c049212900ee082800300763bdc367925f015247f4223886e825b11fc0f884f8810b3a7400186d101090126000812f0092055c0018133211e01dc821810907fa06846868f2d036e40cc04a81d5025904ce821813325e23fa2099c109082642442108e9d083e1fb425884bf212e227427b412f82120ff40018001025e423c02f842108263a74848813307f605548a59097022e3fa425883e5039104ce74e81012122000c0d081bb1e5a00ec77b86cd0d9e497c05491fd088e424c9788fe908ee0a8484b412f825e4ae474e412f82ae000c0d081bb1a1a3cb2096c1050006000474e80670082275410086cd0da60db438f820309161e2416382e705f6422a084c4bd2129033e75682c7230e426a022c12f025a0e6c6c88d950089033608488928193118427692888093315474e402b800613dc4a1909680134ae482140038012000c5b38e9c800700ac067800320860004024821b0a264252024c0090006410c0f580491fd100ae06780090006410c0008d911b2a04cc0de8e9d037e000406780032086062c09982190306032406686b306da36546c88009037a00ac848829502f60ae415a908b0e862222099c00916ce000c09990428307062c06780090006410c0008d911b2a083c0de8e9d030606fe90f92bf1f1200740b9816f1fd1060e6ca8d910002000c8218009019e062c10781bd1d3a0404359836d00564244237806d057205ec83082ad056a060a0dec5d3207a4a220c5c00916ce000c8218001019e086c099c1eb1fd2002474e804982e60122067c0090006410c00081bb1f12033c74e81731fd207ac09982210316425c6138911029222ac545418b984e13da0c1d08b24e6421a099c0090006410c0678e9d212a04040d890330382070c015909108de01b40008d911b2a143c28a90970d1e0784099908f00b6319c22e91830186222484582ad0da244e484341338012000c82181b1206606ec7c480cf1d3a4254287909703c2140c0b98fe903d600f401590ad012a4244080846f10f6329c163844915ce424c069c47d2135033e5b38008805700245b380090006410c0158049898e3e22023cf1b292100ae74e8003208605cc7f492f9006600aca2d909a8057000c8218e9d02e63fa40998d911b2a2f9c6a4909a802b0e6c84a8413275a426a004c3230092011c74e8009215a000c8218f2d03d605bc015800b0002005484980cf2135011e001904303d605bc00e8102802b112c02340098006410c97b8f891e5a327481981a703d605bc08b8015211e00242099094801333fc3c690970012424a067c2d908fa1212024d0950002005484787391d3a000c8218d911b2a033c7f4804907fa10448569099073604cc1fb8be70add012602481a11e5a000400a908f0e723a7401d908b0306418406992d92901060e02481a11e5a000400a908f0e723a7401d908b01f6018477a86cf24be38740c180a6819f01240d08f2d0002005484787391d3a00ec84580fb0006410c0b98f8900be06f4067909908225204367925f01a6387405390610307421c14a92e6819f033c084c1872135033e20f8e9d1e5a424485680cf14ca16d41ce856113a6424a067d08b1e5a154c2a79061058a2232024c001002a423c39c8e9d21163cb42ee909b2132061c84890ad212a107c0248fe902e63e249a3902d088e154c4424049883e4bc41208f88808f00eca4086cf24be03ec0548ca70342140c10d4015800200541fe840d011e3a7200acf2d089e0ebc0019043002a011c06780e100924aca067c0032086002c74e8067089e03ec0498d911b2a423406782951aba1b8c92f87991012140c660838306f604246fc81d303d64b947f48f1b02e60aa47c481bf0d1d0426001904306f60e0c14a8d5d0db242340058d911b2a082c5e281091e360aa484d868f1b1a2f0423e81b51f12425c84981832065042684680fb01261e240f181df0c15033e0019043211a002c74e806701f6024c00080cf0342311436c82f726ae0b1c16a878903c6077c7f4903302620b6a067c003208642340058e9d00ce113c07d8093000204243c882f7058e1e2406781e303be425c7f4885720650426404850320b10126846809d013e0284a229033210e118419b887c808f005474e908b1e5a011c22786dd09f6353414a87b6808f14ac74e40458ade0fda00acf2d089e011c081801b003a014c8308109213214fc022818b2116353402486dd002a1ae20c5c18b0ad5069620d90948317113c023800320860f6c1c985bb077e158c3b98bc10efa425c77c84b102a74be47f441098002023c2129094801711c484d8bc1212d000e00080031d3a002c7f4817118aa3e22081c001229902b62278c9a801732740018e9d0002002c056909481bf0004056cd2923ca423c8198f8903464c0484b804507fa106c5f781050a0a1b94055cb671e590116000808e8017000c74e80010fad000e001807703ea425432581771f1232b4005804502ae06840769033212e04a407e81f517b2423c02083250c7243cc6a984bf1e5a) (q (ReplayFast.packedGroup 6 0x3e22025c00b212601a48488473072e02ac84780c1009602b41f3806d0132041439d8561058e37bc84d40c1a11e02ac005909300d2424423980091f12000c28181050892012424a8e9d0f26497c2a880bfa6323cb2056c0ab0016424c0349091072e11cc3bf92490f2a012c281810508921252025c0091f12012c00590930eea11241df853d00ca13da055c0ad015600247c480ad211e012c1fe800b212601a4848839708e6000c28181050892012424a8e9d0f2a109492487771d524262056c3fd0016424c0349091072e11cc03680091f12000c0008421083e3a7484c8105007a01fc04286cd0efa1bd41f38563211a0764a359087002e07c40f990331fd2046c93740aba11e002c8498069212211cc00181050156109474e89d51afe1b442b084f721361a7434d84830642033a055d08f21224264055903303e2211c00085dd21163d0c84d40ab8016424c08280091f12012c1cb847300da026408d81a300263cb42ee80ab2116426c83082d902d642343b98d430d6e421c11282a7051902ae00085dd2116426c16c91dc80d3002c849809900123e240018841211e012c1ca810508da11240a883fd0836106474e9099009227549bc85030d9a14fc0929061025a1774819908b054a046c0ea86db1dba38f413c9086801700247c4800b208601a479680958352004a034c06922fe4242034c00b208602ac22380091f1202b484780031b1e364c0349033012a046c0ea81a3017e030400082c7211a3c6c166908b054e2f3c14640c180123e24005904300d240cc0d181d5023602540558457088e02b484780031b1e364c66481cb06a602fc8468f1b067e426a05fc3ff08de0e4c036810500961e2492692030de21dcc924814f077e12ac12287ca80d301a4055845908ae42546c88d95017e06e4347850d066902fe060800100d2339c4d0801d032a02fa034c0ab015a423c1ff846f0016410c082844700123e24001909700d2076c2828203092a068c3ca90332492033477c40c1815602b484783ff08de002c8218105088e00247c4800308f6425c03481db0a0a080c24a81a103461e448198477213e3fa2055c00b208600247c480030002041422080ed08f6425c03481db0a0a080c0d081a3018240cc00e819880d302b4847909500061c7436889d51d3a01a43ed909080d31c640348003015a423c38e86d113aa3a7492490970016410c84a80091df2033423b809381be3fa2034c0ad211e0ff41ff878d2121002e056908f212a0284001800100d23a7408080830126424423c89af0f1a106484c80ab1fd2002c07881d32485002e0008003014242540348093212211e44d7878d083202ac7f480ad211e3a744ea86d101d63a740808067000242340f180d300162c54a35908681a7160c84c40ab8bb64be2049c003015a423c0348e9d13aa1b44080806701263fa409781eb2066025407a846f0142000492682c701a603c2049c46f212a020c00180ad211e01a474e89d50d9a1bd4368810100ce00040e490970a1e0cd41b49033058e02540ee924c810700247c481170232054a034c0ab00123e240349033034e004a034d095025e3fa40b4909703ca00247c4811900d2024c056908f0096000c00080fb020611c484884790f1a24d41fe841b058e485c041410387fe11bc0e484b10dfe4bd469040ada12a00247c48003015a3cb40819091002603ec0d481a7208640cc0448e9d215a209c366812f1fd211dc0b49096825f04c497c40ad81a64c9a009d09501f600247c48043000602b474e801321263e0c8fe4013815a3a7400980091f12010c0018103215a04bc2239394815b4794009c0a30006423c00983fd07fe42443c68461002a42ba009d08f188a1b7437980031a1a3a740048f890086364c84a8013094202b40a781332122055620d8151802a12f2099cc450dba1ddc92486d9089e024c03683931df212ac1df86b70c6609142cc830312a902b60048f890232046c3054013988a1b7437980fb008602b400981508207104c3c640f583be4232015c0010442309c01540cd8962182202bc45d079d005600a850300123e24001908f212a015c0e980f51d3a275408086d30e3e033423890970a1e07c482190330346080a066c0031d3a275436b87990a060124066909281eb03b4000944680af425484785030002015c287909708e203d474e841b011d03d600189d500921b5c8498799019b2024223843c80af425484785030006410c02b8e9d0092424c3c684b9083242640b188ec80af002420d878d00ae3fa464e80de80af423c849844908da0264082850300123e24001800100d2075c1bc8f2d013627040d08cbd058e03c4240909a8093275499e899a808b0264236844922790096284850d057100260ab80490a06000c0d080091e5a015c0dd81b7208640cc0ea8025211e0414101871d0da227540818e9c804b002479681bb208606dc81981d5034201242818003020a080c38e86d1004a0fcc74e90ad1d710096000802523be3a72012c0091e5a06ec82181b72066075402485030006068408282030e3a1b440128eb88077111c22a8267092900961cd80091e5a015c04d83fd0822426447d8045019a00da004c04909ae068428180a30012423c0128e9d0266410c01d83fd02aa42b433e839b1dd24a9a01dc0f500063bdc01d86d3212e1c7c6da415589ae) (ReplayFast.packedGroup 6 0x2d020f2c6210505078e3348ad483c345fc2f541df8c7a3cf20edc31721cd07660308fdc83ab03642e641d3829a126c5778902839312e462c41c182864e420dec5a917b5048650b88db070206e41838639037a0d4c64c93d914be05fc0c8812114d6019472a80258b520092090ca5d09d2048452d41bf829221520dec96910ca297c46d8a5b1e3212920dcca6910ca39ca039c03f00e63ee20dbc89b033106a67288a80834f0cbc52041a58d5218d44d341a3a0ee3a520cac89d07d1062e1e192c0830f273c2248e4e83070c1c51e88450d8105ae0b5824705d20a8c311874d062a06a4a02416b848e22b20b4c62726dd059e1a7863b060e05969c486c882ab0ba452b4153881a3ed20a8cfff1d6e05cc7ce414fa6324634234413397be17cc92d41318932400a097c4051eed04b607d86e4824b06c4482411b9176262a08ccf33035904262d4824a820719c43b6837503ea401a07ccc2713ae2fca07bc4d51a71009631a88a1113a1894336853118a2009469b80f717b624a48c4831705f103de61f91cb093e3acc9d740f58a624d040608234804b314429886351142227435586590c4a19b475285c70a8a24a4759917d1c2e0ea4012915681bf18d4355830712f247a48c38c9d05ba4df2069c14d1691033e120884f07c22402066c1711cdd03066298558817f0c1c89f40af855e01f469a40ada2822aca055c95f11cd02a626c85c90ad1026610b820f22061eec078409589c65002049c63109c618843654091919e22f2042c40b1cad020e98c89b480ff189c468406f829a27b2034c49b05e5012e0b186488093135486f40478dda31ea021c415239900ee1748a148057011c0158043116200ea023d36d00920ba4015803b140618b40234049809200ac01d8043143a4e7c50140498076010c3168d60808f50f44f8402b979a010c17a802b0b660cc485e402b979a00ec02186490ff61db4015936d06ea0bd42b08331217a42ec2dc841f0832109485a90b71d6216ec2378f391f3e05dc0ba8f9906563fe2015cbcd04a600aa021c16300770c74129938b00570bd4198906c802b40bc82f906320de2a4c7f140138d5a2c6c17b400b9fca3a540ba90408013077ca35400381b60b64a1b4001a12a00541fe80091f12004c74e803d000200ec821800b21260264001841908264264847810113aa0124224839526f21b3429f876f20c214442ee908b054a220484b908d09c2011a00ac109002a0002009d09502aa000684a802b0076410c009800b212600247c48003000204bc1fd9033212e13241c2402b8076410c00981eb0016424c0048f89000606840218e9d007a4254041812f206600ac2879097215a0784264810110d900ae01d802b2085010e01d90430e62004e848803b208600047f48069008612c484b909507f606845b380131e59010e034804b00123e247f481190016424c848839708e601b401d9043013201bc42d807f0dee48e492f8e750872021484b84c9206602440d081b11e5a010c05480f9015e1aec8458295044a09d49e09086812300ec82181e907fa066400e91d2810b42440059093072e11cc7f4804b00de0fac03f86f70dfa09f492f920d0076410c00081ed2136005c8438091010a423404990330332268400e8033069e1ad2049c2d106da15840ee833706ce1a440fe40918342024c04890328127068401d904300123e2404e81b117823cb4845804301f202a2048c03b208607b40008017210e00247c481191a464232042c03b208607b4000821f0a1e425203fcfe900123e24001816680df00247c480030f0645b40b340699fd24244005909300123e240018e9d007a01bc856806910b501be7f490910962425c84a803b2086143c0f693b72135012e0258fe880d31e0c97a916d0dae38840b2404b888e002c849803b2086112c2248f2d211e016c1f190330096040474e80892129012e0048f890076410c001909501123a74856803d00fe03dc366403b812a3cb401d804b00ce404a025c04b0a0a0414005909308ea076c04c80091f12000c034924d197a48ac0d081a32066427c7f48093213501a6042908f007602447f480ab00d23d7484d406980760254796909100d24c6485640698016424c1cb86d1249204140048f89000601bc0348c091d3902ae0258505020a076c0048f8900061c7410181a10346427c8194091858e012c282810503b6000c00080912116426c049922b0e3a4c5a049c0091f120464042908f0076012c00180928123024484d409383923d74848409180123e2408c8085211e012c282810503b6000c2ee82e72132081c0c3871d212248ac0e4408580760254796804b0a0a002c84980030092404a01dc04b0a0a002c8498003010a424401d908f0092069474e408587fa0214847803b80764252042c00b21260e5c0258505020a11d400184490092125474e879500d24924037403b87fa0254796804b0a0a04140ed800300021084042871d0f2a00ec10140698096002406684b10126425201dc1a1007636e2025d095212e01a4055804b012a02fc856404b800600247c4909700963a7401e80fd00fe1b3437a80911fd204640eb926e8123425c04a8f2d00d2424400180091f12012c74e803d01fa01fc36681f30c1e026c005909308e601b404c80010f120b1c07884832135012e02580ab0002024204ac009012a))) (q (ReplayFast.packedGroup 6 0x2b1a0e8c68b08ba506c44781d0869b0c1c8b1839f069a1a04632882c86f30c5c9c443718eca4b0a1b7c61f0ce10dae337861b068e48dc09c849e86d318e464c436782922a021b1c5c70a890d267bf85dd1f0d0d0600d8c84867f1ad43228348866f4bec1624335a092413429f904086571a2412b90188643288446a88b703f2262a0c1c1830d410c565508a89147e204451442f383a602aa173ccef19e61a3a163c41d023901164e484e30089086e1638cfc829f135410d85c5029d0b1e23f8d130b5a1ffa115c15716ce4ae44da421782ae4ab461f889b00fa2162102c5930bea1f820e4d08307fe41fa0a3c13f231a2dac419413f8682473476f40e191364ab204bc63d06a21b048b191d103e21b7c350404589ba27aa00ac63d0d561a8c3558147027e135427982170d563c3411585b303920c5c5d7866d0c0a185c42683fd088e140c18f820505ce0384230845f09da10a457382531a260b1c0108391263e4afc0d091a3112a00540228096802b094c5dd80ab0029038609f86ab07820f240708bb885cf26bc2578428840b0814807914c845732ec5b3810f0e723fec57842178a1e04fc25c86ab09aa18145d7866d0c2e213455b85b30456085c17340e181c238fa115c22b1f510b9e302833117ee004c157905b071508ae804904d02e205aa10bc6ab028f036c71f413f827e1a1c5d7866d0a761aac4bc413f975e1aac336813f0d56051c27986a2828f135434192a5028e08ac5d782e701b61a0c3558ab70b6616946f08331042e07546b3838b04a651f46c08c9f02ee02aa173c6ab01e22adc2d98de106624bcc638850f180508ae26a86ab1e1a145c279822b0d060b9c2d98cba85cf2d9c0878739044508ae26a86ab0a2e13cc786866d06c616cc65d810f15e1051e26a86ab0cda189425c8435027f14ec4bc40979f0a3efc72e846d169901166a0809705ce041c567813f028e08ac7508e711d9a3b6473e806b008908ae7f6822b1c790b9e7fe81731d6901160ee804485cb35cc0af89fe85b73d5486342d58ae633f440e42cd85b23142157c92b02d50ab6208840b1cda395a155cfd91d0e05cc7ba42a98c0e2452153c14916910a9656c8a38854705ac0fc8094854316b49664125824a06c4713428b8a4a26aa141c6370b7d09e625c86af0b5e1964781866084eb018c11ac2431be9089e33387c483c70cbc22241d3844e05140a48962834f20e41fe83b707721b144df8143163905ae11088e702d6237c4ef932311c505ae46a816b11da069c09e8ea2834f069c46c816b11da088447381630c921fec3b688d5273e234c0e98831173d074e0b5827511d905ae0d388d911aa0884473861f0c4a078c47284d50d5e05ac477866503a634e446b835d06e222cc784867083a705ac477866503c62394357862511aa0884473861f015626cc3b888d7233237eca2e831482d7078c47286af0c4a235411088e702d608d4459416b83c6239447184d50c6a1abc31288d502d634e446b81d311bd05ae4718669034e236446a822102d6239a0f1c1e3034e236446a822111ce23bc332827911660a0c0b5c16b11a50a0e0d38279116623bc33288d90442239c30f91f306ba235c183858511d609c413ec5271e2109e64778665034e236411088e70c3e1dc43f488012332198c13c88d706a609f499788e302fe1a5213ec8d911aa088446980ab22224ccc18842798cca23541ae89b30bf602aa0f1c62511aa088447386a903c608d66fd8b6f11ae02ac4d941e3834e140ca2b81e30cce23aa0f1c22111ce187c44c41a7904a09e447681e311de08d40d388d2846b09e447681e311de09f446b8625052a08d4251427d91aa088447382471365078e13c88ed046a22cc11088e70c3e238c13288d703c6238213cc23504eb058c46a945d096508d646a822111ce08d405580291366235a11ac22111ce23ac29386670b86165c0b192cd11d908a626b859c8443238411088ed0c5a50f44754221844208a4477823504cf12e49e54235846a237411fc48d024108d6110822911de08d401288e8846b088411488ef11c6086c09085c509aa158472f88df11c2167c1f086271aca19a431a866d0d5e235411a88d9161e234c74d8e0528ba243446b423591c60d5c98894551166517446b90d103023daa114c8e111be18844dc88e2843716bc5ab87a71962086a110c22904424f7411a422191d6088411f812b11ca237c310866705121fa43ea880d2182092e2488120847f237c310822911ca092c47788eb0cce08fca2b88988497237c31088e5047e515c4ee88e0847f4b34114423591be188411488e1046a088409588d3047e23a412588ef18c2148c792859711ae236433591c88497239446f82418c4217ba11fc5c50a62430431b85a91ba2151449480c1145d08d611088b311ca237c4708229046a08fc09093cb0b5e0f1c47787a703fa138c217910d00a62cd48a6423f8922239211ac5c51ba2151412183af1cd22352114c8e111da18b447288df097e08840b186430fe21e748db856511de5174792812b06620bd45dd90ba84434424472421f83fe229a0f0d0c103c104960f4812484371a64315420f8a6e0eb2103c3fd0ddd0816211912483ab1acc0ea42038a723c8a0cec5311d4902be2ff819d0cea19e433b8673183e3d941588c75258a095c0578b2e8403189c62541ed8d16) (q (ReplayFast.packedGroup 6 0x138c022c1a9008907b61a885c70cde189c183861b0d82025c1b581390cfe0be422f41e588ae08d42e2853100961fc40f682430aba0ebc0f28a3283db012c3f891b903da201a11ac275100d07b618885f30bda4e1a0b2c307069e05920f0c8070a6208d41cb41dd8dda46342ae413583324b6c19f41178c4e206204ec5c1240501b62e08ade80b3170435e400f8b821d02004c5310a7a15841fe85ab0012211c0b1806d013a27bc2ab867d0d16196c08b8c43001e2dd402c8001063a35448518f930e661d8c2d340598a6216ac04e85570d160024423800f16ea01b44f7867d0cb6058c1fe853d04d61d6c18e8d5104a242d475880591e724ddc0f090b8801f01b429885ab013a27bc2ab867d0cb600240b18847026a003c1f7858703da077212fce4702d507b6345867d06ca0e249ab811326b5003e2d58531001d077618e8d51217d04d62d58531013a002408b85570cfa196c4f7806d0486058c31f93430b1a0fbc2eb8c5b06ca0c7455d8a29141e0a7c51f41178a6216ac04e85570d1627bc31f940c813b0f0c004884707962ee431f86270a6216ac04e820300da14cc22285550f62231a04ec8470c7e189c298841300da14cc22283c307962ee4787809d04720c92036c8470a62189c31f914f202a15f41e186751772302c0368413082e02743c78ba880db0024423914f202a19d41e186270a6215f46058bb90d1616aca1183f502c6430431f8203175204e40f68347075e233c18a40098b56430429886270c7e378c036811704063d8c00483f5229e40542be942307861a2c256884717522ee46058139174a07b41a38fa9018e110c1bd8e49130d002629885ab022e3d8c3ad90e1079a002421541178b5601b4860843d21ca14c408b84130aae436433e84490cb629e208bc5ab21d1027609a8ba51f4a05aa036c3cd04be14c41cb85ab1ec6438400780098b561d6c76085550012439423e8af68013040423785ab00da0ff42b093930f0649248b68117060e09a4716809d2156434c0049038822f16ac6f185310c4e18fc78782f91bc6045c09a8139174a402481c8fa903ba05cc937425f8b560f3486083ef07da161c00083fd0a7a43a4209841b21b23b0421f804121ca0e542248649077e1fdc3bc877b0d8e47ac36b825f0bbd0f362d590ee869b18fc44f415582aa284201bc121080216e41a6844b0b2e00dc4578e40806f16e422580631fb60f342b88f490cde0c1c31f943104d61ec401b44018af650c431f83070cde30fc93c875b047210021a6c66f060e0d34787444b8c7e497418e82f50b72370c1838f0f0c7e370429887b1060e12b4a38912108a50d36256834c887318fc7b190110b15109e279831e80fb171c03e882287eb196c33e8dd080eb1a4403a43ab83e245f2149c6570801011e32b8cc30d1a011a142d259188e0a4a0dcc07515362a8c01288e3153a0a1407a83fd1546415c0dc859f151a0f841d582f507d20d0a1d5ca1f0d5219b411481a512e228dc0a192ab0e9245f426d856686870d0c866428587d62a8a127c8e3143e29fc546934b146d06e61278aa301ea0ff40dc424f9546349c126c32f07d501d653f80f50772168c1fe8075148506e631a92cd065e4bcc63885b50aea18520c5cc2b1d262e5207ccb4718262dfc5fd934b02d503d655180f9143e03d41fa844b0872109c22a81b90b8e0d440319021049e09341d5863d22c62184142818b04de1b2222ac42706a204ac22a90c10c7a458c92380be88ab287c0958454884f287c213812b08c61152213ca1f01f23b940dc80630486109c8d287f123722b6451b44278b8e179c3a6842688c7171c0b186490fe246e423184278bda109c18882432029118ea1e89e9244a2fe221ccaa301ea0fd421c816327f6390221cc065143e10e45be8bdc8873168421c87ef08b329bc1dd8a7e88730d448b18287265e10e41d5444b889628dc22bc1631fc111565d6882120a506de0db9226889b18f4183889088970e1c356809687eb0fd45514439832622e21fac0f9154103d65518a1f01f221cc07a816307d20fd46b040f59546287c07c80f510ca2f0c21c8b630602112c4dd93e51759112e0328f251c86018a21cc065083b189c21c40f5954603d420e43ab92e2489453f40f58c4e10e45508a3725e63d1431e86ad0756271c8aa935707161a2c89986270cda16ac07a43ab87ea46943f891b915b2090c03183970756389221cc3870512128a20ecaa115363f3c72540f9943e03e420e816b0d5218d453f81491e422a6434c88a104ce2a742cb8a9b0e9e3f3c0d28a370cd60c044e293e514de2dbc4b8441d81f20fcc07c8919083a0fcc5c5441d826629fa1f9d2cd065e16b41f540f98d522c5c31a80f9175a249c7908bbf00ca009407c8b17175a249c35486351e422efc52e934b01be2d8a1f5c6a90c6a1a8c4eb8bb50c2903e603286a9170e349c638832f01f10fa69258a0487cf052478a43e583f650121edc299053a419a14dcdc912760a6c83643c7a7d2055a1dbc3fd23e10eb60bb816a8753058c46743a3866e467a1cfc5dd217d0e5e7328062872307fc540419186ae03ac0c888370396073444b92231d210e1e2438c7125e63d1431e86b3069e21d4183873f002e07547f8433fa3f6066400e833e870b02f46c44383a7ca17e47e943818c4219c21bdca271646267c5a38b0514ce) (ReplayFast.packedGroup 6 0xc3a00bc00305c61a1431386870cf61a0c95d809102c6012c3fb86c7002e055c2d2901d1071005e0b18d670d0a1a1c00b93e903de03a6697829b02d5005e0b18d672576189c00b889b031e05b47828d811a5e0a6c05540bb82c63782048c0ed01d617f43028090800717f4302824d01d603b495d800301230df4a4583268033353c342868702ee0a7c67181ef02da0f1a001c24d04d64aec16886870cf6000c1c486270c4a2a240b5915b02922adc95d86850c0a1a1c33d80f927ea02441158157054a064418692ab0ea21e8c5588a950a7e0062048c6270c4a2a240b5915b02921a143438cdd19aa03a468087f5229a1ce44da84bf012202ec67b844f05f103e63128627151205ac8ad81490d0a17f4343831b03de05b436493e9147e055c17e8cd9030203e2135c62502d61a14343867b0d06359c14d8d2f03de05b49f48157119e1692126c62505a2189c13a938b04d603c417d827b1e8a093416886850cf618941f792851f16442a13dc62502d61a1431385fd0c0a1a1c33d868306fa37848ad8a8902920b9c97b832684eb18940b582d10d0a189c343867b0d060bc413582fb04ea0df46f08d7122b62a2444d827a84eb0bc413a826b8c4a0b5c177833104d509d6312816b05a21a14313868701e20c4495a889b19264ab473d816f04ea233c14943118d0a189c33d86251b0235f455b84bf07de3e2c94242f180060b46312862701b203740888113021a0c4417882d1062a05ac9c58d4f18e60c7614f81771712338a18ac6850c4e1a0c0628469062a02ac0b186850d0e19ec3418c9f1ace05dc0ba85a525e234ba18ac1631b010c46089811101b205ac31283311ab23f540bb822d1712517a186c625147d0bf631289768007189c30085fd0c4a4d5c3ec82f704b2000c55b42f98c4a29e2126cab704990b463139263178a094a152c627054a31a46378c73251e03a2152c627053e34446a78173251e337214fc62702ee05d466a80e11a2908b61168d1c85371a14343867b0d0605d40b88c9f256e1692149cc6302ea337213dd2ad02920b9a13ac6251a5e0ea466a426b8bfa181419242598c4e18947b4424d83fa38a2116cc8102ea3562108d38b19c5082e64f81212876328c2068e0084030c6c68841eda55a21720eac35d18d506de0a28aa4830f135c33781ec83070ba48b041698a4e061a0b3c6ab090e18f40c14165977a1014116414790d208ba09ac04b0fe21e7473986690be2199c2e88b4526a22532071c0e31f1a422460e903481c7038c13d90a71d5601cc83440e3a06e39f40399030814314a46e580cb117d026618384c4812f0a4c0ad406580ca0932038d051024101969798065259a15d46384065865e0c8c5e99300808b372414d88791e7100de0ab816b03a63eaa009c037002601941aa86ad0c7a31c40228c031c7d00de0098065006e05a428592f2806f004c3568037086d019604b841d0025005e44d80c4802701941ab86ad0c7a3d149798c71002e4a6c10a8e9f070e121c6018bc500261fca00bc06506ae028400b802d00360cac9574017814201949798071041631c410880170c822f042e792df0b66031404c8835192651842178881186101c6050806518e24bcc7a2863d06ae1ab493d8071180635b40f88f05018a226c95682fd02c9028602587f90f861fc48dc92f309b601946388f450c7a0d5c35687f30512028407180711806004e26c835726ae004c38a80b3258e0c32071c1f50a0d02864f1820080cb019404bc163199d01961a7809700ca440c55c8eed03e204d2032c097069e019477687f301420cfc0cc87eb00620a3400a86a48143025c776834f0d5a3d6204bc6ad0142059c04b40a1869e18f43568e351c7d0266616883526560f4c618406581324e9c0328377028d026632086ad01c606dc04c81d50d16038c0db802d0036026c050825922ae02920eac63b0d5a06dc7e590d10d4e4bcc0b193a703aa026c06a925307160d041fd870e83ab038c0db86410d5a026604c87f309823c320dbc0e30f76440c1aa848703aa03c4016801b06564a8c496927482cf1eec8818ab9288a07548a4411f84d62f12071c63b274e1904356836d25e631c426d827502ce4344071946527ea180c08f40e38d5a4e9c0b3827525e6440c1b680e282cf4bcc31d81671cee06dc26840e389b618ec32090d101c6047e261816321ea409481f8b8d2166047c51c816b05a238549764275a5e63d148bc426b89ea49da134c8d5131e051458e423995024d2c51c423582d60334090422d9cb210447dd4201854a28820fcd34b148d07b61a990de83cb091c64741e18a061aa454089ad16163d8448a8157117608740fc8cdf15b906a68b285f9195105963518bab154d03364958e89082210140668e5880c70c1c244403780c601140f08d370c7e07940b28641066200da031c0450c7e079433786270a620c1c30d8063239630fc24f40378c8200dc1a640458c7e14c40f286270b8e078440382350256011426a81a928860d4433783070c360dac9968585017e04e4974823908cd06a6183866f0c4e186c1008139265d011632084bb02560c1c1a8804b02c607b4022822d0c5206a413489cb13b21eac55f42699ca250f45f841a98352276a116c9e1244a2fd2022c4f70b8e19bc095811702c608b4551804511e23f02022c4dd008908b60958163045a))))) (q (q (q (ReplayFast.packedGroup 6 0x4472001c081026a00ac00186850c4e1a1c3128683013e10845b382c508d24e2c4a082f8813f04d401580030c4e1a1c31286831afa4e2c5b382c48103020409a802b00061a1431386870c4a1a0c376931901060b144678157042102067e6802a80e72a047418a20807b1204669402b813e000c313862500e61584052802b18fa36ac6c581011f26483c366803d07fa1c942dc8dd2807b000c3138d4b010235bc01c803d11360564675402b814a01cc04f802b0176000c08086830d0e189c1298f53044a007c14a889b0ac21a1433d85dd01ca03841b680e9010200f40ac8ce50b4a342c24e857319f503a636686d5241e1d1ca1582ed0592361a070c0e50c4a1a0c00186870c4e094c7a98225003e226c2b080e10d9a483ca15833100010396313862507fa16e46ab40e1810200f40ac945e8177029434180030d0e189c01582531ea60894160862500e6158404f8c770bba50ac64f8ca50e6616e42b992f507fa0392052c0a525d208cc6ce80610072189c129829500e6027c31280bb01c2317464485dd1aba113c64f8ca51bae15cc64640e18ac217740708e011b32380c24e85731bed03862b0823d0d9a1b3c3be925f095635746668cd10ae6331205dc00318fa32fc6e3872104790296039809f0006189c30085fd0c4a00ac63e8d6f1b1602ec2c880e11ba60a543e3872504c614fc0528dc68177000c0158d6f013e362c63e81010c4a01cc2b086270b720ff4130402b8c4a027c03985610006189c343868301d200ac63b85dd285a327c65287330b7202ec2b992f507fa0b14072cc8d272612ac648402b80e6189404f80e90ac2000c31386870d06040401585dd1b4a369c2dc80bb0ae60ff41628d9b1a961b343be928d0956367ca138d98805701cc31280e9007e1584313942d0e56483c92f86cd01ca0ff4392816d0b7200ac11e89491c0103a62b0809f18e635ac24e85dd1aee36042b98d82817701cc2b086270c4a16e41fe809f000602ec63e8d6f1b16040413040bb8ac202ec6398d6b1b0612742b98d768177189c31280ba81c3058c2ee86250c4e000c6b780bb826a4e2a052c4131b9901ce04f80030c4e18942d98ab7193e374c6d28e2904160ff405288291c3201cc313825325d20a546668ef525b22952052c6250c4e2adc2d981010d0a1a1c33d86831b760294659803d01c21692052c0031ba601ce0398d80813f000c31386870c4a1a0c12e80a50b662adc92380bb013e360415e938b1416166c504409f8006189c34386830462027a05dc627052a094c0018dd31b020a5c6dd40a581d203f4074812902da02ec07c80a482db189c31283fd0b7250ea07cc0f90aea058e09a825881f3048430085fd0b16107c71140a58c4e04a405d825301f203a40b185750149058ea1d842b0241029605285610c4e18042fe86250b1616e41fe8e1302c6380a094c0e90af6161c71440bb81d202ec07ecc9f0aea329205dc0e90176383c2ba8e12817703e4074856100061a1c34181290aea50ec090842b01760b146c09427007e039407e8e18825303e42b086270c0217f4312858b0b720ff40948e030082058e25592f50dae0392094c0030d0e1a0c05d82c5284e360c70d803f01ca03f6663928c81f303a40018dd30aea3752074c0030bba31f420881210b2e37542c3842d01d21894313915b0006315c0b58331097e058c74f8a891fa20bf2074c0030bba370205dc06128cd00ae6c080031ba6189c34386250d060b14666802b27161fcc2238d4c814b0294644804d18e5027e7a98252803320d48b840038032027c00186270c4a51443e38c9e813f000c074878d0d0a1a0c05d809f1dd102ee00c80030c4e0f3c05d40e9800650c4001862501d2130470f40e98006048431284090982382205dc003024218942608dfd081e387a052c041007e35d204fc94908bd0066a1880038006006c04f802d013638bc9294017936628e2001c0030b2e0b8c34285fd0d0e19ec3128683002e00640ab809106fa381c17388cf0eaa23c2048c1131a8d006600b80190226189419882731bcd0066312837d0121005e3428687014a005c5b389b4802f029405d801718e605ac6a780190639005e00180a50c4a005c3138135271605ac0748003014a189c312938b066203e42cb80fd16622cf459181850a4e289a07ec62515122a5453c81490932201455d40f98c4e189460d8c0516a24cec9a5879b17061eb42268c4f17c103a6438915f1ac6325407481751a55005e00b816a81771a1434394351cf5005e05d8016814b000c07c81570c4a02944678c6302224ce468040a582ae1a14341816b03a6318c088819b16ce1ce423480a481f303e40b581570d0a1a1c33d868301fa337417381750636335207ec17302ee08046ac40f982d601dc0ab862501fa03e425f8d6302ee340207ec5fd0c0a0cb207cc0030d0a19ec0ab8521083214748c786270c4a1a0c0f99301002e00c400e8d9d066203e416c84830d7e2f140868223018a233c10840f98c4e18042fe86251cb503a63428687193a21aa05dcc811ab21a14343867b0d0608b40bb81ef05ce04a41e340179ab21a14343867b0d063204116817717120b9a001c625002e4b8c05d8002812308546ee4017800602ec00b800302c6359c0748df30d0a189c343867b0d060c6c0b78b891b4a007444d85a505a646146c08c9f01fa) (ReplayFast.packedGroup 6 0x3982058ccfd012d015602a84b902424c6449286350cda1abc05881570422172405a8baf01ca085c0938255040e06ac15742178cae09541f54211924a015405884b9263218d43578baf03b61474279821100b60f3c8c485c720f605bc32b80cb02d5084609080971a32415c9648121012e19b431a814d04223c0201bc657006d08460ab81210baa06742b982af0e3605ac0e982ad1ee9076e0328932816312e498c866d0d5e08a40588b6f079e038e25c86350d5e095409085b50d3e056a02ac925233a13d4279821701b609545b386af0cda0844114919d09e613d410b80db0c6a0c7c02a8c610b6a0ff40d08c5923661a4429081db03560494263831702d6038c4a540558d5e0154108866d045206844928635233a13d4279821701b60c7c63091b30d2209542da83fd231e049426381ab02d631444a582df01c5085e5739006842346cc3578208841730840b54209a04614820d2c689228d000e24386350cda08249978351034a3144422800284130aec10084f30c6a121c18f80db0cda07ca100c8f7103903062e385310b5215140608d3e8133199c0d44003800602620b3c00302cd07ce001828483c7000c10b405d800601720f0c003046d076e0018dec8383000c3d841b9800648220d5c0030a75065e00181968323000c147418d80061d720c5c0032141061600188f48303000c426417b800635920bcc00317ed05b60018e0c82c7000c69c4161800635120a6c0031211052e00185888283000c605413980061b9a097c003275504a600188588203000c10440fd8006345a07cc0031de503de0018ba481eb000c77540e980063812072c00302f503860019174817f000c1d340bb80060ae2052c00307410276001868e8113000c30d407b88a226940a4898880ef0c5c43b40759d5e41140ba8ff6808301040268e8080db0d2c541404b800623d410a81d08057000c26b82150d660d542e48081070a216405e8f051b62307c12b8f1e8027004c015806d0096013c1ab86b100ea116c6cb8bd7024101d654d802b00da012c966859704ca048403a8b810a8229fa027c1e3009e0232033c1dd1f9a1a24033406d805601b425c91b30097012c525406d82d62a341fe80f5009601b45c784d3148d01b61fe80f50056099453f84d304722882025ca1f009605ac03b806d0cca2bb453f40798b3e048203bc077153201b40b58a7f0f822a3203bca0500ee04840258013153e168c054848d14dd01de015869900260d64036807706ba0da451b407780561abc00984b90d32135c0368623146a146a036caa300ea012a033c68b0105012e0258aa3153608845468bfd14fd012e01586a90c722a6c0258a9904423c8453f404b8d2206e40154013802605aa013c3b90241004e01380f526ea004c03b804b00da2c32025c079004e01dc0fb80670242012c55080130c7222847e783e90b2e0dd43b387c92372150ca198a1e80f3009c03b81f700ce2a84090804b1e16165c2d7876b15d101de0338aa11302009c090804b0d32279c00989b1132a14044f285af1e15019e013812100962a8434c80f5002609e403389e51362279c30f862f00ee26a41ae880e80ef2a8403380130096009c09080f50d32279c13c89e50b321abc3328081138627144e640678026012c01381210d3212e407a8067161a2d0c0fb862f16b22bfc1a886390652076c05f40678026012c013812100ce09e40a1862301ea199403681f710aa01645bd406d804e03d433280ba80cf000c02581430d5e29fc5a48a5908b203dc51b405994c644da013c027005704d4550402792e2055c50f8143004e29fc6818fd0804f004c013897103ee292a013ca8d143e009c033807900f600ac02585030026292c4b8824f14fe0ccc99d8bdf07ce4c1424c879b0f4a17dc18183050e021d9c3d4871702f206ac0b0818d0e161c4438680590f720f741d88399096a11d4277806d06be0dca013c0030026055c50f802b004e194432b83fd02fa1c048dc831305fe01dc37d8e4d1c4e24240b2407787fa3f3408e812f1ef5009e1fe8f731c4e01dc729808923a6009c5f2407787fa01dc90d8ccb26c9012e54c804b0026027458689b116be02945518135172a07840a684ff1715029654c809d002626c41518b8a813b287c0258a9912e20384311866503f6075451b404b814a2a8c02589950cca231464389cc80970294009804b01ca287c311809d172a2b5c18380130b0a04045c9827104fa2e4204eca99143e188c02580a501ca2a8c3328013060e07ec07480f901fa0d841af932d0b0a05fc1388101114a30d41138f111eda062c40985e90a5a14bc0a5814105d6139404e410180060c1c2c28287265a427c2e3944306a219bc31c80bf064e076c6e88f0f0a8a04e46e240fd8cca47ca07cc1fb01f20dd43b3822715d503e600983e881d328145518665060e2a6c2db836f0fa21c5c996858502fe09c40e093ff129903965518665002603945108b0d07ca188459440e58cca188c05d83e507062a0205dc0130706291a052c0e51531012e05280e50c3a012c05d87f081cb1a44070c49101e9029602587f10c3a029405dc22718510296551804b0fe218745d382271821020600180f6802702047728aa100961d2c00987b51545027e1f387be81030994127402b828605244e640038056189c34386830006014c1298d9d0466)) (q (ReplayFast.packedGroup 6 0x171404180e280c31e3404b4055806e005425c812128de088c3c69319012d00de00a80b50a12143c336804b03a205ec0c38037038a006c06d86af002a12e466d80b50c6a000c284850f249e21041d78115059a0484009825507d6195c0b28e8902d605dc9918a0127462a1c71c8a32806f005405a850f0a12015200dc0150972336c05a85090a1e13cc27a80f1003602cc01b805583a22bca01bc0b308c235ec4f9401b8036015400a8657016a142427984b90242000c030809d1c6200da04ec25302ae068c179936480ab00540ab80b50a1213cc25c812100c202144208054810b055c072808480c34794046900f0191014e0ab80130cd20594066884f116a235447f859f239222ea00dc5c500a6006c00a80b51082055c25c8121029e015607281648037005405a884102ae143c25c854b0036077402a40538b8a005405a84b90242000c40585452512343c04b403d93ee0524500401580a6318400a80430736105416a401598b2318402984870c6a19b4628803d171205bc0c08319003a00cc2a5856d01fa00541eb403d98c2014c21186af02d600f4610815709ae148201ecc592366000c8be84db18a23184029803d002618d433686af0a163284030810901be153c04e888706b6084c08a8af31ae627fc5068f3f129e44c2030cc5918a23184650917d0a1607d40b591b30006014c211803d0b2e004c3348b0300c2048474c936d0186036c10982b70b6a1dac2ba810313ee077c49f90fa8187165c09182550b69018662c8c61194205ac029803d0b2e46cc00186af0506048c03083c907822ee44bc406183ea0ebc009806110ce084c16e923d1ae6283450483d913fd018658180130cd201843b5877113ee2824715896080c3293c50a896713f6050c2a4405380a6318435780c309aa02ec28b8061019e00cc010815918a238c42b980148187014c35780c30212099c82b80ba8187014c01e8c610b2e31648d980030cda1abc06384d702d60bd42438123233a13cc05d8521087a033c109802121e6058410b80c305c9031e581805318c2165c8d98003002619a405d843d090e049c0ed80c70a320084067412782ae03947d889ff23922912091c83d1086212c2f2885e822741f414e8f4a80a7014c1638c6080a7318401e91b30006004c31a86af00a6382c0878d051f9a4ae410c83fd0b5e0a0c00a80df03420bd49f086a7022635cc4ff91b305ea0b6c5e68a010f4227c2089c03d0a06044a08fc6350756495c5e38b5d0331014e3578f0d200e1a3426b851900a6047c001912702ae059c4d08122823f0074001811f056e099c046411f8006449c630803d0a06072409085af023d014e8038b6118c2121c92b84d700061abc7869127007a140c02983fd0b5e048c08fc2b7022741fc794908308de04b2029d0070a321abc786848724ae136c26b868d0006449c47c803d02424c240918053056e0722029d1010006449c01e91b300261abc084855d05ea185c29a8347052235cc4c2897d099a260a01ecc61000618d43368c3f2396094c2a980610176127c09740199cf21324765400380a600640018c6100c220d4067803d103903960e9945c819f1abc10d40618d5e0424133905680a7006402980bb0006018400c8c610aa6095c31a866d03c102ee13f84290241014e00186350cda014c0f0825704ce1bb200cc00309721bb400c402f86b239ea00cc4b9005e415c3dd8ccb06c6000c25c802f20ae1eec00c402f8c6a062c001866d0d5e00bc26b8359017639ea017c0030cda1abc01780e5017500be001866d0c6a078425c8121005e025c01280a0805f000c336863503c212e4090802f012e02861e78061195e13542e48ae2805f055c00184b902420a5404b85530a9a22747448165109e167c00d892b019e1f4c6d18f50803718d433684870301000e001801b01ba043401784d50b9213c409c402f805e12e4001801b021a044c08880dd01b2047c82b8ccb0f1a45c468c819d006643cc05084d71e0d028625c81210332049c32b80a0824f004c0428839034e168c80b8f17024d047e01784b90242000c00d81130222036433686af012e0f3c8c48bd9045205bc06ac23500ab048432b815326c900be001801b021a044c08880dd01b2035416686af10ce401c47c868d058600bc141868d044100be01790571996081a017c121200e1abc78680130cd209fc8c4934724ae05bc6198c21117e230440a88c28037000c166801b23660bea00dc00300361a2434685092032207401780ed0fcd00be344868d20320b3431a9277257603c200dc01b09e602d200dc4b902420b3402a801b005e178c8b8811f07a2025a08fc17905f50156166863501e2047c95d40038c6a015415d8003103e045627a84268007045449280db10ce015400141158c6a04540c5c50f103d04560c580550229062e06d8055034a0aec31a866d0d5e062c07481f2831712e4046802100aa06947e6930901b23c1c00e8199093e036c31a866d0d161b040c54201a19210148624127919a232446087a1117d015609380550d121a3415e8925090e084410b84f30401084602a86890d1a135426b82bd0ba6049c10880db044318d4923866d0d9207ca10bd3f701e10846357869902120f3c103c6990242318413f857318a1054e065945c824f0154072c509016b18d440f4085816a104404240b582a6) (q (ReplayFast.packedGroup 6 0x13641ab815b002a01220b6c07d143a057446a80e71442003c0b68ac309a60fcc564416d80fa039c5108a1d02ba10c45818a2702da089c40993b3030905b603e80e70d6205740b68a27099609dc1508b00801f01f4358800f0251057603e815d02f20fc403e88d501ce288459c8b2b133206dc0c2c3f316a505e603e817902ba349c5114179943601f48d98179000612f20bcc6211456289450e8665093217bc6548007144105760bc815d12c601f40738a2111aa28740db83f3145505ee197807c82bb01f40bc8991065e01f459388d501ce28846d98b2d02f60574599417b87e601f20bcc0af02f2009c50d417980fa46cc25e8007144e4c1c3e787a30952286a0bbce53019e3e8a0b3c0f70a3d017e02f886282cb02bc511407980f22892070c367144100ce3c69171003200cc3c240c581c2032406280df1d9103860b28ed101c23b5a078c6e9018a1cf2063c0c70dd1006607881670192031400c41678192031476740f181e203343f14165819a033c87c415b937a1112086c10d1d76043406490e082a72a040a480991551053e04c8c3c827f03dc5ec413980fa18dc2d4865b125236a209aca4707220aa2097c1af043904b603e86590c6e025a093c2431c6d048e04b85530175048607591b4810b18c48a991b681071fa43b887cd0f3e081203ec08500fa020a08fc023231504560138114823b129c18985f70b7904661ae86650ce207543a98759067901f60b58149013201f208ac0af1485012e1e7878d0736012a089cd1b1ba20f3a086c0df019e3b02081cf4f019e3912043c353068e0d140bf801304e210ca03dc48f150101d676190db01aa438a015c07b02d5001e07286b309ae085428e813d0d663624003810d1dfd001e09e8d89057e2d9c197802b042a1acc1ab838b05ee04f426b81cb03e21f6416c8d89193a2ffc1ab838b000e05ac04280750292021a078cee31db639fa063c0df0ebd022e71980c70115038e1fe83bc81c30ffc09040df880a048206ac4030241033e2038120819b103409040c988220482063c40902410316205812081870f8409040b982ae33c205bc61f0f9502d618581c0816714c431f806a8163060c1ae85e10bda0cea045c08b01623cc414b8f3a81630f6c5aa40af8b46048204eca9114062a3c1458a1c812f04fc090408ba0ce3c9c14c9070810f04d45b84085826a28a2041c135151101fe0a48a5880fb04d455d406b8cde0c1c0444061a6321e2c1d1405d81ba4152022c04512c501565108c0f163d012e2e4846507aa117a022d2ab12c900be238837e802b46cc090868b0d1219d410a804b01060052011c3b50241003e017867506ae008c1628b67005e19d41ab8023057a4b8416280b71dde19cc14a87370e5a01ac165838b06da0f8c04386f90882482c0838daf001d008e33a802f1df60d5c33780231e3e011400f91a080470bbc01580bd16ce0ce45b380550f0e19b438480232532096c37d870702e2250a011c0130cda008c9b48728808b19dc33a866f1e3e307c0e6402f805e066c339835719620e2a017c44506ae021c017867706ae0df415880af039900be0178189088100be33b866f017a4b7c88d81ec801f11ac007402b8056135c03f807d09ae085401782b11d3d00ae74f802b008a268c02ad20b010d011602a84d7042a0d5c07082b5039a004c0bf82b301ce00ac062804515122aec2c08a7880ab135c1ab89bd00aa01741978e9f00aa135c1ab89bd056a3d9c0c2405d89ae0e3c22282b501c1015601584d7042a0d5c02a91b3137a04841e7801480ab00ac1ab84d7042a1acc02e80c5079e4a6c0e684cf181a26f40b587c70b720f7c0b7901680a707dc0a18118808b306c0b58b510266301201bc37119c1009619b82c50172226c4cb401b8ae215e40444015812e005432b83fd1c6236b200ac6af002a4bfc042401587fa006c00a815b19fa43cc02a816a80370ff498080330161005632b83fd012e33f4879825e8007005425c8121004a00dc04b8037004a006c00a80b50a1e13cc27a84b90006343c67e8d19006a0084879804500a5015649582ad0822102c743405384a206f409082af02d61c6c15682aa808b005405a84b919fa43cc27a84f31a3200dc2878052806f02d427984f5002a12e42f18037059a51f201bc01509724c6400180370cae46041638055011e023402280db003e0a3202ac015006e195c00a84b92632009405a850f0242000c046930917ca007402a88b4806f005425c9319004a006c05a850f09e60484001889d0dda018401b808d26120074010811f087e071c5db88b51f6225f2030c0150972047201bc03708160ffc7a89085053a0d0a01bc201022610147a6829d21010096001801b006e48f406d8024806f00dc00d801509724bac8c480b50a1e015608f81c6804b005400d84b9079e1abc01286351c7d014e32b825e806f005405a84b90036462498092eb1082143c8f280d48037005405a85090a1e12e400186af0036036c166803700aa21040cf924f00c2455c34585c521ee32bc98092c9024232ac029406180aa12bc05a4055806e006c00a84b9016a142428784f30242000c35780550446117c944806080ab036c09086350d1638d486880550f1a4d9c010808b012d01560ab8121019236fc0109171012d00de00d80db002a12e466d80b50a12143c01b80550d16) (ReplayFast.packedGroup 6 0x25145108a8101c2026460b408980aa05ac0bb81ff146a1cbc0094015802a251c5f68b390292026460c401582b2018409684db02f2029400a895b18820674541809f16a5005600a8fe71026413c3ce826b0112090449c4089a67602220acc43b02b10056540801512a505660fe90ec825b2a445a78c3b03a231244ac87c11801006600c801281db098c5cb40eb81d603b42ec412383fa3792090c2a51ee5045e9ec801302fe2b4a088c1c904a6278c149906c804b0d642e480bd0049035e13b80d719920e74532410f93a2094a006cb670236003204fc09f2359040e0ef81028213055c0ef80e5020706247b940fb897a0182032c6ed0dd6019472940d394160ba40e2408983fe07ca030d0eb01a608540e5857321ba018412881110111018606982150ae643742ba800103f206dc340867d0396165c13d8561217602246ef8ddb263201847a3824920f1034e11981fd21d50296090912a812f008c03d4089819e3af202ec5191f9a034c04b81fb00ba080428b86770212063404b805d0402145c26a8677017646240444097840204b2044c54b03f60224052849e80bb14647e68287012e080428b84d70d12183433b86170a3206dc18c811702120c5c26a80bb02460174773810301f63b84067901b213a3edc84181732791025e100851709ae042413a405d9d8e033c878402d805a007c04640358c42188c0aa403181c200d2016c01f0062056401680d902de082a01aca3914422044540402d806a03748b8810f005a025c101802d821e042c02e81e30176513c00f802d006230dc1d7803502862ee40448497192e49440ad41e381ba043c05d944f0a9e4954085803526ce455a00dc3170035052e18b814a827f29cc12389fe80bf43cc97581e300bd04d657a854b027d046e33f86810455001e00381348227001c08d407d822601f2156ce8b00f9000e001807c8183030403e4209800e0822155ccf900f90aa60038b98830f061c03e42a5800e0f12151c3eb00f90a861fa807c853f0da403e429d800e3492023c04700f90a6e0038f2e8533001c5674297800e2e72084c10900f90a4e0038bd4851f001c1904195832a01f2092c00702490a2e0038bba8077001c01d428791ee01f2142c00717990a0e0038cc084db001c136427f800e27f213ec0071bfd09ee32f807c801b001c0064279800e376213bc0071e6909d600383f884e72da403e42718cb601f2135c007120d099e0038b1884cb001c8674263800e2472130c0071c4d097600386e084b734c403e42599d3601f212bc0071195095600384fc84a3001c139424f800e4db2126c007149908f600389208473001c8154237800e26da11ac007122d08ce62c807c8463228403e422d800e4ca2113cbd300f90896003895084472f2c03e4221800e4f3a10ec54500f9086e00392b28433227403e421798c201f210ac87f00f9084e25c807c8423196403e42078ca601f2102c6a900f90806357807c83f7193c03e41f98c6e01f20f9c007148d07c60038a4483db001c58441e5800e259a0f0c0070431077e003821c83bb001c48d41db800e2c420e9c00714a507460038ba0839b16a403e41cb8b5a01f20e4c00705e907160038a50838316bc03e41bd8cae01f20dbc65d00f906be0038ac0834f001c4fd41a3800e23ca0cec0071745066632a807c8317001c51640ff800e07e450a403f81fe00fc1db8fb88313001ca2b4185990e05aa048c007012105ee024896c82f3001c6034177800e2922097c007025d05b60038a1482ab01244c841438c7201f2030c06104a5040622e810082672f6457a807d0c9a152c07b412789be0152069c32900f9027604e8a96815b001c12980ad02aa0bd4839409d945604cc0b54055945605ac545814901322af2029c3bb01a500ce0038b0900aa2be2010cccb22e200848e9803300250126003807d1436055c0298a81043a04d40b581430092337c7b98f79091e195c25e8a8314da049c3d3405382d6001c03e80031436188c52381f702862a2c332885514661c4c02c8053140101260038a4703f6187c66f87df07ca466450d816b14024aac02c8a32801f09c49ff8a86800f01f4197800f01ca012400780b9000d0216729804302ed001e03e8265000e06a4037ca591465010e0218065819a3e82027c06f15010126032807c801f01f4032807d04ca003a00ac0e10109003e03e801503ea0d5c00386230d620124027816b02f6003c5038b6c801f01f400a81f5042a013c024816b02f61994966859706ae001c31186b1091e29b40078a0702da36cc2d7809c809f05ac003804f16e6052404c8b84809f01f402483570d6205e40c283f1009e116c2478a7a82f301f433592cd0b2e001c0bc807f000d0616003830115064a440094049802a085451c8015042a05ac024801282f7001c0a48b9b002505e60f2848f15ca003c5e8416d800e01fc0adc24b1501039e247911e8093001c070890d1501005603e86b106ae0e22003c07d002a05b458e8049000e23540738a2102b6134c592416d80fa001c073815d891e28820adc07d07e6001a024c07d000e039c5108015091e2c7a003c07d065e01f40248157236612f4003815b1f4200546f4415b80fa01240ab91b3097a001c00a83cf208e28948e68a1d0187030c7d1404980fa46cc25e817b057d005603e91b302ba05b425e832f00fa)))) (q (q (ReplayFast.packedGroup 6 0x7e40ef8261000608c428780210871005e00b8a20803b07e41088201045a0a6c14182170bae124a00dc17f0e4e004a005c03f039a072c00e800b002a01540bd8a090cca0452005c01b004a073400e8253039200fc0a1861912960cb40188147001500c6000835306f1006e00080250f0200740e682530392072c01f81430036252c196830704aa06446b94025800207343c08207003a009412981c90396050c04d8125009e01644ae813b001215ec2b9822f01ea01ac0a08291041e0b84530824b00610166000810b040e077c0f084d50869013e0858101033d00960e581cd079e01840e581cd00b1007600081cb040e073400e802504c21e040a183cf0012013c0394059879e0162039c17b1296019472e80cd1f6500763c0803f0252077c0488081129605ec0328f9b00aa01cc1ae801d12c901ce0b681e5031609fc0f34065807e23c4015814506ba044a030c1cb0ae6002202cc71b21fd014e01f8a8a804b000401281cd040e083426b81cb079e00fc28b91c3001100960e68283004a072c038404f860e0532026c0ab04b501160b681f3049e322a021c48f03d901060b5818b01fe05da01fc00300623cfc0b58041007e07cc54386670559010679f816b168a0ab40b6403f82d608140a183e70292402c01ac09903a500c60b581531441007e17489f6803b000c024801f003a199433585f316ee2f7c583401d806a012400e81f700060dbc02a871703aa06b450980a300a60a9c8068a30803f00d402c80031d2d00760018c4d050a000c02a8a231e6e016451d401582ae039400a816b052a07241748ced02f600740d48962803b07dc9af9402802b05ac000801503be055c07281f302da0a5412681e51ef206f400e8177267604c43d28243049e1c5c3d3944903e1007625e8f78802b07cc0b6800303ca02743328fd0801b37ac10e400b9ae60952004c001017606f40624007838232e2000c0010432001c0e582a2800f000400180fa80030004139859700c2084c0b58055000e00742da84450012039412c81c9001a05240f98a010532002a006c16d13ee0ba4005cbe30ed50026000806104260154003801d088a09cc2da8009001604cc87983f703fa01d2005c1c904e601841098e531f32010c06980c305390026222800104e6018410982010452055c04240078cca05ac10082710016001c541925b1445001e1008271000e01841098009143608fc536810f01ae072414c834b20d9002603082130011002e030821314fa2a3c004c0272646004a003c66502d605ec0038a1d1fa225ba003c06101ca055c109827300ca3e040bd86651e7e05ac2cb82010932001c0138083026e129c4b582b70f4a02043a98044800f05ec332816b071a25d2000c10901f605ac00080090396002c64e800707660a0c097816b073e2de2005c00103960aac005828300123092005c6810cfe050c9f4809f06160c9a004c00100121a041ac82ab04e2072c12581108013002411383230016000403092f9097a072c04f82aa8013002c0008007088a00240a185750b0e15fc155810d085602d433f83af17b24fa497c8225002605ac75f81270061002e0008007001607a40f7818f064615d42c3810d011210aa005c007088a002c0a1832301a20602005c001000e111400481430afe02d48e24009828608ea003c001000e002498c806123ca3f3498489f31246002c7d08097049629c2004c1cb001a0aaa003c00100c2005400481cb0842077c05c801f007e001c147823d0082024c03981a8808305dc13c8235167500fe415819b0669007e0ab81df01d900560008015049628845558a810cca0454027814e802b0a843ad8138801703849f1814901cd00060a180150a7a023c0528001106a498c44d89f5255a186430980f904bd00060479065014a02340a180fb00c2005406c8425083211140008d5b20923a14825804102d60e4c69980cb1c8e068407b8d531e3a113c62286dd24921ddc77c900501c5000603080fb002a050c046808f014a036421284450b2e419430f800b1cd6347c7f2801f02d6391c67a80f71aa6243c000803f0fc9002e07d8015011a023c052816b03ae01840a180d9020a109420c941f088a165c832861f02ea391c7eb800b19063aec67a80f7009a007c2378d53052a243c71d8001089e0a0416587e481b30aac7ef833502d605d40b880d9001a046c08140d9985e3b02052c1430536023c191826f06120c9a04fc67f0d0221ac052408f993a050c00a853d013e023c11c81eb088a06aa047c1fd011e04f40e38b67209e0eb476140a58cfe24f204fc09f014a09f497b8faa814b3dcc82780eb1711027e00a861f00aa027c51088d503fe02940bb409f8cca28d404f81a91501027e28286ca811f055c0ef80b9011e3dcc00381a9051d023e0ab808f03be23c455a8073000e090411a408d81f6018400a83af083e0aac33f8681011a4bc413380b91b42023e0ef884f0241023616780fb00c21084046829b011e0c2c044408f82860c9a046c06101f610842228143032e0c8a044cbd904bd007e29e82a912bd0076047808d01b6036400f801d04de4f9a00ac0150112015451a809e814b134c0f9409f8246263200aca21002a054c4ab40158112005403084bd15020704155867d03fa065404f855f0aae034491f839e813f288431183af23161e7c3da40898112) (q (ReplayFast.packedGroup 6 0x4ac0878276801b0064001814903e603840ff80130c46003400b866503e62a0c2db81d50fa228cc183800f0b09005e00680190006052407080e50256123c536400d8032000c0a481f301c207fc00986650c460032009c00300320524029400b80aa2d2c0b64003803200fc0018a21001623c40aa828f028a02544c9400b807e004c0018a210016006c0f9801d03fe005a00dc03f0026000c510800b0036134c0ed401b807e004c0018a21001600440018a2103fe025200bc307022d002e59f8177164e0d740ff8afd0036308a001c011002600640a18231000601e40a1823102ca03940b68a1d0a620d740338a13002e4e92001c143046208040098019027a000c11f800b02aa0054134808100c9002e8c68fcd16ce27cc50c400382da050c1188011002600641ae800b000608fc015801f142500ae100801500560204134400b8022004c1ae8019027a24ac64e800b00620054997802a80634f64509401f86a60a7a009c03f0032004c510801f11e205540a280331325007e01f80190026007c02a8a21006207cc0bb8033896e05c489a40318cca07fc89a8ac5240a1884593401f807e01540098a21003e244c14188a2803f123c0218817163d004e009803f003e015200ac0151169007e3328f3f0f5e05b2009c011143a286c31886970032204c3ce8013028608c408f8a188027204c07286470f3a01a4009401d96662bec10f8b268033006450d803f00aa199400c90051439005e2e3820102860844118866f01020c1c07480c10a12004c0c684e9002d006600c803503e5006600e806f003e2a040a1801904020204016c231005308fc536402594da021c5434019860e050c9cd80150031008e14c8a83069602bc136401f8022007c010c0110cca321a00fc6230cca07fc3e287bf17d2141a00ec7570351005e00b80df01923b5200bcee3019e441a000c0470001002e18c8000800f081c0004005837a0002001c001000a072c7e68003039a0f3c0308007037a43fa003c005039a072c38d8003800200140e58fcd037a1e0400e8003000e002c0fa8015002e000400281bd0396001c00e84d5040e0994016820904ae024400581cd225e335c795401d800e077a00cc04912fd002e00080050396073410381bd0b2e077c00a803f010202b40bd8a090013009c5704007800200140e581cd000e32bc103812903b23f340de81f9026a002497c800a80130724145804c800f000400281bd03963f3405d84d90f1a11840dd8001000a072c0de8fcd017600240b080068013000400281cb040e06f467e91710a2e08b2003c00b02d500160028009000e05ac0fa803f00aa199458187c50ece01141b9897b182a321c50940178042069a002c009000a0a240ef400d83e60a649ce4009800a0024006812f265d003600281df001200340da932e801b000400e800503be0024183800d007e0d64110866f034208b414d81f903ea4f6414b85d702fe07a449a8193002608dc0798017017e127c0a586c8802f00fc14a84390b6200e425e805502d6005c80086cf24be029c7a040179cc61c14070400d824a4f62004c001003a001411681df03320024664902702510026002800900f629b2004c005000e077c1418b0306b20024008815d091e28e400b800d0486070c0d24011807e0152004c03f00aa19944009119006606a40a48931012624ba002c007003a07e4118850f0a263f34004878d000a012c2768019024a007c6af8013193a1e34008401f803a07e4118850f0a2600243c68fcd000e00140258019024a327427680f1060e053406e825d002600460b5871b02be4c8c5364005800200740fc823100121e347e68513000e06640fa825300220ebc02f944f195e36f41cd8c6d03924be407782610e46016c146801f02fe0014011801300524c8c5414005800a05aa011c253006e008c12780410691008e001802180aa05ac01289f6802300740fc823100121e347e6850f000e03c400c81e9024a118400891fb0366172c111401184620c1c0a682610b96061a004c001003a066400381f904623f340048031004232bc97c80c70022018c0c84011800207e400e82311f9a001c0cc8009006200840e4805f018e01dc0dc802301fa016c008803d02d501060d78149034500de0f9829900a62b0c01b8ad0806300040fc8231003a06647e6800900be001c06380770372008c07e805b079e080c2898257002a22d40b1858f04360aea011c02301be032472c40239cc2033c7dd4021a89e0f3c09480bd0142014200fc68b00ae073a008c08b0021003603f811903b9001e00e800d045a14c401f8023000e104c21c4007801a14c40118007007e08b401081f52582156c4f786890d16090c8e58cb1187e0a245c0816b002e10fc28f92f9103606c40af801f03e6322c0f6401f80621884645801f273900c614c8bd116ca35e45e44023803a12f4006c001004214c400e819903f207d426b8231041a3f34018800d06a60de40598f63074a4eba006c001033207e426b82310062000c00681f90462000c298805500460102018c5310b3a171c4f7812b018e0e6c03e402382d6072401282e90e6e05ac01281c90302059c011402593f206fc500402390760ba43b481510e06008c0a48a87016228ca011c0c902f900365c08a1b0c42200c3d18a1d0932462c00680230b8a2862010c531003a) (ReplayFast.packedGroup 4 0x1f92006c00d0032006e00b8028803300fc00180050032073409580e502ae07f47e240198006165c00b80191505003601f805502d600040018597039607040068013002e00660bd80a9150d005e01f80550cca0612009c665190e2a0a006cf3f0b2e00fc02a8665001a05ac0098295002a18bc00b81f114e6214453b82450cca29643f2880f0d962cdc0838361005d005e041912d07021dc48b28aaf0faa1d4c3cf85f902390056556808314e9004e0a4800d94da2a0c0b48a86800300fc02a80010006165c00982991e7e0032009c0550cca05ac0098c8b02d9004e001800100aa05ac00989f70d26280a009c6210cca165c8e440018002199400840018006165c0008a1b007e003c51180b722d228940e58026801f015479f8003039a289431781c1000a1b2c26d824b00ba2882000c011000205ac0018597191e322c54140018d22000c0e081cd0b8e003c009817b000a05ac072800102ae399c72e80d504ea3eda009c003039a070412c81fd0e521bb46c2400f80060704007812b00e1003e001800501ca06240ab81df1ef1003633287e4800705ac00c803f000605240a1800d0462003c00a802304022804009830725de0092009c1f30c4628cc4bd830106762a1a007c143001a08c400c8003029204f4009800f02f5004e0a1802c801f))) (q (ReplayFast.packedGroup 2 0x165c6e791c88003000c003803f00aa003400a8001039a005c0f9817b14022a14977862f030628ca000c003000200fc006801302d600640108a8280330d2c01382a680270154332816b0382004c643834a802b003401f805502d63cfc00080030036072c0e0806d000204fc33280030b2e052400a89c5050a) (q (ReplayFast.packedGroup 1 0x27dc50d8597000e288c00581cb0011002e3488a25001a002c1a8829e801b18bc79f880e800f1a44000800e800b00040018295039200ec0b68f3f000a) (ReplayFast.packedGroup 0 0x440018001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36132 : (runProg 6 (evenMask 217) (s36132,get4 s36132 0) p36132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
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
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h54 h55 h56 h64 h76 h84 h90 h91 h95 h104 h106 h107 h109 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s36132 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R Z7249 u28 28),(R u1 Z3 1)⟩,⟨Z779,(R (R (R Z5063 u20 20) u84 84) u106 106),Z779,Z779⟩,⟨Z1821,(R Z5774 u106 106),Z1821,Z1821⟩,⟨(R u121 Z2951 121),Z6622,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z164 u20 20),Z4393,Z7544,(R Z164 u20 20)⟩,⟨Z1047,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1047,Z1047⟩,⟨(R u71 Z2022 71),(R Z5990 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3203 126),Z6779,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R (R Z4790 u76 76) u90 90) u107 107),Z7815,(R u40 (R u7 Z341 7) 40)⟩,⟨(R u57 Z1242 57),(R Z5335 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z6154 u44 44),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3433,Z6899,Z3433,Z3433⟩⟩,⟨⟨Z609,(R Z4929 u109 109),Z609,Z609⟩,⟨Z1651,(R Z5565 u109 109),Z1651,Z1651⟩,⟨Z2655,Z6394,Z2655,Z2655⟩,⟨Z3645,(R Z7085 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3974 u76 76),Z7281,(R u65 Z23 65)⟩,⟨(R Z809 u76 76),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1859,(R (R Z5812 u107 107) u117 117),Z1859,Z1859⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6696 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4614 u107 107),(R Z7628 u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5170 u20 20) u84 84) u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2145,Z6023,Z2145,Z2145⟩,⟨(R Z3259 u95 95),(R Z6814 u44 44),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4837 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1381 91),(R Z5367 u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2506 u104 104),(R Z6196 u28 28),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3488,Z6939,Z3488,Z3488⟩⟩,⟨⟨Z652,(R Z4951 u90 90),Z652,Z652⟩,⟨(R u65 Z1695 65),Z5638,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2677 56),Z6428,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3712,(R Z7129 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7401 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),(R (R Z5114 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5842,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3071,Z6724,Z3071,Z3071⟩⟩,⟨⟨Z295,(R (R Z4741 u76 76) u106 106),(R Z7698 u95 95),Z295⟩,⟨Z1126,(R Z5195 u90 90),Z1126,Z1126⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6060,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3323,(R Z6846 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z446,(R (R Z4867 u76 76) u106 106),Z446,Z446⟩,⟨Z1481,(R (R Z5390 u90 90) u109 109),Z1481,Z1481⟩,⟨(R Z2581 u54 54),(R Z6260 u95 95),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3545,(R Z6991 u55 55),Z3545,Z3545⟩⟩,⟨⟨Z692,(R Z5003 u107 107),Z692,Z692⟩,⟨Z1739,(R (R Z5683 u109 109) u117 117),Z1739,Z1739⟩,⟨(R (R Z2743 u54 54) u55 55),(R Z6494 u28 28),(R (R Z2743 u54 54) u55 55),(R (R Z2743 u54 54) u55 55)⟩,⟨Z3760,(R Z7167 u44 44),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4170 u20 20) u84 84),(R Z7491 u28 28),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R (R Z5131 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1972 u104 104),Z5957,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3123,Z6746,Z3123,Z3123⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R Z7752 u28 28),(R u71 Z325 71)⟩,⟨(R Z1177 u95 95),(R (R Z5268 u106 106) u107 107),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2405,Z6112,Z2405,Z2405⟩,⟨Z3378,(R (R Z6880 u44 44) u55 55),Z3378,Z3378⟩⟩,⟨⟨Z500,(R (R Z4904 u20 20) u84 84),Z500,Z500⟩,⟨Z1563,Z5520,Z1563,Z1563⟩,⟨Z2613,Z6328,Z2613,Z2613⟩,⟨Z3611,Z7046,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z720 7),(R Z5028 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,Z5741,Z1773,Z1773⟩,⟨(R u57 Z2933 57),(R Z6562 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3823,Z7203,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R Z7255 u28 28),(R u1 Z7 1)⟩,⟨Z784,(R (R Z5067 u20 20) u84 84),Z784,Z784⟩,⟨Z1828,(R (R Z5785 u106 106) u117 117),Z1828,Z1828⟩,⟨(R u121 Z2955 121),(R Z6638 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4478 u107 107),(R Z7574 u44 44),(R Z189 u76 76)⟩,⟨Z1060,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1060,Z1060⟩,⟨(R u56 (R u40 Z2036 40) 56),Z5998,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u126 Z3207 126),Z6786,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4794 u76 76) u90 90),(R Z7838 u44 44),(R u71 Z361 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5341 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2481,Z6164,Z2481,Z2481⟩,⟨Z3443,Z6905,Z3443,Z3443⟩⟩,⟨⟨Z621,(R Z4938 u90 90),Z621,Z621⟩,⟨(R Z1655 u95 95),Z5601,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2659,Z6404,Z2659,Z2659⟩,⟨Z3661,(R Z7097 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3998 u76 76),Z7299,(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1866 u104 104),(R (R Z5819 u109 109) u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z3019 57),(R Z6710 u55 55),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z269,Z4665,Z7641,Z269⟩,⟨Z1106,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1106,Z1106⟩,⟨(R (R Z2162 u44 44) u46 46),Z6029,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3291 126),Z6822,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4842 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1391 91),(R (R (R Z5374 u90 90) u106 106) u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u57 Z2515 57),Z6212,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3498,(R Z6955 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z663,(R Z4971 u109 109),Z663,Z663⟩,⟨(R u65 Z1703 65),(R Z5654 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2694,(R Z6448 u55 55),Z2694,Z2694⟩,⟨Z3718,(R Z7135 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4138 u20 20) u84 84),(R Z7445 u28 28),(R u1 Z43 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 Z1925 40),Z5856,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6731,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4745 u76 76),Z7710,(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z5207 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2310,Z6080,Z2310,Z2310⟩,⟨Z3337,Z6856,Z3337,Z3337⟩⟩,⟨⟨Z456,(R (R Z4875 u76 76) u107 107),Z456,Z456⟩,⟨(R Z1497 u95 95),(R (R Z5396 u90 90) u109 109),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2586 u54 54),Z6284,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3563,(R Z6999 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z700,Z5010,Z700,Z700⟩,⟨Z1751,(R (R Z5708 u106 106) u107 107),Z1751,Z1751⟩,⟨(R u126 Z2818 126),Z6508,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3776,Z7173,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7508 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z954 91),(R (R Z5136 u20 20) u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1976 u104 104),Z5962,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6753,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4763 u20 20) u76 76) u84 84),(R (R Z7764 u28 28) u44 44),(R u71 Z329 71)⟩,⟨(R u56 Z1197 56),(R Z5286 u109 109),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2413,Z6124,Z2413,Z2413⟩,⟨Z3385,Z6886,Z3385,Z3385⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4909 u20 20) u84 84),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1578 u27 27),(R Z5538 u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2634 u55 55),(R Z6348 u55 55),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3616,Z7060,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5032 u109 109) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1790,(R (R (R Z5753 u106 106) u107 107) u109 109),Z1790,Z1790⟩,⟨(R u57 Z2939 57),(R (R Z6568 u28 28) u55 55),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3833,(R Z7217 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R Z7263 u95 95),(R u1 Z15 1)⟩,⟨Z798,(R (R Z5072 u20 20) u84 84),Z798,Z798⟩,⟨(R u40 Z1837 40),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u121 Z2959 121),Z6648,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4518 u107 107),(R Z7590 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1074 u117 117),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6006,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3211,Z6794,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4816 u76 76) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5351 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2490,Z6174,Z2490,Z2490⟩,⟨Z3449,Z6911,Z3449,Z3449⟩⟩,⟨⟨Z628,(R (R Z4942 u90 90) u106 106),Z628,Z628⟩,⟨Z1659,(R Z5626 u109 109),Z1659,Z1659⟩,⟨Z2663,(R Z6410 u28 28),Z2663,Z2663⟩,⟨Z3689,Z7107,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4022 u76 76),(R Z7316 u44 44),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R (R Z5104 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z5826 u109 109),Z1871,Z1871⟩,⟨(R u57 Z3030 57),Z6716,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z287,Z4730,(R Z7674 u44 44),Z287⟩,⟨Z1114,(R (R Z5181 u20 20) u84 84),Z1114,Z1114⟩,⟨Z2207,Z6036,Z2207,Z2207⟩,⟨(R u126 Z3303 126),(R Z6829 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4852 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5380 u90 90) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2535 121),Z6228,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,Z6975,Z3505,Z3505⟩⟩,⟨⟨Z680,(R Z4983 u109 109),Z680,Z680⟩,⟨Z1714,(R Z5666 u106 106),Z1714,Z1714⟩,⟨(R Z2713 u120 120),(R Z6460 u95 95),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3737,Z7146,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4145 u20 20) u84 84),Z7466,(R u65 Z63 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5122 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5868,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3107,Z6735,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z316 7),(R Z4750 u76 76),(R (R Z7729 u44 44) u55 55),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R Z5225 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2319 u46 46),(R Z6098 u55 55),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3353,Z6861,Z3353,Z3353⟩⟩,⟨⟨Z462,(R (R Z4882 u76 76) u109 109),Z462,Z462⟩,⟨(R u126 Z1535 126),(R Z5406 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2599,Z6296,Z2599,Z2599⟩,⟨Z3569,Z7020,Z3569,Z3569⟩⟩,⟨⟨Z704,(R Z5016 u106 106),Z704,Z704⟩,⟨(R Z1760 u106 106),(R Z5716 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2872 u117 117) u120 120),Z6524,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,⟨Z3784,Z7189,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4228,Z7515,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R (R Z5141 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5972,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z6760 u44 44),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4768 u76 76) u90 90),(R (R Z7778 u44 44) u95 95),(R u71 Z333 71)⟩,⟨Z1222,Z5296,Z1222,Z1222⟩,⟨Z2426,(R Z6131 u28 28),Z2426,Z2426⟩,⟨Z3412,Z6890,Z3412,Z3412⟩⟩,⟨⟨Z547,(R (R (R Z4913 u20 20) u84 84) u109 109),Z547,Z547⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5549 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2643,(R Z6362 u28 28),Z2643,Z2643⟩,⟨Z3621,Z7069,Z3621,Z3621⟩⟩,⟨⟨(R u71 Z746 71),(R Z5038 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1803,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1803,Z1803⟩,⟨(R u57 Z2943 57),(R Z6592 u95 95),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3859,Z7231,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3895 u76 76),Z7272,(R u65 Z19 65)⟩,⟨(R Z805 u76 76),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1852,(R (R Z5803 u107 107) u117 117),Z1852,Z1852⟩,⟨(R u121 Z2963 121),Z6666,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4590 u107 107) u109 109),(R Z7595 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1079,Z1079⟩,⟨(R u57 Z2086 57),(R Z6016 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3234 u64 64),(R Z6802 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4830 u76 76) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1370 91),(R Z5357 u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2502 u104 104),Z6184,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3469,Z6925,Z3469,Z3469⟩⟩,⟨⟨(R Z647 u109 109),(R Z4946 u90 90),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1680,Z5633,Z1680,Z1680⟩,⟨(R u56 Z2667 56),Z6418,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3696,(R Z7118 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z35,(R Z4082 u106 106),(R Z7360 u28 28),Z35⟩,⟨(R u65 Z849 65),(R (R Z5108 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R Z5837 u109 109),Z1894,Z1894⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6720,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z291,(R Z4737 u76 76),(R Z7691 u28 28),Z291⟩,⟨Z1121,(R (R Z5186 u20 20) u84 84),Z1121,Z1121⟩,⟨Z2285,Z6048,Z2285,Z2285⟩,⟨Z3318,(R Z6840 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4862 u76 76) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,(R (R Z5384 u90 90) u107 107),Z1464,Z1464⟩,⟨(R u121 Z2548 121),Z6244,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,(R Z6982 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z686,(R Z4993 u107 107),Z686,Z686⟩,⟨Z1726,(R Z5674 u107 107),Z1726,Z1726⟩,⟨(R (R Z2718 u84 84) u120 120),Z6484,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3756,Z7155,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z7483 u44 44),(R u65 Z67 65)⟩,⟨(R Z915 u90 90),(R (R Z5127 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1960,(R Z5918 u95 95),Z1960,Z1960⟩,⟨Z3118,Z6741,Z3118,Z3118⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4755 u20 20) u76 76) u84 84),(R Z7746 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R Z5243 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2394 126),Z6106,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3372,(R Z6870 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4889 u76 76),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1546 126),(R (R Z5414 u90 90) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2608,(R Z6310 u28 28),Z2608,Z2608⟩,⟨Z3596,(R Z7036 u55 55),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5021 u107 107) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1764 u106 106),(R Z5730 u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2876 u120 120),(R (R Z6536 u28 28) u95 95),(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨Z3803,Z7194,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z156,(R Z4306 u90 90),(R (R Z7527 u28 28) u44 44),Z156⟩,⟨Z1034,(R (R Z5146 u20 20) u84 84),Z1034,Z1034⟩,⟨(R u71 Z2016 71),Z5980,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3199 126),Z6771,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4777 u76 76),Z7801,(R u7 Z337 7)⟩,⟨(R Z1232 u120 120),(R Z5329 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6140,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3425,Z6894,Z3425,Z3425⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4920 u20 20) u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1644,(R Z5559 u109 109),Z1644,Z1644⟩,⟨Z2648,Z6376,Z2648,Z2648⟩,⟨Z3639,(R Z7078 u44 44),Z3639,Z3639⟩⟩,⟨⟨Z771,(R (R Z5059 u20 20) u84 84),Z771,Z771⟩,⟨(R Z1816 u107 107),(R (R (R Z5764 u106 106) u109 109) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2947 57),Z6604,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3863,(R Z7238 u28 28),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R Z7250 u28 28),(R u1 Z4 1)⟩,⟨Z780,(R (R (R Z5064 u20 20) u84 84) u107 107),Z780,Z780⟩,⟨Z1822,(R (R Z5775 u106 106) u117 117),Z1822,Z1822⟩,⟨(R u121 Z2952 121),(R Z6626 u55 55),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4408 u117 117),(R Z7548 u44 44),(R Z165 u20 20)⟩,⟨Z1049,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1049,Z1049⟩,⟨(R u71 Z2023 71),(R Z5991 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3204 126),Z6780,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4791 u76 76) u90 90) u109 109),(R Z7819 u44 44),(R u7 Z342 7)⟩,⟨(R u57 Z1244 57),(R (R Z5336 u90 90) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2454,(R Z6155 u44 44),Z2454,Z2454⟩,⟨Z3434,(R Z6900 u55 55),Z3434,Z3434⟩⟩,⟨⟨Z615,Z4932,Z615,Z615⟩,⟨Z1652,Z5575,Z1652,Z1652⟩,⟨Z2656,(R Z6398 u55 55),Z2656,Z2656⟩,⟨Z3647,Z7088,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7287 u44 44),(R u65 Z24 65)⟩,⟨(R Z810 u76 76),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1860,(R (R Z5813 u107 107) u117 117),Z1860,Z1860⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6698 u44 44) u55 55),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z247,(R Z4618 u107 107),(R Z7633 u28 28),Z247⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5171 u20 20) u84 84) u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6024,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R Z3260 u95 95),Z6816,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4838 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5371 u90 90),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2507,(R Z6200 u95 95),Z2507,Z2507⟩,⟨Z3489,(R Z6942 u44 44),Z3489,Z3489⟩⟩,⟨⟨Z653,Z4968,Z653,Z653⟩,⟨(R u65 Z1698 65),Z5642,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2678 56),Z6440,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3713,(R Z7130 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7413 u28 28),(R u1 Z40 1)⟩,⟨Z864,(R (R Z5115 u20 20) u84 84),Z864,Z864⟩,⟨(R (R Z1922 u109 109) u117 117),Z5845,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6725,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z296,(R (R Z4742 u76 76) u107 107),(R (R Z7701 u44 44) u95 95),Z296⟩,⟨Z1127,(R (R Z5198 u90 90) u106 106),Z1127,Z1127⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6068 u95 95),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3326,(R (R Z6847 u28 28) u55 55),Z3326,Z3326⟩⟩,⟨⟨Z452,(R (R (R Z4868 u76 76) u107 107) u109 109),Z452,Z452⟩,⟨Z1490,(R (R Z5392 u90 90) u109 109),Z1490,Z1490⟩,⟨(R Z2582 u54 54),Z6264,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3547,(R Z6993 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z693,(R Z5004 u109 109),Z693,Z693⟩,⟨Z1741,(R Z5685 u109 109),Z1741,Z1741⟩,⟨(R Z2744 u54 54),(R Z6496 u28 28),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3762,(R Z7168 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4172 u20 20) u84 84),Z7501,Z87⟩,⟨(R (R Z941 u20 20) u27 27),(R (R Z5132 u20 20) u84 84),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R Z1973 u104 104),Z5958,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3124,(R Z6747 u55 55),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R (R Z7753 u28 28) u55 55),(R u71 Z326 71)⟩,⟨Z1182,(R Z5275 u106 106),Z1182,Z1182⟩,⟨Z2407,Z6114,Z2407,Z2407⟩,⟨Z3380,Z6881,Z3380,Z3380⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1568,(R Z5524 u109 109),Z1568,Z1568⟩,⟨Z2623,(R Z6334 u44 44),Z2623,Z2623⟩,⟨Z3613,(R Z7049 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),(R Z5029 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1779,(R Z5748 u117 117),Z1779,Z1779⟩,⟨(R u57 Z2935 57),(R Z6564 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3827,Z7204,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R (R Z7256 u28 28) u55 55),(R u1 Z12 1)⟩,⟨Z787,(R (R Z5068 u20 20) u84 84),Z787,Z787⟩,⟨(R u40 Z1830 40),(R Z5788 u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u121 Z2956 121),(R Z6639 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z190 u84 84),Z4490,(R Z7578 u28 28),(R Z190 u84 84)⟩,⟨Z1070,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1070,Z1070⟩,⟨(R u56 (R u40 Z2038 40) 56),Z6000,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u126 Z3208 126),(R Z6789 u44 44),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z7849 u44 44),(R u71 Z362 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5342 u90 90) u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2484,(R Z6166 u55 55),Z2484,Z2484⟩,⟨Z3445,Z6906,Z3445,Z3445⟩⟩,⟨⟨Z623,(R Z4939 u90 90),Z623,Z623⟩,⟨(R Z1656 u95 95),(R (R Z5617 u107 107) u109 109),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2660,Z6406,Z2660,Z2660⟩,⟨Z3663,Z7100,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4006 u76 76),Z7300,(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1867 u104 104),(R Z5821 u109 109),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z3020 57),(R Z6712 u55 55),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z270,Z4670,(R Z7650 u28 28),Z270⟩,⟨Z1108,(R (R Z5177 u20 20) u84 84),Z1108,Z1108⟩,⟨Z2200,Z6030,Z2200,Z2200⟩,⟨(R u126 Z3293 126),(R Z6825 u44 44),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4843 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R Z5376 u90 90) u106 106),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u57 Z2518 57),(R Z6218 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3500,Z6957,Z3500,Z3500⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4975 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5661,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2695,Z6450,Z2695,Z2695⟩,⟨Z3722,(R (R Z7136 u28 28) u55 55),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4140 u20 20) u84 84),(R Z7446 u28 28),(R u1 Z44 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5119 u20 20) u84 84) u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z1928 40),(R Z5858 u117 117),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3102,Z6732,Z3102,Z3102⟩⟩,⟨⟨(R u7 Z306 7),(R Z4746 u76 76),(R Z7714 u44 44),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),Z5222,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2313,Z6092,Z2313,Z2313⟩,⟨Z3341,Z6857,Z3341,Z3341⟩⟩,⟨⟨Z457,(R (R Z4876 u76 76) u109 109),Z457,Z457⟩,⟨Z1498,(R Z5401 u90 90),Z1498,Z1498⟩,⟨Z2589,Z6288,Z2589,Z2589⟩,⟨Z3564,Z7009,Z3564,Z3564⟩⟩,⟨⟨Z701,(R (R Z5012 u106 106) u107 107),Z701,Z701⟩,⟨Z1754,(R Z5710 u106 106),Z1754,Z1754⟩,⟨(R (R Z2821 u117 117) u120 120),Z6512,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3778,Z7177,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4182 u20 20) u84 84),Z7510,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z958 91),(R (R Z5137 u20 20) u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1977,Z5964,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6754 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R (R (R Z7765 u28 28) u44 44) u55 55),(R u71 Z330 71)⟩,⟨(R u56 Z1202 56),(R (R Z5288 u109 109) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2418,Z6126,Z2418,Z2418⟩,⟨Z3386,Z6887,Z3386,Z3386⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4910 u20 20) u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1579 u27 27),Z5541,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2635 u55 55),Z6350,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3617,Z7061,Z3617,Z3617⟩⟩,⟨⟨(R u71 Z736 71),(R Z5035 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,(R (R Z5754 u106 106) u107 107),Z1791,Z1791⟩,⟨(R u57 Z2940 57),(R Z6572 u95 95),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3839,Z7220,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,Z7265,(R u1 Z16 1)⟩,⟨Z799,(R (R (R Z5074 u20 20) u84 84) u90 90),Z799,Z799⟩,⟨Z1846,(R (R Z5794 u107 107) u109 109),Z1846,Z1846⟩,⟨(R u121 Z2960 121),(R Z6650 u55 55),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4554 u106 106) u107 107),(R Z7591 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1075 u117 117),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u56 (R u40 Z2049 40) 56),Z6008,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3230,Z6795,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4822 u76 76) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5352 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2493,Z6176,Z2493,Z2493⟩,⟨Z3454,Z6915,Z3454,Z3454⟩⟩,⟨⟨Z631,(R (R Z4943 u90 90) u107 107),Z631,Z631⟩,⟨(R u1 Z1663 1),(R (R Z5628 u109 109) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2664,(R Z6411 u28 28),Z2664,Z2664⟩,⟨Z3690,Z7111,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4042 u76 76),(R Z7322 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R Z5827 u109 109),Z1879,Z1879⟩,⟨(R u57 Z3032 57),Z6717,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z288,(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z7683 u44 44),Z288⟩,⟨Z1115,(R (R Z5182 u20 20) u84 84),Z1115,Z1115⟩,⟨Z2209,Z6040,Z2209,Z2209⟩,⟨(R u126 Z3306 126),Z6832,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R Z5381 u90 90) u106 106),Z1447,Z1447⟩,⟨(R u121 Z2541 121),(R Z6232 u55 55),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3506,Z6976,Z3506,Z3506⟩⟩,⟨⟨Z681,Z4985,Z681,Z681⟩,⟨Z1718,(R Z5670 u106 106),Z1718,Z1718⟩,⟨(R (R Z2714 u84 84) u120 120),Z6464,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3738,(R Z7148 u44 44),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7470 u44 44),(R u65 Z64 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5123 u20 20) u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1956,(R Z5871 u117 117),Z1956,Z1956⟩,⟨Z3115,(R Z6738 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4751 u20 20) u76 76) u84 84),(R (R Z7739 u28 28) u95 95),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z5227 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2320 u46 46),(R Z6100 u55 55),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3355,(R Z6865 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4883 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1536 126),(R Z5407 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2602,Z6300,Z2602,Z2602⟩,⟨Z3570,(R Z7021 u55 55),Z3570,Z3570⟩⟩,⟨⟨Z705,(R (R Z5017 u106 106) u117 117),Z705,Z705⟩,⟨Z1761,(R Z5723 u107 107),Z1761,Z1761⟩,⟨(R (R Z2873 u117 117) u120 120),Z6526,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,⟨Z3789,Z7190,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4266 u90 90),(R Z7518 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1027,(R (R Z5142 u20 20) u84 84),Z1027,Z1027⟩,⟨(R u7 Z1990 7),Z5974,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3195 126),Z6762,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z334,(R Z4771 u76 76),(R Z7780 u95 95),Z334⟩,⟨(R Z1229 u84 84),(R Z5308 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2435,(R Z6132 u28 28),Z2435,Z2435⟩,⟨Z3415,(R Z6891 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z548,(R (R Z4914 u20 20) u84 84),Z548,Z548⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5550 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2645,(R Z6368 u95 95),Z2645,Z2645⟩,⟨Z3632,(R Z7072 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z749 71),Z5041,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1813 u107 107),(R (R Z5759 u106 106) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2944 57),(R Z6594 u95 95),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3860,(R Z7234 u44 44),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3903 u20 20) u84 84),(R Z7274 u44 44),(R u65 Z20 65)⟩,⟨(R Z806 u76 76),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1853,(R Z5805 u107 107),Z1853,Z1853⟩,⟨(R u121 Z2964 121),(R Z6670 u55 55),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4594 u107 107),(R (R Z7596 u28 28) u55 55),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z6020,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3245,Z6804,Z3245,Z3245⟩⟩,⟨⟨(R u1 Z392 1),(R Z4831 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1375 91),(R Z5361 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2503,Z6188,Z2503,Z2503⟩,⟨Z3470,(R Z6928 u44 44),Z3470,Z3470⟩⟩,⟨⟨(R Z649 u109 109),(R Z4947 u90 90),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u65 Z1689 65),(R Z5634 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,Z6422,Z2668,Z2668⟩,⟨Z3707,(R Z7124 u44 44),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4086 u107 107),Z7375,(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R (R Z5109 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1898,Z5838,Z1898,Z1898⟩,⟨(R u121 Z3055 121),(R Z6721 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z292,(R Z4738 u76 76),(R (R Z7693 u28 28) u44 44),Z292⟩,⟨Z1123,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1123,Z1123⟩,⟨(R (R Z2289 u106 106) u107 107),Z6052,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3319,(R Z6841 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z436,(R (R Z4863 u76 76) u106 106),Z436,Z436⟩,⟨(R Z1469 u30 30),(R (R Z5385 u90 90) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2556 u117 117),Z6248,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3530,Z6985,Z3530,Z3530⟩⟩,⟨⟨Z689,(R Z4994 u109 109),Z689,Z689⟩,⟨Z1729,(R (R Z5676 u107 107) u117 117),Z1729,Z1729⟩,⟨Z2738,Z6486,Z2738,Z2738⟩,⟨Z3757,Z7156,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4162 u20 20) u84 84),(R Z7484 u44 44),(R u65 Z68 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5128 u20 20) u84 84) u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1968,Z5926,Z1968,Z1968⟩,⟨Z3119,Z6742,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4756 u20 20) u76 76) u84 84),(R (R Z7747 u28 28) u55 55),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z5246,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2401,Z6108,Z2401,Z2401⟩,⟨Z3373,Z6872,Z3373,Z3373⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4893 u76 76),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1547 u90 90),(R Z5417 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2610,(R Z6311 u28 28),Z2610,Z2610⟩,⟨Z3608,Z7038,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z714 7),(R Z5022 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,(R Z5734 u117 117),Z1765,Z1765⟩,⟨(R Z2877 u117 117),(R (R Z6553 u28 28) u44 44),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3805,Z7195,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z159,(R Z4310 u90 90),(R Z7529 u28 28),Z159⟩,⟨Z1038,(R (R Z5147 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u71 Z2018 71),Z5984,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3200 126),Z6772,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4785 u76 76) u90 90),Z7806,(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5330 u90 90) u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2450 u107 107) u109 109),Z6142,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3427,Z6895,Z3427,Z3427⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4921 u90 90),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1646,(R Z5560 u109 109),Z1646,Z1646⟩,⟨Z2649,Z6380,Z2649,Z2649⟩,⟨Z3641,Z7080,Z3641,Z3641⟩⟩,⟨⟨Z774,(R (R Z5060 u20 20) u84 84),Z774,Z774⟩,⟨(R Z1817 u107 107),(R (R Z5766 u106 106) u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2948 57),Z6608,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3864,Z7241,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R (R Z7253 u28 28) u44 44),(R u1 Z5 1)⟩,⟨Z782,(R (R (R Z5065 u20 20) u84 84) u109 109),Z782,Z782⟩,⟨(R u40 Z1824 40),(R Z5777 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u121 Z2953 121),(R Z6628 u55 55),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z166 u20 20),Z4423,Z7550,(R Z166 u20 20)⟩,⟨Z1051,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1051,Z1051⟩,⟨(R Z2024 u104 104),(R Z5992 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3205 126),(R Z6783 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4792 u76 76) u90 90),(R Z7828 u44 44),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u57 Z1245 57),(R Z5338 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u40 Z2463 40),Z6160,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3437,Z6902,Z3437,Z3437⟩⟩,⟨⟨Z618,(R Z4933 u117 117),Z618,Z618⟩,⟨(R Z1653 u95 95),(R Z5583 u117 117),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2657,(R Z6400 u55 55),Z2657,Z2657⟩,⟨Z3649,(R Z7091 u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z7288 u44 44),(R u65 Z25 65)⟩,⟨Z811,(R (R (R Z5083 u20 20) u84 84) u90 90),Z811,Z811⟩,⟨Z1864,(R Z5816 u107 107),Z1864,Z1864⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6700 u44 44) u55 55),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z267,(R Z4641 u109 109),Z7636,Z267⟩,⟨Z1103,(R (R Z5172 u20 20) u84 84),Z1103,Z1103⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6026 u55 55),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z3261 u95 95),Z6818,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4839 u76 76) u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5372 u90 90),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u57 Z2509 57),Z6206,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3491,(R Z6949 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z654,(R Z4969 u106 106),Z654,Z654⟩,⟨(R u65 Z1700 65),Z5652,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2683 56),Z6442,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3715,(R (R Z7133 u28 28) u44 44),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4133 u20 20) u84 84),(R Z7433 u55 55),(R u1 Z41 1)⟩,⟨Z873,(R (R Z5116 u20 20) u84 84),Z873,Z873⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5848 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6727 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z297,(R (R Z4743 u76 76) u109 109),Z7705,Z297⟩,⟨Z1128,(R (R Z5199 u90 90) u107 107),Z1128,Z1128⟩,⟨(R (R Z2294 u76 76) u106 106),Z6074,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3328,(R Z6849 u95 95),Z3328,Z3328⟩⟩,⟨⟨Z453,(R (R Z4869 u76 76) u107 107),Z453,Z453⟩,⟨(R Z1495 u95 95),(R (R (R Z5393 u90 90) u109 109) u117 117),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2584,Z6268,Z2584,Z2584⟩,⟨Z3548,(R Z6995 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z695,Z5006,Z695,Z695⟩,⟨Z1744,Z5691,Z1744,Z1744⟩,⟨(R u126 Z2815 126),(R Z6500 u95 95),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3763,(R (R Z7169 u44 44) u55 55),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z7502 u28 28),Z88⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z5133 u20 20) u84 84),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z1974 u104 104),Z5959,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6750,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4761 u20 20) u76 76) u84 84),(R Z7757 u28 28),(R u71 Z327 71)⟩,⟨Z1184,(R Z5276 u106 106),Z1184,Z1184⟩,⟨Z2409,Z6118,Z2409,Z2409⟩,⟨Z3382,Z6884,Z3382,Z3382⟩⟩,⟨⟨Z515,(R (R Z4907 u20 20) u84 84),Z515,Z515⟩,⟨(R Z1574 u27 27),(R Z5532 u106 106),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2629,Z6340,Z2629,Z2629⟩,⟨Z3614,Z7051,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z723 7),(R Z5030 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,(R Z5749 u117 117),Z1787,Z1787⟩,⟨(R u57 Z2936 57),(R (R Z6565 u28 28) u55 55),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3829,(R Z7205 u28 28),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R Z7258 u95 95),(R u1 Z13 1)⟩,⟨Z788,(R (R (R Z5069 u20 20) u84 84) u117 117),Z788,Z788⟩,⟨(R u40 Z1831 40),(R (R Z5790 u107 107) u109 109),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u121 Z2957 121),Z6644,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4498 u117 117),(R (R Z7588 u28 28) u95 95),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1072 u117 117),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6002,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u126 Z3209 126),Z6790,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4797 u76 76) u90 90),(R (R Z7850 u44 44) u55 55),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R (R Z5344 u90 90) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2486,(R Z6168 u55 55),Z2486,Z2486⟩,⟨Z3446,Z6909,Z3446,Z3446⟩⟩,⟨⟨Z625,(R Z4940 u90 90),Z625,Z625⟩,⟨(R Z1657 u95 95),(R Z5623 u107 107),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2661,Z6408,Z2661,Z2661⟩,⟨Z3670,(R Z7103 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4010 u76 76) u106 106),(R Z7303 u44 44),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),(R (R Z5102 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1869 u104 104),(R Z5822 u109 109),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z3021 57),Z6713,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z271,Z4686,(R Z7663 u44 44),Z271⟩,⟨Z1112,(R (R Z5178 u20 20) u84 84),Z1112,Z1112⟩,⟨Z2204,Z6031,Z2204,Z2204⟩,⟨(R u126 Z3294 126),Z6827,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4849 u76 76) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R Z5377 u90 90) u106 106),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u57 Z2524 57),Z6224,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3501,(R Z6961 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4981 u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1706,(R (R Z5664 u106 106) u109 109),Z1706,Z1706⟩,⟨Z2700,Z6452,Z2700,Z2700⟩,⟨Z3733,(R (R Z7141 u44 44) u95 95),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4142 u20 20) u84 84),(R Z7451 u28 28),(R u1 Z45 1)⟩,⟨Z897,(R (R Z5120 u20 20) u84 84),Z897,Z897⟩,⟨Z1931,(R Z5859 u117 117),Z1931,Z1931⟩,⟨Z3105,Z6733,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4747 u76 76) u117 117),Z7716,(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),Z5223,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2316 u46 46),Z6094,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3351,(R Z6859 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z459,(R (R (R Z4879 u76 76) u109 109) u117 117),Z459,Z459⟩,⟨(R Z1499 u95 95),(R Z5402 u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2596,(R Z6292 u55 55),Z2596,Z2596⟩,⟨Z3566,Z7014,Z3566,Z3566⟩⟩,⟨⟨Z702,(R (R Z5013 u106 106) u109 109),Z702,Z702⟩,⟨Z1757,(R Z5711 u106 106),Z1757,Z1757⟩,⟨Z2868,(R Z6518 u44 44),Z2868,Z2868⟩,⟨Z3780,Z7181,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4186 u20 20) u84 84),(R Z7512 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z961 91),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5968,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6756,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4766 u20 20) u76 76) u84 84),(R (R Z7767 u28 28) u55 55),(R u71 Z331 71)⟩,⟨(R Z1203 u20 20),(R Z5290 u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2423,Z6127,Z2423,Z2423⟩,⟨Z3388,Z6888,Z3388,Z3388⟩⟩,⟨⟨(R u91 Z531 91),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1606,(R (R Z5542 u106 106) u107 107),Z1606,Z1606⟩,⟨Z2640,Z6356,Z2640,Z2640⟩,⟨Z3619,(R Z7064 u44 44),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z740 71),Z5036,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1794,(R (R Z5755 u106 106) u107 107),Z1794,Z1794⟩,⟨(R u57 Z2941 57),(R Z6576 u95 95),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3854,(R Z7223 u44 44),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,Z7266,(R u1 Z17 1)⟩,⟨Z800,(R (R (R Z5075 u20 20) u84 84) u90 90),Z800,Z800⟩,⟨Z1847,(R Z5796 u107 107),Z1847,Z1847⟩,⟨(R u121 Z2961 121),(R Z6652 u55 55),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4582 u106 106),(R (R Z7593 u28 28) u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1076,Z1076⟩,⟨(R u40 Z2052 40),(R Z6014 u44 44),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R (R Z3232 u55 55) u64 64),(R Z6796 u28 28),(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4828 u76 76) u106 106),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5354 u90 90) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2499,Z6178,Z2499,Z2499⟩,⟨Z3456,(R Z6922 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z637,(R (R Z4944 u90 90) u109 109),Z637,Z637⟩,⟨(R u1 Z1666 1),(R Z5630 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,(R Z6412 u28 28),Z2665,Z2665⟩,⟨Z3691,(R Z7114 u44 44),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4046 u76 76),(R Z7328 u44 44),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,(R (R Z5833 u109 109) u117 117),Z1888,Z1888⟩,⟨(R u121 Z3045 121),Z6718,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z289,(R Z4734 u76 76),(R Z7689 u28 28),Z289⟩,⟨Z1118,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1118,Z1118⟩,⟨(R Z2210 u44 44),Z6044,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3315 u120 120),(R Z6835 u44 44),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4860 u76 76) u106 106) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1458,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1458,Z1458⟩,⟨(R u121 Z2542 121),Z6236,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,(R Z6978 u44 44),Z3519,Z3519⟩⟩,⟨⟨Z682,Z4986,Z682,Z682⟩,⟨Z1723,(R Z5671 u106 106),Z1723,Z1723⟩,⟨(R (R Z2715 u84 84) u120 120),Z6468,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3739,Z7150,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4152 u20 20) u84 84) u106 106),Z7472,(R u65 Z65 65)⟩,⟨(R Z913 u84 84),(R (R Z5125 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1957,Z5874,Z1957,Z1957⟩,⟨Z3116,(R Z6739 u95 95),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R Z7741 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5231 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 Z2388 126),Z6102,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3357,Z6866,Z3357,Z3357⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4884 u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u126 Z1541 126),(R Z5410 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2605,Z6304,Z2605,Z2605⟩,⟨Z3589,(R Z7023 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z707 7),(R Z5019 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u106 106),(R Z5724 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6530 u55 55),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3800,(R Z7192 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4274 u90 90) u106 106),Z7520,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1030,(R (R Z5143 u20 20) u84 84),Z1030,Z1030⟩,⟨(R u7 Z1992 7),Z5976,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3197 126),Z6764,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4772 u76 76),(R (R Z7792 u44 44) u95 95),(R u7 Z335 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5309 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2437,(R Z6136 u95 95),Z2437,Z2437⟩,⟨Z3422,(R Z6892 u95 95),Z3422,Z3422⟩⟩,⟨⟨Z551,(R (R Z4915 u20 20) u84 84),Z551,Z551⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5551 u107 107) u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2646,Z6370,Z2646,Z2646⟩,⟨Z3633,Z7074,Z3633,Z3633⟩⟩,⟨⟨Z758,(R Z5053 u117 117),Z758,Z758⟩,⟨Z1814,(R (R Z5760 u106 106) u107 107),Z1814,Z1814⟩,⟨(R u57 Z2945 57),(R (R Z6600 u55 55) u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3861,Z7236,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3907,Z7275,(R u65 Z21 65)⟩,⟨(R Z807 u76 76),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1854,(R Z5806 u107 107),Z1854,Z1854⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6672 u55 55),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4595 u107 107),(R Z7614 u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z6021,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3254,(R Z6808 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u1 Z396 1),(R Z4832 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1376 91),(R (R Z5363 u90 90) u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2504 u104 104),(R Z6194 u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3471,(R Z6936 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4948 u90 90) u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u65 Z1692 65),Z5636,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2671 56),Z6424,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3708,Z7126,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4124 u20 20) u84 84),(R Z7392 u44 44),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1919 u109 109),(R Z5839 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6722 u95 95),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z293,(R Z4739 u76 76),(R Z7695 u28 28),Z293⟩,⟨Z1124,(R (R (R Z5189 u20 20) u84 84) u117 117),Z1124,Z1124⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6056,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3321,(R (R Z6844 u28 28) u44 44),Z3321,Z3321⟩⟩,⟨⟨Z440,(R (R (R Z4864 u76 76) u106 106) u117 117),Z440,Z440⟩,⟨(R Z1470 u30 30),(R (R Z5388 u90 90) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2560,Z6252,Z2560,Z2560⟩,⟨Z3531,(R Z6988 u44 44),Z3531,Z3531⟩⟩,⟨⟨Z690,Z5000,Z690,Z690⟩,⟨Z1734,(R Z5678 u107 107),Z1734,Z1734⟩,⟨(R (R Z2740 u54 54) u55 55),Z6488,(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩,⟨Z3758,(R Z7157 u55 55),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4166 u20 20) u84 84),(R (R Z7485 u44 44) u55 55),(R u65 Z69 65)⟩,⟨Z917,(R (R (R Z5129 u20 20) u84 84) u107 107),Z917,Z917⟩,⟨Z1969,Z5954,Z1969,Z1969⟩,⟨Z3120,(R Z6744 u44 44),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4757 u20 20) u76 76) u84 84),(R (R Z7750 u28 28) u44 44),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z5249 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2402,Z6110,Z2402,Z2402⟩,⟨Z3375,(R Z6878 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4900 u76 76) u117 117),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1557,(R Z5512 u107 107),Z1557,Z1557⟩,⟨Z2611,(R Z6316 u95 95),Z2611,Z2611⟩,⟨Z3609,Z7042,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z716 7),(R Z5024 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1767,Z5736,Z1767,Z1767⟩,⟨(R u56 (R u40 Z2897 40) 56),(R (R Z6554 u28 28) u44 44),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,⟨Z3806,(R Z7198 u44 44),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4380,Z7539,(R Z162 u20 20)⟩,⟨Z1044,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1044,Z1044⟩,⟨(R u71 Z2019 71),Z5986,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3201 126),(R Z6775 u44 44),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4787 u76 76) u90 90),(R Z7813 u44 44),(R u7 Z339 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5331 u90 90) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2451 u109 109),Z6144,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3428,(R Z6897 u44 44),Z3428,Z3428⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4926,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1649,(R (R Z5562 u109 109) u117 117),Z1649,Z1649⟩,⟨Z2651,(R Z6386 u44 44),Z2651,Z2651⟩,⟨Z3642,Z7083,Z3642,Z3642⟩⟩,⟨⟨Z775,(R (R Z5061 u20 20) u84 84),Z775,Z775⟩,⟨Z1818,(R (R Z5770 u106 106) u117 117),Z1818,Z1818⟩,⟨(R u121 Z2949 121),(R Z6614 u44 44),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3866,(R Z7244 u44 44),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R Z7254 u28 28),(R u1 Z6 1)⟩,⟨Z783,(R (R Z5066 u20 20) u84 84),Z783,Z783⟩,⟨(R u40 Z1825 40),(R (R Z5784 u106 106) u117 117),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u121 Z2954 121),Z6632,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4434 u107 107),(R Z7568 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1054,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z1054,Z1054⟩,⟨(R u40 Z2031 40),(R Z5996 u95 95),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u126 Z3206 126),Z6785,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4793 u76 76) u90 90),Z7830,(R u40 (R u7 Z344 7) 40)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5339 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6162,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3441,Z6903,Z3441,Z3441⟩⟩,⟨⟨Z620,Z4935,Z620,Z620⟩,⟨(R Z1654 u95 95),(R Z5590 u109 109),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2658,Z6402,Z2658,Z2658⟩,⟨Z3651,Z7093,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3986 u76 76) u90 90),(R Z7297 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1865 u104 104),(R Z5817 u109 109),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6708 u55 55),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z268,(R Z4646 u109 109),(R Z7639 u44 44),Z268⟩,⟨Z1105,(R (R Z5173 u20 20) u84 84),Z1105,Z1105⟩,⟨(R Z2161 u46 46),(R Z6028 u55 55),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3263 u95 95),Z6821,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4841 u76 76) u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u57 Z2512 57),Z6208,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3495,Z6952,Z3495,Z3495⟩⟩,⟨⟨Z657,(R Z4970 u107 107),Z657,Z657⟩,⟨(R u65 Z1701 65),(R Z5653 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2690 u20 20),(R Z6446 u55 55),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3716,(R Z7134 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4136 u20 20) u84 84),(R Z7434 u28 28),(R u1 Z42 1)⟩,⟨Z882,(R (R (R Z5117 u20 20) u84 84) u106 106),Z882,Z882⟩,⟨Z1924,(R Z5849 u117 117),Z1924,Z1924⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6729,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z298,(R Z4744 u76 76),(R Z7708 u44 44),Z298⟩,⟨Z1129,(R Z5206 u90 90),Z1129,Z1129⟩,⟨Z2306,Z6076,Z2306,Z2306⟩,⟨Z3335,(R (R Z6852 u44 44) u95 95),Z3335,Z3335⟩⟩,⟨⟨Z455,(R (R Z4870 u76 76) u107 107),Z455,Z455⟩,⟨(R Z1496 u95 95),(R (R Z5395 u90 90) u109 109),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2585 u54 54),Z6272,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3550,(R (R Z6997 u28 28) u44 44),Z3550,Z3550⟩⟩,⟨⟨Z699,(R Z5008 u117 117),Z699,Z699⟩,⟨Z1750,Z5696,Z1750,Z1750⟩,⟨(R u126 Z2816 126),Z6502,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3775,(R Z7172 u55 55),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4175 u20 20) u84 84) u117 117),Z7505,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z943 u27 27),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1975,Z5960,Z1975,Z1975⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6751,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R (R Z7763 u28 28) u44 44),(R u71 Z328 71)⟩,⟨(R u56 Z1191 56),(R Z5283 u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2412,Z6120,Z2412,Z2412⟩,⟨Z3384,Z6885,Z3384,Z3384⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4908 u20 20) u84 84),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1577,(R Z5534 u109 109),Z1577,Z1577⟩,⟨Z2633,Z6342,Z2633,Z2633⟩,⟨Z3615,(R Z7058 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z725 7),(R Z5031 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1788,Z5752,Z1788,Z1788⟩,⟨(R u57 Z2938 57),(R (R Z6566 u28 28) u55 55),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3830,Z7208,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R (R Z7261 u44 44) u95 95),(R u1 Z14 1)⟩,⟨Z794,(R (R Z5071 u20 20) u84 84),Z794,Z794⟩,⟨Z1834,(R (R Z5791 u107 107) u109 109),Z1834,Z1834⟩,⟨(R u121 Z2958 121),Z6646,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4506,(R Z7589 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1073 u117 117),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6004,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u126 Z3210 126),Z6791,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4798 u76 76) u90 90),(R (R Z7851 u44 44) u55 55),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),(R Z5346 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2487,Z6172,Z2487,Z2487⟩,⟨Z3447,Z6910,Z3447,Z3447⟩⟩,⟨⟨Z626,(R Z4941 u90 90),Z626,Z626⟩,⟨Z1658,(R Z5625 u109 109),Z1658,Z1658⟩,⟨Z2662,(R Z6409 u28 28),Z2662,Z2662⟩,⟨Z3677,Z7105,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4014 u76 76) u107 107),Z7309,(R u65 Z30 65)⟩,⟨(R u1 Z827 1),(R (R Z5103 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1870 u104 104),(R (R Z5824 u109 109) u117 117),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z3029 57),Z6715,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z272,(R Z4720 u117 117),(R Z7669 u44 44),Z272⟩,⟨Z1113,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1113,Z1113⟩,⟨Z2206,Z6032,Z2206,Z2206⟩,⟨(R u126 Z3302 126),(R Z6828 u55 55),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4850 u76 76) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1427 91),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2525 57),Z6226,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3503,(R Z6972 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z679,(R Z4982 u107 107),Z679,Z679⟩,⟨Z1712,(R Z5665 u106 106),Z1712,Z1712⟩,⟨Z2706,(R Z6456 u28 28),Z2706,Z2706⟩,⟨Z3735,Z7145,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4143 u20 20) u84 84),(R (R Z7452 u28 28) u55 55),(R u65 Z62 65)⟩,⟨Z909,(R (R Z5121 u20 20) u84 84),Z909,Z909⟩,⟨(R u40 Z1937 40),Z5862,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z3106,Z6734,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z315 7),(R Z4749 u76 76),(R Z7728 u44 44),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z5224,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2318 u46 46),Z6095,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3352,Z6860,Z3352,Z3352⟩⟩,⟨⟨Z461,(R (R Z4881 u76 76) u109 109),Z461,Z461⟩,⟨(R u126 Z1530 126),(R Z5403 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2598,Z6294,Z2598,Z2598⟩,⟨Z3568,(R Z7018 u44 44),Z3568,Z3568⟩⟩,⟨⟨Z703,(R Z5015 u106 106),Z703,Z703⟩,⟨(R Z1759 u106 106),(R Z5715 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2869,(R Z6519 u44 44),Z2869,Z2869⟩,⟨Z3782,Z7186,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4218 u107 107),(R Z7513 u95 95),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),(R (R (R Z5140 u20 20) u84 84) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5970,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6757,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4767 u20 20) u76 76) u84 84),(R (R Z7768 u28 28) u55 55),(R u71 Z332 71)⟩,⟨Z1210,(R Z5294 u117 117),Z1210,Z1210⟩,⟨Z2425,(R Z6130 u28 28),Z2425,Z2425⟩,⟨Z3390,Z6889,Z3390,Z3390⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4912 u20 20) u84 84) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1614,(R (R Z5547 u106 106) u117 117),Z1614,Z1614⟩,⟨Z2642,Z6358,Z2642,Z2642⟩,⟨Z3620,Z7068,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z742 71),Z5037,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1797,(R (R Z5756 u106 106) u107 107),Z1797,Z1797⟩,⟨(R u57 Z2942 57),(R Z6580 u95 95),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3858,Z7227,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,Z7270,(R u1 Z18 1)⟩,⟨Z804,(R (R (R Z5076 u20 20) u84 84) u90 90),Z804,Z804⟩,⟨Z1848,(R (R Z5798 u107 107) u117 117),Z1848,Z1848⟩,⟨(R u121 Z2962 121),Z6664,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4586 u106 106),(R Z7594 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1077,Z1077⟩,⟨Z2083,(R Z6015 u44 44),Z2083,Z2083⟩,⟨(R (R Z3233 u55 55) u64 64),Z6798,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4829 u76 76) u107 107),Z387,Z387⟩,⟨(R u91 Z1369 91),(R (R Z5355 u90 90) u109 109),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2501 u104 104),Z6180,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3458,Z6924,Z3458,Z3458⟩⟩,⟨⟨Z646,(R Z4945 u90 90),Z646,Z646⟩,⟨(R u1 Z1672 1),Z5632,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2666,(R Z6416 u95 95),Z2666,Z2666⟩,⟨Z3692,Z7116,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4058 u90 90),(R Z7349 u44 44),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R (R Z5834 u109 109) u117 117),Z1893,Z1893⟩,⟨(R u121 Z3046 121),Z6719,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z290,(R (R Z4735 u76 76) u90 90),(R Z7690 u28 28),Z290⟩,⟨Z1119,(R (R Z5185 u20 20) u84 84),Z1119,Z1119⟩,⟨(R Z2212 u44 44),Z6046,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3317,Z6837,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4861 u76 76) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R (R Z5383 u90 90) u107 107),Z1461,Z1461⟩,⟨(R u121 Z2547 121),Z6240,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3522,Z6980,Z3522,Z3522⟩⟩,⟨⟨Z683,Z4990,Z683,Z683⟩,⟨Z1724,(R (R Z5672 u107 107) u109 109),Z1724,Z1724⟩,⟨(R (R Z2717 u84 84) u120 120),Z6472,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3754,(R Z7154 u44 44),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7473 u55 55),(R u65 Z66 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5126 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1959,Z5911,Z1959,Z1959⟩,⟨Z3117,Z6740,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4754 u20 20) u76 76) u84 84),(R Z7742 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5239 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2390 126),Z6104,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3359,Z6867,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4888 u76 76),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1542 126),(R (R Z5413 u90 90) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2607,Z6308,Z2607,Z2607⟩,⟨Z3591,(R Z7032 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z710 7),(R Z5020 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1763 u106 106),(R Z5725 u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z6532 u55 55),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,⟨Z3801,(R Z7193 u95 95),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4278 u90 90) u107 107),(R Z7524 u28 28),Z141⟩,⟨Z1032,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z5978,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3198 126),Z6768,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4774 u76 76) u106 106),(R Z7799 u44 44),(R u7 Z336 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5312,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2448 u107 107) u109 109),Z6138,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3424,Z6893,Z3424,Z3424⟩⟩,⟨⟨Z557,(R (R Z4919 u20 20) u84 84),Z557,Z557⟩,⟨Z1643,(R Z5558 u107 107),Z1643,Z1643⟩,⟨Z2647,Z6374,Z2647,Z2647⟩,⟨Z3635,Z7075,Z3635,Z3635⟩⟩,⟨⟨Z770,(R (R (R Z5057 u20 20) u84 84) u90 90),Z770,Z770⟩,⟨(R Z1815 u107 107),(R (R Z5761 u106 106) u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2946 57),Z6602,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3862,(R Z7237 u55 55),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3939 u107 107),Z7276,(R u65 Z22 65)⟩,⟨Z808,(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),Z808,Z808⟩,⟨Z1858,(R Z5810 u107 107),Z1858,Z1858⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6694 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4598 u107 107),Z7616,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),Z6022,(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨Z3258,Z6811,Z3258,Z3258⟩⟩,⟨⟨(R u1 Z398 1),(R Z4833 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1377 91),(R (R Z5364 u90 90) u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2505 u104 104),(R Z6195 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3472,Z6938,Z3472,Z3472⟩⟩,⟨⟨(R Z651 u109 109),(R Z4950 u90 90),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1694 65),Z5637,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2672 56),Z6426,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3710,(R Z7127 u55 55),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7393 u44 44),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R (R Z5113 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u117 117),Z5841,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6723,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z294,(R Z4740 u76 76),(R (R Z7696 u28 28) u55 55),Z294⟩,⟨Z1125,(R (R Z5192 u20 20) u84 84),Z1125,Z1125⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6058,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3322,(R Z6845 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z444,(R (R Z4866 u76 76) u106 106),Z444,Z444⟩,⟨(R Z1472 u30 30),(R (R Z5389 u90 90) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2576,(R Z6256 u28 28),Z2576,Z2576⟩,⟨Z3534,Z6990,Z3534,Z3534⟩⟩,⟨⟨Z691,(R Z5002 u106 106),Z691,Z691⟩,⟨Z1735,(R Z5680 u109 109),Z1735,Z1735⟩,⟨(R (R Z2741 u54 54) u55 55),(R Z6492 u55 55),(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩,⟨Z3759,(R Z7159 u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4168 u20 20) u84 84),Z7490,(R u65 Z70 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R (R Z5130 u20 20) u84 84) u109 109),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R Z1971 u104 104),Z5956,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3121,Z6745,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R Z7751 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R Z5260 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2404,Z6111,Z2404,Z2404⟩,⟨Z3376,(R Z6879 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z493,(R Z4903 u76 76),Z493,Z493⟩,⟨Z1562,(R Z5513 u109 109),Z1562,Z1562⟩,⟨Z2612,Z6324,Z2612,Z2612⟩,⟨Z3610,(R Z7043 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5025 u107 107) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1770,Z5737,Z1770,Z1770⟩,⟨(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R Z6555 u28 28) u44 44),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64)⟩,⟨Z3809,Z7200,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z163,(R Z4392 u109 109),(R Z7542 u44 44),Z163⟩,⟨Z1046,(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),Z1046,Z1046⟩,⟨(R u71 Z2021 71),Z5988,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3202 126),Z6777,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4789 u76 76) u90 90) u106 106),(R (R Z7814 u44 44) u55 55),(R u7 Z340 7)⟩,⟨Z1235,(R (R Z5332 u90 90) u109 109),Z1235,Z1235⟩,⟨(R Z2452 u107 107),Z6148,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3430,Z6898,Z3430,Z3430⟩⟩,⟨⟨Z599,(R Z4927 u106 106),Z599,Z599⟩,⟨Z1650,(R Z5564 u109 109),Z1650,Z1650⟩,⟨Z2652,Z6392,Z2652,Z2652⟩,⟨Z3644,Z7084,Z3644,Z3644⟩⟩,⟨⟨Z777,(R (R Z5062 u20 20) u84 84),Z777,Z777⟩,⟨(R u40 Z1819 40),(R Z5772 u106 106),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u121 Z2950 121),Z6620,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3868,Z7246,Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36132 ok36132)
