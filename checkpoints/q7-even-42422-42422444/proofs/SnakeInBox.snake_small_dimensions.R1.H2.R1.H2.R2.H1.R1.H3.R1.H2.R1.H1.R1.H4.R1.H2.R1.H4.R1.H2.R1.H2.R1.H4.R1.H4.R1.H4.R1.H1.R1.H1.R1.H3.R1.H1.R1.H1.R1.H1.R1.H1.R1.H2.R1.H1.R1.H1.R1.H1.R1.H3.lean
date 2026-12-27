import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s29545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105562445267008) (lf 57349) (lf 57349)) (node (lf 11611185285) (lf 1035922479409578028) (lf 11611185285) (lf 11611185285)) (node (lf 13490503816) (lf 6272568599774962565128) (lf 13490503816) (lf 13490503816)) (node (lf 974931) (lf 6979977242) (lf 974931) (lf 974931))) (node (node (lf 352267) (lf 136349911810076) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 954868679756480566) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 74772159954952) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 91266444984358) (lf 3326217) (lf 3326217))) (node (node (lf 11879456909) (lf 125357748158536) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 9150485886046581620800) (lf 12550840499) (lf 12550840499)) (node (lf 53332690034767) (lf 828753600296828940) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244363) (lf 108858631127110) (lf 3244363) (lf 3244363))) (node (node (lf 1302559) (lf 9150485866255372320796) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 8412724220483030745172) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 7453250299084138692628) (lf 131407143297191) (lf 131407143297191)) (lf 1035913685531148316))) (node (node (node (lf 1138823) (lf 1080976068271767563) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 8043645206227906461748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 6125039683181291503624) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1108019663920054450) (lf 792721500716531744) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 112710479126669) (lf 102266661453876) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 1008918473160097846) (lf 4228243499) (lf 4228243499)) (node (lf 48384216432660) (lf 972852293282758664) (lf 48384216432660) (lf 48384216432660)) (node (lf 3277077) (lf 909820588586516522) (lf 3277077) (lf 3277077))) (node (node (lf 46731190509587) (lf 14227947604) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098979476296319124) (lf 8265060189303468556360) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332690018337) (lf 891789696731480076) (lf 53332690018337) (lf 53332690018337)) (lf 3162479)) (node (node (lf 14966841503) (lf 8855473069064303984668) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128323) (lf 8855464095949909688410) (lf 46734412128323) (lf 46734412128323)) (node (lf 66527500738633) (lf 909808495569223700) (lf 66527500738633) (lf 66527500738633)) (lf 1035922481624170540))) (node (node (node (lf 1409392645) (lf 1026943867054456843) (lf 1409392645) (lf 1409392645)) (node (lf 96768164659336) (lf 8043699249423435006004) (lf 96768164659336) (lf 96768164659336)) (node (lf 129756131049612) (lf 7453232278088559411208) (lf 129756131049612) (lf 129756131049612)) (node (lf 66528440295513) (lf 7010528450110397169700) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 385031) (lf 14630469686) (lf 385031) (lf 385031)) (node (lf 35737416622125) (lf 1035951066443415606) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973385289) (lf 8191020978444014092300) (lf 5973385289) (lf 5973385289)) (node (lf 3326241) (lf 111063023042628) (lf 3326241) (lf 3326241))) (node (node (lf 954862087519248530) (lf 131956697071716) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 32439015923739) (lf 8855419050058031251528) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 765693303332225044) (lf 7181492323) (lf 7181492323)) (lf 1138742)) (node (node (lf 1008911880453079196) (lf 1008900880973873196) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 98531217785703672605851654) (lf 1117019159479009382) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906480301) (lf 891795196571336726) (lf 15906480301) (lf 15906480301)) (lf 1080962875944468532))) (node (node (node (lf 1122439) (lf 136348770959466) (lf 1122439) (lf 1122439)) (node (lf 783720904639398026) (lf 9150566944242804670516) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 792708306576998408) (lf 16040714443) (lf 16040714443)) (node (lf 16510599358) (lf 8191327236412815376420) (lf 16510599358) (lf 16510599358))) (node (node (lf 1695903) (lf 131953878499386) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 9150485882748046737466) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354476007636) (lf 76972793479180) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211569) (lf 909835981346619460) (lf 3211569) (lf 3211569))) (node (node (lf 85232590957989897477251082) (lf 918820090991263772) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575611) (lf 9150666034429723279432) (lf 12953575611) (lf 12953575611)) (node (lf 134156258156770) (lf 7305631310497920057364) (lf 134156258156770) (lf 134156258156770)) (lf 1138794)) (node (node (lf 15235113123) (lf 7822338316140471222316) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 7453115184498247565320) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974385) (lf 101166210138138) (lf 1974385) (lf 1974385)) (lf 900822189384204346)))) (node (node (node (node (lf 548869) (lf 1026930672914726919) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 954862082686631988) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 720650709317664776) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 738678306798600224) (lf 679987) (lf 679987))) (node (node (lf 1663115) (lf 105564659515436) (lf 1663115) (lf 1663115)) (node (lf 130303739076749) (lf 1116998268757737526) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 7453376393276635529224) (lf 14698586323) (lf 14698586323)) (node (lf 3260685) (lf 828759099868315690) (lf 3260685) (lf 3260685))) (node (node (lf 792721505079361672) (lf 136352864600136) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12550824083) (lf 9150539929242110165056) (lf 12550824083) (lf 12550824083)) (node (lf 6376087631) (lf 7305676342096147333132) (lf 6376087631) (lf 6376087631)) (node (lf 3244369) (lf 111057654382666) (lf 3244369) (lf 3244369))) (node (node (lf 6375612447) (lf 8043735265026314502172) (lf 6375612447) (lf 6375612447)) (node (lf 106115221553312) (lf 8486529211176512684116) (lf 106115221553312) (lf 106115221553312)) (node (lf 1071983720075411622) (lf 7010555462912068419604) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 810742500255236140))) (node (node (node (lf 1204363) (lf 1008922871206674439) (lf 1204363) (lf 1204363)) (node (lf 11879637157) (lf 8855301945472603127860) (lf 11879637157) (lf 11879637157)) (node (lf 1679437) (lf 6272631650169745866760) (lf 1679437) (lf 1679437)) (node (lf 2007221) (lf 891800691847757856) (lf 2007221) (lf 2007221))) (node (node (lf 112711552835717) (lf 116560312827956) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 981901273039798326) (lf 7449600047) (lf 7449600047)) (node (lf 134154714497172) (lf 5903624713299868942348) (lf 134154714497172) (lf 134154714497172)) (node (lf 3293463) (lf 7453340386469849055280) (lf 3293463) (lf 3293463))) (node (node (lf 46732801122309) (lf 125358956118106) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307680279) (lf 8855355999663247949896) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332622901280) (lf 891789697402585100) (lf 53332622901280) (lf 53332622901280)) (lf 3342703)) (node (node (lf 10625756950164884652048) (lf 7527082324569524437036) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 42336097181701) (lf 9150666044325327929434) (lf 42336097181701) (lf 42336097181701)) (node (lf 13282196226605860044872) (lf 101165136298006) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 1080958477897957420))) (node (node (node (lf 4630683653) (lf 1117015862219309152) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 8043735278220454035508) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 8781397851398063046664) (lf 5436465227) (lf 5436465227)) (node (lf 8121024600) (lf 7010555471708161441828) (lf 8121024600) (lf 8121024600))) (node (node (lf 81605370723245044590002182) (lf 868406) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124826914795126800) (lf 125351439925302) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8120901705) (lf 6124994649384040972300) (lf 8120901705) (lf 8120901705)) (node (lf 3162407) (lf 108863999836230) (lf 3162407) (lf 3162407))) (node (node (lf 1237015) (lf 16107044970) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 1008916274808094792) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369789635) (lf 81368424071188) (lf 15369789635) (lf 15369789635)) (lf 13422911560)) (node (node (lf 1335331) (lf 7379562415175108132908) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 134702523793446) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129856929839) (lf 747685501624123418) (lf 62129856929839) (lf 62129856929839)) (lf 109955995058187))) (node (node (node (lf 1188959098322862084) (lf 10469425180) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1417261) (lf 8855446060660679245876) (lf 1417261) (lf 1417261)) (node (lf 1071978770998051014) (lf 891813890416492552) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3187075) (lf 828759099599880230) (lf 3187075) (lf 3187075))) (node (node (lf 1140957193) (lf 116561118134336) (lf 1140957193) (lf 1140957193)) (node (lf 16174817457) (lf 981886980462428218) (lf 16174817457) (lf 16174817457)) (node (lf 52232909840411) (lf 6272613637970259607564) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 111056043720772) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 1026906483658768412) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325087) (lf 9150539935839179931724) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 8781370836397368541204) (lf 1892455) (lf 1892455)) (lf 16644104312)) (node (node (lf 55528894275619) (lf 8265096202707324796972) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852101) (lf 5534689829625983565832) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454063665) (lf 93463052107802) (lf 62129454063665) (lf 62129454063665)) (lf 1026922976333217803)))) (node (node (node (node (lf 548883) (lf 1117002666804314119) (lf 548883) (lf 548883)) (node (lf 125906229436549) (lf 1080962874132054068) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979607107) (lf 792708304429334536) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007251) (lf 747685504442744864) (lf 2007251) (lf 2007251))) (node (node (lf 42333143932933) (lf 119858310889516) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062944631225090188) (lf 1008916274136809526) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569875) (lf 891787499989942280) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 792726999885283370) (lf 3211535) (lf 3211535))) (node (node (lf 1812127763) (lf 125358016593996) (lf 1812127763) (lf 1812127763)) (node (lf 3557179412) (lf 8855464081656258527296) (lf 3557179412) (lf 3557179412)) (node (lf 123710025195679) (lf 828759097855049740) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211609) (lf 999917871512141912) (lf 3211609) (lf 3211609))) (node (node (lf 4228112407) (lf 9150539909450900865052) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 1035944469642133588) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243941) (lf 909828289731313684) (lf 62129454243941) (lf 62129454243941)) (lf 954857684640038923))) (node (node (node (lf 1597587) (lf 116557561544788) (lf 1597587) (lf 1597587)) (node (lf 11879637129) (lf 8043681235024925491252) (lf 11879637129) (lf 11879637129)) (node (lf 44535388872717) (lf 7453223270889304653832) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 891800692518862880) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046280383705464964) (lf 126455917625396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 116555346772022) (lf 16040468655) (lf 16040468655)) (node (lf 6376071191) (lf 6493920523659648335884) (lf 6376071191) (lf 6376071191)) (node (lf 3244315) (lf 96764003123248) (lf 3244315) (lf 3244315))) (node (node (lf 117108525670547) (lf 136354072559706) (lf 117108525670547) (lf 117108525670547)) (node (lf 531458844581576742) (lf 8412670170690432434248) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 15101313240) (lf 972854492306014220) (lf 15101313240) (lf 15101313240)) (lf 9328574471)) (node (node (lf 123705863954589) (lf 810742498040643628) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042021381) (lf 9150621011627589025888) (lf 55531042021381) (lf 55531042021381)) (node (lf 60480320978986) (lf 7010555464011580047382) (lf 60480320978986) (lf 60480320978986)) (lf 900818890849321012))) (node (node (node (lf 11074084997) (lf 1117018060974129252) (lf 11074084997) (lf 11074084997)) (node (lf 58827831894059) (lf 954862084163272756) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 7305676339897124077576) (lf 5302214727) (lf 5302214727)) (node (lf 2007277) (lf 891802890871013412) (lf 2007277) (lf 2007277))) (node (node (lf 1433745) (lf 109963645616186) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 1117024657037197366) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769417) (lf 765688905285713932) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309863) (lf 111063023091786) (lf 3309863) (lf 3309863))) (node (node (lf 86871553228934) (lf 7379472334386467536924) (lf 86871553228934) (lf 86871553228934)) (node (lf 12550815914) (lf 1026930673317609544) (lf 12550815914) (lf 12550815914)) (node (lf 1035953273856082082) (lf 81370839990292) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 14630871130)) (node (node (lf 11208532131) (lf 7822320301741961707564) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278150) (lf 630578716367486984) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175194343) (lf 891800691847462938) (lf 16175194343) (lf 16175194343)) (lf 119856096297014))) (node (node (node (lf 1188989885118226438) (lf 112160655638556) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 26941055082509) (lf 9150620987438333214772) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 999900281473581064) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260675) (lf 891813892429758502) (lf 3260675) (lf 3260675))) (node (node (lf 2214731785) (lf 126456722931776) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 8855464078357723643962) (lf 1466419) (lf 1466419)) (node (lf 50033282596890) (lf 7453205258689818394636) (lf 50033282596890) (lf 50033282596890)) (node (lf 3260741) (lf 122052099571780) (lf 3260741) (lf 3260741))) (node (node (lf 15944663597068) (lf 837755299711893532) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362584112) (lf 9150611993433217990732) (lf 4362584112) (lf 4362584112)) (node (lf 57731273252903) (lf 7453223277486374420500) (lf 57731273252903) (lf 57731273252903)) (lf 810733704162213916)) (node (node (lf 10773348923200854310916) (lf 9150566939844758159404) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 7010429355525432049672) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129386946608) (lf 101166881308698) (lf 62129386946608) (lf 62129386946608)) (lf 1080966174479351866)))) (node (node (node (node (lf 1138821) (lf 954875280517398604) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 837768493851426868) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416455883) (lf 891787497707880456) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023603) (lf 7453250305681208459296) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 11543593004) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 1080973869248479286) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 909801898499457032) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326223) (lf 101166479114282) (lf 3326223) (lf 3326223))) (node (node (lf 12013723795) (lf 119860995244116) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 1116998268758081600) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967070879) (lf 909828289194442764) (lf 14967070879) (lf 14967070879)) (lf 3342687)) (node (node (lf 12819112095) (lf 9150593952646429409308) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 8412724223781565628506) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243913) (lf 909808493555908628) (lf 62129454243913) (lf 62129454243913)) (lf 1008900880973791243))) (node (node (node (lf 872488965) (lf 1026940568519524363) (lf 872488965) (lf 872488965)) (node (lf 12416491657) (lf 900818888634728500) (lf 12416491657) (lf 12416491657)) (node (lf 43985633050636) (lf 6494001586253917896712) (lf 43985633050636) (lf 43985633050636)) (node (lf 2040055) (lf 87967910199328) (lf 2040055) (lf 2040055))) (node (node (lf 385041) (lf 12482723894) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 1035947767908483126) (lf 12819226791) (lf 12819226791)) (node (lf 531476438982475846) (lf 7305577262904345001996) (lf 531476438982475846) (lf 531476438982475846)) (node (lf 3178785) (lf 96764003221552) (lf 3178785) (lf 3178785))) (node (node (lf 117110136348821) (lf 131956428636256) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711688377) (lf 9150539933640156676168) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 7010438369321756573716) (lf 6913040483) (lf 6913040483)) (lf 12080701492)) (node (node (lf 123708011454621) (lf 900814488306368556) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926681115943860034904068) (lf 9150621013826612281444) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16175177933) (lf 972859988790247446) (lf 16175177933) (lf 16175177933)) (lf 1008905281906409524))) (node (node (node (lf 73735) (lf 1117019159478976519) (lf 73735) (lf 73735)) (node (lf 96218878664867) (lf 8412697181293080428596) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731143) (lf 8781415865796572561416) (lf 7449731143) (lf 7449731143)) (node (lf 16577716415) (lf 891802891542118436) (lf 16577716415) (lf 16577716415))) (node (node (lf 1695883) (lf 123157785346106) (lf 1695883) (lf 1695883)) (node (lf 132504104607919) (lf 8043681238323460374586) (lf 132504104607919) (lf 132504104607919)) (node (lf 136903762026697) (lf 76970377560076) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260715) (lf 122058139566174) (lf 3260715) (lf 3260715))) (node (node (lf 50031738740763) (lf 7822230220953321111580) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244511) (lf 8855473093253559795784) (lf 35738356244511) (lf 35738356244511)) (node (lf 57731139018789) (lf 6272613642368306118676) (lf 57731139018789) (lf 57731139018789)) (lf 15301959780)) (node (node (lf 11476983971) (lf 8486403088396713525292) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 6272523563778688778248) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194287) (lf 765702099425329178) (lf 16175194287) (lf 16175194287)) (lf 9329000502))) (node (node (node (lf 900799099506311300) (lf 125354795368476) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26391299260428) (lf 900822184887795766) (lf 26391299260428) (lf 26391299260428)) (node (lf 101553901350691461298454544) (lf 7453340364479616499720) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3211529) (lf 999900283486847014) (lf 3211529) (lf 3211529))) (node (node (lf 5436088337) (lf 112163608428616) (lf 5436088337) (lf 5436088337)) (node (lf 3557187603) (lf 8043681241621995257920) (lf 3557187603) (lf 3557187603)) (node (lf 14698561738) (lf 7010501415318493364236) (lf 14698561738) (lf 14698561738)) (node (lf 3227975) (lf 130849266532420) (lf 3227975) (lf 3227975))) (node (node (lf 10738704532) (lf 8265042150715703230492) (lf 10738704532) (lf 10738704532)) (node (lf 4362469408) (lf 8265123246295321624660) (lf 4362469408) (lf 4362469408)) (node (lf 131407143526567) (lf 828753600833699860) (lf 131407143526567) (lf 131407143526567)) (lf 918820095219302428)) (node (node (lf 99517413499043) (lf 8855446056262632734764) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729796874249) (lf 675614712641273864) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507124990128) (lf 12348882970) (lf 132507124990128) (lf 132507124990128)) (lf 918839886428602432))))) (node (node (node (node (node (lf 90117) (lf 1116998270033264704) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 1116987273641803820) (lf 15369347237) (lf 15369347237)) (node (lf 118760746303624) (lf 6493929528659879837704) (lf 118760746303624) (lf 118760746303624)) (node (lf 974899) (lf 738678304382681120) (lf 974899) (lf 974899))) (node (node (lf 614411) (lf 98967589650476) (lf 614411) (lf 614411)) (node (lf 130303739125901) (lf 1008911876090232886) (lf 130303739125901) (lf 130303739125901)) (node (lf 745555) (lf 972852292208853000) (lf 745555) (lf 745555)) (node (lf 3178765) (lf 7969885243834116915238) (lf 3178765) (lf 3178765))) (node (node (lf 10805715081) (lf 126457259802696) (lf 10805715081) (lf 10805715081)) (node (lf 12148170915) (lf 9150503900445091135552) (lf 12148170915) (lf 12148170915)) (node (lf 53332690034719) (lf 6494019602851450667020) (lf 53332690034719) (lf 53332690034719)) (node (lf 3342667) (lf 972886378143219782) (lf 3342667) (lf 3342667))) (node (node (lf 2214846491) (lf 7822338307344378200092) (lf 2214846491) (lf 2214846491)) (node (lf 106115624272048) (lf 8486511196778003169364) (lf 106115624272048) (lf 106115624272048)) (node (lf 135805189808295) (lf 765693305882492948) (lf 135805189808295) (lf 135805189808295)) (lf 85771235967004))) (node (node (node (lf 1204359) (lf 1117004866834595916) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 8265006135112823734324) (lf 15503515811) (lf 15503515811)) (node (lf 981897982156300426) (lf 6272613635771236352008) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2040053) (lf 792721502327144480) (lf 2040053) (lf 2040053))) (node (node (lf 112711552868493) (lf 105565196386356) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 1035940071326974006) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530389) (lf 999873891047030792) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162391) (lf 8191264189316566958122) (lf 3162391) (lf 3162391))) (node (node (lf 46732801122323) (lf 131955623329876) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098977826827436180) (lf 8412634141893413404744) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332689952801) (lf 76971183210508) (lf 53332689952801) (lf 53332689952801)) (lf 3244399)) (node (node (lf 1318945) (lf 1116978477548781596) (lf 1318945) (lf 1318945)) (node (lf 55530505150531) (lf 9150612001129799385178) (lf 55530505150531) (lf 55530505150531)) (node (lf 66528037642313) (lf 81370840432660) (lf 66528037642313) (lf 66528037642313)) (lf 94565113888779))) (node (node (node (lf 2483134469) (lf 1117015860944044039) (lf 2483134469) (lf 2483134469)) (node (lf 101166211170440) (lf 8265060178308352278580) (lf 101166211170440) (lf 101166211170440)) (node (lf 129756131049612) (lf 747672310303211528) (lf 129756131049612) (lf 129756131049612)) (node (lf 66528373178456) (lf 7453250307880231714852) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 385055) (lf 15033172022) (lf 385055) (lf 385055)) (node (lf 35737416605713) (lf 123152416636982) (lf 35737416605713) (lf 35737416605713)) (node (lf 8120901717) (lf 666609717644263436) (lf 8120901717) (lf 8120901717)) (node (lf 3178789) (lf 12348686404) (lf 3178789) (lf 3178789))) (node (node (lf 954862087049461892) (lf 136354743648356) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34088820293674) (lf 9150566955237920948296) (lf 34088820293674) (lf 34088820293674)) (node (lf 7181459523) (lf 792714901499101204) (lf 7181459523) (lf 7181459523)) (lf 12483387450)) (node (node (lf 8265006124671624773776) (lf 1035922479140749356) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 113812943986883) (lf 9150666050922397696102) (lf 113812943986883) (lf 113812943986883)) (node (lf 1080994217999302828) (lf 82470352060438) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1116991672963498036))) (node (node (node (lf 1237127) (lf 1117024658312331376) (lf 1237127) (lf 1237127)) (node (lf 837765199746654346) (lf 8412724202890844700724) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14966972615) (lf 8191147077034557440008) (lf 14966972615) (lf 14966972615)) (node (lf 15973728446) (lf 972867686445547556) (lf 15973728446) (lf 15973728446))) (node (node (lf 1695919) (lf 136351925076026) (lf 1695919) (lf 1695919)) (node (lf 132504104607917) (lf 9150503897146556252218) (lf 132504104607917) (lf 132504104607917)) (node (lf 136354006204616) (lf 1071933684510310412) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244337) (lf 108857020432452) (lf 3244337) (lf 3244337))) (node (node (lf 85232590957989897410068490) (lf 954848888547098652) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575599) (lf 8043735291414593568844) (lf 12953575599) (lf 12953575599)) (node (lf 134155788370084) (lf 7453205263087864905748) (lf 134155788370084) (lf 134155788370084)) (lf 16107044875)) (node (node (lf 8338730055520019054755) (lf 8043699245025388494892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745223) (lf 630578719991365640) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856913489) (lf 792726996127137818) (lf 62129856913489) (lf 62129856913489)) (lf 918836583665713163)))) (node (node (node (node (lf 286731) (lf 1026930672914726923) (lf 286731) (lf 286731)) (node (lf 99517413499013) (lf 981883680853508148) (lf 99517413499013) (lf 99517413499013)) (node (lf 50032947060803) (lf 738665108095582216) (lf 50032947060803) (lf 50032947060803)) (node (lf 64877763379250) (lf 828753601639006240) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1155085) (lf 109962706092076) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 918844280247222326) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 891787498379329544) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 7010555475006696325162) (lf 3293453) (lf 3293453))) (node (node (lf 1204243) (lf 116561923440716) (lf 1204243) (lf 1204243)) (node (lf 837768498751226002) (lf 9150566950839874437184) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12913153249393756454942) (lf 7453250294686092181516) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260753) (lf 972888577166475338) (lf 3260753) (lf 3260753))) (node (node (lf 2080595991) (lf 8265096193911231774748) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 1026937270387376212) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 7453277320681902964756) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 94567328563244))) (node (node (node (lf 1335435) (lf 1008922873824018516) (lf 1335435) (lf 1335435)) (node (lf 12416508069) (lf 9150449850652492824628) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921925) (lf 6493992579054663139336) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023543) (lf 87966299488288) (lf 2023543) (lf 2023543))) (node (node (lf 112711552966797) (lf 119858847760436) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 1008922871206674486) (lf 11879702699) (lf 11879702699)) (node (lf 134154915848340) (lf 6051198665889813790732) (lf 134154915848340) (lf 134154915848340)) (node (lf 3326231) (lf 891809487940780080) (lf 3326231) (lf 3326231))) (node (node (lf 10182836931262867980292) (lf 126458467762266) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 30239992635415) (lf 9150503904843137646664) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332622835744) (lf 891789699013197836) (lf 53332622835744) (lf 53332622835744)) (lf 3252619)) (node (node (lf 87046201075363972919820304) (lf 8043591158634331406380) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042054213) (lf 1026943867457142880) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 7969732112650693017622) (lf 61030076604459) (lf 61030076604459)) (lf 1116987274916986924))) (node (node (node (lf 4630814725) (lf 125351439925259) (lf 4630814725) (lf 4630814725)) (node (lf 32438613270563) (lf 8265096207105371308084) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436465223) (lf 6494019600652427411464) (lf 5436465223) (lf 5436465223)) (node (lf 136905708437720) (lf 7453277329477995986980) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1187979) (lf 16107044918) (lf 1187979) (lf 1187979)) (node (lf 11216124835161333678096) (lf 1117018059967332406) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332287332425) (lf 6272568601973985820684) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211559) (lf 972886383511928902) (lf 3211559) (lf 3211559))) (node (node (lf 3691175955) (lf 16643981418) (lf 3691175955) (lf 3691175955)) (node (lf 104466155454634) (lf 8855446071655795523656) (lf 104466155454634) (lf 104466155454634)) (node (lf 15369789603) (lf 891794094777647124) (lf 15369789603) (lf 15369789603)) (lf 13691347020)) (node (node (lf 2617548835) (lf 8855301941074556616748) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 134704670638148) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129856897071) (lf 765699900402040858) (lf 62129856897071) (lf 62129856897071)) (lf 109960491499574))) (node (node (node (lf 9740205138888510980100) (lf 102265050841116) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 9150593965840568942644) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 909828288926007304) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195139) (lf 7010555472807673069606) (lf 3195139) (lf 3195139))) (node (node (lf 2214731789) (lf 119859653066816) (lf 2214731789) (lf 2214731789)) (node (lf 16174686353) (lf 8412724206189379584058) (lf 16174686353) (lf 16174686353)) (node (lf 50033349713947) (lf 7010483400919983849484) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178821) (lf 972888576092618820) (lf 3178821) (lf 3178821))) (node (node (lf 15944730714125) (lf 1035913683047727132) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299262110) (lf 9150566957436944203852) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 65428391796839) (lf 6272631656766815633428) (lf 65428391796839) (lf 65428391796839)) (lf 16643981323)) (node (node (lf 29140078338053) (lf 954857686116761644) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874309) (lf 666607513386516488) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129789796432) (lf 891806189405683738) (lf 62129789796432) (lf 62129789796432)) (lf 1026922978950807610)))) (node (node (node (node (lf 548899) (lf 1117002667811340360) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 1116991671687888948) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99739700883462732043010058) (lf 101164196773896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 747685506053357600) (lf 2007219) (lf 2007219))) (node (node (lf 42334217805837) (lf 123156845821996) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 1026930672914726966) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 981901281160872082) (lf 8781541966586139164680) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244303) (lf 8781442906086034505770) (lf 3244303) (lf 3244303))) (node (node (lf 10134659219) (lf 13691076684) (lf 10134659219) (lf 10134659219)) (node (lf 29140413874196) (lf 9150611986836148224064) (lf 29140413874196) (lf 29140413874196)) (node (lf 15101321423) (lf 7010555458514021908492) (lf 15101321423) (lf 15101321423)) (node (lf 3227993) (lf 1071975465952804952) (lf 3227993) (lf 3227993))) (node (node (lf 6375596055) (lf 981870487788011548) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 9150621005030519259220) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 101165002522644) (lf 66527500755045) (lf 66527500755045)) (lf 954857688331354156))) (node (node (node (lf 1597603) (lf 1117009263874179079) (lf 1597603) (lf 1597603)) (node (lf 12416508041) (lf 8265042163909842763828) (lf 12416508041) (lf 12416508041)) (node (lf 43985633099844) (lf 8191093033839028895752) (lf 43985633099844) (lf 43985633099844)) (node (lf 974951) (lf 7969885240535582031904) (lf 974951) (lf 974951))) (node (node (lf 7527046286980976582794) (lf 12080463924) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 1080980466318344246) (lf 11745452199) (lf 11745452199)) (node (lf 5973270551) (lf 828743704692031500) (lf 5973270551) (lf 5973270551)) (node (lf 3277083) (lf 891809488611885104) (lf 3277083) (lf 3277083))) (node (node (lf 117110136283283) (lf 125359358771296) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 8486457146985404858440) (lf 12953526453) (lf 12953526453)) (node (lf 15101313184) (lf 675621309711040532) (lf 15101313184) (lf 15101313184)) (lf 136348770959367)) (node (node (lf 123708011454623) (lf 8855247897879028072492) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926090784102505085681668) (lf 1117015860944126048) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 60480320782378) (lf 101165136936982) (lf 60480320782378) (lf 60480320782378)) (lf 918833289358835764))) (node (node (node (lf 10000375941) (lf 1117018059967332363) (lf 10000375941) (lf 10000375941)) (node (lf 58827831861283) (lf 8855392017465150701620) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989323) (lf 7453250292487068925960) (lf 6375989323) (lf 6375989323)) (node (lf 1999084) (lf 90165322743844) (lf 1999084) (lf 1999084))) (node (node (lf 1695889) (lf 112162668904506) (lf 1695889) (lf 1695889)) (node (lf 132503030849709) (lf 9150449853951027707962) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691900407449987481672) (lf 792710503452590092) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326247) (lf 118759604551760) (lf 3326247) (lf 3326247))) (node (node (lf 10134634630) (lf 7527046286976412385308) (lf 10134634630) (lf 10134634630)) (node (lf 1564735) (lf 8855464086054305038408) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1071938082556821524) (lf 1876069) (lf 1876069)) (lf 15033491552)) (node (node (lf 11476967587) (lf 8043681230626878980140) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 5903588682303826657288) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192058063) (lf 909815090625380378) (lf 132507192058063) (lf 132507192058063)) (lf 123154631229494))) (node (node (node (lf 9731907717) (lf 116558702215196) (lf 9731907717) (lf 9731907717)) (node (lf 26391299309604) (lf 1080962874132480052) (lf 26391299309604) (lf 26391299309604)) (node (lf 101553310987325458780586000) (lf 101164197412872) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3318163) (lf 909828290939273254) (lf 3318163) (lf 3318163))) (node (node (lf 3288473609) (lf 12885770304) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 9150611983537613340730) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066955) (lf 720652911562194956) (lf 122610245066955) (lf 122610245066955)) (node (lf 3342661) (lf 6979977284) (lf 3342661) (lf 3342661))) (node (node (lf 17594132365324) (lf 9150422815860589019164) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362584096) (lf 9150621000632472748108) (lf 4362584096) (lf 4362584096)) (node (lf 61029808136231) (lf 738671708118220820) (lf 61029808136231) (lf 61029808136231)) (lf 85771235541020)) (node (node (lf 11611185315) (lf 8412724198492798189612) (lf 11611185315) (lf 11611185315)) (node (lf 57729259970569) (lf 666607516205088776) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192107185) (lf 855780690384781338) (lf 132507192107185) (lf 132507192107185)) (lf 1116994971498381370)))) (node (node (node (node (lf 1204357) (lf 1026932871938015243) (lf 1204357) (lf 1204357)) (node (lf 10846928735012479320070) (lf 7379562419573154644020) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410282221763) (lf 909801896485797896) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 765699902952259616) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017453136398098442) (lf 131952938975276) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228259887) (lf 1117002666804314166) (lf 4228259887) (lf 4228259887)) (node (lf 48384216547396) (lf 972852292208951304) (lf 48384216547396) (lf 48384216547396)) (node (lf 3178773) (lf 972870983906525226) (lf 3178773) (lf 3178773))) (node (node (lf 14161207443) (lf 123159530176596) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 9150666030031676768320) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008928926708908190) (lf 101164465651724) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3228009)) (node (node (lf 14966595743) (lf 8486529180390187106332) (lf 14966595743) (lf 14966595743)) (node (lf 15235375299) (lf 8486511200076538052698) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 81369229721620) (lf 66527500755017) (lf 66527500755017)) (lf 1008900883859898412))) (node (node (node (lf 1409359877) (lf 1035947770391609434) (lf 1409359877) (lf 1409359877)) (node (lf 12416589961) (lf 8855337974269622157364) (lf 12416589961) (lf 12416589961)) (node (lf 130305886871693) (lf 828753600028393480) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130791) (lf 972865487422292000) (lf 16712130791) (lf 16712130791))) (node (node (lf 647185) (lf 13422362678) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 119853881704502) (lf 16040452263) (lf 16040452263)) (node (lf 531476438579724310) (lf 7453151215494289850380) (lf 531476438579724310) (lf 531476438579724310)) (node (lf 3211553) (lf 972874283515314224) (lf 3211553) (lf 3211553))) (node (node (lf 117110136283269) (lf 136354475212896) (lf 117110136283269) (lf 117110136283269)) (node (lf 136352328261812) (lf 8265123239698251857992) (lf 136352328261812) (lf 136352328261812)) (node (lf 7181475939) (lf 720657306387431444) (lf 7181475939) (lf 7181475939)) (lf 12080021515)) (node (node (lf 123708011454609) (lf 918828887084285996) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 1080989262411546724) (lf 1630279) (lf 1630279)) (node (lf 16175177901) (lf 82470351962134) (lf 16175177901) (lf 16175177901)) (lf 1026919680415924276))) (node (node (node (lf 188423) (lf 1117019160754192486) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 8486484157588052852788) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 7010555456314998652936) (lf 7449862223) (lf 7449862223)) (node (lf 16040845503) (lf 7969885242734605287460) (lf 16040845503) (lf 16040845503))) (node (node (lf 1302663) (lf 125356808634426) (lf 1302663) (lf 1302663)) (node (lf 12953460909) (lf 8412616119798322495546) (lf 12953460909) (lf 12953460909)) (node (lf 136904298930377) (lf 891789696731136012) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309867) (lf 130854232637544) (lf 3309867) (lf 3309867))) (node (node (lf 50031738707987) (lf 8412526031313100505116) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356211759) (lf 9150620998433449492552) (lf 35738356211759) (lf 35738356211759)) (node (lf 57181383442500) (lf 828750302298767380) (lf 57181383442500) (lf 57181383442500)) (lf 15435874315)) (node (node (lf 12013854883) (lf 900814490588217388) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 6493884492663606050824) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 792723697592205338) (lf 16040911055) (lf 16040911055)) (lf 131950724382774))) (node (node (node (lf 1138699) (lf 126454307012636) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 1008908577555300406) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461164236816) (lf 855758701360300040) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3227913) (lf 101166210678822) (lf 3227913) (lf 3227913))) (node (node (lf 5436219409) (lf 116561655005256) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 8412616123096857378880) (lf 3959873587) (lf 3959873587)) (node (lf 122060489244874) (lf 7453223273088327909388) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293511) (lf 909835981749305414) (lf 3293511) (lf 3293511))) (node (node (lf 10738704524) (lf 8412616103305648078876) (lf 10738704524) (lf 10738704524)) (node (lf 106115691389105) (lf 8412697198885266473044) (lf 106115691389105) (lf 106115691389105)) (node (lf 127008828350631) (lf 6494019607249497178132) (lf 127008828350631) (lf 127008828350631)) (lf 954848892238331932)) (node (node (lf 125905692565667) (lf 9150593961442522431532) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745161) (lf 5903633718300100444168) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175186096) (lf 5369266202) (lf 16175186096) (lf 16175186096)) (lf 981890281211904064))))) (node (node (node (node (node (lf 155653) (lf 1008916274136809479) (lf 155653) (lf 155653)) (node (lf 12148056197) (lf 900818886352879668) (lf 12148056197) (lf 12148056197)) (node (lf 118760746303624) (lf 7010438362724686807048) (lf 118760746303624) (lf 118760746303624)) (node (lf 811091) (lf 7305649331493499338784) (lf 811091) (lf 811091))) (node (node (lf 1155211) (lf 11543167020) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 1026926274868150326) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586627) (lf 999873890375729160) (lf 6107586627) (lf 6107586627)) (node (lf 3195149) (lf 891803992664358950) (lf 3195149) (lf 3195149))) (node (node (lf 11879456905) (lf 13422641224) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 8043735284817523802176) (lf 12148170899) (lf 12148170899)) (node (lf 6510338127) (lf 828755799320117260) (lf 6510338127) (lf 6510338127)) (node (lf 3178833) (lf 8781623065464292442182) (lf 3178833) (lf 3178833))) (node (node (lf 2214846487) (lf 8265060165114212745244) (lf 2214846487) (lf 2214846487)) (node (lf 106115624272032) (lf 1008922871877861460) (lf 106115624272032) (lf 106115624272032)) (node (lf 1108016365720846534) (lf 765693307493105684) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1080949681804935196))) (node (node (node (lf 1335431) (lf 1117004867103031372) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 8412580087702768582708) (lf 15503581351) (lf 15503581351)) (node (lf 981896882577490058) (lf 7010483398720960593928) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007269) (lf 891813892027105312) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049477) (lf 109963242962996) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 1080976068271767606) (lf 4228243495) (lf 4228243495)) (node (lf 134154915848402) (lf 5534689831825006821388) (lf 134154915848402) (lf 134154915848402)) (node (lf 3227927) (lf 972870984980430890) (lf 3227927) (lf 3227927))) (node (node (lf 46731190509573) (lf 136353669906516) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098979476296204436) (lf 8486421118188385828936) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287299617) (lf 76972793823244) (lf 53332287299617) (lf 53332287299617)) (lf 3285391)) (node (node (lf 53330676293661) (lf 9150666010240467468316) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412161093) (lf 9150621008329054142554) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196226605860044900) (lf 1071938082557460500) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 94567328989228))) (node (node (node (lf 4630618117) (lf 1117015861950873696) (lf 4630618117) (lf 4630618117)) (node (lf 101166882275464) (lf 918833287144243252) (lf 101166882275464) (lf 101166882275464)) (node (lf 15839371404) (lf 7969741112153366380552) (lf 15839371404) (lf 15839371404)) (node (lf 8121139304) (lf 765702103586127908) (lf 8121139304) (lf 8121139304))) (node (node (lf 647199) (lf 15301640246) (lf 647199) (lf 647199)) (node (lf 62126769446957) (lf 1080987063388209206) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288969) (lf 8781316788803793485836) (lf 6510288969) (lf 6510288969)) (node (lf 3195173) (lf 118759604551748) (lf 3195173) (lf 3195173))) (node (node (lf 7822230220957683957892) (lf 131956831289446) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34088820293658) (lf 8412724213885960978504) (lf 34088820293658) (lf 34088820293658)) (node (lf 7181459491) (lf 101165002080276) (lf 7181459491) (lf 7181459491)) (lf 12886040640)) (node (node (lf 1008911880453079184) (lf 1116987273641377836) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127007083520195) (lf 1117024657037197418) (lf 127007083520195) (lf 127007083520195)) (node (lf 1957999) (lf 972859989864153110) (lf 1957999) (lf 1957999)) (lf 105562444922934))) (node (node (node (lf 1368199) (lf 94568469331996) (lf 1368199) (lf 1368199)) (node (lf 837764100167843978) (lf 8486511179185817124916) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714439) (lf 8781442887394336833544) (lf 16040714439) (lf 16040714439)) (node (lf 135255903944894) (lf 6494019617145101828134) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 7600842271574581133446) (lf 109964048269376) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030833297) (lf 954865382698156090) (lf 132503030833297) (lf 132503030833297)) (node (lf 136354476007624) (lf 6051252709085342334988) (lf 136354476007624) (lf 136354476007624)) (node (lf 3309873) (lf 972886377069330500) (lf 3309873) (lf 3309873))) (node (node (lf 1286173) (lf 981870486713974812) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 8265096220299510841420) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820260004) (lf 720657309608706068) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 16107266160)) (node (node (lf 1351717) (lf 9150503889449974857772) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 8190984947447971807240) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856913457) (lf 101166478606362) (lf 62129856913457) (lf 62129856913457)) (lf 918836587893719098)))) (node (node (node (node (lf 548875) (lf 1026930675532202056) (lf 548875) (lf 548875)) (node (lf 125906229502117) (lf 1008905279020384308) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 747672307484540936) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023669) (lf 747685503637438496) (lf 2023669) (lf 2023669))) (node (node (lf 24740957921293) (lf 112161729380396) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062946280693907620) (lf 954873077803057206) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916691) (lf 7969885227341442498568) (lf 14295916691) (lf 14295916691)) (node (lf 3326221) (lf 7305703380186586021930) (lf 3326221) (lf 3326221))) (node (node (lf 1543675923) (lf 119860458373196) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 1008911876761583680) (lf 1482805) (lf 1482805)) (node (lf 123710025195727) (lf 765688909446594572) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293521) (lf 118754235842640) (lf 3293521) (lf 3293521))) (node (node (lf 4228112411) (lf 954848890023739420) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 8855464092651374805076) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720617126) (lf 8781442893991406600212) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 864785695783780396))) (node (node (node (lf 1597579) (lf 1008922871206674443) (lf 1597579) (lf 1597579)) (node (lf 11208532105) (lf 7527172400960118521908) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921869) (lf 7010501413119470108680) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147495) (lf 87967910101024) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 123157382692916) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 1026937269984591926) (lf 11879702695) (lf 11879702695)) (node (lf 6376071239) (lf 6124985642184786214924) (lf 6376071239) (lf 6376071239)) (node (lf 3162395) (lf 96762392510512) (lf 3162395) (lf 3162395))) (node (node (lf 10182981046450943836164) (lf 14630600794) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638307581975) (lf 8043735289215570313288) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332220182560) (lf 7969903243938975268876) (lf 53332220182560) (lf 53332220182560)) (lf 3187075)) (node (node (lf 10625756967207516225552) (lf 8264952087519248678956) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 9150612004428334268512) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830516477995) (lf 828753600967917590) (lf 58830516477995) (lf 58830516477995)) (lf 98965375074356))) (node (node (node (lf 9463472261) (lf 1080989262411497483) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 8412670159695316156468) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 828755799051681800) (lf 6376005711) (lf 6376005711)) (node (lf 136905708437688) (lf 792723701350400036) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1187975) (lf 16643981366) (lf 1187975) (lf 1187975)) (node (lf 11216124835161333661712) (lf 126450951569462) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 66526963769429) (lf 738667307118837772) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227943) (lf 108864000032838) (lf 3227943) (lf 3227943))) (node (node (lf 10256632915856606773254) (lf 136355548954736) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12752216242) (lf 9150593976835685220424) (lf 12752216242) (lf 12752216242)) (node (lf 15504007363) (lf 909808493555564564) (lf 15504007363) (lf 15504007363)) (lf 14228185172)) (node (node (lf 2885984291) (lf 9150449846254446313516) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 5460866824533992112136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110620845065368920025317422) (lf 855771894291628058) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 112159514787894))) (node (node (node (lf 9740205138888510980100) (lf 105563585773596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 8855464075059188760628) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 101164197216264) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227907) (lf 855785095410728998) (lf 3227907) (lf 3227907))) (node (node (lf 3288473613) (lf 123158187999296) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607889) (lf 8486511182484352008250) (lf 132504104607889) (lf 132504104607889)) (node (lf 51683154083914) (lf 720652910756888588) (lf 51683154083914) (lf 51683154083914)) (node (lf 3195205) (lf 111057654333508) (lf 3195205) (lf 3195205))) (node (node (lf 18143888187405) (lf 85769020948508) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 8486511192379956658252) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 6493992585651732906004) (lf 61029942616135) (lf 61029942616135)) (lf 16644137080)) (node (node (lf 55528894341157) (lf 9150539918246993887276) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 5903624711100845686792) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129789796400) (lf 909820588183601178) (lf 62129789796400) (lf 62129789796400)) (lf 1035930178205564986)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117002666804314123) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 7379535397975390371892) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 855758700152045576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 765699902146953248) (lf 2023651) (lf 2023651))) (node (node (lf 80999653353768227677749252) (lf 125355869110316) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 1035937872303685686) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 909801896888844296) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 909828291207708714) (lf 3260687) (lf 3260687))) (node (node (lf 12013707411) (lf 131955086458956) (lf 12013707411) (lf 12013707411)) (node (lf 3557064724) (lf 1035933474525855808) (lf 3557064724) (lf 3557064724)) (node (lf 15101321375) (lf 792710507210866700) (lf 15101321375) (lf 15101321375)) (lf 3277145)) (node (node (lf 6375858207) (lf 8412724189696705167388) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 1117009263874359380) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 999900282278887444) (lf 57731273498697) (lf 57731273498697)) (lf 981879282806915083))) (node (node (node (lf 7158066364012550996100) (lf 1117009263874179083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589989) (lf 8412616116499787612212) (lf 12416589989) (lf 12416589989)) (node (lf 43985633099788) (lf 8781388844198808289288) (lf 43985633099788) (lf 43985633099788)) (node (lf 7986798647) (lf 891800694129475616) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046286980775231620) (lf 131953475846196) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 1117009263874179126) (lf 12819226795) (lf 12819226795)) (node (lf 5570617367) (lf 7010429357724455305228) (lf 5570617367) (lf 5570617367)) (node (lf 3293467) (lf 7969885249331675054128) (lf 3293467) (lf 3293467))) (node (node (lf 99516339626117) (lf 126458870415456) (lf 99516339626117) (lf 99516339626117)) (node (lf 136902151184565) (lf 954873079279550536) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101264032) (lf 5903633724897170210836) (lf 15101264032) (lf 15101264032)) (lf 10470121500)) (node (node (lf 106113677893777) (lf 9150395803058917769260) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926681079912863791333380) (lf 9150666047623862812768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 58830449360938) (lf 891795194289618966) (lf 58830449360938) (lf 58830449360938)) (lf 954862086377865268))) (node (node (node (lf 11074117765) (lf 1117018061242564708) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 9150539922645040398388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 765686708812726280) (lf 7449731147) (lf 7449731147)) (node (lf 16577847519) (lf 972867685371641892) (lf 16577847519) (lf 16577847519))) (node (node (lf 1302667) (lf 116560715481146) (lf 1302667) (lf 1302667)) (node (lf 12953460911) (lf 7527172404258653405242) (lf 12953460911) (lf 12953460911)) (node (lf 123709622493385) (lf 101164465209356) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195179) (lf 12348883024) (lf 3195179) (lf 3195179))) (node (node (lf 10604437638) (lf 9150359765465805717532) (lf 10604437638) (lf 10604437638)) (node (lf 35738356244535) (lf 9150611991234194735176) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139264581) (lf 6051252713483388846100) (lf 57731139264581) (lf 57731139264581)) (lf 15033524320)) (node (node (lf 12013838499) (lf 8265042159511796252716) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 6051162634893771505672) (lf 1646665) (lf 1646665)) (node (lf 132507192058031) (lf 87966299193370) (lf 132507192058031) (lf 132507192058031)) (lf 125353654517814))) (node (node (node (lf 13490004101) (lf 119857237147676) (lf 13490004101) (lf 13490004101)) (node (lf 26391299309580) (lf 1116991671688314932) (lf 26391299309580) (lf 26391299309580)) (node (lf 101553901283135817486237712) (lf 1071957875511640072) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326211) (lf 101166210482214) (lf 3326211) (lf 3326211))) (node (node (lf 5435957257) (lf 131954281152576) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 1116994970223198266) (lf 3959857203) (lf 3959857203)) (node (lf 14899962066) (lf 720652913172807692) (lf 14899962066) (lf 14899962066)) (node (lf 3162439) (lf 118754235842628) (lf 3162439) (lf 3162439))) (node (node (lf 88521223348365) (lf 9150449837458353291292) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738289045536) (lf 1117004865827848268) (lf 35738289045536) (lf 35738289045536)) (node (lf 4353927054535982596166) (lf 738671709728833556) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 837755301926486044)) (node (node (lf 12148056227) (lf 8486511174787770613804) (lf 12148056227) (lf 12148056227)) (node (lf 57730333810761) (lf 666607517010395144) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175186156) (lf 104465953177626) (lf 16175186156) (lf 16175186156)) (lf 900825487919087680)))) (node (node (node (node (lf 1335429) (lf 112157300195339) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 7527136372163099492404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439491) (lf 74772159610888) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859763) (lf 792721499911225376) (lf 1859763) (lf 1859763))) (node (node (lf 86321394720901) (lf 136350985551916) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449485359) (lf 954875276826345526) (lf 7449485359) (lf 7449485359)) (node (lf 48384216547348) (lf 999873890375827464) (lf 48384216547348) (lf 48384216547348)) (node (lf 3195157) (lf 93465468239914) (lf 3195157) (lf 3195157))) (node (node (lf 1220629) (lf 125358553464916) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 7822338331533634011208) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843297) (lf 101164465848332) (lf 1843297) (lf 1843297)) (lf 3309929)) (node (node (lf 12819095703) (lf 8855464061865049227292) (lf 12819095703) (lf 12819095703)) (node (lf 1017928978064261315) (lf 9150593986731289870426) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 66528037642341) (lf 81370840334356) (lf 66528037642341) (lf 66528037642341)) (lf 1026915279751708683))) (node (node (node (lf 2483101701) (lf 1080983766665396314) (lf 2483101701) (lf 2483101701)) (node (lf 828759099600830600) (lf 9150485879449511854132) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15839371466) (lf 7010510420318724866056) (lf 15839371466) (lf 15839371466)) (node (lf 2023655) (lf 828753601907441700) (lf 2023655) (lf 2023655))) (node (node (lf 385035) (lf 13690830902) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 1117012562409111606) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 666609716033650700) (lf 1777753) (lf 1777753)) (node (lf 3244321) (lf 891817192172601406) (lf 3244321) (lf 3244321))) (node (node (lf 810733704834072708) (lf 126459138850916) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531963) (lf 8412697192288196706376) (lf 1531963) (lf 1531963)) (node (lf 6778806339) (lf 738671705165348884) (lf 6778806339) (lf 6778806339)) (lf 12080734260)) (node (node (lf 864779649745649808) (lf 954857684640120876) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56630151028807) (lf 1117018059967381604) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676941) (lf 891795194960723990) (lf 15906676941) (lf 15906676941)) (lf 1035926879670681652))) (node (node (node (lf 319495) (lf 131948912394251) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 981883681927544884) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 7305703361494888349704) (lf 13893198023) (lf 13893198023)) (node (lf 16510730462) (lf 891802893152731172) (lf 16510730462) (lf 16510730462))) (node (node (lf 1695879) (lf 126456320278586) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 900822187169611834) (lf 11879686289) (lf 11879686289)) (node (lf 1117015867454554312) (lf 909804095509053452) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326251) (lf 104460584517694) (lf 3326251) (lf 3326251))) (node (node (lf 85231410240267290920763402) (lf 810733701947621404) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211743) (lf 1080973869248757832) (lf 35738356211743) (lf 35738356211743)) (node (lf 57181383442468) (lf 7010483405318030360596) (lf 57181383442468) (lf 57181383442468)) (lf 15436177510)) (node (node (lf 15235080355) (lf 8855337969871575646252) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 7010393326728413020168) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911023) (lf 101166075904026) (lf 16040911023) (lf 16040911023)) (lf 136348770959414))) (node (node (node (lf 106507) (lf 10469851164) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 900825483422728246) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 891787497708224520) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 1071957877524906022) (lf 3260681) (lf 3260681))) (node (node (lf 9731940489) (lf 119860189937736) (lf 9731940489) (lf 9731940489)) (node (lf 3959840803) (lf 900825485704495168) (lf 3959840803) (lf 3959840803)) (node (lf 1826911) (lf 738667311682322444) (lf 1826911) (lf 1826911)) (node (lf 3162443) (lf 7969903275824812474438) (lf 3162443) (lf 3162443))) (node (node (lf 10537304204) (lf 8486403079600620503068) (lf 10537304204) (lf 10537304204)) (node (lf 106115691389089) (lf 981901274113589332) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726941383) (lf 828755799856988180) (lf 135805726941383) (lf 135805726941383)) (lf 981870490002604060)) (node (node (lf 125906229436579) (lf 1026915280154820652) (lf 125906229436579) (lf 125906229436579)) (node (lf 119310502125705) (lf 6051207670890045292552) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175169712) (lf 118753161936922) (lf 16175169712) (lf 16175169712)) (lf 1026926274868150283))))) (node (node (node (node (node (lf 286725) (lf 1008916274136809483) (lf 286725) (lf 286725)) (node (lf 15369412773) (lf 918833285130797108) (lf 15369412773) (lf 15369412773)) (node (lf 14497161352) (lf 7305586267904576503816) (lf 14497161352) (lf 14497161352)) (node (lf 811059) (lf 738678305187987488) (lf 811059) (lf 811059))) (node (node (lf 1400971) (lf 102266124582956) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 1080969471201902646) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586579) (lf 74773770567688) (lf 6107586579) (lf 6107586579)) (node (lf 3244301) (lf 91266445082662) (lf 3244301) (lf 3244301))) (node (node (lf 11879587985) (lf 131954818023496) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 8486457142587358347328) (lf 12550824099) (lf 12550824099)) (node (lf 6510338079) (lf 7010528436916257636364) (lf 6510338079) (lf 6510338079)) (node (lf 3211601) (lf 999907975907491910) (lf 3211601) (lf 3211601))) (node (node (lf 4228128799) (lf 8855355975473992138780) (lf 4228128799) (lf 4228128799)) (node (lf 106115624206496) (lf 9150593983432754987092) (lf 106115624206496) (lf 106115624206496)) (node (lf 1108016365720846502) (lf 828759098391920660) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1116978478823964700))) (node (node (node (lf 1597575) (lf 981901276328181844) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 864790091615698996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982089117834) (lf 720650712538939400) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007253) (lf 101165808025632) (lf 2007253) (lf 2007253))) (node (node (lf 112710479093893) (lf 112162266251316) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 1117004865827602486) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070630109332) (lf 666609712409772044) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3277079) (lf 101166881767472) (lf 3277079) (lf 3277079))) (node (node (lf 46732801187861) (lf 123159932829786) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307680295) (lf 918844282260521032) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332622901328) (lf 7453376395475658784780) (lf 53332622901328) (lf 53332622901328)) (lf 3309935)) (node (node (lf 10625612834976808796176) (lf 7379508371979579588652) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55530505183301) (lf 1117012562409242714) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282160193960349040712) (lf 765694402843852822) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 1080958476085461003))) (node (node (node (lf 2483200005) (lf 1117015860944044043) (lf 2483200005) (lf 2483200005)) (node (lf 101166882259080) (lf 9150503893848021368884) (lf 101166882259080) (lf 101166882259080)) (node (lf 1695823) (lf 8191102041038283653128) (lf 1695823) (lf 1695823)) (node (lf 8121139288) (lf 828759099465662500) (lf 8121139288) (lf 8121139288))) (node (node (lf 647215) (lf 15435874358) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 1117015860944044086) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120967257) (lf 675616911664529420) (lf 8120967257) (lf 8120967257)) (node (lf 3227941) (lf 12348883012) (lf 3227941) (lf 3227941))) (node (node (lf 954862087519248516) (lf 136354877866086) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 32438948806682) (lf 8486511190180933402696) (lf 32438948806682) (lf 32438948806682)) (node (lf 15504023779) (lf 855765297221812244) (lf 15504023779) (lf 15504023779)) (lf 13422878792)) (node (node (lf 1008911880453062800) (lf 7379535393577343860780) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 127007486189767) (lf 1103463281961631756) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129856929895) (lf 738678302235164698) (lf 62129856929895) (lf 62129856929895)) (lf 109955995058183))) (node (node (node (lf 1630343) (lf 98966515908636) (lf 1630343) (lf 1630343)) (node (lf 837765199679471754) (lf 1008905279691817012) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040845519) (lf 101164197117960) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 828755801064947750) (lf 3162371) (lf 3162371))) (node (node (lf 1187857) (lf 112163071557696) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 9150539925943575281722) (lf 12953460881) (lf 12953460881)) (node (lf 1794139) (lf 6125039685380314759180) (lf 1794139) (lf 1794139)) (node (lf 3326257) (lf 108858631045188) (lf 3326257) (lf 3326257))) (node (node (lf 18143888236565) (lf 1008892084880850972) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325103) (lf 8855392030659290234956) (lf 12819325103) (lf 12819325103)) (node (lf 134156258156708) (lf 720657311219318804) (lf 134156258156708) (lf 134156258156708)) (lf 16643981319)) (node (node (lf 29140078338083) (lf 8043735273822407524396) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729259986953) (lf 8781280757807751200776) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856716849) (lf 855777391849848858) (lf 62129856716849) (lf 62129856716849)) (lf 981886982677020730)))) (node (node (node (node (lf 286739) (lf 1080973871060746312) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 98963160481844) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 765686706262458376) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007267) (lf 7305658338692754096160) (lf 2007267) (lf 2007267))) (node (node (lf 24740957888517) (lf 116559775957036) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062946280693907596) (lf 981894675969933366) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569923) (lf 8191246156226359771144) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 7453277332776530870314) (lf 3162383) (lf 3162383))) (node (node (lf 1812111379) (lf 123158993305676) (lf 1812111379) (lf 1812111379)) (node (lf 3557179428) (lf 9150593972437638709312) (lf 3557179428) (lf 3557179428)) (node (lf 15101321435) (lf 8781415867995595816972) (lf 15101321435) (lf 15101321435)) (node (lf 3342673) (lf 122052770775120) (lf 3342673) (lf 3342673))) (node (node (lf 6375596059) (lf 8855392004271011168284) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 9150611997831264501844) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 855785094202769428) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 918828887084204043))) (node (node (node (lf 1335443) (lf 1026937269984591883) (lf 1335443) (lf 1335443)) (node (lf 12416589991) (lf 7822320306140008218676) (lf 12416589991) (lf 12416589991)) (node (lf 42336231399437) (lf 7305649318299359805448) (lf 42336231399437) (lf 42336231399437)) (node (lf 991351) (lf 7453376406470775062560) (lf 991351) (lf 991351))) (node (node (lf 7526974222789667537028) (lf 125356405981236) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 1035944469373550646) (lf 12819243183) (lf 12819243183)) (node (lf 7986733145) (lf 6272559594774731063308) (lf 7986733145) (lf 7986733145)) (node (lf 3195163) (lf 972874282441408560) (lf 3195163) (lf 3195163))) (node (node (lf 99516339626131) (lf 131956025983066) (lf 99516339626131) (lf 99516339626131)) (node (lf 65425170161687) (lf 8265096218100487585864) (lf 65425170161687) (lf 65425170161687)) (node (lf 123710025179297) (lf 76972793921548) (lf 123710025179297) (lf 123710025179297)) (lf 3219847)) (node (node (lf 106113677910173) (lf 8412526040109193527340) (lf 106113677910173) (lf 106113677910173)) (node (lf 46734412128261) (lf 1035951066711900256) (lf 46734412128261) (lf 46734412128261)) (node (lf 60480320979018) (lf 6494019608349008805910) (lf 60480320979018) (lf 60480320979018)) (lf 864790093830291508))) (node (node (node (lf 10000343173) (lf 1117018059967332359) (lf 10000343173) (lf 10000343173)) (node (lf 32438747488291) (lf 8486457135990288580660) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449747535) (lf 7010528434717234380808) (lf 7449747535) (lf 7449747535)) (node (lf 1121531563521802424) (lf 101166076166180) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302673) (lf 105565599039546) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 136347495776310) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865737) (lf 747674506507796492) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260711) (lf 1071965575314260038) (lf 3260711) (lf 3260711))) (node (node (lf 86871553228934) (lf 774704901438930972) (lf 86871553228934) (lf 86871553228934)) (node (lf 12752216234) (lf 8486529204579442917448) (lf 12752216234) (lf 12752216234)) (node (lf 15504007331) (lf 81369229377556) (lf 15504007331) (lf 15504007331)) (lf 14228217940)) (node (node (lf 2886000675) (lf 7527172396562072010796) (lf 2886000675) (lf 2886000675)) (node (lf 1035937878814244998) (lf 5534653800828964536328) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13503521126143398363182) (lf 87965493887002) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 116557561364534))) (node (node (node (lf 1188989884648439812) (lf 109961632350236) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 24741897609229) (lf 9150611980239078457396) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 972878683709308936) (lf 62128917192781) (lf 62128917192781)) (node (lf 3252619) (lf 101166210383910) (lf 3252619) (lf 3252619))) (node (node (lf 5435957261) (lf 125357211287616) (lf 5435957261) (lf 5435957261)) (node (lf 8855301943827497320592) (lf 8486529196882861523002) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 51683154083866) (lf 7305631306099873546252) (lf 51683154083866) (lf 51683154083866)) (node (lf 3227973) (lf 118753162035268) (lf 3227973) (lf 3227973))) (node (node (lf 17594132414476) (lf 1080949679992520732) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356162593) (lf 9150593979034708475980) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616103) (lf 828752501322055700) (lf 61029942616103) (lf 61029942616103)) (lf 774704907143184412)) (node (node (lf 10773132750418740527108) (lf 8265123224305089069100) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745221) (lf 828743704423596040) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129789599792) (lf 93463857414170) (lf 62129789599792) (lf 62129789599792)) (lf 102263910383674)))) (node (node (node (node (lf 1106053) (lf 1117002668079775816) (lf 1106053) (lf 1106053)) (node (lf 56628540137507) (lf 8412553066105004310580) (lf 56628540137507) (lf 56628540137507)) (node (lf 113813212455107) (lf 74771354304520) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023635) (lf 7305676353091263610912) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 126455380754476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 109958276907062) (lf 3288719403) (lf 3288719403)) (node (lf 48933972369429) (lf 8191264170624869285896) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293455) (lf 101166478917674) (lf 3293455) (lf 3293455))) (node (node (lf 14161191059) (lf 136353133035596) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 9150620994035402981440) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967070927) (lf 101164465553420) (lf 14967070927) (lf 14967070927)) (lf 3318163)) (node (node (lf 10805829783) (lf 8855446047466539712540) (lf 10805829783) (lf 10805829783)) (node (lf 15235342531) (lf 9150666041026793046100) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642343) (lf 101165002719252) (lf 66528037642343) (lf 66528037642343)) (lf 981879286095626284))) (node (node (node (lf 1089541) (lf 1117009265149542484) (lf 1089541) (lf 1089541)) (node (lf 11879620745) (lf 8486403092794760036404) (lf 11879620745) (lf 11879620745)) (node (lf 42336164282380) (lf 6272640657369000624136) (lf 42336164282380) (lf 42336164282380)) (node (lf 974903) (lf 8781541979780278698016) (lf 974903) (lf 974903))) (node (node (lf 139275) (lf 136351522422836) (lf 139275) (lf 139275)) (node (lf 16040452267) (lf 1008926169741606966) (lf 16040452267) (lf 16040452267)) (node (lf 6375923735) (lf 666609715228344332) (lf 6375923735) (lf 6375923735)) (node (lf 3326235) (lf 891809490222497840) (lf 3326235) (lf 3326235))) (node (node (lf 117108525670533) (lf 15033253984) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622837) (lf 8855392028460266979400) (lf 16711622837) (lf 16711622837)) (node (lf 1859683) (lf 6272568606372032331796) (lf 1859683) (lf 1859683)) (lf 11543863340)) (node (node (lf 123705863938193) (lf 864785690750533676) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926681115941660810297348) (lf 8855473108646722584676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175177957) (lf 82468741349398) (lf 16175177957) (lf 16175177957)) (lf 981883684142137396))) (node (node (node (lf 11074183301) (lf 126453166194790) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 8265123228703135580212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 8191120055436793167880) (lf 6375989319) (lf 6375989319)) (node (lf 16577847487) (lf 90166933356580) (lf 16577847487) (lf 16577847487))) (node (node (lf 1433739) (lf 119859250413626) (lf 1433739) (lf 1433739)) (node (lf 16174686383) (lf 7822320309438543102010) (lf 16174686383) (lf 16174686383)) (node (lf 136904298930389) (lf 855760899175301132) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244331) (lf 118759604682840) (lf 3244331) (lf 3244331))) (node (node (lf 50031738724379) (lf 7379508363183486566428) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244527) (lf 1035937872572366920) (lf 35738356244527) (lf 35738356244527)) (node (lf 55531981545509) (lf 6125039689778361270292) (lf 55531981545509) (lf 55531981545509)) (lf 15301927012)) (node (node (lf 15235063971) (lf 8412616112101741101100) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 6124949611188743929864) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194319) (lf 87967909806106) (lf 16175194319) (lf 16175194319)) (lf 126452897726518))) (node (node (node (lf 13490069641) (lf 123155772080156) (lf 13490069641) (lf 13490069641)) (node (lf 24741830492172) (lf 9150666023434607001652) (lf 24741830492172) (lf 24741830492172)) (node (lf 101553901350691461298487312) (lf 7305766411889671651336) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3178761) (lf 972878685722574886) (lf 3178761) (lf 3178761))) (node (node (lf 3288604689) (lf 136352327729216) (lf 3288604689) (lf 3288604689)) (node (lf 3557187619) (lf 7527172407557188288576) (lf 3557187619) (lf 3557187619)) (node (lf 14899962058) (lf 828752500785184780) (lf 14899962058) (lf 14899962058)) (node (lf 3211591) (lf 122052770775108) (lf 3211591) (lf 3211591))) (node (node (lf 87971467526284) (lf 7527172387765978988572) (lf 87971467526284) (lf 87971467526284)) (node (lf 35738289045536) (lf 9150666036628746534988) (lf 35738289045536) (lf 35738289045536)) (node (lf 131407143526599) (lf 6272640663966070390804) (lf 131407143526599) (lf 131407143526599)) (lf 864776899690758172)) (node (node (lf 15369281699) (lf 1008900881645305900) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852041) (lf 666607518621007880) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507124990128) (lf 111063023042586) (lf 132507124990128) (lf 132507124990128)) (lf 918839882200645643)))) (node (node (node (node (lf 1597573) (lf 112159515033676) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109417990) (lf 7822284277342989189172) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8043708269824413548682) (lf 74773770223624) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 7305703374689027883040) (lf 1728691) (lf 1728691))) (node (node (lf 95118293082253) (lf 12080037940) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 981896874993221686) (lf 3154468903) (lf 3154468903)) (node (lf 46734747664404) (lf 74773770665992) (lf 46734747664404) (lf 46734747664404)) (node (lf 3227925) (lf 7969885246033140170794) (lf 3227925) (lf 3227925))) (node (node (lf 29139004465171) (lf 126458065109076) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098979476296319140) (lf 8043699260418551283784) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690018385) (lf 855760901994168332) (lf 53332690018385) (lf 53332690018385)) (lf 3342697)) (node (node (lf 14966579351) (lf 9150611967044938924060) (lf 14966579351) (lf 14966579351)) (node (lf 42336097181763) (lf 8486529214475047567450) (lf 42336097181763) (lf 42336097181763)) (node (lf 62129454227529) (lf 909808493958610964) (lf 62129454227529) (lf 62129454227529)) (lf 1026915282369413164))) (node (node (node (lf 4630585349) (lf 1117012563684425818) (lf 4630585349) (lf 4630585349)) (node (lf 101166882275492) (lf 7822338320538517733428) (lf 101166882275492) (lf 101166882275492)) (node (lf 13758972044) (lf 7305658325498614562824) (lf 13758972044) (lf 13758972044)) (node (lf 2039929) (lf 828755800930730020) (lf 2039929) (lf 2039929))) (node (node (lf 647179) (lf 14227767350) (lf 647179) (lf 647179)) (node (lf 1450033) (lf 1026943867054456886) (lf 1450033) (lf 1450033)) (node (lf 6510288981) (lf 7969660049559096819724) (lf 6510288981) (lf 6510288981)) (node (lf 3277089) (lf 104465953521726) (lf 3277089) (lf 3277089))) (node (node (lf 954848892909928580) (lf 15301689444) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 981894677043822664) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806307) (lf 747678904554307604) (lf 6778806307) (lf 6778806307)) (lf 1105974)) (node (node (lf 1008894837821505680) (lf 981879282806997036) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6912811079) (lf 9150666049822886068324) (lf 6912811079) (lf 6912811079)) (node (lf 15906676909) (lf 7969885235038023893014) (lf 15906676909) (lf 15906676909)) (lf 98965375500340))) (node (node (node (lf 581639) (lf 131950724382826) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 8855419039062914973748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972619) (lf 7453277314084833198088) (lf 14966972619) (lf 14966972619)) (node (lf 16510730430) (lf 90166933454884) (lf 16510730430) (lf 16510730430))) (node (node (lf 1433759) (lf 12483117114) (lf 1433759) (lf 1433759)) (node (lf 16174686381) (lf 8855337977568157040698) (lf 16174686381) (lf 16174686381)) (node (lf 123159866671304) (lf 76971182866444) (lf 123159866671304) (lf 123159866671304)) (node (lf 3178801) (lf 104460584615998) (lf 3178801) (lf 3178801))) (node (node (lf 85232590831888008332066826) (lf 9150395794262824747036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148527) (lf 1117002666804592712) (lf 34638576148527) (lf 34638576148527)) (node (lf 55531914428452) (lf 720657308803399700) (lf 55531914428452) (lf 55531914428452)) (lf 868363)) (node (node (lf 12013887651) (lf 9150485875051465343020) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 7305541231908302716936) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080995317645164718) (lf 765703198936973338) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 864793392365174842))) (node (node (node (lf 221195) (lf 131951865233436) (lf 221195) (lf 221195)) (node (lf 130304007577771) (lf 918839882200645686) (lf 130304007577771) (lf 130304007577771)) (node (lf 696403) (lf 909801896486141960) (lf 696403) (lf 696403)) (node (lf 3293449) (lf 972868784883269670) (lf 3293449) (lf 3293449))) (node (node (lf 10805715085) (lf 123158724870216) (lf 10805715085) (lf 10805715085)) (node (lf 3959840787) (lf 8855337980866691924032) (lf 3959840787) (lf 3959840787)) (node (lf 6510338139) (lf 6272640659568023879692) (lf 6510338139) (lf 6510338139)) (node (lf 3195211) (lf 972886377069412422) (lf 3195211) (lf 3195211))) (node (node (lf 87971467526284) (lf 900805694495195164) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115691323553) (lf 9150566961834990714964) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941351) (lf 7010528441314304147476) (lf 135805726941351) (lf 135805726941351)) (lf 1026906486276390940)) (node (node (lf 12148121765) (lf 9150611975841031946284) (lf 12148121765) (lf 12148121765)) (node (lf 14497161414) (lf 6124994647185017716744) (lf 14497161414) (lf 14497161414)) (node (lf 974947) (lf 6979878938) (lf 974947) (lf 974947)) (lf 1026926277485690944))))))
set_option maxRecDepth 524288 in
private def p29545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c5235fc7250d7d19ae397866a8d8b1cbc37646758e5e1b1200ac675002919c633880148cdb19b400a466b8cd60052333c66700293e4602e8f909f4f044402d8fa6a05b060c8164fd383323f4a81ac63b0c953da60438f689ed7021c7b550338a5e3d7220fc089083d02d604280b48163021405843238c520c8a794c0651e5110860448420884b0224212422780ca089a133c08704cd097e043825e84c3021c1304265810e09921e6c067079901e60308078815f021405740ad810a02b2059c0850165054603181508ac318942b045678c4a159a2b1c6250ac5159631285648957189c25544a78c4e129a254c62709510c863148320864b18a4192431f8c520c7a327c6230c9d0f3e03383ce87a3019c1e850318c763dd27a4c6291e913d1e1c98f469e3b019478e502f8b7a194a367c19700c61b3a816c07f021e059c0ae502b8226054e03181528daf194c2de83330425053e031814e8dab1704146421d80ba1b5c10e86d499e333c40b48167197533c6678816b1ac540a614d80f706de0b1a0aac063032e05527d8cfb10da9409e2e0843c80d301640345025833614bc0df43d380ce0f4a381c6e90e051ab639686ac8d9b01f407682710086025210ec72b0e5e1b1c36686e103e208742c882c8a04704340a6414f832e053a810c19701c93cc60438f3089d713ac305469580ba0872064c69501913ebe02e832d1f5d407e2418f32a03b11fc30546f98df2026280dc2d701c91a8639286a0a033179c23a501786de069a80ac6f50ced3f9e7f381ac9f5f3ebc0644f91853e3e4237fc72f0dfd1a3e04382ab01c9108e044842280db0164064868f0e5a19dc03680071f250b9617280e4884f0224213501387da11ca368c32d0da1404631b860aa01f04042225005a00a109a806c0390131402e0798451065d4026224805907220f841e050078e0a11d2802c02701c9400e08085fc8d331a6406450018a463ce2337c67b0e110cbe1f380590cdd0ca619783290c153ffe1a0860a9ffb1a3c0644f939f2608727cfc32d1f3d3fde02c8ff69ff719ec3714ff981e201c602c80709fef00f40344ff580b23ea27edc0591fb53fce1b782ca9f6b148c23c4f9f854a1b4602c8fb50e2e1b4410d800f000e3e7a7dac0590cfe1aa47da4faf9f5e087a7d0c01501923e8433546db8e2e1b6a7f8c1131fdf018c0cf81508ddf1cac37746f98df20322348c69101913e8e19f80c91f46057279cc0c908f23ce43474fed8cf61a1a12ac33f04a93fae24184ff09dd3fa604082549fcf1a9435e4fe58e1e1ba4346468b8db61c5c3454fc7810a04041428fc69fc722cc7f0c921024e21f27c6c0c91f1a01aa34bc69701913f7e17a83109fbb06e41c34fdb87e600fc0364fd98b2619127ebc3891f1703fc7c5467381fa19ca7eac063033a053a7e9c37d020606f27e8c72b0d993f3e35e867b8e5619ea7e6c2f5061d3f2e36a8fb105913f260278f4c8d0b1cbc3424f8f9f1e0b227e3c05501593f1639786d49f5f3ebc3664fc383720e227dec05d1f793eae0c181690192025c37cc68f0e5a1a0a364c0ed04e20b22339c085009a02b2334c6c90da219a433986770df63eaa349c693019119be064868f0d2619a433786770df23eae7d5806c9f831cac37c4fbf8da21c5c37d4fbd839e08727ddc19d1f73018c0aa4fb781ca00a40a84fb580d200140a64fb38d0a3ec639786e09f5b3eb406446a58e561a927d7c72b0d253eb634a8f4b02991b9633986e49f5700241e04f8b810a05d47c546a38e5a1a8a7d4c06901923e367c686768d671c943594f9b9f361b227d3c18b02993e9639686c88d5f1cbc35746f58e5a1bd27d1c6af1f431cbc34846b98d7206a2367c113029d1a9e35387250d9d3e7e0a680691f3b1a8c7cdc72d0ced3e6635d869d8e5e1a72131c08704c53d160448f449f2f19cc3684f958a7616ba7c9c6d1019219cc34b4263856a098a7c8c1cf04353e3e06486df1f1b1cb43474f8b80a602b2252c5d10cbd077631384a483b7076c0ee86209f1318e4326c62306721932325c62309b2192a7c3c07708013e1605084449f0718b42cd86429f030afc1b84f7f88fe127225cc633077e12e27bec6230c993dee0ea80349ef306941b94f778c72197a7bac6230c953dce0dc85349ee30d341a7830704c10b6617682d901c93dbe01780310aa13db605081b702f53dae15a825e9ed30acc1304f678b7a10f27b2c62509493d8e2608f6188fe126a7afc34d06a2021c0e982b504c13d762318f3c9eb70d841a64f3787263cda7acc08908ba0e4c2134f578c520ccc18f43e387c6326c1ef8c8c87c73d3c64f83e319153d5616486c90e5a1b7a7a9c0cf01a6146a7a8c0d301c206fa7a7c3f507ba32421e5c06707953d36030810300f13d2e39286a69e930c0418f41d781b2037401a41d583aa075c3104f4780ce11741e54f4588be109a7a1c103032e06f27a0c46701c93cfe08b84929e7b066c28d41c78206065c0df41c1838e033c0e04f3b8c4618e43274f398e5a1c1279bc08908ba107a79ac629040e159a0fec21103fa00d2799c40d09d93cc615b82629e5f1844796c5c10ca53cae20684f09e53160478e4f278c62191a792c48b091a00d2791c6470c060c3a790c2c50be13c7e17d835506853c760ec82b3044d3c6e27f8f19890613b278bc2c504e53c56236847116dd) (ReplayFast.packedGroup 6 0xa400c813d010a055c19f8d7f196a09b46c44de3849a1f62699c37d07021d040148019027a02140438ddf02ae39246bf8caf04e234ca6bfcd351aef34dc3a84d339a6635fc6b5832d045635da6efccd11b4e378c6f3832d04e2377c1158dd8a2df1cd41998029003204f4674916d849a1d828b5cd5502d232aa6a1c085194e09b41378d43046a34f266bccc7199e0cb466b4e49810a021c681816b1af5344e137826b1a25334e042826f04d6334a67cccf904da39228b4c089010a11028b3c53b0ab935661268ce89a83022428784f699d3021c6a08ce902d205ac6ac4ce99a8202140438caf02ce33a28b2c1b902f5458e26690dca2c310342d7515f810a34e608e817c9a6f022484e4d339a6e34cc1be8d389a6b1cd439e81270e9d34ce6998ca502d234d269bcd37067e34ca8aec24d081a390a8adc11d0621456629d824d081a16d28a7c08502f5376e0428087199a37641368ddaa13b122427c4df582ae37d26e6c5bb051d372e12683469a8302140438cd11b9605b46a04d5d88a242726a3c1ff052133ae0428d47229e35740b58cea9a8f351c6e64fed8c52194a394c03900d63fb4394515786aa0dca8aac02901aa05428a9c4cd1e4d337e0b6816719bd4546240849c9a8f351c0b68cd6a29f059c0b48cb49fb73f6c7ce814ca29b09341a1514b83be078431051498c4207841a8514781020a5c34b51458106114c3904195854a06543495143820209f40585141820e44fe0cc80e4a27b041c89dc19b01c944e623283d0a26f0aac13d81d304bd44d60cc82af06fe0daa028c05100f12d662d0859d16b144ce2cb859b0b262d4a898c48109dd44be29d855ea25b3c74120512ba22e0d42894c42d085632da893c2c506e136366c58d8d0b5635ea892c26b1fd13e462d58f908d1709b434546dd8dd21b72891c05702851a2e04a868b1fd144862c08226a23f1acc3448096a23b062c088815ca21b010c886511b855e0daa88cc66f08e9413e024904ea22f021c15a80e4a22b04340888ca6a22719ac33c5111839a09bc7f44fb1852e0b1c7d88fe8a21f11642b683c0a21b10b413880991f660b2287cc45d21f1442e1439109820202c2883c0ab02fd44162cc83bf1e01440e23f84bf0939440629c855ca1ff0cdc190414783fe0c7a0a0c1470036050287ec61b0ac143ee24481dca1f30e4c1e650f78b6e17f287acf750c2a1592879c61d0ac943c61808350a1df122425450ed815605f2875c207064943a625e8530a1cf130c24e50e583720e12871c353069943861788310a1bf0ba41c450dd893a436e3008646a1b304dc25450d78a96152401a50d5891213ea172c61709f50b4e16982e4a1a717642eb90d1a19a14ca867c5d901c943360db81b101c9432e25e8646a193068c29950c782720c8a862c2c504e9430e2618646a183081c18f50bf8c5e167432150bd85ea0d1a85dc2b72173074c13050b7810601f485650b58106020485450b386660c92858c62b0c8d42be16d8382a15b11bc21a50ab8cb20d32854c53b0b69429e24084f0a14b017437d8fc11f2e1a4c0058694a147020c22a8720a143021407f80e4a13f1114211509d87220f9c80a509b8082016c075909b0e561a8c341509b82da025284cc03f01e60fcc0355015878240540355097809a02ba221c5c1088542560c8832d0299424e0778045086202627c8c26b039a3e4283ec60d0ca53d0e83e8f42a123139c28d508f8062045408b83d3211b15dc2be8620a117189c329506f831e41ba844c397072a18827d1c08105423e8a7cdcf9b0d291a9e19686a6a10f175c32e508587fa01e2841c44d0e4142060cc836aa0ff00e41f6843100d63fb404b507d85b619ca810c063204141ee06f81bca0f306841b550778b72194a83ac5bb052141ce0d08f40a0e304fc0a38115063d41be22b8f92a0db054401883caa0d706a404b86850d7541a623183d29e830af47a0506788c60f42832cfcf0351418e23183caa0c30bd41a1505f8862025a82ec0d1019e0daa82dc5bd0881416629281a8a0af3d2c338505585f60d12829c6230ca53d5614c856f0bca3d5434a46b98e421ae2803c721200d41462ac81f0a09f1264096503fa07e0daa350c6a10ce141360bc80aca097149449c50498ad20f4a823c33d02b941161448652a087075410950418cf601aa7dfc5711f7e3ef281fc2bd0cb940f62b8903b871a0f0281cc0e306d53f2e23280e49f230a5c7e582568d4f3e443538fa6a06f0d4c1b95023831e1c82809c0691f3a3e9a806c2f3061d402e23684329ffb12047f9c3a50935087e10f8fbf9f7e0f0237cc07d0df13e4e02e8f929f5703ac7d54fb58106402a334c05f0cd1095604082549e9f03d4809472f889a3ed2396c29b1fe51cae0c290228e5301f4806472787ee3d3a037c05900dd01ae02c806a82bb01fc0ae421b80ba086a04cc07d0131095e040825682bf01fc0af416380fe058a1e0c05f0781025603e8094882b020c20a416180fe0582110c05d0441087e02e821e829b016c0a644138106104a04bc07d012d026e03e809a8e4b11bc219466d8e5619b238dc72b0e351c4e39587128d8f1cac363469f8e561a7a390c72d1ff9199e39686668e3f1cb439046fd8e5a1bf2374c6e90e511c76374871e8e331ba438c470f8dd21c3a379c6e90de51c5e38b87268e2b1c5c38e46ed8e4a)) (q (ReplayFast.packedGroup 6 0x322e8ef8c8b07b60f848e051e38902126a835c04120d5451e36586948db73fa436d9146a3bf477c64551e1858a0de28efc067237f46fc1f683f31e01477611a8564a0cb06140789064a3b305b48ec51db8102073c33551d981d6025a8ebc04102d604b28eac5c1015941ae0b6906aa3a7186c25451b9a1fa12a2645c06700c246e463e8c8b07d632428dcc061237246ec64351b987b20f5c8dc51d187d6322a832d06500d1473e33b8068a39b09c404c51bfa37e3b8a8e5c5b71bc947261268f1ea38f073c7c95111853e44427dec29f1f791b8633a86e08df316ec32943bd8532072c13886f901320ef43438fd10d2947161b58c76a3770f7c8dd51c38c5e190a8e0c3e71de546fe1fc8ee6a05f189481743e587c20f9c1f251bd8c060c4277fceff07ee0fe47814eff9dfe0fec78051bb87b232028dcc061193d46de2a385649f5701fc7d543e587ca3c322c6c3db1de516262c686150b11036e06d80cd038937468db8dd102d633ba8dbc16d02ce336a8dac5c1015611128d9c1cb232146be1c88412a33f16e421050158026001c80a4f07a2e6092c8cf91af1e0e0f5406e80db09be146c24483370e721cfc179919ca3630bcc3e851af80ce01842008746a35b16dc2b051ab807e01ac1da91a98d8a19e28d3c1a30a513c1e0338061234e3c1c1fc8c8ea34f0f841ef8ca2a34b16fc32951a380ce018420251a18d8a0eca8cfd173097a149c3a9519d8622466e08e84a8a3330afc12050f386c20e1a106c5bf041a43cc18f519780ce01948cac5470b15464e7bb863906f63df28c8c2991f2519a63348694a31f186c30f81e2a31b072c8c5c2a70d2946262399041a0821c22380c04d01fa01e235ac4490856104c1d986ef0e01025623283cc801f038406981c4800b0cfc136809502ba0014007868a812b1ad435986db0d1209540038094a30f13a40b1468b852e1a2a8c2c39b0c41088614f8220a30707641305181823605428bfc1bb0a6545f6230839b084145ee0ab8dcaa2f322bc43c812712393ede0318fb6a2ef22140498868a2eb055c27751738c723dd28b7c5d122d318f432e50578c5a190a7cdc60706253a5e1d58e958a76156a746c5ff0c8937c60cc91169bcf05ec0bc8053016137962a385609bc716546eec5390ab536a618281330645369e2e38d778a8216ba682c5c101560a3a663ccc70119335604280870b7e08341484cc7810a021c16d884983fe0a2a41bc1ff06491de67cd806a85fb13f4295408d8e86023439b86d70e6a0e0417e8157010a3354049874b0e570224042843e85fb35043a8408d8e820bec04683810112021c17e87ab0e5634dc41f8779104a3a54430477990c21eac1268d37107e189c042914d068e0d4c0ab878702fa194c1c181390b7a0afc3e1885503da09ca395c08d05fa1eac3a082fb106e1cac3bc8861049a45341a987d110b618f432f85c50b6214ec42a87d38b7a45a23e8c6350a82182a3e6c5b90881129631e84a48efb18ac1a9865e8ef3022423e848109f220fa398c2711a091cae1c0808d0e820bf43d5884905f61cac43182e907020e0c20888608e572094043846f10c2093474b441186a64532205c5390c150bfe04484f685fb0e04125c6391ef905be31d8f7c824b0e447d041218ea213fc3aa408f88de149a046c38122aa1cdc6f38e8d0ef21dcc3e9877d011a35043e8408d8f9e1cc4042807b010e055c24090a709de02343e6809308163344663817102de092c092812120ae1caa046c45302ae1cc4042807b010e34cc3ed87d9049a10446688da7068e023404781930c0e0bfc17e85b10cd61724348477d9a6e1f440ab80871bc637923bcc7371bce45541c08e8d22de1de417d80850efa055c1a38cd51b5209b413783451be2377419682291bc11df66bb916e8ef334dc3be908b0c620e04044808722e61de474a8782a2e734cc2de87850efe45c62ce8644a2df1cdc6f383811d1a45bc8b8824d05f602140148019010e0d1c682816b027e35f28b8cd43106145be6a1877aa1470eb42ad4e95849a103474a4feb875a126a746c6d70ea939962db86529bcf379c7468e649f6b07b47e64e93881a3c6a746c735010a05f408e81391fbe1cf2732c74122a61d3a724c2e90bf9379e6d78ddb0f9e34dc3e88ddf82ae3faa6edc631098e191a6d7c4cd1b1318bc3234d7f840e15923d6c4cd0c8d0e0619c876d07021d0c3d687369a8718c48614d338b7245a2687c11d22c51eb616d8cd7010a021c147828b0b7e1eb43b24d0989aa07723d6c1e5066634243188fcd0f5934263228d038b3a1d6267fc2030515335e042808705c63732665c2f30621207e042817c87030e043a146d7810a45921c0c3390eda4554042808706661b5c8a7838106fa45b4665881f1bbd332e3d6915f1fbd207e8a7838106fa45b406b8089010a01ec043802b103e340c66b8d0904e2332c1968cfe9a1336bc1968e6499af089c1198cd69a0702140438e8b04e2341a66bc569031a0d7c6998d0b1996340c6868bd900b63ed40798d090b02343c2f28cd69a6715a413880431b5e312c7488e8f00b603a46ae8e8d0b023a4c8518cd70cee168c0354cd788aa334e2e787170d2d207e1998fcd0e791b5e199826922aa02140148019005604f48b7838106fa1cd4699824d1bc635fc6a18cd31a6a376c313822b0dae335c049881e9aff) (ReplayFast.packedGroup 6 0x29748548993109a16cc2da85c70a6e163c57781571335264e5c6899d249a2bc24b8d12123ae3d64124840914ba42a45d085b30b6a171c29b858f173d0d1e9169245068e47644c98ae5049225c41a991cc95cb492c1248ae502ae42f2572cae5244e2bd24c9d22d248a0d1c574899316fa48960938fdea3b317d4890c461056e4922426c84d0b690d1e916924514ba0d1a2c7c63d0b1d29764ae826701c6109c50cc39b0ac1285e15591d892bb0784912434784921024890895d21520d1c50b8a5902ae256a4aeca1914ba2574926c157214d492e31c91bb0cba0ad4230924984ce00cc2134b49899a133c5a44b4b899a133c5a5524789fe14a2922d187245a194c8e6860d06d21974230924501461112922c427004e445a0b9c1a502e5490e29c85910ab5482e16d920aa483137c79d523f8c76161291ec639210d1c9e23082df0bf50f8e1f1872690db049c436507d86d241f2913c481244d48ee07d9006a47311fc913507da0fa198291bc4610bf148d615a90d0a1cf11fc8734aefa15216cc57885c715dd48ce2638d88a4630efc2ba522f87563d8a916cf2f09e948ae25f849aa453136c2985227824e439a4b8d06112e148960e98564a44713d43088652a443130c6c4521f824e127290ec1271995083e1078564a437138c298521983ca0c5290bc127062148560938876a42714dc2da52118406159a906c4cb099a2d52905c203052547be2cf8e96a3cb0694238852ca3b7131459851d9856e17da8ebc1d90566099a8e6c6630cc218f480a51bb8c7219828c4c1a51635461e16f85fca2830b741495121949a42a452843478b6a181c29d8347142d440626584cd147942de26688b6a16b03d48c44005853600127d1c18d1f4541ae2c991e49a2703ac83546b5871e1ad2345c0ed0d1533e66898cf89bc70e9c6f1419580ba0652847c465211d3d060428f40a0ff043c8eb505f80864732751c05d23b53a861f391ba9c33063c8c34b598b262d626f7c0ef20bd37b615791409bd716e42fe4de981de41fa12ac2a104a91cbe07c872e8e5b03dc3964dd9889247ba42ec04123b1212e2c8910090830aec890481d866643aa3d3c30106951e8e21d82830e771e8c3af80b0816f02dc03f807d01061cec66e479584c20adc15585fa8ec743bc211473b8e7602dc3b1478f847617ea3b1c07d010201fc668475f803a007c3adc26101c6108239dc73b0f2a1d8c7b4875f0f1e10a43d380e3056e10841c9875a8f4f3da43c7842904c200cc210846108ba1d6e04180810b12336c3ad47918cba185c27a40b78e761e5405b875f0f1e10a43c8881d0f4e212c07f853302021d7c40e8083010216dc42e8ea31d42386429190b5108121760688f6904c2074c6f4484d8c0a13c2425c75f103a1e3c03f8083010237b421480b1003a3da413082ab085202c4026805504811e4639d8795016e1e3c214879101a620e62118421073213d23c8c75f0f1e10a43b180b1003a007c026805510721084071845d04c21e443d3482f89ea187c1a847918f1e01fc04085b710963764200879110160e94417479183da1e42425c08300fa10da41cc01f00a643bc21247a381a2034c1308033084102de3ca873b00fa020405b885d0f4616dc907884a816f02dc41c807f010602046f64839816e1cec3ca8839103a3da442680d104c2074c1758de980fe020c03e8cdd01fa0902426c73b0f2a207405b884d00fa020c03f8cdc99c7119c15b80e4909b3da43c7842901620074026805504c20aac12040b78e761e543c7881d085202dc0068003017e01fc041807d0102117c2108033003e0e6c1c9884d19a237a46f580b101fa37bc60783d700d619dc37a83c119b715042da484d80fe01f47b4826504c2034415a82b701620d346718cdb199e18642b9858f0eb520e63c7881d08521e9e3d385c3010601f404082770b6a0794410c5370ac520762df85bb216a21323b1c5bb0ec51e8e42e85bb0f451e461d687908f2b1e5439d481b8066089a3fec61906951e563ca875e8fef0eb421b47e9823a0c523cec4d50a611e660dc85328f2b1e3c3ce8083010242d42d98da70b6a17143ad860522d21e5427e8f33107242dc28788408f2b45a427e85bf1e661e5485b850f0f311f8e7be85870456158a3cec083010216cc041807d010209d42f384348f1f020c03e80810f3a16fc2db85bd103a20843c785b31b4e16d42e2875b0c0e18f432f827506a60b143fb914d0fc51e76905807d0102206c2e085b90f3a21344258275058a1ff403f8083010216cc6d385b50b8a1d6c303863d0cbe0d1c1b087e8a417484490685c124154846040807d241f07b413b520da16a1e8a905d0b510391f8e1b087e2a41318ec32652078c3a162a902c3010699480e1359028a02b118415b85de8cd340543344221839e0882900c3ad225d47fe3b684c30e9d47f62cf85990b462ee21f2c3e1237d0f8e1f283e2a3f70d4413d8f5e8e4f0f9464f872719413bfe51a8b31024e25ea1f2c3e51dfd47e65c983ad16e547de2c8859f0b3a2d6a899cb5522662d3a7a0c06101fa3d0284bc0fd212d47d624484f4a3e7153c01a51f1899a190a8f7c38f0856104a7b4c1d91ed147b602583eb0ab20ed28f5c1d1044d47a614d80fb1e7317a479c51e780fe04440c58fa0a3cb18b432251df85e6182a8c5c5732315470634386c703e1))) (q (q (ReplayFast.packedGroup 6 0x49ae984836126212a0e97793130952047497e8a83237649aa541c35306c2332c54153158a92151c0eb85dea62735dc30b92ff2623186c1a992fd259e2a0e56289c1224e2a0a987c48923ea12a428b84f9023a40bc210803321c2493a986c36126173dc41a79303856e197a977d1bd25fa4c241b09303097a4bba984c61f06994c1e233865ea6074bf41b09302a60b038c28d52ef8956047466592eea6073c9c9775301825a3e640d452ff86c21982977cac513824bbc54152fd8c4a399297dc625060e152c31052f9976a2dbc5a6840d20154bde1158f7ca5eb09241a74b9f8c5e2e7a979c5b720a54bc67af8562a5df0b148de83710c3e438a913c61b0a96152491384a8a5db49942b152998b7a4a62975c58b0b0e4ba623283caa5cf0fd421952e581be06847b852e38b7a3792970c35303460dd296fc2f31a730c4c13b808b1a714b7617992db86220de408e92d9834605e296bc17925ab047488145f18b4617c2969c5990be105ce0498172a5a317142f652cfa01a4b360f28562a59711bc0498434a5930b142f7529b8a8e158a3adc82f0eb616f494d52b984e20c5295ac5bd21f92eee5dd859d0b462d425ddcbbb0b422d7255dd27715754abe30e854b249d4a9602980aca53f16f42b049f7975627dc0f6900d15854a5627281dc9f0303743138f81201e108c21280330ca616ec9278619210d4a2e0f68ba0a50b2af493b89f0a4f3153c3105269820202b2927c351069a48d615a826096fb10941cc801f00622df28dec1dd095212f408e8b88a0fb19cc222500f8c4e41da801c4450ce61002583c0e1160d3e068fa80dc9743466c1894b91874e3a525c5c54b03ee15925c4d1bd0c8d2c562db908a961b152c0fd8564960f034c5d04a4f823a43824f5c4bd094d1c9e2448057095103765c8907d0e4e16e482980dc868f4a7c4f540dd81ba0d1c8b78b8a8e4f2e442128727143316dc50c472781ba0d1c39389eb250a29421a3ca4f1f0a0d1a527cb91084648f41a34a4d92ba09821a3c347252a0d1c5c8842308c24aa21a3c0dd068e293458480dd15020bcc8b78b070a822e443189253160929365c8907d01ba2e448b78a4d0812293c2e28b88949f16e4934900e949b108c230866306a611843fed27906e11eb62fd8589046210122d9c2bf25150d1e06e8b9114aa0d1c06e8a0922de4a0c5274347a0fa293206ecb91254a2e4495a85b9068e48d42d9924f22de037458c8b0d0f5a2c5206ecb91256a0d1c06e85b91f02109c80785d9006609843fe801f088a400c0564f8188c248dc7c08662a54b48f47c28422a49f2e441b0924f0cc60d1c95245b3972216cc95a85b9068e48d2950c5b90be91c9e5c887268b674a842d952a588c2108a950cb9120fb16dc95745b3a56a16e482985b29f0b16e482945b38b662e4495a8347259645bc06e8409084e00cc80785c50bb209843fe8f9525424a923fec5b90ca61ff4309907d1f0a44aa807c5b901ba0224331836706d2039480785f8a49f0d8433187fd08c2176495c84268b672e449648409249e4ad42dc85b2a59716e493443478b720d1a964c40914c63c6c52c52b59722108c21280e3210e00cc30c92b50b7609841a852c7875a478a962c3ad07562c9a961c5550c1548d6299926901ba0224213909f003e03fc32980ad0c260d4491a834ca58318b432352bf874a132c8f152b38c16092495952bd899a4aee0f68f228e4f1c9c21152b98066098224fc3ad093d4ade0f69166a56b2e449348422a5670bc41a852b18c3218742c252af943249a42134b91a44616e441c4b8b97162e44558928317294ab625b8cc0a5574aac556483990721e462308790a5570bcc8bc8310a5530ba42fd52a786d213d46bbc6170cc12e267ca8d7717114a966bb899aa54712f48b952a1824e48e46658aca9f030d4c7c0529f83da4034558529d85d20e0a38dc71b0d254a6e27a861b0c3e3d7c2b252998ac2159c30e8f5ea52f2b1c93b89faa52b0ba46f5529385d60392948d12b251f0bac2fd4ae981422ba2946c31506221824301849f0ab21912945c1a306f1406e175901aa513069445652878c721972942cab124ee2e2a941c6351fb1125e24b8310a50318e493fc4db1ee949f62e285aea4f7015405a5279857e17ea3d6c62d0f5949de0f6900ca4eb12f47bf5185873246123adc75b0ebe1cec574527388fa127250bca1704c11d6e01780310eb549c602a80aea4df0bcc932526d9ef2292a935cccb158d415e2c99056a2a7454c507526988c217d2909d2130ac9499e1a98370a4cb07941875263848e35a684b82929aa7354c6b481691989498624884f4a4bf18647ad525d875a11fc24f525b8986496623f8feaa4af0e4c22e8420a4ab080c14647fd8ffa1982929c4830c1549460cc834ea49f17147ca524d9e4e282a1a3c34724970d443098652a4930b8c2fe5245834a24ca916c2db00f20902913c131006947660d29246a39b16742d08a3a90fb069443e51218b3a167c5af4ba1837a14ca1dec0ed07792e7e2648646971b134479348139916204a5bec13d09512bbe319860a868f0d1c9168aef0b65037601380dc95e318c43224aef815611842138031003e2ba60a1817c95cb00c452ec01f0285037606e842693270e6c2134971838a05ea2d9c6530c1a19721a3d22d248a47641a389712242475c7ac82490812) (ReplayFast.packedGroup 6 0x13e450c875b88be1082257c15d205e009c3ad8daf095d201e08e8178895f131c257475b8c5e430c3ad475f85e60b1496d475b804e246a257c4af1e4e2a02257cb89023a4ccc0bc801d0346493c1b9861f06a613e43af834e892f1d6c27b415d82ba125c53080272442292224bc02702ba125c52a902f148e29ac2408ac314e9125e817815d092e009c2578807105213347938a0a906b3c9c508483389fa149a414c4cd1009201e7498a3e8d43171432e44af804e454c5284497804e12169108a4a873f175c2fa415da05e0e7c0ae41eb892e1f420aec02702ba2e9c5bf8abd08fe0bcc3e887c917490576242815d097e07aa1d4c2230b1507ae242815d0d4212040b2833d16de211c42189fb1e662b1c80682f303d6079c18884af07511a8625f8bb282bb121424091e3093a0474091812910521a840ae8e9313c90576240883502ca0cf442687d110663cac1d08f3300fe13f4281933902ba18643588807232e1974330817902fa176c2ee83692141201e42c8806906720cc5b9484d890249aa41ac2f126711a86240802702ca0cf45b78847108627ec99b83a11e66063c99c815d05e20c3c35086b0905312142408acf05e6403496685370a8e182c31a8bc0890b009c5c38b951d262da21cfc39f090a36bc41448338a8e4bb2416c1d3262120a60138918890b009c9108b78873f40bc1cf9221090919c62a092b319b5121e2db91b6890b009c24284871d2619c240ac5b70acd19c66ed8ab0890f12140138ddb1539121601383d502ca154c19e882d105227a45c28b65081a2aac179863106220c3c0f581e70752181424284870b6a199c13786eb076e10da1d4cf330c163cac0c78543021e19c21cfd02f073e009c51983a9148e28f452a8ffd14c10ea61cf902f004e28cc1d4924d100a3ff47938a04900b3c9c50344d1a61e13b21d4c39f004e28cc7938a08873f40bc19e8165004e0e7c26883a9100a2d0c5b58811874a3d8a402c02702ca201498c8481067a12748f1812302520e941d08a9b102a20444ef8b5f1e663cac281815d0d62201e33681e7201920162408b75154e0bcc3e88b730f93151c96743a9899a0ea43e48f27099a2a3c1d290db09351f261d48481099a0cf48f18f27075e0e941d087c90f8e2a5c4dc849d1e563ccc091850302ba1ac479186a183ce19b21d4c4cd1e4e26ec5458f83154618f48e58aa508e2168c7908527075229fa268c4d116de2d348808b9d17662ec41d28f33244e17c627e916e89a34cec2678b49265a2c8459d89d5100a201c20682f30c6212048538311061e3ccc305810f0252079c0c785430ce10ea627e92fe873f009c97384d1156a2dfc59c8b95106627b441a8b6905e611ac2068433086a0ea41cf8311061e079c137884d021e1a8483f44d1a67a13445548b8d165913462f884d1151a2cd4179840d061e07942b385630b6e151c59b8da7170517c67938a8d137a11ac7c18527155e13f431e91cb25fe2acc54082c50be14cf654e8b8d16394b9e5b28b8715562cbc5bc8b850c62103432392e70c8919c60ae86b30ce14cee7938aa115223ff455b52e787de4b9a99cd24f003a4cca99bcb6f22022e747958bb2a66b4abc978533382f205f407f80b0a66308242b352ef8a9615249774b83966613445c14bb1958e2ec488091b117654cbe0a1931ca2032e742408b86946728cc51e8a6b09962952519ca33220213445174a339466133c525532d9556133c548532b99161d1a994cf0d1c76148c7885319a63212fc2638924a6334ca42619318a6532e1c2648b2ea64f00ac927531989822d3206ec0dd08792a0e1808a0f827225767af8322819b493c4ae8350804f009c81780cd205e4bf45418a0f091247d40ee84fd097a22b445a808f114d283e8178a83141e22b2986c63906c24bfc7bb84670a364b9606a92e4941f229c4558f1b081a22ca505ca0f1d26282a94cc13109513e1e211897188be11849434027804e0c0409c82070645009e94c84891a6e47d428b851903ba13e4272902f0842495c0198027249e1864986897106ce3e1c0725299a5322a0c99493191b124c9a994d321116d4c9e53a8a611d26291a992c5410b8e16c298ccd8914d5036e06f83691ee103361808139064212a440f8323066a122c246821103fa033406d9318a64711c42935321898e22b298fc06100ce100298ed313069a4c6e0cc8178a63302c40bf5315869a0d3c0438d76a61f13f492f5309810e0d3a97dc4671e794be606580d5038a453a977cd77249d4ad626488fea44f4be45ce4d77860e0c2401a4a83a61e2a0a4b8cf71069e034439d8970950735dc27e8a830c723c1c95a92fb25de12a409b813101b2117c23181d7244e0e7295ad02f150635dc30d930903420d8428d917301a6128c0e2817f016201542b14a83a56a40bc54151bd869e0d340438619261935de97e86251aee12a408e8131026e46f431c91bb250e4bec1b3931521c218828ded2991aee2a0e8de8a82a4bf497c97f51bd895204748de8310a62f0d841c251bd8c120bcc8de926a9aef185c97f8d7706d24ad48b984a326254ad695a861b08fa2a0c98b92cf24d54c5e9198a82a62705e40be80ff038949ae55e8aa7159e2b0e27f8f3295074c3c541926b095204748178ac2a6230aac1304ac389fa332c56152ef9e7a146c8a792e495872b0c55b901f1541)) (q (ReplayFast.packedGroup 6 0x13648b949efa3763d8c28d49e993d2292a4d7c0db13de281c52b82f125f226bc08e83111159295e31186390e764c742519172940f0c0409c931c93df188c31c882b0a76036c51f82f10602281c4f4830f03da27bc4e08481171927a64f492771555281e52b8a0d1496120480849b181124012415c4af0c46009c415848923ea34dc27c84fd0a2e14644d786391e0e04dc329873b1aee281c20d834f0b860d9c32d8835a51e0392415c82b061a26c441a482b81b620ac456503785e62e3423e8ba09a1f07b496f4b8d85e640425bcc1ed10952c46265932295d312fc92c4a87897e4b1a296c46f0a5929b619b864e949f07b469c4a3b8a76182a4e5c701048126c697c8a4f135f05e498980df03323dc239dd149249d036e25780db0e76188c32985b9004e26bc4d889cb113625040f6900d1195272e4e58895120211c45bc49cb939620ce2cf84710bd6171494384c51065272e44581ed1396167c7fe49cba01a22ea4d8c9af0e76188c32985b9004e26c458889cb24ee2a1a4d8c9af01b6009c4d888ee9453167c95b49b1911207b4187860705e615742cf8a7c935f036c39d86230ca616e401389af136222d250dcd0f0a5126c645788a31362220a4d7c9af060204e487f49af95d2036c39d86230ca616e40138a29143622a44d78a6d14762e3452f49af915e26c44d3859f135d26c67fe859f114926be4d889a71d2e26ba7fec2c5224e0d4c9688f769453036c31c833709be193a503c3070692281a513c2b71eed286e50d8a27144a287c8f78a289f9714ec2d84ae98e7618e43118fcb091247d469b84f921b213f428c841b1e0e4c4c6bb813915d13f2e06d88589f0713f48d380cc90570c044154f639eee119c8dd4ae997624c9c9278351069a0074012802f056a452c1b480e509122ba25d8c517083213da06dcaa50e764be48b984bd09b220d41848b7b01b6033498981c5028605d4069801f084e10fa5bdc835061203340d1861f09ea13f42944835906a493a587c0671f95296601984928e7712bc39d4921881a3e523afc1ed061d1cee013875f127e1d7c52c8aa51242009c4808b0f08d63a4c5bd89290e7612f487d4b7b96f6476c39d475f954a1d7c459889924ee23223afcaa51242009c5d8875f161e11ac1d38f63225e07b48b984bd0e7622427b1c46b22e612f439d88aa8ebf009c4908aa514b22ec44528f630ebe12248fa84f90a2e1084019924f05e24a2c4454f63951e49dc4e9475f8ebe2cb25d8cbb1161e11ac1d3840d0865343e27e903723752ec67498bb094b32a944908a5894732a5c4ed927714712ec64e78a8b24ee28b25c6c4cb15530eac8f14a59892a009c3af8a591252244495f890094b32aa4496890d14b222aa554c481161e0eb49154921895e2e344908aa5004e45cc26c875f1492279c5bd927715512e364908aa5004e12548b984bd0ebe24b452ec805121a24a452cd201148307b4448480594b24964520475f900a1d7c27a84f9249e145c28c8309084229749894ac383da4802490caa5004e2b0c8b984d912423a4c4854b878a762dce179848320212b0e8b984bd161e2b0c8f183ad127d2b0e587848115852c3e48888a7111a49dc45e4aa5866e092a51fd24f06a200bc51f4a738bfa08dc2004a5ba1120f4a51fc0330926452a510c3ad1d29281e7bb82b704c120ae7af83371e911d7e00e802f141503360bc817b00a6050a013c027140e296c0668a211495033652d882b140e009c51080cd25e6294c81792a30ebe28fa533c4c511f5296e51080cd254620ac257902f08fe26ac28c849d023a4c4a522c4c111fd28861809334941314a40d192d6935b0c047af92d5064526ae41c84f6905740bc97e8027140e20ac06689ab14ce295c5218a4b14d2120498689ad14460b1450449aba61a26ac52289b114e6289c23792c90b8a45cc94384bd106526ae31c8aa5148226ac52f8a2108de4b242e285c714b61f8e2a387e2954b3a4c4534a9d8b8a13f4943482b954a0c041089327004e2a7441592ef15012a769108a9c954b2a941808211264e081c01385630e9a4bba552ca9d0602081c6878322953b12bc5528301153a2c3a5a4c4670a352c3e5da89fb16922c3a504ca091e652a965b98aa512612de61628b78970b18f432f4b83866a092a5b9cb73004e2a944924b79a5920dc42e283531eed2dce5b9830104224c9c98f92ef25e12dce5528917257e24225b7c5c525912d96204843c96930b1493392049563103448b4aa586022a7619b90c09503081c2b14a7f9ebe0c7a108c13504220c8a505c143266528261b884fd06a646ea503d2af266a0bc4976485989be45ca426c6191ef9211e2068da690870b142f64835803a00bc99748058c3e1244927801d265d125e8918562890b079413c415d8b7a414a066c027205e05740668497090a291c52a8a6b14ee11bc85b873a890b009c0ae902f019a125c2428829099a20d43af88049053376c5044485804e121424bc4af092d1d7e237873a895f0d848de4497804e40bc0ae80cd255e12bc24b882910861d7c4238b028ebf40bc0ae92af004e033425784971052210c3af884788de12fc39dc52d0a4e068c27e817b105e1cec27b475f93ca1d7c5534843a59e2b42414c9ed16122e5c3af8ab4892f12bc817802702ba03344fd8b0f176a0b1496e8ac6819b16dc24b80cd0c3e) (ReplayFast.packedGroup 6 0x14ec8084017804e414c1a385c3002e0c0418480cc802f18647ba8309060226cc30c89c5002e282a4e2c52f0ca126ce00c8143103d0d1e4d980270602186493f834708fe27124d9c9e30c26009c83b830105e2187c4fc9281140628a44d984810a76478c1d58b8d137126ce4d991ef134d28a63af84810a762aa48088a049407280c50488c09407297c8f78a3093f3143c27a49e38c26009c83b83010c32278c44749e98b8e48c24f1cf7509b622a44f38a2913c5279e93b8a8c93c749dc55949c589360eac51c49b5a4b2245a4d7c025249d214631d927e8a1b4c9c013924f1eda009407284190a1a13da427c3690699208e1d58b2a900b0d9c2ec865e8ce3144c33140dd81ba0b0c402860d0c72194c2e1884f090626d431c863d0c5626bc33892c71046127408e89e9004e4c9c1908323046a17ec32a90d28ce32da45c9840d0ce1213e31c860d109e49645bf480581ba20144fc8851136b27b496389e490a3201406e89f9090626bc29d8851061a26d496389e8936b120c5c68ab4935f2e547f58b7490a3201406e89f9058626bc9638851148d26be52a88518c5228fa402c0dd058620145908b7e900b0b0c402885113ce49644f14851957607b418680270a7645cc2af84db11fa29741d38b62900b0b0c552880514911946869865c81bb0b0c21480dd0ca218344278483095e18e43158851140627144d5c53b23bd214631c860d20ee18f401389ab0699194606e89f9113a07b41618027069a493c1a88f6d147e0da40128249222e194413b851301161974230844081bb21444d789b5095e03724dac60d0c7218f483b8a75136a29c44228a7681bb21444d789f914aa26d42418a2b093a047406e8a77058a0d34970817893f30b0c3118a3e93e3197429985db219926be01389af03720d841998384935f27c44d749ab86a6196486489aa93e318f431c80270c5241dc7af834d06460d4c32c811d0a66068c4d5915113d926ae1b989ab163526be31482c3147d26ae58c8845162d2146161885114c2188c429c639147d214621482c30c5228fc427c6390c7a2e9c4d589f1174a21162c885c70bd920e61b39303069520a6299851301c90b0e01393270a1e0d3492792a709ee0d9c01288391eda2ec40724027908a26bc42280db004e0b0c5de84c7004e036c42282c3177a3c9c564435d85e62af479342c3a46612bc4278027108a036c4ff882914de0b0c30c8ba310aa120c1ae930a909f211406d802713fe20a41618ba314de120c1ae834c8587009c42280db14de0b0c244885305e24672414c84501b6009c18082c302720c8c428885510512116422861f0586213c25e81dc909f27e4422830114d62b144274347868e294255ec4bd1543456c2534a6ba466213e42789f9908a0b0c4fbc2f10c3e4672427c84506022af2422c845109e27e401389f694af186c24592ea93f3213c44982c310a6295c4228a6b05860c3442786270c5e191493b85930b3a2b044fc848322de41dc27e8f331541295e422884f14ad2b2e2a691f294d7213c06d92971089283e2dc843c8753153c1d44845941e21149908a6a941f283c422884f14d62a1e261891a94d73624422c84f01b629ac42780db058604e41918845264e20a2527c11d0955213e919884e935b07b44d646a189fa1a824d6d19b0629213e06d884f135a2af41a88249150e14ec52781ed16e62712543ca031a1e2b3a527cabd09ce0b0c31380db0a76459c2d88a4f201a2712527ca4f04e6182417985e524d641dc5434abd81b622da4d6c2c301b6213c42989f1174e29840f68abd0a7640da429c34d0c4e12248fa86590e75213e50782c2905308140fa85459e4a12a2282c1f5040a00d206ec5b901ba10f427e840909d90cc62dc8444858720a40138331058648845c043318586009c4148daf0a0908561988371042a4662282cddb15590b0e41480db004e2e3c257802701b626b45378bad13fe0b0c5de435d96260d4c565912705e62efc3e88bb922de29a427e85b91e662dc2161cb1310a6213c56584bf08fe440c5c6811d0252048c2a1854502f219b40d183730a520de41ad835d0a0a0b0c34949ad804e036c4d68bac958f3f942394649899a3c8c8f185590c912a1e53b927715a127a65239277154d17b68b385ed04d63f2a4d5cba920ee2daa36dc2970db520a625789ab105227a49108a86958b3c9c5064a8781b62ecc5358ac7141311fc29d8b8c905320a46d7882913562a1c25f80db158a28249424b7b823a13fc96c8528958b298485b8a0989fe2822543c829097e26ac5bd4a698ba217d2414c9ab01b629a44148a8703da376c4de4a87898e3c8a534c9ed14aa07b48068ab4935729a491089ab01b624ea534c91b135726ac31480db14d241dc562922112622a1c48b4b21a4b22daa562c9ab01b6249426383010c5242c451f4a6994d2036c1809205263a0d4c08e916311ee253455bd127113929a6902835311d2223c893892293570c047af8f49249e00941a88f69240a0da43148a690ca616e44d585170cb6445c3c782eb048129a6314802714d22aae2e1865294d30c047af924f004a0d447b4920506d22ec488b80a102f6040c083824094970eb41d58b2893f3292c4fc482b875a0eac59040db9056036c4d7c027126520ae41580db126d20ae415930d135d295e93b8ab694972b1493b8a68940f)))) (q (q (q (ReplayFast.packedGroup 6 0x119c3305285856e099a6e7cdef0cc135861d3855a9abf135c7ba4d578b3a3a5266cccd902d6059c6764cd999b205b46e74d4b9a9632e269fcd3f195935266a481691abd352e6b081691a9534fe69f81691aad35466b38cc302d235426ebc16d02d6375a3bfc77f0f3e09bc67451c1808609c48e0905e95a31034568526b805e04f2926c11102bd31c62748c70991f323c2748c88a46306147e75065807241927fdcffb058d48ae19a8f3aa44f0e4422883c0a3e7024c44e51df833e3ee28edc6e50e593ec60e6826b1f613f9e0c28fe7029946f614b82ca93431bcc346497d92fa167c4d0505981f241628d3c04f0285468e08181c4a3373ee40a980cf003601e28a3c45d07260f4a369c56f231a1b4c38e85a6a14b42941e0800d00263e4a1cdc39b0ac53a8e7519146a33316ec14651978ba216128b8c44908e9458e19b8207109a0c7a8a9c5d506d50e6e30d84f509f20e6c3ad5149885617aa889cf2503b9418612490609317130c4c55101a2e612f450d50ff849209bc56850198ae615bc7664f8d84b6009a381c39108a2017c041818b0d321a443818fc50d0a104c7f481570135322e07d90188eaf01647c6474781f60b2423a870f0dcd1ce621591ec8aaf322c3a391a30e7e43fc25e863719161ce43a382f309b21d3423f830f0936182c0f285370aae158c3ab50ff897a36243b450db81e601aa86cc5bf1bc942ae30c8617215613d2867c6f9004d3f3e07881a71f9e01aa864c4bd1b11430e889806aa183189c31084a30645110e0558442a16316fc90850a78b7a15927a0c1a11e81417e076905e961b16fc58643bd80be0ef210ec29904393eb602d8fac8fc718ec3f1507f87da00fc0355037a5720de2168c2e105a20392802c54d07953db631c865d057a46ea783c04f00f13a2631e85dd0cbd393e11285869c9714542994e47837637ba1bac2c506e9390e2eb90ce9c830e0c71fc2b1227937be1b2836301c9376e0dd83869b5f143c2994d7f8a8e35fa687c08909f127de04280cb01aa27da2eac2d70baa17ea683c0fd016133e62a4856098d312f429a4bc38d5e19e25d9c57f0c412eb60dc817e974f09341394b8184d60dc25b1c48b09512c86043835095a333ec725826d1c852b3e2db85648e633a243988e3e959333e47458d0704e23902562c1a106992af60228dee9577074c1324aa9849a42f2546c2b504cd2a0e24884f50eb613e253dc4c7256929de08d862094eb0f7c1fc8c6894e3159430e85490a960c8c537c12f006927ee18183050069132e4ef89fb099627b2536c2bb044d291e523931294cf04e4192475f8ebe23da530cf25006a04c42534a5f897e299a528c115022e1882523c19b02f128a617a82f314f527de0e28176902711ac40949f1a19a0394429c09f02f5204e1d284cb1ddd1d7e26188e88587123c21041b1802e12f45358017097a009c16185350a62009c83b86130362204a161c0170586009c25e875e85870b0c429801693c700a44d949af8986223a429c4c30c5e45c449144c98986132459a48298986132447d48138a2606dc4f8475fa1f62942161c2c3113a0b0c0138017097a4a04409888f135e20a2161c2c3002e214c01384bd0a6214d497285130a1e06dc4f882f10ebe278a4f8c34d249e291c1a84853a546005a414c82913e111a623489249027130444542c3804e005c25e8535002e12f4161863914d90b0e0d182c288d3130448442c3913a2a0c234862906020b0c429446991ee47844a640179b1211a400b8a2913ee009c53584d509ae204c52f4a2988d229ac013801714522982535cf73004d298626b88b694bf06e41b0884f0a660e1c1a5851305ce1a3a234cd8908d129760d1853494a30774255848b0a6a14c40ba8f45087d291e0129116942706c429949c581a20abc15c8a4888d311a400b89c5135e27c60139327069627c415b865f0c2e07724f8ca130d15271600b8469105226be30f81dc90530d9c0139327135e1a2e29885350a264332234c82908d21864183880504c20d3c23486191052009c00b84d509ae204c345881f138a05e2345c46906d20c1c01388290c322014130861f13f2187400b862720ee28a426b833b09aa204c329833d026e084c34585130a5e108c8a78d77073a280c1e8468b82ca45bc328865d044e02143d587c30be607b43454469869a005c4148a29004e135426b8813109e11a429985130cb64a42345ce3d1c8e33dc71f8e4f039e0114345446986ce4c9c01389c50a5e433431e8657249e3e042348033079d20a600b802709ae135440986270ca6170c4f886191052197c2e2894b25ea3f2a51cca770b3e28f2414ca3f0c3e27e430c836706d23db451c914f105128e62978a391362197251fc61f095128e60ba843e936311844d849f1804e005c26b8a2906761354409834d264e009c31386530b8613541b38a47147206dc29782ef149227c41238a3f23d527c629784d51e9a12a400e861713e2089a524c24500a208fa523c0270c4e0d9c26a84a30e76196429981b71f920bbc7af8246947f18f44f84a39909e05fc29980a10a2644aa515c595178528a65418016942700941304a0b8666437a501d16f0ba2129428985fb06ce4a4a00bcd89002d208e282831e81bb0eb4411401781ba005c18082f10c3e009c4fc89e3061e07b444e49e394c229d45098483068f) (ReplayFast.packedGroup 6 0x11441c8832d0faa1f6c2cf821e800b15a45f18bfd000a316c608833f0e8500162b48be317fa035401481510196021400c8ea10f96214481a81c5028605dc69a8be917d62fb45e68bf1031600123e5c80f0fc21f2c3fa85e906aa31ea002c16900092ff602f808900f6021c6078c53189e312c2288391031a0a6c3498fc107820f7c62a4be7894a2f9c12583370e792f9e42a88610f86481466388630b3e15a440192050fe6017c044808500f6021c3ee915506aa2f7463c8c15180a313c22883910222093412983c10f561bdc0ff866b008630b242fc85f049621840448087189a31ac5f385ab18e92f9e42f808918d6304c125865b05fe31c441f4be5810e43c242fc25517ca217c1b0838090bf188c31e80d701aa0214014808718622f9c1b5885f045608bc145815117fa196c91f861b0c3a1cea5fecc57039a30cc25b8bfc98af021c60084b718ad30c642f822f17c702146188bdb01f62f8a618c0ed01de318242fc63d10bd302e042808717b203bc62a4be797ce0e44228805f01aa021401480871816303c5ec8c310cb6162462c822b185208bc02181511896300414e91e69863021c60580d50052315c0a884b71801302e31e8c0b10bf162c30e8c308f531ea442f824d0fe130c606b80d5010e0d441b54c0b810a021c115822f0516302c5ed8c2b04de1cda605c0850e6e09b41358bd497cf0224042808717c2314c5f38c0b045630c4117826f05161cda605c0870112314c60d856900f631042c4829f039e196c8378c9697cf02240428be101de32525f2c25510aa218429d8be70b8a1744431859f0b5e21845f3865b05fe20fc2b4808508a20e441e086f70df61a147cb8c651f7a103460584e917ca311c115822f1866417c6314c0b810a30345e8822b045e302c82f8c1098cb02240438c0f18ae13a48884be7810a021c2c4822b045e0a2c3d58c8f17ce16ac61acbd9185209c46254be797ce31941388c34991f0224042808717c243fc6294255a61609546478c930cb63f1263bc33f18ed323e60c8089191d444627b883e9f8b30640438c51004200b400c8c77262a0cfc3f94c93810e31440448c89192616ac4304c2f811202146a0883f081a110441242558c763df431d808718a20214904833704aa08bc1158c5d051630bc135873684ab15a460c808718a2035c06a8019005630fc2c581cf1f7a18743658fc5222230bc109826906a209548e25111810e31440e78c19010a2f7c06b80d504de444412a833d23894c2e3ae87590b2a10043a44c8f89ee323c41f5303806600c418553018b76414a8e9d1d3214d49e631e9278a5eb123c27c420f8b7e083a979c291020202ba0fdc54b03f6429a17cc1ff0519047e17c811f06214bc649d846f122d4bbe0818050a5db227c45f812710d14b9e1b092e599ae0232970c607061d4b7e14c8694a5bb113485a52db81ea41fa96cc02d07a54b5e31186270c522ce451e812713014b56483859d12014b462cb8940a59f22dc0f68942a58f16444a151498bb217da7b2cd0f0a353c8673d8db3065a3afa720c333253920d61b08f6323763ddc720931689a3171c8a48da6890b121449984d1127220d4790893a906b188c41a865287330e6427984269a73294401a48359eca20d425e8d39049624ea41ac485126620d42e08893097a4b1c45681ed201a230a963cd39066e24ea7b2d1731276121449984d112723c862ce92d09a73121449984d1217e24e241ac4851266243c41a891b075a11fc49b84d1127212144998d5709364a8c49d4835906a1224493890f090a24cc31e89370a7610342d785c50cba2e4627e901e906b07742688485126620d4487893909b223fc1d3859f08da3bca41ac48509a2077425e8939126642fc49d460f80a602d2268ca690b761344307861d0c3612948b781a10ba218f495485d50e760daa268c4a522de06842e88485126618f4268893b22e648fc53484bd08c616e428d890f24ae20d41e5864b24b2246a41ac39509f11346242893314d216e44878937106a23fc2d084d0906b12948b781a10ba218f43aa87530b0a161c1e382b9106913465c888fe890b4b8c2a387530eaa121449d88c309a2350c48d44d18ac607dc1048f271e4a12f47b244859a7213448e58939121e151c8b987e3206a12f42e2891b08fe17bc86c8893093610c424285629a73472c49c890f0a8e23fc23692cd112634e42d1893b0fc648242e292c911d934e62a392cd1126243c8e5893911fe11b469c893b24123c844764d39921e472c49c88ff08da18fc27288ff258e3c32268c90f239624e42a392cf11da18f4326893b09a2249c46186310c8e12f4261891b09123d92268c547239624e496788ed259a224c96a85631502079445689371a7210d413b85e7049a16bc46c860509a134e6049826d10ee16d43038d388407080c2df8292a5ab103449b52d195e2230a967c2c511264b3610185bf0ac938fe2338e3ea58f0f5453d52bf867608fa4f4c59913d14ae602c805b00be301a8dec0f30bd246f20d5c52303554ad61a883190612050a7fdcffb1fed341e0868185260114f60268d06874709c400980090d961a1433a905f03e214f41d1855aa56716f42b352af822e13d2667c16d02ce333a75ecebd0ae239b294bc41b073942962b890a4843f15c4152821ea52709bc217888ca52303a4035528b8bbe)) (q (ReplayFast.packedGroup 6 0x1e6c06d87a51a6e070c0a2876f0f2606940938ce91ac616ac6a945a584aa008600c8021011200b40438351262a187c32d84fb0ea10956134832b01aa032c06d81c304a913ae137826d1ad909565f2863b011202140148019010e0d4430e8587049645cc3f1822b09b204f469a843f04a90cae00280d9005a0cac1e5885107a50cae399832b1a6620944308d41107e2e448b743818b7629a2195c733000a0354014886102a20cac36b87871a8220fc2758353261202342d2838089d71b5c3c387dd09d60d843f9815720a91696617840d0e9d0e0604487f30702055c6fb44eba6121fcc1c08df48657218440187dd0c6e218c010802d003218f46a0883f09061c0c32f858106560d5498a87f28657218c40180d70196022404385a50f560bbc1628db11d1637cc7548e6b065616b427545a5a6121fcc17d85a50f86335451d88548e07200c3ee80d701aa0d4c1b58be50f861c0c1b889ab057e1f2c42a474f8b822092399c00501b24b6238dc2df04051b6e5f28cc6800b0014552876c8db30cdc0b745a5810a021c1b88fcd057e07941454203810a021c6e64005800a1db4101914f1f12035406585a503891ace1f391be8b4b00a431c8d5f1365080e7c480d5019606f400c8029027a169469a808522e6136439a82030e9116968b98019005204f40428735081e0f9c3a484d909b61d3c8818754890f45ac69e421599ca371c0b58d5484070f9c207412588a20492048c24d0fce10343f2407b82d6339a002c00500f602442a392cd0406085406b80cb05de121c1148be8842b0d8498442038a8e080c966808c8407151c06b80d506d64b3406b80cb094a0bba048c0050c4a032c06b809100f6080c73282ee840701ec5f3877e812300142df807b01b2035c06a8085010e482c96682df0c3a18542ef835106d6197a03dc00501220854101807b06c2080c5f280870b4a092c11c83510c3a158a2d2c0d70056089c3ee87c324de4afa207cdd11a9501ee00287cb012208541018733067a035c015822701aa022403d8029010e05445f186b30f421b642078c5d18be312c6088c391806114414f81cf03163e4a207d2b9000a154c044807b010e0b0413682c5081e303c6298c010b4a062c228871a8db30224042807b010e2f645f08bdf17a22f6c5eb8bcf039e11440c591908d67021436c86b317be15c45eb46d998ba15c461c46b3a572036406b808900f6021c207856d0ae230dc6208c0d17fe3124136829708a2062c2ef85e11f1d103e95c8089010e32246288c19187e301c14f81cf04da062c08887a51fd21b6c36c840f0d66058a101c08504062b22399c0d700560854113809117ca0d843e287af05e6499412042158122001410a8be90f962b243c58ac906c2200c3c6824b04561cca3c5c08704660d44426836110050856002854701220d4c31e85850b1617443e582150466092c4318703a24e1eaa10ac0050122035c06a836d0a8e18f42c285d10b161f2c1b58be506a6021c381824b04560d4417887330f1618dc10a4733810a021c61a873317aa09ac5ed473384da09bc6154703810a021c3ee87c310c61eac1628c4b17b609bc8064091800a0224042807b010e217c42d8beb0e661f744308803261245543f98bf906aa30546278bdd18f2316c6028251049a094c07684510722062c088870301923e8420686b30122057a5f5c00510b618e41258bf10a8e162c1158bea97e33ddc06c80d717e12fe60438c5118ee30625f8d0f70bbd2fae06b802b04824a6c113485b81b2035c42d824b1eee08e45f585b72536177a5f6c2330b152fae11c856690bf0214043930919fe023242dc8610fba035c010802d0032021c015877f10061f2c3d5885b044e08b42438863262a0b143f98355049a3a2a42dc77f0fba217c42d8be98a8e18f42c5485f9006021c42f8355069e1fca3e5c085010e33fa3bfc21f0f9500163bf800490bf02140438ebd0472217a3bfc77f0ed92f9e1b082db01192b2606b80d5011a0daa42fc28b15921eaa407c619240d1dfe06a80cb011202140148019010e18e48b9824b00f2193411d8239066e49fc26c828b2346469c21f81771a6a09563bf82550e951dfe0428177011235c46cc85590efe32ea12ac085225209523fac26b19611f6e6558559196d09560448085087e021c6b98d83197a4a4c6cd4005800a095406b802b044e022404387f5101e31043ed8c490ada215a3fac7f5101f15c43ae47f58052035406b802b044e1fd40a88bfe8feb035c015822701123104228808517ae30340438c3700be036406a807b0222062c25b8c470cb630f4150833f096631143fa851b09ce058c35980c901de310a3fac52f1886308407781691f451f6e61b85ab18911f560b481a88f974c24857808c800b15a412a808710be12945f3800510aa2184431859f0faa1f2c857834f01191f2e3e588548fab218442a8569043e1f2e40193090fe6017c044808500f6021c3ee915506aa2f7463c8c15180a313c22883910222094c1e086f70cd60114021912e843f021c10f4005810e092c002821f869e0e02002c24b094a021c1a780d5005205441868569011201ec0438005045e08d43a1821f181e314c6278c0b186e30a40c6845103960a947c9421f8112021410f8bdd18f230546028c3d185a0e44088829f039e010c751421f81120cfc6068c1b17f2) (ReplayFast.packedGroup 6 0x160028085040604841bb85ad0122035c0b887b70f821efc2bb859702ee1ef43b8854719d24b34126878882e302442d68377040600140b885770e6620f42cb929b107505c62d68091040e0c8c30f8d0f0ea1035e0488203093e2f943f3914f0db61dd438d87de8123080c014801909ce024406b914f0279024604885ad06ee00145f287f10b2e1c0c3f6409189ce05c404880d7840602140bb837702420bbc1864091840602140b881770b5a335436d80910f061dbc3bb91c90ee5024606b81710db6035419e85ad0406335400283770b4a165c1958d7f06d616f42738ce9043e33ac3a2809106aa1f62195c08502ee1e0442b8d590f4105c61bb8203010a05c4195817b0f090cae0b885ad0242080c0028085005200642cb873106551cce10385ac8e630214398817b0ee11cc609c87810e07081c94d4171823a16b4014801902ca055c09e8cd50fa605c43a580930e6d16b61bb85ac8b4b02140bb87850f5233a21bbc203229e0ddc24fc1210e790dde10183770aee2f9436d849f0e06169238dc20317ca1b6c381c7430aee035c06a836b19d60d543a045a586ee34dc3bd92210009127e36d877719d22f943ef85a5093e0934400449f94161e321bbcd3306ee127c5f285a50e6e1d2c3ac87510ec245643a145a5810a021c2dd8d46893f34cc09082030052006424f43779a660484101802900320ddc24fc13d06190dde6998cd50ea21cd439b8be506ee45b43a1437797ca1d2c0448085010e024c6858cd1081a055c3f7409197ca024438d430d8f6e1dc43d987bf081a087a090c121061a080c044802900320ddc69b849f02ca04f410f8a0f0ea21d2c2068760843f02240428cf1043e374c0b68cdc893f080c8a7873486f3135429a4377861a0064014814306ee080c04281771a6a00143ac831105e64a343e743778406048418680190052050c04281771a6a16dc18a81e50acd087e044808519e23532090c203000a0ddc090830d003200a40a1808502ee34d45c44121800a1d942d185970b5a087c69b830d0052006409e87510ec21d243ae92e306fe1d2c090901e86ef001431f91ff061a00a400c821f027a12f4255421fa29e080e1018765043e00142ce87d30eb10bbe00287c10b3a165c3dd92e30f79087e10182ef0b4a068c0028089010a00a400c849f043e1f043db87b30b3a168c2cb87bb0f621ef42a387bf259a10343c48377037204f43b8837f012634d465d43778f5e0b141bb421f81aa032c10f81bd22be080c10f85a503461d143b287510e961d84206831106f2181c2f285ae843f127c0dc8703043e006401482ef027a080c0028d3506fe1d942d1874886ff1354255421f803200a4177849f037204f42d28089010e087c6a28d7d1b221cc41bf834f1b1e0cfc3f387e5081a1fba398c085196602246c880871afa361c3e5826d0f4a1e5c38dc40d11191c0e10185ad8eca340c002449f800a127c68182030ec9127e06a80cb038a127c04285bf2415127e06a80cb037e009c06a80cb011a0712101c0d50196080c0e281bf19ae023466b802686ef0de43d7420385de127c1018d3301aa032c0de92fd004216b415f85a5034600640439333023a0ddc1a787030e621c6c3c447318112021c1bc87fb0ffe1e343ef880103da45721bbc49f06a6080c15f81a306ee1d122d6c085010e41d2010c01900560082101d2fd05de006401585ad0406084a2d6c49f05de001431f833b0b591c6e002871b0f5e1eec1b9859306a612943de471b86220bd418a81ed0fd51c0e3d98fdf0fc916b669992fd093e16b408e82ef0b4a068c2fd85c50e06021c042828b01121fec3ff87f910021e343d781ed15a11c0e38187bb0f7e1edc49087b28e07021c042828b0e061e943cb888d12421e7a381c7310e0609ac1378d108e0740dc67b45ad81aa032c24f881f0379127e97e82ef019600a400c808700560db466b81b9042604f417492e5067a2c84984861f06fa091c03c849f1a6a1354253449f9b2635bc6c38d7d01f63ec2177c2ef25fa169406a80cb0db606f440f813905de34cc2d68759093e209c40c88310e3645643c9449f8b4a1b6c06a80cb037a207c08e82ef1a661d443a58481093d0bbe00282ef0eb216743b242ef8db61d142d286db019616b466a80d705de0224042905b0112021c39b87650ec21d443a582c5049a103474745ad97ca1d0a2d2c0d5019616946a081be843f0df410f45a59a8203540148d370196071436d89b28aef34dc042802900320cae0bd813e800b00143b6425597ca0232010c2df0425001600280d9005a0f4c00280d9005a00841e540db87f20fcc6cd4021a4121b6481a802106561d1406a80cb038a00640148143010a05dc69a85a50e860bd43dc8771034a33a41a08d3a8043001431d8623065600b40148be50042139c06d82550aee40c426c84930c420bc42d2c73d01aa032c0e28085003200a40a181771a6a0c4206dc02109ce2f94002863b0c460cac0448085005a00a406d857720621364249843f0c420bc43a5873726120d4c32985bf01aa032c0e28085003200a40a181771a6a021c2d28371057e0a2c0f283110f7e1ed490087ba8b4b0c443d740db81aa0364195802109ce146c94340218c760cac04280870b4a008406d83510c3a092c2c3822f04560a2a06dcbe501aa032c0448085005200643c487970f1a))) (q (q (ReplayFast.packedGroup 6 0x9465681810d4632a407c84b71982068465a8ca7222a0a94196807f1f591b4e1ea8cc3207a32da351c19b255917967ce80708a13452c133445b804a32b40c0819f034232941adcf9f19690b1e8a38cba804b1d1401282a381ee03cc034cca9039e2f32012c0df196608cc1158bcd19561eec33f86e5004a32d40348ca5032e32a49019029195e09a48c14069996608cc0128cb505362f343dd867f0dca0a8c660867b00b208ac655845b0d5a1a8c03485e5198a32a41ad82c7096e09ac65c8f29195d00960ce87bd194a32e40348cc5004a21021adc181032e06643698ca5194e445465a835b06aa01fc0b185090d251ef60ce81a1255a329222dc6770f76116a165c29d05951eee6618745213232da369c1970da51ee60ce86d38da63292154c3f901ea11343ab42a38342066c1544069854606640348ca888b702545e642a3812a1d8415142a98bca32a2151cbcd196a0aa42f28ca90336329c660845b0f7200f46558229054603cc65847b98336330422d82a900b606047d480f30e8b169c6584069812a0684660845b194e06045e680f10f7201a466145e58b4e1792369cfa7194d179606f8cb1179a32d41b7829b01e21d146558ffb04d209ac8c18cae8b4f08bc65942cb8bca0b2a151c07f03021b4c7fa406981be2f3405c82a3053a32bc65881d9045232ac01e80690cfe1c541138569196e1f6c1f987370b4d1ee603f87b79fea1ed601f8cb68f571c8400391ce8ef703d43ab402583b232bc0e88cab005600943d5858105921dec65c47ab80661dfc3c6c7af19711e0e2c0877f88ca0f4a369c03d0f3d173623781ad06b60dc222bc10720410ace224838f0829073e0068095846632ca006ccc3020632b4369800d197e115c65c83fd05663d340288caf003e00dc65587db039e025222bc00d197e1e346608cb70da632b46618005020615c41ec838d08ae0f0437d8fc11f2e1c247de8caf056e1734652902108c232f465d877f196203ec370c5e905dd17360068cbf0f1a4ab2006ccbd0da6330c002810300c2003465c8465056632bc2e680e52042066c65284b1198117363698cad19860ac465880fb0bd21d640e7829f196e32ac3ed804b04d6173437081f0812b02542b48fbd0d9619d465981f104761fd2369ccc3195a331465b87ab0f0632fc1f787590da51e0e66287ab196e330c65687830da60fac65e47839986040c02883fd197a1e0c65c47ab998617943c046d399561f6c36947a987e632da3c5c38f0e710ace232810300c2021c15b80e52042066c6528cc1096232fc1fe8f4d003e4ba2040c2b3195e02041568cb10576331402d829501f6113c2f38cd28eeb179c91d42c98102160465c805f1986039c06980cf01a2032c1648bcd02061e5c65e8ca91962112c2f4829704d61e2c7c742c98b0232e466180e7007a0f9c03586770cfe1dd43728cb1052e09ac16485e919791dd665e87750896113c65c858119891dd60838ca901ce033c0408bc70eea32e43d482a1054632d466285790afe1eac3d9cca50f5f12dc32d8cc08f57054408c8a768f5301643c587208eeb32f401e8cc307f21dd42b481e50cee19fc7d287150f5232b42c08cc519860fe42f187db0b4d1ea60e6829f0d291e9622690008f4301c45e6479f996608ac655479b8eb232aa3cbc061020a03923c9c08105421a4a3c6c0610206066c2978cb723461e3465c8cbd071a112c1eb8cc3000a1e0c23380e5052a0adc15d8caf1f7e32b23c6c3fd20ce4824272478b8306329a3c4c57119851e1e0c78ca68f0b113c662477ba0e64ab23bac0f500d5003600281030eea0184225805f0ef60034009839119761e0c23087850ae232b415d80e50302066c0cc8cc1196a147c8f487808f0b040c030844b096612b46528cc1032e3edc71f9073194e0aec6588cb5031a32b407d91908ef71dec3c1ccc500121e023bdc1030eea112c3bd83c10ae212cc2568cad194a330415d819708ce3eda3bdc00502061dd4030844b0df63f047cb87090f061dfc658877b08f11e0e7e087090eea112c2338cc10a3e11e43c0ccb10eff08ec659447981f617a423c477b8a3e33040cd80e5052a0adc15d8caf195a073c3bcc5710d291dde0048cc28eeb0f5c65b46dd856e118480a842100661be413045cd84d60b2212bc2a304ae1b742e6439988be0e623b9c34923f51dc604091c68edf00146614765889e32f23aec5e50ade1d743b0c07f194d1d7614c805d1f263e3c0e481cf04d248d46574759847232ca3aac00300161de23a7c083089201b2391c4491e8e32ea36fc42924ad1b463688ca4845b054465240098ada0f7c14e85e7089600241e086fb0e2e173a004c5e7053a15b422580090e46173a004c0130012179c14e80fb0dbe0b24134856d07be19ec7e8806b0d2a2f34656822d195609ac7b48cae8dbf15b414e85e708961b7c38f85ce8e8b08ac6594741889632f239bc5e319790be62dd82df05f11cd68f582468e67223c432812711051cc62c084650576206c1e94729a252366a38dc71b1b3e10bc65e471b886210ac65d45ad81ea410417745a5a3f22ee21eec44b0a4a0f7423c449f8a26421a1bbc17502890cae0748728828b014c0a2430d88560bbc2d587070dfe1052177c42b22e1087e010829084073f9423a417187c20f5c643412185d2091a06bc139103d024630d8617232d) (ReplayFast.packedGroup 6 0x169c65885e90b59004e7d286f52316004c8874023994a06443684007994e01b46628023195a0b24652818b00fe001c65c80b902160b4c65e844b096e3eb405d8cc0817b0b2425b8ca480db0b4c0038cb908b2008c65682c9194a062c03f805b01721a5c7cb806d196215e48c587ab179901b61648ca5004632b46598007197211640c580b900fe016c34b8f970ae608d48c68caa804700bc011806d054632c4038c2ad044d01b6011806d059232940c5807f000e32e405c8071198a32cc1198cc3179a15b41974071804600bc536406d800e32e4017845914da3312011ccc3000e32e43a082d30ad20b24652818b00fe001c65c80b9196608cc1978bcc800f0b24652805b017a01c40038cad194e062c05c807f1986160466282250b0615a40118029001a1cdc32e85cf08c61ba407280e70d31001e1648ca50d6e0b246528007065a32d405c80710ad202f40d6800d196601b4658837b06d632f40348771195e329c03f8f9303961dcc655406d829a2f3405e80710ad202e401882a3043211941e583d50eaa01b210cc2a3017a0b246528007065a32d42858cc4835b0abc15a8cb1195e0a8c3b8414d812a01c405e82c9194a073c6548185197a01a42b48cb3047608e46588cab0ec246ca04ac095195902f600382c9194a32f4227844d198a330405e8cad01770cb432d8cb480e300c41e98cbd00d20b24652805b088e118c66081930172117465d80830e4219dc01884b1079e32fc1fe8cb720fe2f32003c2c9194a016c05c8031000e111c231845d08ca330465d8cbd198a064c04180690d321c3c03883cf07aa32dc66185e305dd01c6003846319820b246528447032632f403480b908ba32ec041805b0d2e1c5c2328cc50ad2330c2f185ce800f00c41e583d5029a3d2c33e81ad179a001c65680bb19620a8c03840bd889e02f205dc2210eca02f2003c1ad179a05347a5867d0d523e5c1ea80b90436001c65880bb044106b60a686ab0e1e0f540e783fd195232f465b8cbf0a4a08642f28cb1044206b43c2400787aa02e4003806a8437436c003c007043505361648ca5029a1ade0c58ca6829b0b24652810b029908861648ca502161adc15882ad055e0aac6628cad196a32bc661856f04423e5c35490948d6f0b2465280b90216008c014800d01ca1e5c0738107197a2f346548185029a3eb47a580030cfa009403546578b4e32b205ec0bd198915e6151857323661e6a285c75d19850b8665d8569228d0b4e0348cbc859300347dc42c78af6160c31040bd80621e0a05cc0b9017a331414e8744817b02e414a802f044e176c05c8295004600a4017800d01ca02f41338caf052e32c416382c90f3d0b1e17585de817b00a414a8023017200c400d802f178e35dc05e8227018315e45d940bd806200a4011801b1aee02e414a802f02363294113858119721ebc1a640b981720a5408580310036008c014802f001a32b415382a505320a7c6628cb5196232bc65e80bd1bda1e5c6548bcd01820cf46bb8ca704c247ec1698cab0cb6177c01e8cc10cae148c1638491084e32ec7fb8bc31c310b1e2b480c701722f1c310908d1972330c1f08d5d216a32ec214917c818332b414c8cb1001a00a414a80bd054a32d401180e5053e32bc0178f6b05c20daa05eccad054e33142308cbb08ca32e41c88467198232f414f8caf053232c406380c3018202f414a810b005e0984133827b067a32ac65381cb09d2386435886b70cda1c6401e850b179a148c16346a383121e922f2c45b197212cc65284ad23be330222dc3d50a4a01a466185e90dbe11ea10cc06919761c6c2248472835b119400682b10ede1e5a07bc299039e32a407b8465030a01741fe81ad0ad20f3487c9067071632ec6608cb7228a44a437591ed198506b614c81cb0d2a1b2c36284651e8e0f2c65d8cb707161ce4661419f81e201aa064ccc320c60e4c65b8cbd087e1c6c1f588f8801b067c5e6800d07aa1a8c0648cb8833f003465e802587da32da006ccbd00d200342268cc1004a116c5e64025997a00342248cbb0d4632e40128cbf033b0ff47a34025804a32b465e800d089a33040d08cb5033e3294196819b1952445403485250f6a3f9a006c00d196a06740d08ca5198206b42588cbe835b17945e686a319720ff4064c0e1019e1eea006ccbd00d208642f28bcd0ec200346548025195a01740c082a501921afc3698ca5033e330429187b503591ef61fe87bb87961ee600f80788f6b0dbc3c046d3804a32b465e80690ec206041528fae8bcb1d840068ca9197a01a410c8025195a060422d806d19820a9414c852300e219f435f83710359003665e8069043200946568181001a06645e68ca7196a01fc152806c80d303d407c8068858f073c65442198ad21a8c65c8cbd04322f340e78ca90bca0ff46618cb7197e149416386a31972451c65e8025195a01740c080df19761c6c1c784730e121c1437787210e720a7c14c8cab195e32c40e9827b04c117963518cb901c20f4210cc6d3004a32b41528219196a17943dc46d38ad21a8c65c8181196e00fc3ab82c781060b1a351ccbd0d4632940cb8ca901f2112c653807f03020094656819d196a0a943698bcd07c21ed43ab46d38d4632948cd8cbd08961a8c6528ca700fe06040128cad00ba065c65480f9033a32d415286931f821b4a351ccbd0896)) (q (ReplayFast.packedGroup 6 0xa96531895b034a2892150c2a50542399a38cc719126d1e1649c88f5034a21fa3c1cbb5231226923c0ca2906211dde30c86130c3e142208cc1191fa91dd621f91d508791dce9848f708e73060c39c43dd81f20f720b8c3df02e11dc620d92f48edf113c64541b18aa606c200bc553002d1d9622891ae856710ac15947618b824842170c06105c11d762e08fec85c70b8c8cc475980724a4212bc17504ad1d56076910c8e9f0c0453f4469905211a23a2c519254d1cd639a82448e83015c7bd473981d61f5239bc0572226448a397c13702622b2a393c4c31ec11c8e8b7844709491c6643e88f28c0719143018aa08c13164c5ab43458c120d1238bcb6509d91c3679680268d4311c42f586a10a4d1ba617381b507111b4e28b90868da3076c120411b8226046c25346cd86ce0d3a35bc80722a11aae31d8547236e4bdc97546a988fe3fca34cc1f7043519ae15d82448747143c94341ef8b7e0b6c92a411f8cd23c741a5405d83960174138804300fa1b2c1d186850cea19ac366811f03dd1a5e52f8a4512351a56981908886270bd418946698572089a2b9c5730cc1195e1b0857325fd179622584748b9b01141d989a1012d15fe16c8386818315fc06081db061516b65258b37074e2d9a2d3c2e70711166e0c281a88b0717cc32945798c7a144c2ed865c8ae70e141c18e3f0cbd142e84483ca88b70074017813e888f0ae483c437b81a241ea1adca35145a0eb4517433f826a04bc565432f90a218ec3808fc91efa357c19b817b02810cb643d891f024e22c2170c1031be10b4e31e8660859b40fc33042c98ab201bc8d483b6854f41647cc904e854705ec02981788387015c02a817c824b020c09240d5819603540e1429f8b76422a12bc0ff045b014c0574009801247f411685a10b362eda116d1fd177e154c8fe8a2a845301140758169223e057a110c1a10949086e86b8562843311bc2f5420b85ae45220ecc5612662435a0e8c5bb2491073e2b1861d0645065616e8240829b3afc74c833f1bf103de2e08292819300c400f813c818f022422f913a8027004c68a8cfd04d63432062c0c5127612fc49240c5898e2a1a061c5910bd502fe14f87708177171c2cc85ea8173129c30d91ac810304e4254406d82761c9c0064069841604ec1914065814e1512012c2bd227d008e02790848027004c748826f1c99004e138826d1c89002e07c9082801344cc5ac91f716c1001e0038cad0b4e002c0118012800f32cc00482a5196a0a9c6628007197a0a641648ca500162f340118ca9018e030c0738025195600f47fb867d0d021afc3878cc307f2196c6608ca70a461cbc80985cd216900960048299046a32c2011c009000e041c658829b196a0a7466282c9194a1e340048297195e0a7466282991e5232b2009c109000d002600480c50592329400380e700162f343b28cbd198a11340098cc1195a196c1ad40138e8232e40058bcd089e33142c08024801b0c04191400980121d8400380e700161edc5e64007800e002616486b71949001e65e800d001232e40098007195a0a640058bcd054632dc01f83ed0eae1d5404182e0801b32f40068cc10026001c65682990546002c5e682c9004632d40048cb900ce113c2248cc519760224839400d889a32f2004ccbd0026001c656829900162f3415183e108961e24334400780120aec6628013197a0ae465a800b179a001c0068777197200942b48151194a06440404009997a019400982bf001a330c00280e500d202e465c8009017501a60058bcd1986004c003800d017e32e42c0846308ba33146608cbb02a201a403640bf8ad2111c0058bcd07f2004c2f482a3001a0024662846708c2330465d90090df63f04372870908f21cbc28e8ca9038a0db48de82cd195e09a47b440958b56095a034c1931949018e01f83ed0b59004e6588cc30cae004c002800d0ade15c46628cb905622c3a009c00b179a01a4031806500ce32941698cad19720f9c04a87d7065a32d46598235195600f4035867700261ebc662409580d2025403380650b1232e403187b2812b002c5e68065195a018c1698cb5054a008a034c65700d2331400680950d1e32bc1698fbd1f4a19dc0058bcd0f52002c3d04095854e002c5e6844705a6025465c846308ba32f46608cbb07f21e1c3a7409587ce19a2034c00500162f3400682b1197a0394034844708ca11842338cb91976330480480830df63f047cb8d5d007a32ac1148cad032a3ef465a8caf0ee644da005c781197a0254003800d045a0a641518cc3039e32a40c2800b1972112c1ef90a4801705340e78ca9030a0a6402e8cc30bd20a8c00580bf197e0ff439186970dca1cb465a8cb30eba08e466280f7195502fe00581cf1952061414c805d198617a4151800500c20fd43d28cc1019201dc05f844f0892331465d907308b632d48ed870c817f0a6402e8f3880170a646618083017e002c65d839308ba074465f83f508f21c247e890490d290746041819d197505363b081cf195206143ac81cf1952149465f8523198214741518cc31956072c0a68cb908c60ff41e584df035b0e54254414d889615c48c840bd88960f5c81d40bb998a119c05e8cc0817332c42f482a308ca11746628cbb044e07440ec8cab1f2232ba036c3f900b2020c14e844722521dd2012c025196e451c01f8cbb1986) (q (ReplayFast.packedGroup 6 0x3ff44eb462d8c463cb2304c2db01ed17b696a89088b5f1674483456b8a4224222abcb5f0a8714ec2f6914d0c1617143be45219202241c23490be8a03144c3cc44cd9e5a26e2264cb39086716743d043b1968616745788a8e868709d41d88faa82b72a642ce8a9a82b34c6485f40ed82b23e240ac80ed02b62c7c56a8b1d09022c9c1a18ad50c72188c5458253164a174439187cf0b12118c2854343890245bc5928a8b04a70bec3e8415b82b2094c5968b3102b62cd2129c15901da094c1a0c47f075a4a8c24d4253967a1204129916f09fa3ccc5a84253967a12045a78b510a82094c3e1928684a7103493e415982b22c7458f848116462b545958b270a7627a430582fb1515094617d8a9a82b3056459e8a4b165905660ac80ed04a2094c59a8b39081a14ec2da824d13a241ac2dd8a691665094e129916f09fa12041d68f3316be13248f142538902094c1a18b5f16b614ec20685b51f2a3cac1a0856b0c150d0e320860884a70eb45108ddd16ad09460ac80ed16622d542408b51081a3cac79984fd22de2d3c31685411ffe336a0accadb15c22b6456b83ad0a42478a076c8f911fa03b4266815902b710347ca85c50aae4a1a0acc0ed099a2cd496289b281db13342198b3116a22cf4206848116a6202c4048f2b1e66055c0ac815b09fa369c4bd9287169e17141a1880d0b5e094c1288b450a861c9428090ad0ff60ebc0768fa088672b7456d8ad715b22b7c20683ad08662882266ca29099a2cb459a8b31081a1edc599863d1f2a17142ab865c8f6f369c59b44cd94b2297c26687b716822d745b086418a76103424083ad09363a5479590a90c823ffa3dbca5914be13341d687b71686355c59f47b794b2297c26683ad0f6e20ec206843388663e523dbc3ad1d2a29145af44338bc610ca266cb51099a2d52296c0610af2194c0dc8853054605ec6f7910b070d13365a98b3d081a12047958f3302ae13f44bd880d168a13343db852d215a04740d1808b02ed2036030880d0c7a45a42bc8661057a434252fcadd15b62b7c570859d1441296648083ad14b21c9c5b04a59875a490c5ab8d5716b5292e92d8b42948b3a348514a39805e2962515c843153a13b2514cb2b16522c8c2ce864513d318c454549d5875a26ce95191e293433bdc776895b89d237fa1adca3d145e0d6c39340dd967203745aa4937914a07b44804921a5762752411c309060204f2363c50f0a611a66287865c8c0f0184411452189862b5a283c0610d310d0e31e82d30cba0d4c2e283430c0e16c2209c5bd088905160308085222605120cbc175029304f40a0811703b902fe022807d089a424c21880ef0d0e1a0c3468fc10dde1bf43878149017e017c1eb80bd071a11cc23a8569076a13fc28385e10b22104c39085cb052a13f46e285211e163c4c0448461202a115c75282971d7502fe030814921261a3438786830dfa1a1c37786c70cf603bc218844d008a022c6df83ff1e0600141f5847308ea148c2f185e91c663c1475a8107032e0ac4072892108c23a0c21f8efd126e273c1c78dd91cb60ed4281827b0b2202fc74f4149a1261a3438786870d8e19ec34180ef08621134022807d00b6064c25b872102923a0c490c44d1e060fac23a85e91d6a08c496d8c8c8293052414c8eb509fa4b6c646823712423c0c49bc1cb20a1248672d8dab096e3982479c061026a29ba3b4c54113d11d361c683b28817120c205473f807a48c22abc4fd1e3101863a68557066e01843b4406783fe431a030c061097a3c9c39f406180ce0184202932a90ff0d545c08f1e90fb04e425540f7815603da3a9d2c309351d36995806700c221f43a6875309aa100a3a9c753049648cc3b4487d84961da46a1873e90c704e4430c4a90c3e0c8242fc5bb1fd9214e0da88528caf0d8498486568b1b37bc2b9417182e2327c2c68f0090b70ad43bb43e588120e720b8c3e502e2324242bc3a71a49215617d82f5141921368ef8fbb23751f962de91b8890f171c3f285ea842b08542434841908205ac0b48d649083001c0b38cf2907f425c41ed0270ce520ee5dd8bbd22422f1210ac21502da059c66644cf9c7234bc84d8da28997133c26548318126001a413cd291df610bc771482581f603e470f45cf889e0a742f385ce8133112421684731fca026221cc3ad0871206e1e292b09033120c58248078c422006248848f00691ffe2e084448ff711bc2f785c522e64a1c25e84fd011d1fe629a819b0a611fd61d3900a8fe7139487d47f180d61d6401d80068fdf130c49147ed88c21082370c0fb07d61b823f5c08719c51f9e03f90228fcb10ac2d745ab9df23a742d58eec899f133c26689d48a43148471c851f26511f7e030804f1a71148629093288fbb21fc09388b48fb722fc26188cc89d713ac00347d98cbe38fc33047d794f624223eac61f0916123428290c68f9f186430e85868f9703243b147c581a603840de47c389fa3cca3e0c4d51a1212ac246813c8f7f077430d90a6817711c405d478982ae1e223ddd05f1f661b22301d0bf097a180a3dbc4cd22a11ed65348a368f67375c67a816719c11b0e33386c303e11ebe0cc82cc8f57021414547a9a12e0a2a3d2c02902791e8631786448f3f049c8a8420180123b5a0f9c1f3040200d23cdc919024e22aa3c6c9251102049c45b478986aa41523c3d1cd1471) (ReplayFast.packedGroup 6 0x11e12880ab100214740b284950676477c04e86170c7a129c004852f1c4e011c07c8ed4813b02ac4008641067609440a691df014a197c04e8e8905760adc0048f211d3229e454b824d137105360438005029a1f8204ec8010156094419d91df0a2a144c28e8165092a132c07280e7008e0024254861b091a122c0bf92eb013a088c01a40479b2e36cc7138d07114a22ec023900c814b145428985ff103e201c30b865f05760adc05246419056094428a844706d6034440440a58c4e201c30d861f091605e40be852f208a02940f186409057200419d480b899605e22ffc81f0bfd0946400880b05a6198c004913906763b6476684b71b6645541288fb89017284c400880a901b1c04143824090170cec405425181be0942405c9c506d520261578a48900f129c2978178900302ac06bc0d701031f1c04047b786721eda176c51505da376c345467188b60c8a176c2ed05b21a2c33847fb86c24812308d16f0a2a18422a2c1010165018603085448fd701843f5458d80c216323ecc061100d1f5603088008caf018432b474180c21d023e3c0610fa91f0e03087d883e701840f947b780c220d2397c0610e5d15ce03085728e6f018439b47b580c2406a10dc0610435031e03080c68f3f0184868477d80c22b2a19fc061067d01960308064804b0184012475380c2435a392c0611b9d1c8e030911285a30184168471780c237ba347c0611c8d1a2e0308e428ca3018471f41d980c20762324c06114e119060308a608c230184501460180c227ea2ffc06113e1141603085048be3018498a45b180c21a3a2d6c061227915ae03091168aaf0184895455580c237b2290c0612141132e03090cc89930184869441180c241ca16cc06105b107f603081fc81cb0184072403580c200d21a0c0611e49005e37c8016815723ec055834110de22940938343999622ea1a0caa5068502ae1a180ab0c4624040ac834111f10dd61d688f88687488448442e580c21a2a0accf2d036102ae0ac86390c9a02ac0ac88590a1e132a161c50f13f20b0c27b415981561044055815905ca13242dc8fed0686234448083751302489451e4375a632415c1ba862f1ec214842aa91f0899302ac46882e502b216e43208fed0686132432493191b11148623f862f0c160bd43da44c996aa1c5c39142e581560b94208c343165e48cc59c42e589920b940ac88d126320744208890089930d0c05544118f6e132429085930be215ac2d682fb082212921adc50f0f310b96172835b2632155c24d86010c8e1eda2d6cb2515d22d1a2b5ca8b15d22a421adcb550e2e3622172c15911a202ac287916f06b6217c2d682e486b715ac2d888d106b60bd490b898124b625da2d8cb551dfe439a2d6c50f22de16b2172c50f16a22d3c4eb8541049a16c42da85c508120b9434c456b8ad6184446887250bfe277c92d89ce8c2305642b587250b76194c98c84dd0aae2f2a306d233168915ae0ac88d10156143c8b7856b0c1a1be42d6460d80c23504287860d0ca116b62d685ff8bfe2bdc92d8b008bff17c41268f1f0efa2a6a2f8cb2724b62d7a2d6c9df13b24a0c4dc455781ba48cc4154543834a4402290c9db137214ec23f82fb202105660ac8f890a4221640ac452182b202ac31c850f0cc20d4c6d781a306e62392128c06101c243420acc8d1015617c40ac852116722d842ab84fd0a1e2d3498c852908fe068c24e852716be16b44ef824d1f96178c12885428b5b0474796910725ad155e5b0834315360bec59c85ad1e5a277c98c847f0c6e1d4c2ab45ad8c22183427d865d16be17142048f948993190c2ff863121462a2a0acc5f102b2132459b41598be21e7c0ac8b610b5a2d2c7b0415982b21ede5958ae916991e7e2f8879f1652496c5b0479f8be21e7c0558b2b0d8e12f492c479f8b3a2bc43bed25b15151c965a2923316a917c62b58b308aff023c54e82188687143c90d40ed99962a4a055c0ab0c4603b483b8342899718e48dd87af0a650dd65348b46868f34cc03085b90ca6183424f81b90f32145416c857f0cb617e21a2c15722de129427e8353068a13ba055c0ab08d2362459c40ab81560d1c07683430b723fb41ba8b3d168628c44e992bd16750dd607683430b723fb41ba80ab068e17c451984cb1f6a1c5e9068b448be31c942dc8fed0be2192651e8fb513bd17c624090570be2192449045f18b723fb451b85f10e2d1c962dc8b550e474b045348b4e8c833cb430682df01ee34140e982b584ce4a1415a865e868f0dd41a180ed015613342b58347090216e421e840909da13f490d456ba4422d52266c62920ed02ae076834306ea217c48080ab08d213346c48b42899b1204266879f13023c8c8e18559093513362408a3d12ae45d427e905722de28da055c5b90156110c16f9237213d0dd657084c31e4e29e21a3ca311f6a274a1a1c56b1f1215ac31180ed06862cc45528a2f1e5a279c4e843438ad603b41a188d1120e2a9448088fd0c4645cc25e8f2d11ca478c2ac8fcd134e449c1aa8a04868715ac07688d10c5a0d0c5a08af913a62a3c1aa9126868719041a18aff13ba2a648e48b5c86870d0c17d8481068e27242a18afc868f0bec2408355224e0d1c4ed43438c4612042148a7d099a1f1c42182c51456171422a8f77250e2a5c1a984fd049a3a542e48375068644c2320cb5315f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8240fb80349003158c30d81dc8c2b00142b181cf0a92152c1d845118a2214ca2b3c01b0ace163e67c8625000a158430d86150b1d1f863bf85f48f9721ec0d289348f8f43f40ee47b79ede29423d8c53d016602d4200928f003e1dfa3c3c4c3123d1d262c98a6513ea3ed4576473fa28e400a392d1f508be4272335c3410c4119968bc81ed0e65195e002917f01c9191631384890c411906203804f0955183612e828c876304ec1d844a78c361cbc25345ff814203922f6c5890b0e118c80245b382661df22c7c7410951132e26585348a5b174c1e3858889e312f47914459878e0392219c4c712710ec60998034870f130c48e419580ee06521adc47f243d0ab60dd85a682a30c041998146808f054431c864d008d09463e5875a8157452c1324047808e0ab40a886390156357c01388e511fe45cc25e825110dd0ab602381511202234455282ad11490b468b782d109490d1e2dd9186868b120c8ba4151921205441a284af008f011c14f80aa868b22ec1a286310fae191a1a2c901068e23440558627008e41dc1a285b311f90d1631386f90c5e0d141ad82fb09060e1c0ab8dcb12090e1e51d897e86b72a2c8ac8a96868b25444e7834513b50d1e0558627008e054437c8901068e0d6c0ad8387055a269c5168a3122b222ca1c3c9c7142a49dc53c4345881a120c0ab84f082a324240a888e486870a7c013415182a20d0c1c38047015623fc14f8027068a21ba1c3c60d0687240402381510c5e1d243088fd9120505460a88047015623441a1829f11150d0e45289371f9905460a88343008e239448088ff068b3de48358353094a240a1a1c15101562404023862f11a219142c985b312060d1447e4151815621bc3a481391b121f1c4f54047917602ac0a883430c720e1c1d88047114a23fc17983390cae23446ef88fd0912467445243b1815616bc1a1438782a22e0c1a14361a516197a0a8c15122e60d0e4838901086624220a8c8e50156054426b84bd008e23fc128c1a51435054625e890104a20542023c04710dd0b460d08287a60a0daa05fc2cf05ba0392032d0810cc5011e02380bf01560194143862705a214d438642d18156011c05f83b106860a1e1b081b5035e497c7ad834f0c3203b63f5865e80cb011c05f836126121edc02380bf06c24c24055862705a21c340ac81b900ca0a1c51a8bad023a03b2168c0ab0c4e194c2e180bf008e0b441a1c2db21e50b4602381b909c902fe0238f89017d0ade15b82d1085a10ac68b42d19d8210c468c42b79a363b442178ec281830a5c73340bf808e02ac31380bf1e5a030415b82d10686128c3eb817b0c2e06d41c38399087d0e1e330865d011a0df438b85db04010d0e0558047017e0adc94a42d18156011c05f80c1056e04dc3138f2d010a3e2c0508701252a185c30d848b09460d043eb82d10686197c1c392e905620ea49454343808e0db40b28fbb0e2e196c231858f001238ec77a8ca11b8a061401f8fce85a31f5c32e87250bb6002499488fe856f06e40bd82878dae02843cc85130a2a039438b82d51fb9030615b85ec817f02ac1d880c1015602fc30b9294817f02ac05f848908b102fe0558343026e047416882690182011c296861b0916128c3eb82870bfe0d040bd81b5017e180e33092fb0cbd02fe1be8717017e118c32d82010b1f088c2c740bf8cba4ba42ed80be8bff205c5c487b0817f002477a8f0d1a6202fc78842878156128c09b80470c4e194c1b68165010a095c3808289050e0a0c1a08387231e3eec11180091942398c6e2873f1c7514b6055845981824a521a1c0c10bda02aa168c0ab027205f405580470272189c32982892165030605586270ca6170c0238f730156011c06087990dae144c28a865905a23f72060c6270ca60adc09b84a322ca1b5c0dc809f05120a1c29683870e2e48b428980c0856f06e40bc415b837204e40bc40478156189c023815b0e1a422c2e1815b0156011c15b88a52116116408e834288b305f49898179050649420adc45902b516be31c8d5e82b7011c0ad85ae8bdb139425545af8156189c2d781591201019618081390f4e431c0bf81d300c916be05583b18c4e2aaa0adc15b120d03de8068ccb03ca047407b415b82b61f5c48090bf1211056e2d78047015616cc48085ed097a02ac2d983b1015617fc0ad8b87107517fe2ff86170c3e2c8441c82e48bff129c301811d19962a6a2f6d0bf16be2d0c5c38a9a8b6712244fc45af808e02ac45282b78602019a156cfcd03da222a023c5af055a011c46888a51fbe047415b45af808e116631c8d5f01550ab602380ab02720ab415bca470c7246ec98d82cc855b04e426b84aa808f17b402342518b5e2422023c0470fae054207bd1070b6603da0a8d1c312110536111918e8183076c11386690576199204ec243013a08fa052c581048102760828078808f02ac3138901100209442898047023a04c409b809d0c82029400487870c7a1cbc32f80c10b16438428540c18c4e088c1a080c081e74c0c28540a581562004023809d0c82094428a813102a204dc289816506763afc6d98df900b6239408880a501a23a2403c906718e63b340a68edb08b20adc78e82ad1d323a9c0798fa2856f3c8473d901915290536158866a814b14740b284cb01ca389c1b78ea70f2e040463990651a39027600287a1102d) (ReplayFast.packedGroup 6 0x436431f89af1ee61d7c52e91e083fb20a440481fc8867135400285dd05c90e1e2bc82c2837b06f41038567064604bc1088005043507f604085970f0e3c9a0dec829037a159c10386251e4e07f42a38209064604fc31e8a5083fb02042cb8786837b00141bf8d090c2a04cc24581fc810302042198081119620a404083870de606f4338862f08a91bce4148809070d19c626a887c8ccb143c32bc57922d217743cf45678c3a2a0225dc82b050b0a1488441bd8ace02040de81d9100e1fbc79343bb866613c21d4c77d0c8906f604081bd1195046e08d8152837b20a41c383a90102135431786571292250447a853b0d8e1e7429a87f9125e13f40d181bd09060dcc03b8329077612ea32bc08103b20ea428e83330cad10ce21986f28caf00144a089390b262514278c63d0af221ba0ecc82909e219940ec88090cad19960ec86650b3a22ba332c1d9010222d20ecc1d909e220a426a86410f8107ae12e81e283b307640f585970cca2abc1968cca8ccb165c463921d10f507ae0408923010218bc0ec8567128a07ac4a445678102232a0f5c2f303d6191a1ddc3bb0809130e2ee858683b3159c26181d925c6436410480b5028219943e488be8ccb049c0038ccb0ce1159e49081d8870f02043f78d888413082494d41d98ace16748bc81d90ace16741c341d9a1ba020479381d889e313c4317866489e321dc1d48597105213c43d6876121621d2487d84bd1e4e231a278c7ad10ee151c2b181e509e220023d6c7ad05da0ea23d6c3a90b3a3c9c4624763898e230a3b0d2e30b7a3d9c222914708021d8433947498e9225ac5608aa313862b343b18ab88f0316f43e34763881a4b2a379c0811e4e232a1dbcf27113d005600a86f3076d1d2679382f3097a1f941874657a44222a2261c4c310e5159e04085670cae488452946579e4e195c261898e8caf4874491456794222acc91c896e88ab22d41798949128214ec4ac43a99b120204219420b8102082a17cc0050c2e0ea41a042ed8b3a0b5e263893284170e1c2ce87ee83b32acc2ce8aac812b115404a40b985be16ec05c82f8837f425c12040b99e3a07fc41d4081868e0202048c4f909ee187c5624081817220a43d681bf000a020404841bf800a135417285d905ae17ea048c7ad0172159c04880271b12131c17640b98f5a20a400281bf0e92195c2db81d9102e0e7c1058f35149a03943fe862f2466432c05c811d0c8e1e0499047498f3a13541bc851510851cd603b87b10211195e04892331266164c49a44cb86761cd2176c749126506fe17490f7095e024441487ad05da06fc72482e912ca132c919865710aa253c24489670ec613e24b3c0c9233e42724b2c5d70bf5253e4a7859313ea2db45cd9159175d253e4ca89f3175645ec5cc48058a3243523d6c0050f5a16dc1cf88770bfa1ed428a90e91b111ff61848369069501ee20785711a7e333c03d8dc885f70bec6e547ad812236241c385930f0d0bb600282e90bf617642eb82ec8caf2bac2c98aec85db0bb432b81b30a650bb632d82ec8acf16dc00291ad0ace186c94c87528e7f0ccc431472789023cca265c5b90e7e283a0dfca0b066639040cc82b900ee06fa15cc2e9048e09148f582b90705024641480050122132c31e8727004e201426a82e48e4f1c9c3fe45d5845e17ea2e9c937040a07d445e44cb812221dc41480051b1212f42ea84cb0ba60f1c3d64937863e0c9409a8600917b23cc300832090ef18fc0628d888a5b0f142004091812220a439388770ffa45bc25281a10ba24a3c18085570bf608bc29648778e9e1ff68b784a50342454a338d17711790d7687183728623015c01a42a5860619c2048d1cb01220a9400285d1094a26e41a992330ffa288a152c09110520a94188835c8ccb4c8432343118c62191c188932086bb0c449198a0c81230a94332835d10520014048435d86ba20a41528311246621da332c35d054a1994414896112d225b44a781ed257612f418a811d21f60dfc4b28e9312cd0d761528829000a24dc2e892a9012326e4048835c92b326043054937854a20a40028727094a26e41a98091126e20a44d689b712b20dca048c4a522de0684048848912ff0f1c28d4959834606941bc89c08e4f1744954431185d2001426a83790ff217542fd81bb12fd0a9600282a5062225642e884a506a64aa44dc926d143d0c4615292ab054a0c4480688be862307b418889bc854b271443389c50cca00142e884a506a64aa44dc8727054a0eb450e8f7914850a961528373144902960528400938b48e433289c5201a199491c8311138b25844b4896d1586253a4dcc4a522de068430891528ccb16e4534431185e6199418849b393960a4a4d3c5b71e69260623e835c92ff174c072497b8c6225fa414c829173e25ec318804712ff191c25e880092f72e7c45d49778b82422a359c6b31d42474463e43e794ea31b41f38ec892af1c0412349518c7a1744252916f0a2a17b415c861106d524de54289691ef22afa490cf23123f079494d48d18282001a437c5730b1a1a3c2d348299052362242cc5050019214e3be8586908706f403b8406907735a4120477f8efe41a432e483594a204fa415c05500ae05fa40bc2eb21ed202626a8800900f081c30a4801800a200440381dc8fcb0794400458f8b7a1f9495981310b1d201e245848d03ef)) (q (ReplayFast.packedGroup 6 0x13c65d2915117250e2619981210c520c9418f86db0c32187418185a70fbe0e241748e41047e19a42e8881a871318a41998325063e186430e83030db6169c3ef812100ee159c30f8f4909e215cc1b1858d07120f0c47a81751fda12ec2e18417073913c63148333064a0c7c30c861d06061b6c2d387df024201dc7be861f0c6213c439f858d09c21b5a394c41d0a2e13ea36bc3c30dae0e72392cb9724b22efa38dcb95178207ec5de44f186660c7c18182d50c520c9430c861d0db6169c3ef812100ea01dc30f90710ae60d942c683c30e4a0e744d884f08daf451c1ff4631878a204a2d3c3330b4e091a302c94b1286245c51089248b4f0b9c16a8333063e186436d812107ce163431883c7256113c622f865c80a3014403c804f064912ee284828a87f736ec1eb8dc087eb0e9c1d589e087cf0c7c1218303044d0cd62748c9882b7056c30283fb07de0fd464042ed8e361ca46cc415b8c0a056c1f883e9193d056e64383f71de50486090833302b61dec19241218666056c09081351f92169c03c415b82b6458c09084f11086056c25d833510c6137c36b81e5037214cc0b7906707ce0bb236bc3350dae06e449b831f0c3e1874829817b087648243e98532897704840ad833510aa216c7e181b9064a12ec5d6485b824204d40ad8855066a3f0c0dc9053221605ea42ac12102b60cd4421886309bd056e0ad8843a456048443e84690c0a362448445498ac6073c2a5854911e51816462860507d60fb4650460599360fcc786415b8242138c0ad84e489e30ccc97e8605008d0486199812082a3241c47c846f11fd0486090815110860b9c081838885db241c481884b12010956477893908da243a0a8c12104aa0c7c7f68325027618740a8824705d2158c42d425590aa0544176825505d2091472081f509e219a2430c5c31fd90bb60a8812110c204ec10381f505da1acc7f6885b9242216a176c12110c21b6c18d82ec92433d1c10046978d2e2532485cfc71fad2156090890b0db6082c0ee47d790aa1f5a0a8c1510241242e5c184e491eb3d441c4483b8c0220ea477c46b08e2245242aca7b10a9204e118880e8ef708dc97783888eaf1dec3ab80e91a3515be409856f0ae23b3a409ce710ada39f21f1cf1516ee2e5c4098bb487c30f8473a420182e2011a090c20107c6048450583331f920c92090c3e304020ccc09048c59dea3bbc1fc8c8287c708041f1823925de437a1f1c333118a08041748207048a17ec46383e3008d231e2c09138918b0804271833502de0ae2100c2010c7e11a4271808106663b5a437cef510de3282461c031003e04fa43bd071064921be1f68f0c905b0c04927427b84f620b2436c03b0072001a359c2450cd20e0a0b8c6b302e1216e2e19269087d1816302885b07f20fac633485b98e60fb4763484380a201e409d832487cf0f9c4214855898a24ea02ec1cb00ba4b7a424c5bd2115210e6398ed507c23b3241dc3b1064120768339139250d080610084bd245611a2100cb830402242234bc59f12850806199820087b73eec8ef866084031a5c5c182010db60eea100c4e30402081c40e9071003e013c1e783db1d891a5e19992411212210c920869709be20ea421d241129920ee49d84711da50d164c88ae7068a2dfa415c43f0b8520a615885de87b731bc1ed8eca8fa7419c1ce46059daa31b41f98ec28ab70eac2ad86050935111608e8f7e83f7164429c90a280c3474c3e985bd16c6111402a806103f602b406984271ecd20668b785d10bd9205e7c5853485770aec32f48098e9218f42bc88390e8a039210fc5bb010e021410f828e900f186494287870cbd200623f88188ffb143c8b447ef860e09741a8460d80660b7c0f985bb0c191f967a28f808fbb21b447447c7826e04c43a945658fba248a108ccd50b7e159430e82108c93027c0724211842219223e0c2070f63159c18f47afa512219a3d6c879248a23ba2cec61f0b3919966a08664835703e40d547a180622a0a3cec549253d1e1e1a4885a861b112418642c980b2430a01ec03d0591049602f8124877b010c1de421d83960872005c18900151da63c38946835706240d547638c661da2335c4c71315054619988370276054416d876323ae19aa3bbc225059e08f23bac5c1014645020f1c22303c50a461498291059e099a3b1c14703fe08f43808079109203443bb4761a13a1c9421047498c3e27e2379c3ab074e242a30ac63d0c2919ae0ff8957109118c62ed858c8c5f17442fd46158efa19aa303c63d0d8e143c271830117ca01b432292610ef916ce1d885050649167618183b10951165e25e85350189129e1b48ac505a510ce3d7866085f32fb420042ed8c7a082c19986291eae0c8431082050b65082e199861f091a122c30341eb81021e820ecca51266506f611181ea810320a40de808103b220246c4863f0fb507660de87631b110206040859d118a06f63188647010206f41768829041606f404085970b3a0be40ec843312790be60408829041606f42cb859d0ce224f417c893f09aa1b1c29884fd0b3a24a480f89108867001426a84a70c7a10cc72782e485f313540ee90fb0c820be42038f5900ee1dd2261c3671d1111562a683c5091e4a5a105c1bd04163c9a0dec97b037a18fc0628f2683fb18f426141bd905206f40ec81fd010218c44048647097a) (ReplayFast.packedGroup 6 0x495c20043798912435414886590da1097624481ff1e3a096c12e819501ca1ca41d84291a1aa201428b80be84ab07ac0e78337064e128429681eb066e073c05c8329064e12840048065063207fc0908069213a1d8492b803305220de41418a8d129a23dc48b82550b4a0eea1bcc62b08010a461d282911e3a0654116432780ca0a96090832680cb0cdc0f58065078d0026004840b12990196194811d039e02e40ff833703d618d403282a5129a250c27885910e4a0f0c12484bd0c61019631a83290632073c05c81ff066e07ac090862900d204cc329806517ca1fbc1a8811f082e0d0417d827f04820024023807901a6108c1f38537122e35844a140658652073c05c81ff066e07ac090876d00ca0de40f583370c6a011c48b89471bc6250a032c37b0f8a095c2ef80650a2a16b4072828b020644b231ac1cf094316fc79a440b808e13943eb8f151e190a9627182a48653073c0ff833703d60c8c30e92cd06521d24877852c86530cdc0e781ff03d60c8c30e92cd05e2250c4668947126218d420542bb900e18aa113c2270cd20aea0dfc1bf09750a96004804708d20e2477a41cf86521fe418c831d054a04843fc831d06320ca45f283511e3a0b8408e81eb066e073c25087fb06f21f7a3fdc047113a245c4a389431102024c2ca885685c30d443e2834d0aaa0b8412047f98ae60ca60f58337039e0484105877b064f36bc3e282c2843714bc21941cfa5fa073c10d845b20560c6419b81eb094204844a6889d119a23dc48b8947124a252c44086e9058a150423f87d10126047c1b88329064e332210dc1eb066e073c10d81fb929a245c4a3892503f6250a10dc33703d60484103800d0dd1073e3148aab039e04ec099831d0fa62f9410d47df82e623da3e9c1eb066e1b6e09086e882e7227448b888102e624ea36bc6db1299073e31481cf155516969638946894349ec2a28673016602d412080d1003a089a0e7c207039d121e2e3821887871b5c29d83c30b4a12842438b688e4b250c392894c8f97185c4fc47a9922e249492e89428e4b1b5c1e18fcb0b8e16921e1d24307850d760d1835c8c872c6c5898643162d1ace7f786b284c73cc4131865e878f24ec1d5c91712623a4c4a5437393f242c40bc81a3086613f41d5894d0fb61d7c3b48783122e14e41b98ddd06aa121c57a43ab878e1e0c1d58b030bd7496458443c78e4a2dda1d5c78307560dcc1a9865f0b8a17ac7ca8e950856169431983c68f072e3c5b88ba30e4e2ef23bdc8f71276220412a8f788e9f0dac1b0473f83321982374c8e3113a233447b91c912951b6e12a8ab68d673f54330425591c60d54466415184aa054234bc4eb1ad50f9e1f3839c8c8f07ac47144058bf61e3c20285310ff2118c3da44a1a2a212841d68b6a83c30d440f0924e854b0a949274643963221144e64631880e18ae11d87a8837b153c0de45ff972a27b45738ab523922c222d1c78306e5168622d924e8b1b127449245738602257228dc94d224e23da16ac2d5110114063d683731625105e5f283b110b10f8e1f183891ddd0dd647d837512010bee09d82fa87cf419c58383d0878f190c48b41d795e609344ff41af878e2b8a04ed08903ae296a028c071013a06bc02843c796062a9c4f291c916e90f0e74a8bc08777347c76f84311db90e96979828c87130e241d28b8e848f44bc1d54071848e01c412143ab972a49645ba43a5874a0eac5b84389874e0eac5b4438583fe3d7a199c59112990bee1a08d0885cf0b7c2dd926285ab24ec0d288f6855b0ab434b42b98602051c3a742ad8b4616844a0420b83d60d920d7c0d1044d055e3e588f082430ccc36d81af055a048487285010e2d048619986db035e0ab420b83bb154a18a43fd812105aa07fc10382050a0a082c3008321022e27e4173862b0572144c29884bd0c8e252c440893111c62274466815705f50d964a5893111c6250c48b915911390b9e7b7883485ab048419986db035e0eec31483251eae186430e83030ae61f7c1b183e682430ccc09086db035e0ab4018801f041604fc190861f0c3218743a485730b1a0d8c1b28513078619744d8839c85731c5c1c182d5070906be36d8121154a0ccc1c481f503fe081c10283c70c7a06bc41d88bd018a138439f82b91dae02044a6889d1286251c422894a835f0ccc1e3863d07121b6c0908aa505ce218c37484e1082e06bc3bd836306ca17fa20bc2e9253a259438b42e786660f1c30c83210c7a0e240ff81f5040e1b6c09086290e7e0ae432985c30d660b541738385082e18c21c2c71701ca20a41c2819b0cc50f1e199838903ea081410386db02422a9431485730a3600d441d88bd0c02138439f8321106a045c7b78405078e0b1c38b82e70489146e19986db02422a9428d88630dd213842c683c307fd1dee1c481ff0b4f081c430451b86660e2428d8121154a1b6c39f84e1080d14b649d892512862ba448b451b8666048436d83890e7e15cc1b283630ef643bc29685a711ea146c32e82b90bbd169e17385a70b191dee01883330db6081410381ff03ea18a418d8615230a0ae43188aaa8e7f01dc11b88f50e2e0e0a0d7c6e9070a0e0c16a8237035d0f961f28f948e372dfc8b08b6889e31da4278420b8242082c68445ff87fe451c1e185ff087d1b5e38d8b748c63242c21f41af835e03942d3c3c30801))) (q (q (ReplayFast.packedGroup 6 0x252c3f98f950b8a206a055c0d721de18a406b8489001218f4055812103d634dc028811d026604ec0a686010ee21f7a06bc12103d6014400482d1129a019c06b81af25f2174c4a5854d124a027408e83250642081c30f894323de011c1e2881b0b8a0f920d7c12103d601443bd40d780ce218c0fd405181ae00243ae81eb02420784028414d80121df431e86290c2a18840fa814c81af002403381eb043607fc0a3883721b20bc408e80d714ce250c4a5853b124a11fc7bf860b0c6e1f6a06bc0090436436406b81eb00ce051c09088370c3e07fc2bc863d0c5221dc4a1876d00a6013c3bb84bb057e02fc28a82d306a60dc40d740d783d6019c10d8147024200240f090d9106e0c0c4a1894d0eda0bec023859f122e0e9c74a894a80cf04840f581cf037e07ac004806704160c5c06b80c5124a245c23f8feb2536250a105c1eb00ce082c0628925041a250c11e832303ca091c1d68916847b07ac49280c50889083638180088417035c0df4067837e002431e81210af2019c30e8319103e05e440584330bba09520d7cb030ebe17aa033c1eb037e082c85881ff00ce06bc191420b824200240f086290ca61c0c2e141bf824207ac0df877a83af18f48b784a50ba2094a0dfc1eb024206fc0e7c75d0dd106fe090800903c2075c3a483170606187430f81eb0c52073c37482bb041625344a1820d080e15e431e84bd129608f428a82f904aa17742c081bf0eda02fa12ac63d170a094e2238586847b14ec8b485c5136a1c6a106c0470b3e1812105c1d7063228fa0f1cb71177a407c5d141d783d604843bd81eb001204840f081d703fe1ba20f0d16f094a14548a941d783d6075c3ae86da83af00242bc82c3024207ac00481cf0dd218f419181d708b60ad431588c307b615e44a681e1080e250c06e804708d20f2c6dc8ee50b3e252c74b84b70689078631480090c7a075c09081eb0dd20c8c4618f3f0eda116c15a862b0af2138c200908d058e45a41208515017d075e3148009024207ac37485790c7a36a4034876d0efa185486080330446078c29882590a2a03940ca92ea839f00240f5812121b21ba2004caa5001218a483b80090eba073c0eb820b03d600240d8894283af078431481d683c307840e783010b4215cc0e741e1824207ac10581e10c8608341a98211956e168a106d205039d07860e7830103c207d492741e1839e0c045f2812103c20d4478e82e1240a14d4299865921810276062809c841740bc00442058f6a17f20fdc12103d623dc4718881119a1e2449841cf8c52073c0ebcf2d0011073e090800903d618a483b8050813b3dfc49240518dae23da004c00905722a940288009013a20dc0ff8a6703d642c40d7c11d0f51047e7b685de8173032c03c409d83f602e410381e5013a07ac09080510012250c43180c5035d02e604e81eb0012014453380c504ba047a04ec62900a2194c0f58121041607d410382050b864ccc09c812f0636047455d81e5039e094c05c84bd0a62101c11b85fb0caa02741ff41cf88d203742718e9b039e075a105c00900a218a4192831f026a186418182270416083411f8583226a197a106c009063e18a432985670b85082e329817b0a7a442c11e405180a2002415c40dd871203720fdc009049506be12381af075a17fa0ebc1d7177905ce238846d130901c6023931909ba0f8a028caa5041600240f5812100e201440fd817303fe0b9a0fdc1eb001204840b9820d03f505ce08e87de80a3082c090807103d60474028885f0fbd01460f58009041601440908071038215dc3b08033213a1f0420e817303fe051c30c8227047e02fc41485190cb905ce08e81730c85082e552805103d601c487780c5023e00248754071854a01460048051049607ac1e340518012092c0f5805104aa0024105845b06ca07fc0388876841707ac12a8009106e0d92028c009041607fc0a388370c3e04ec68480508417002410882550415097600487b084ab00243e0405186060142038c04f00e1084626b8f3a80cb33c46e9401799b235240034009866e07ac0048065063a04e412a80170a5a084401340178012019409c831d066e07ac314801704221be40fd401784ba18a4004825517ca019409c833703d60a444a18017097a11a420285d905c90a46430825d84aa269c12e850f215620bc27b90150d310976004806504aa04e44d38319023a0cdc0f5812104ba1d7c1ae859684bb25347bf8b7f172a2da44238b9284ab0cdc0048065027207ac08e831d0fa608443d442539b5e143c3e584328173094c7bf80b884a72a2458b8ad31002094c58c40b9956a2e544f691c915cd0196004833703d601940ff82110172035c29640b9801201940ff83230606186430f800d04220cdc0f581210c520d1c3298749044e05f40bc880d086619c427e837304aa02e43c14255929a1da42c8878280cb002409080650fa60c0498e421b824207ac37441cf8abe44bc29c8bc0823f250c05cc91724b22492032c009103e0194180800d03ea08d405c87950bf60d2c32d84c8817301942d3800c80cb0024032820526650196004881f02420c8c30c817d266605e429e801f0436152420383cf0401002619b81eb039e02e41948065064e095425080090a5a04840e08577063207fc314874504ba18ac1a583790762047c0ca82410aae1074148437986f2) (ReplayFast.packedGroup 6 0x34040c98e0b020630ec01c8e75089a0dd485a81c386f639d20c9c07d00be39d4226837501ce06240c981c30d260c4461d8105053a39a20c9ce75089a0e1461d81051cd20a5c73381930e0e1a1473a80e701a20dec82f8e3d217209a41b2809a86bb1c24188c37507490a762f48e7a8133040407e8244800739d473c844d0006340407e8101187639a40c987090cf60e22001ce791cea11341ba80030d0e1a3433d870f032639a4082835c800739e400180991ce60e4c0658385187604140818e691c160a7414b8e7d1cce1fb42148f5920be217471e8d79255e074c18843a58cf61d621c2ce75089a0dd407383a50d021c3c1c243a586ea1d6204cce75089a026438386ff1cea39bc6ec84e91bc10e2696d8e6e81330dd473a80e708e610b46808101074a39a2001ce751cf211341ba80991a0203f408080ff1cd20e9461d8e0b1cea0dd407380590e121c1433d800b000601aa0c9c375074a39d204cce751cf211341ba80e700fa02646d6805b03261c841c440999cea39e4226837501ce034c06880cb0132382c0818457187639a401c806b0d021c3c1d2c4791cf5026603e8e751cf211341ba80d1074a002c02c80011876041473483a91ce602641d8c26904e209b471e90b91ccd0ea602c8c3b00ee3d1a1d2c3751cea039c1c4c705070b11cc1bdc4311cdd0de673b83e91cdd0dd673a8e7b07d639ba1b9ce751ce20f7c73d43678d22060c6f0436582d237821b1c32b20be09a41368e3d2176399a1aec75918750d1631c928720f2197a19fc7d509f10cde15d81c483ef1e740fb92b281db15ac076432986a6198432f84fd0b8a14ac1b785ee864f0a64138807d00be112c7c7846d07790c96192832707f6370a193c3d907be36da192cdc11b7a0fac6da4323897e22b2190c8af1162164445a431f8f5e440210dc21b0d2d0c7600e926a86371c7418cc1eb0b510c5e2f1910f0ada1bec0f587150b510c362f184748607185c6af817d038102e600c80b8801b19ac00643018e5e12a217dc7e108010be6004833a81e703cc1e54147828e4a7a173c89d049a238a172c43f204e4132170c44908563d3a169c3d70bc90b4607d8f8f200e09a4214853c81e300fc03592db01e23842163ca3903a9035e82280d6857706640cd91ba857342243bf42a59eee111c94342918b2a004a144c0d1019e0dac4f74285855e3dda12ec3d1079e034c3dc425ba0ce44e432e4259a59e227212ac02f0036084a129d2f1129909460a38560823f047c9434247908237544208cdf1a9d05ce4bc8173132d08f62678dc283e707cc1454229a0ce451c1e7839509f5088e44e891702821e3405988311101086e00384eb04e235ea108c0c9035908360648b62841704dc8774207a31e07720fac1f5006907ee0f68a4f03f507fe04387aa83f73e6c2ae406f8cf201ba0fcc6f306e907d6015860c837b00740de41e3891607720f0c45f04a1075e144880c839f0024821414580a605120e1c0f90d4506fe1c7830c832f014c0cb41bd8056141a01ec3f3007906be0c18228832b4c0c8c2414d828e158a04cc0ef0131051e30d87c7095104ee06487608273423409ac1710802011a099ca3903b504be3a987d880db01b444e4121956224c206ec1090d15035e0e1933280ab015414240bf8c7a45a432f8585034225fa055d14b056902961b18e8880e311fc241898880d301a418f81f910750186877806080db131c4494051877e349a006c999097e2642004caa5001218f4028830117ca18a4006806d067e04d44278071069a1f641b381f5037a009c286838680e318a402880090c7a0c040068be500da0cfc310812f027207ac2499089230a02940a390d9088602ac27080bf070201c205fcbed080502ae31e883905ca0be427140a5806602fa036c00902420e0400680ab001218f403680a509c20484028814d21b20c040a381ff17ca07ac09d813301ba06540d787a704b6035c07241af832a0d9c2ab80d78bb6035a099c8c300e204cc3ba80530be22ec42ab413b801207ac028800d0156029431e806d06020474314813b0c4105361b49204827711f4062858c82671ffc0384121801218f400680ab00da116c05fc82d00a10296004863d00da230c0288be50d32143c30392611012141403b8daf020e0292036c05106022f94004806d02660ea2055c00d023a07ac05580bf01390376119857b0805035e0ca84590b1102fe0288301001a0d44055845b001218a431e88c31e7e1884927825b028e07fc2a3902b17ca15a40f586110af21d7425380bf01ca039c06b819500ee15ec20040d7884e138c23480470a1603744a68ee51caa36e46fe8eeb1d5e11440c5807f096e46cc0f18e7f0b3e08cc43740ab801a002431e805106022f9431481330276185411180ab0ba2214a055c1eb0c5200240288be50602003409d81330c2a00cc0fa81bd06a249e4251929b0156048411182490c7a214c2e280d706a608442808fcb1631035e9028050815718442bc8653084e170c40b843e801b014418083850019019e2cf855a80a3002436c81eb00a202ac0628925088a04840f58067001206bc028894b01ae4be42e9848f015615340eb894d124a43ac192894303ca480448b841b08aa13ec02384fd16221212055c06710c607ac03380d71a6e08340288943001202ac0ff81471b520c0c84e85b30812)) (q (ReplayFast.packedGroup 6 0x1a0c34486a50d5a1afc7d3911d0b36455c47340cb885e495c73940038226013c001406d819639dc0368f3b018905a607c859b01e21b04680870f002a11ca08cc001085210c41168d00819701b40654115822a39e2036c1cf187639d408c8e7700da05a47388e6f21f6065c0e9d2db0d021c3c17081c2839f01b40008f0682d304640b48e76834f20f421f406d823201b473b8e751cde43ec1ff8f371ce610ac48781978a4a147c7058f5d1cf101b673d8005023239dc73a8bc903ba1e043208617068239bc203864f001205248da806d034e38f411b81d31cd2399c2f4826d1a02065c70590772095069e2ac82d704b1046673a849500022f242518e6f034e136408c8429039e30ec0118e711cf6090c12b80bd0ade080c12f8583047d097e00084951cea128c73781a7023210a40e78c3b004639ec7388257017a136412182030b7229ca12bc38d0dee3f04362870923da38f411b8e6901f617a4169420384064b444a142438b7a163c858907c8407164c19941cf83562f2407a803f25b619e434086c50e1e1d341d983b91ce20e2c1c78e731cf602248a381af0ab239f471e908f0afa1d020d3c1cf0852069a0e7ce751cde06ac24a80011e0e30ec01f92db0cf21b143a683b31ce20e3c0e1cf471ce506ae00083d707da39c40118c3a823339d40d3811909b2245c0408e7a823339bc08c8e71071a112c02f83d5000210c42158d0104ae014c1168e0b02ca378403f8183035630ec00a8111205636b20d5c18301f24b6c33b867d0d5a1afc0d485231cf23fc46d684b509da493208cc4d91cde00041fe8c3b1cf64b6c33b86ad035610c42158d011ce6095c1168f371c16059409884e71bc247d47f78183023106ae0408916834f39bc73a84950002069c73880231e8e30ec73983ed007e4b6c215838f0355069e7378e7507ae069a0d5d1a10cf1069e00088f909ca05442188d0100a64c0405841939cf239c42568e7682d312cc2568dad1fe239e202ac0550485035e73d8e0b06da39c4225805f1cd203ec2f480d71cfa15bc165831b0dcd035e0ba823f1cd203ec6bc8de1021e05945e4838301ae3d042148e79031e02620b0c2a10551054e2aa8244829f05546d64115896e36b2082c4b11ced03fe0aa8e0a81fb0ac4230902081cf03bc101809681830fac73d409b829e36b2025c44f089a39f43288e78802b39ec0008429016209a402582372286005471e8e67075a0ebc0e686c2809739ec734823f0bd20b4414080c0802b08dc8a18e3d1cce012c2ac81cd0029026603f8e7b1cd208fc2f482d108ea0a6c14b87071cda399c35781d30502411c7b540578862173201cc00102a6006c03c83fd1ce2017c73a844b01f239ec1ea8031005e39bc6f08d79021e059c0c18e790a4603c468080391f7639b201cc07f06a647a47d18e691cce0aac13e85f104bd002e0048140800700240a140018132015c73c80031c1639d4291844d06ea039c03e81c308e61c1c382870b0d0a1afc07e81ab012e00040218039001638f461d82371cd20b0404d40fd820a000e02b8e791bc2063c00180cf01a2034c2908d0100fa040c61d8039020e39a473a80571cf211341ba875705360a5c73687871ccd03c62188ac71579015e00183751cea039c02b8e0b022a39bc07e8c3b01e200fc33b86790cfa1ab434286bf1bc2058455e8fcf0352340428e81011ea639a4273836f02be39b408880fe82c3026402b810586ca382a07ec0571c1603f468083651cde39d407e8d01086204147348375157a1a34387876f1cfa196c73a80fd1a0239bc55e86890d7e0414734800300ae382c08a80e7202e39b20a5c0fd02f504660af81111b5904560c381851cda03fe08c8dac8197092c27040579cde032c06980d10b5a39a406785211a02040c61d80030c32187c1ba8e7501ce2f242188de11bd20cac0b5826904e235e471e811500ae1d040e7838b0aa646aa001c0990386032c069800301a203fc70585ad1cd2052c61d837507620caa07fc14b187600e407f8e7706ea39d4292819f0cfa1afc0b4414b81fa040c6808e0b06ca03f46808e751cde10c407f8e770206382c29281051cd20dd40738abd0d1a1c3c14e847a81ff39d4073814b1ce203fc6808161020a040c7348e0b1cde10c40228e7b0bd20b4c38386850619058607f8d011cea052c738844b0006034c06880cb1876058470585ad1cd2064c07f81c31a0105866808c3b06ea068c18881090d621af415f87590cee05840b4c7391bc1058603e8e750896017c073851d1ea6139c6f081690306069c0b0872106ae0dc2186c0e706ca025a07fc37501fa03fc61d8e0b1ff239d4001814b01fe382c0808e690cee19fc38f86e5061a39ec3968e6d0cb639f42b785ce861b0404734829d1ce9052e0a58099813234020a5cbc901a6000c73d8e6f06ea39d4073843106f639a408381051c1630ec1ae81af1cfa052c32a8a5a835f113c186414b9cde39d4218808b1cf6000c1ba80e7019e2f2484683991ce610fc22484730a3a3d4c12584e7010237848c08aa7035e052c6d6437b800639bc73a843101162f240698e7b06ea0afc2f4837b07fa30ec08481930a5e3cf4031844f1ce639f48a384f321190dee833850b120e15f42fd419386ea39d40738e7b0eb217a488c4003800639d473c85231c16040c0838244800739e40018e710132) (ReplayFast.packedGroup 6 0x5673c800b1ce6003473884510722005473780390e0e00fc1e0805f010639d407c82ef06ce17842b482950b9639f423385de807f00540058e73001a39c41c886f70073000c6bc8049001639cc73a80238d8a10ac1da8553008d00560068e6f07aa39c473d84011bc200140058e731cea10ac07c80031af201241c8845100be020c000810f02ce004468080230dc206bc00a8e691cfa38f415884110f1639b43758fa30cce399c0e4827d04c1008e0b38183021e10ac024839100be020c38487071f821a7c377866d0d5e02f409583b505ee14fc0af848315dd00560058e730dc208dc734400d801639cc04180031af239bc024838f1cea03e4224842b001a0f541fe8c3b1cf64b6c8d586770d021564356870f1c7a1b846f08e6904f6043c0c1902d1fea0b241278e66801b000c23183cb072a00342548022801b419c0b784e48017000c6bc800d1c16002c01f8d008017025c0068003001630ec0bc9096801739d4737800b09fa003470580031af2102496d86770d5a3784087818302ce3c640af400b801a382c73a80f9000635e473c81890a4601a4737800b0d7a19ec96d8c3b002a067473840159cde1af433d92db187639e40068e0b0016000c25b80391b5900367378089000239d40068c3b00b203d496d86770d5a00540268e7108ba0e4c73d81551b5a012c07280c70302066473c8de11fb639b422687e706be058c27384268097022473a800d009a39c422e81551b5a39bc61d92db0cf6037c73a8c3b01ea016400081531cda0644122804b0b621e4c733404d829e112c737800d18764b6c33d80f500b2000425b8e79018e378414a807f03161a4a00ac0031af2042c086809a801b01546808e6f00160224000804d00f20f541fe8e711cf6017c1c6844b001a095c02d83c10ade11840128e6d002a39a407d85e905361d1c13486731bc205940c68098802b022400080fd0ca20452006c00b00020154680804d00f20ff4738844b1cde0e3402f83d5000635e46f0807f021e00540c7818b00da39e2005ce6f001605946f0807d1cf2063c0018d79021e39dc2588dad1cea0a9c07f400b81960154680800b00fa39e46f08e77000635e42558e751cde0fa428f8499015e134c258863f004636b400681c702ce382a057c51f089a0fa40268001015e10a40018d79021e1c44389869d0e12413c258847302ce36b407d8e0b1e8639a2065c07d0325002e03e800b1cf101f603e80551a02025e21d8bc90ca501f603e801f0eb501f6737845f000635e46f0810f00aa340473b8001015e0594827869b0d5a01f470584230f42139c0af818b013501f60018d791cee37840878183054e39d202ac0031af237840b580108083000c6bc803f82da0042005ce77187639d428f8e6f095a002c73840119cea39bc0608e751cde2af4343869f1bd230ec0018d790082015473b8011092a016c095803f1ce20ff401184de807f2af434386ef1f821a0c218807d00be00fc1c680bd076a199c0f4884a80b7000c6bc8057821e3782008cabd0d0e1a7c077804100ae00440964055957a1a1c34f80ef0932413c0088056807f112c21883d701cd008e28e8e75000635e47378023007e060402d8c3b25b603d433e86bf00aa113473c852f1c1601a66f081670351015673d8e7518764b6c340870f0a3a0fb47a78479085210c473480551a01016e07080010f7900fe0118e6f0a3a39d401f852f1cf2113402d8c3b07fa138c0b7825c80b74b6c02286811ce61c3c36f8f4e807f008c737851d1cea000c6bc8e0b01f2016c61d92db0cfa1afc7dc8dad007e166a02dc00307fa3d1c02d8dad00d2118c01c405b9cde39d4739842b0892020c07c851d000635e4000805b030a344c6808085107e05942cd86b90d761b0414a86ff0e1e0394159847708ca172473e406da3be36b2034c3fd20d9011696d866f05c100fe0b38de0804739bc73b80031af2126473d8f3b01022492005c40703a5000e0368023000636b436785348007000c011811703ba002a001ce6f004639dc00183ef1cf5000e0018de1008a00fc0788c3a807f382c7378023000601b428e8001007e19f435f87391a02021402992a5027e04f40f1859d00d101167378023000600045e480cb1cf2066c73a811901e230ec04b80451a02113c952822d1cfa1d7482287eb06ee081c0a240f1809e002409e40cb8046041201fc03f033d025e0118e7707ee1d64340870f0cfa1afc33c868501d201b428e8473089e112473e8e7301120d8c6f08e690e72012c70540239cde39d404b80cb000201b400180231876011422481c2819700040368003004630ec7388e7508960114737409780da1354005c00300150116001806d0a3a046496d866f1e9d008e78384d50015000e036851d000205940228d0100a605d47058de100fe060c7378e7501f206a435e867b25b630ec04b8e77004606ac0018e711b5a017c1c6844b022205a204bc06d008a34040ba8c68808b39bc02280ef1ce901160b2806d0a3a00040228e77012e008c7838e751ce20f5422580f0812f059461d8de91ce9000e78384d50005011625e80451b5a025c61d811b0005025e6f0806d0a3a0fc43ac867d0d7e1ce43678e0a808b12f42598e71008a022c0b28de1031604440658429012e1a0c356815f09ce3d6421f40cb9bc201b47b9804502ca147406580970d0e)))) (q (q (q (ReplayFast.packedGroup 6 0x2e82037d0c909b2135449d84fd09fe47d44984045a19213644a68045128601bc04184fd21aa10244a58f950b8a171c8b48946810701bc86484d9008a020c877811d0012005412c83148107432426c84d51276253425e8977011e245a037d0c909b224c486484d91102135449d848309fe45d447184bd23b223dc27685270812094c81384ae808b432426c84d51276253425e806f1262120c27f808f122e0114276406fa1921364877811d00b723340048ccb0029014e2db82508083016c3f2403d807a009c01fc8dd236222e201ec87b236221a201cc0090029000e25e90fb097a1e0401c8627234a12ac09b8f73000600f401f8f3d0c4e46947b98f531bcd00fe25e80d308ce02c43eb817b1e760df47bb403d8c4e469425581371ee63d4c058817b1e7a118c1ff4003897a1e0431391a514d63dcc001853d22e6101c3eb4003897a3dcc001817b097a1f5c79d837d2375000e31391a5011a077430b865d0cc205ec0da80030e2d00e625e8781095643ec0ee80c90292186c30f801d041e014c0f58425249e099401c894b00ce01b41738d0a807312f40ee86170c99005600881eb1f1222da008c03d0046281c4518011008200fc01c88af00de00541904039a05e0042011c011114a008c0ae88ae80470044020859f00dd004601c88af03d622dc7c488a3002222d403783210b3e005481a88a4802300e445781eb116e45cc7c48023115a227c45388a31166004429d84d9114a0c7c1d3829f0686157c441887f114100e601c92fd116900e62f081eb116e18e401c8a071abe020c4528151103a44144584083940e01f201cc8a703d622dc041824b067200e44514083a2e618e426b927f11522044452407f8c76357a008c623115a3e244518011219e0c7a011cf89004501f6452863b00fa229c03f8d5f102222a203fc8a50a8e18ec31187e322e6092c2ed84df1bca158c2df823902e24ba42858b630192009c981407d8f3a16f4355406f83d622dc7c4806f03d622dc03e84bd09b6135c452855b115101f60f59173116d01be0f588b70c723dd445681eb116e18e425e806f09b21a84452406f80de12f445681eb116e188c008857f02b2229a037c1eb116e228c03788a509b200e2037c8ad10ce228c25e91e4804701bc45888a30b5e005601180150ba222d2037c07d114a4a04037407d9bc6229a037d06b116d01b6090894a80d73f3447140698a8215d2033c91723e6220202fc1010481016e02d85b92495016e2dc805b142e077c91185b90bea196c1a6405b8b72016c02f809105be019c149828d01461fac2fc406780be16e432992fd0eba016c03382810881019e16f8613043e16e4147834b014610442fb405f80b616e420c86530c262b141a683510ad6028c198405b80b6498417f84fb091e1f3405481f480b700247c04059837606cc052857901c9015e3c688d080ab0fac5f9404d8e023c1c0bb404b8a7a05ea024c70102f501162048f66808322d401fc1eb1f0a22da011c36d1152008c45991ef1149008e451903510a2008a008c8a30022228200ad28709fa18e43f188af002a229445484c1007e1a644558067116a4a844ea88a6807f137c81840158c46214412588ad11520c8c00a8528807b07ac45b403ba1ee08dc2db91ad14e60e5c17d4039915a008c91988b68047188c456824b2202005600888a111521cf40d187af002a22ac3298179019a0a8c0bd802f256a1e8c19f4011915a22a400891730046440200ac8ad06460052008d0b70021008e45487af097a068c7bf8f61023a008c45383ad115e42c444188b32392227a011d107110605fc04588b3049a431413a88b5057e37aa00ad1e322a2047427f8f1b0a4e10242158177114e029c05082e480230edc45b400d8066007c109400b8a1e1a6415e8660800711941ff40019cde008c1ea80031af2005461d803b00de000c6bc800d1cee126400a8c3b001639cc1c7802300760f5473d803d1c7a0004362869d076610a42178d0124e2059402b904e801b008c1ea80031af2005461d803b00220034705800b1ce6020c0008e751cf639bc07a92db008a10ac002838f235619dc34085590dfa1c3c71e8dd90dc206bc2738e691cfa09ec8198465004a39e4736850302c1008e73a800b1ce639bc1c780031af2005461d803b07da4b6c0118678802b005473b8e750022002c73980031af239bc024838f07d210ac24c83b30d6a1bc427386ed1cf60204269851d032d005673a801100160ff43808e6f056e10fc06088f8802300347058155001639cc7388391001a382c0008dad002a12dc2598e791cee066c2979025038a059400880850e020f5473a8e7b01ae0c5c3288e7c802300446804015987600546d68e71096e12cc73c8e7707c20034705852f0336000c6bc803b001639cc738839108a239d407a806b0cee1a0437a86fd0e1e489c3b2841508ea171c2738b491cf9005673a800b1ce610ac737400d9cde0104680800d1cea148c0058e7308a6062421580451876030407c84730e161afc0d48165107d00360018d79002a39b46f08167021e061c0068e771cea0a9c7374015801a39dc73a80011cf201046808085082239f41bc80f9002a39c40058e73072239ec2f1910f1f821c241ee4015800202142088e7d0342002c739846301ca15ac1578e671cd2179c0df8e6e801b005473c800d06e5) (ReplayFast.packedGroup 6 0x45609d81408227056c02c40b783d602dc3b5411180163e1a05bc009016e414a087c0190f49042e141834e820f3f240a58078820b0be40e08e2701ff07ac16a40fd9dee3c3c1f68ca281f700d497c813c81eb3f3400a40f18f1a356a077c2ad00b103a6013878d1995039e7e6803081af00547ef8030819b08441e540cb8aaa1f0a063c3cb02e1030e28a873f1c9503061588284817b0aec8d140bb90ca22240d28892815302a407a80ef17a502a661380e919e502961d392e10abd02462388058807f11bc1948370807b0a5c0e69124806300c446c86470c7200fc470803d1abe235201ec03111b2191c31c927f00b24bf446d803d1d2e237a01fc03f00b2024446a80a51022234a052d22f11b616f46f288dd0ec6237a048c03f0062236400588d70c8e00f426b80090a62120c00a84fd0122234c05288db03f601fa052c4d70f01024646b8f3311bd00fe01888d92502191a018c03110d6191c01f8543119d00fe7c486468063237c01f803111b900fe323803f11b61f8c8e585c511c200f410c80a8807f191c01e803f11a618b44439167001207b400a403f8a76191c01e8a2111aa40d46b080588063191c31c803111ae00fc46d80c311a6378c4ea80590c96235201fc03111ae13fc2418f33205e234a018c5410ad2191c31c87430c66029401f80330062123c05e88db0ea6024417880c1140e016411480bb073a286447040c1a03a235205ec0330a8200f43a180c311a6378c02c80bd00761c8a052c541014a236c06088d30187191c3168887007a211495b88e1099a0052060c03d041602f685188d4814b00f481788d3014a121c47040af92e2108201fc03f015e152c05e902f11aa12fc23f803d11a6126c26891ad11c102f62a586470c72188c2448a0703aa016456780bb11c102be323862311b602bc4438f2d2602234c470846f0b8e030a057c00911b600f4053d2b7002900fe2b486470c72188c3a180350f4218b4443902f11b615443ec803f060a005201fd2b7007b191c01e803f11b6281c02c80a711ba166458a88e0814f00fc46d80a723962382053c647007a18ec6af88d9007e236c97188d3140e01642358547259a482444388cf16de1f8a01fc03d0c8e00fc470859f0147281c02c403f8c8e00fc02c859511ba18ec90485d122de0a942f6403f8c8e281c01ec009002a00f446c88df11aa11fc32380a300b2214401f40a3814e238405188db11aa166440888dd01534b8c469403d91aa028c46d847f002a12fc90f851d002a237c85888b90f9200f2053c0a325fa236a052c5b720a6191a051c8df11aa002400a8a091171026e01d84e480ff18b402c809b113601fc44791ef113101fe03f8897110a0bcc31985390016494c448409b80b20d1c82985b9111a2044447807f1bc6225a02cc059120902661b88fcd057e0794830828c80b301643118047013239944834099808e016404c85c50b8e1f8c48140999176002400a926f00b2011c31c809b0132222c86c8b0d044d026604c80468137011c04d888b01332084023902f117602644728009002a028c0058b7311f9028e2f081512591026e04d809911ca178402c8639008e43642df89b3059e499c1b0409b80b2011c04c88e50c460b148d2888a81333e2402c4097a2f20f540fc402f805e06f2048c625025d023e93d8545048102060f682c504f20c540b691e080a7368c1f68d9c8017024487781eb13f2002c79780968017026404b8429011e0244040800900161ff42ee850f0d8e15e46a0851d00a61d140728daf0a42040c3c684e31b2a2fbc6c983d510da4b72029c47d011e02040048053012e143c00586c7097a45bc817809b0f1a0294051921f13d9029624e8a548147028c18981ed243e2e3a051d21f15cd026e4b98975134a257c4d1899f12aa0b140f68ba68133020400480530675025e1c3800a8123002c332800b0122151c004863d0e9219140a040918a1e4abc004800b0ffa023c3a4813d0282013c31384890271023e332800a8103002c2bc82c300161b1c28787fd09b635042bc85dd010203946d7863d02061d24311850b24c207dc10040838026086c8bc859f0ac9020615d85108017002c6d7406f80de25f44cd406f8b2a16644ce405983d62422005cd410a1e002c03780590a6248f426d83a3237620740128047020605c202cc08300b20664004805300de35042eb82bd0d16155408184ca80df01bc02cc50f00b101be037850f011e03440698103023e0202047cd410a1e020c047802480df350403791350aaa024485586988123143c047c46109ed01be083850f0cc2198c30b84fb08c201ba005c50f09ee002c041c7cb0d31002e97e84610016177a040c00900a6132a037cd410a1e009402c400b8f96002a029cd410a1e014c6d7868f00b31f2c33040538a1e1e4427b40458102251a020c0590a6900ee022834709b243244a584d92192002401d825909aa24ec03784d92192002401d894300a60114507820d0812010417390a880df00541d587e921dd00ee0228815239600ea029c045053e135426c90c9008a00243b68053002a09647e6834311c5011686484d9008a245c26a893b129a12f4037808e808b011486484d90eda020c0a389428107136426a804500120054864893b097a154c0418931236a09645bd8314810746d4013801511c60bd4244855304b2)) (q (ReplayFast.packedGroup 6 0xc07789290ea221d400480f112321e6c93a8875001203a40f580030ea203bc49480f10f3616f404e8011243243d2078c4d703ba1efc255848d063a1cda077c1eb01d2010400140e981d2018497e8041125103b604e88ea81d3249c43a80e9013a23ac0d28f7906a600e449791bb08e20bf2074c09d10ea07ac5858b9d175200e426291e481cf031479640d79236485400a40458ae20112064c22501c903163118060816f00244598fe1001222cc66588c8814b18e403040a38266089a04ecf8900c1026e4dd89a913c248744a9409987a604d202bc00900ad022e983866080d7144c076404180720f54020806b00da207431c806b00723df411d817080db05bc117806c80d7002400a806b148201ac045900d137d022e01c804124ee37ac0528a9e810308848b7406d8c722062035c3470081019e2848a3904cd016e24f8d331bd6030c3da40478c723df48b785d10baa17b2020c92f0082246401c859f1d2e24b2020c039125e16bc4198926807300e449781eb25fa011c02d85b9008218e43258f75097a01aa02dc1eb25fa011c03385fd05d2016a033c6390c963dd425e806700d724a448692591231019e12592a11bd6174421e91470476100202dc05b161500e601c806183d6010201cc0a311fa18e432688eb00c200e44948919118211fc31b89ab1259018600480150c7245cc25e800900c200c44608355224e22442df809880c349fc03380610f3621d2033cf7f12310186858802680af065420f40418082000c04d8003127601841d54041801201043c68003013901462ca80588083000c00480410812249449d8057126201440d180c50d6d014600480150006252c028802700620b9c49d90bd0082102402b893109d20314294405789f213dc06284911f05014685880510082102422140519286245c001892515d224ea020c04100a2253402d81d111ed014602882490082252c85493250256250a028c05b11ee0104492800300a20794171805712860b6c36a828b122e094c045843880af016c47b81ef00810146020805100b607bc47b405180b623dc020894305b6252c4928009002a480448b83151a0a1e32020c0031296002400a889d0082015c173826f00a1015e4a5800900ce015c12c85b50a824a6c4a340578012005402b80e680cf002400a800303ca01440f280b6808322744a5804103ca019c173827680cf079402bc009002a000c028c0270f1a0c52020c009002a2274001894b0082009c1738051241e40bc4a140518006249449d8917215a253497e87f71285010644e80090f1a050402b804100a2088c05a854501a6007c2108d7104d6362a028c0090f1a014403540418012015c44e804100ce10ec13b894b0012484c12c4067801205043c68d7100a34acc12c4041801205043c68223016a0344069801d003e09842108d808007002406b80610102002c0368041113a019c001878d0282088c02b80d101a602d40808423003a362c6b8826104d63602001c0e925fa253404080610082019c005806d122e000c1bf805908da10d2001c05b11ee03a4004800b00c2000c0408b7d0082019c03680d70c1e0324696803b00b24a6c4a383cf00a103a600480610102002c5be804100ce01b448b80d71286096421b8cfb0c1e03a2020c061001601b4498891700b623dc4a5876d01de42c44a1853b211616ec4a680f1007601044a385c722c103c63fa805881df02044408009002a249490e88cc8103018406b8081073624c4077892500c2016c47b891712961e6427e872681df020406b876d0299020602d88f700c2245c4a1808101de0e9c484803b1ee503be005805b11ee06e4030891700da05ec04584368103250c0308917124a0eb4492805b11ee06e423f85970935018606b805b11ee002400a80610c122274817894303620202030c009002a018466588cc80c3252c08e80090f1a01844a1853b0236189c796900f04b203bc2ae40e9874e0dfc48440d78012035c00a406b80120c5400a405b80d624c44a5805b128614ec004801509062e34466405b80b64bf44a640819f6a00c202dc94b00120054074894301e2016c44e8259058a02045d388810362191a078c0e91286252c0358931122e01b47ca85c50b8e251c5c8916880b7016c00485c101e2422c3c640f1801203dc00a40e9a162252c074803105ce3c7c46640e9913a0b142f08009002a0db4078891701ea146c1398353049203a418740f583ca4aca078c89d129601ac498840d1b4e251c48f8009002a17841b6851b06a60c3c78b824901d30bc41a540d783ca048205bc031001203d2035c06b01ae046449280b70c8e002400a812d06b62202035c06b0016045a035c009002a002c05b864700d6250c46690b101d102de004801501e2002400a8fdf00d6250c0048015124a048c0938129205e02da08cc00b018902de0358943122e252c05b90b1113902de05b8009002a002c7e6892505ea139c3b38aa9229a079c1ac815f018a1ac47b083a10cd901ae035800b0aa60462035c0d700d503c617a915b21dd035e005809b813643ea035c55300120054078812d00d6035c12c811d21d904b60058009002a009c07bc0f7119903c6004800b06da0be4078412ba1b2251a090d00d119903c60a081c105aa03c208dc03b0955046649d89171286045c5748924822f24ec04d90fb0755) (ReplayFast.packedGroup 6 0x1b403040838016018203ec46b00b101be0f5880280d712240014053860202ca023c4fb000500fe02980bb005d009609091a680470b1401f400ba2e6136c02c800b02e245cc012851309b6011c83380c500461f8c32d85dd0ee5008e31c804722e6136c012802320ce418c326802d12a2170c829400b804a144c28a917309b602e400580c10f2d002e005917309b6092c11c80b90e02008c012852f00b2135c02386390012419c7a3906325361934119895100660e5c57281fd02ee0984041809a80bf0bb4446400ba2e6136c12582390e02008c02c84d7008e014c02f800b07ea01ac75c8e5f1a5e01bc8e0823303963a1a037c023085e0444784406b804645cc02384db00b222341ec8111104d002e02f917309b60164380824b0472014c011802509fa011c00580031de63b8c446806b077e407c500929b13f901ae2cf8595113617ec2e8901f1401017e8b984d7008e136c02c8701049608e402980250a5e00bc011805f025201ac44683df1a4210b40888ee080d7092c11c870100b2349472b8ee701f2092c119884d1d020c940c2832680bf0fac1fa83d71a56397475b84312382072c1198e8480a7014c02f83eb07ae34ac72e82711d6d017e094806f07be34941388e5680a7014c02d83d91d5a394c1388d2280b73ae472f82711a5d014e6948eb304e23962017c02f1c6238e41ec8e2a805f00bc71683df1c5100be1f583d71c69008e017802322e6135c26d80250a5e144c00580d100b2014c7a38427003e01e40b840538012050402c81a705ca007c063402f804645cc26d80250a5e144c02c804902e2419c26180c4804745cc26b872b004a14bc2898515001600240728023014210fc0bf8ae51e89008e12580090c72002c023917309b6135c0128513005e016c0298233047208ec3808141034e3d1c21389930066162c130802280a7050402c805322f215943998fe30b3e029a017c5bd22e6009426d8059008e104c6f2867320ce05c2012c025205e00948b986391eda4a1c26d805909ae0024017817104b64ba4232929b005a2b943cf81e500a64bb4806807c805f011c012802f1eda098412586390c9a4bf48b9866106a6136c02c84d70016000c0048701047608e494d85630a6e025c009801500be2dcc465405fa24e16644784025a2e63db431c866109b6092c012849f22de207409a80b90f3e0362012d173250e18e433084db00b2135c023800900be14cc0db89e3004a195c380881d02e1017e8b9928709b601640238639001201ac339817104b64ba42c0801f001a017c056406ba2e6135c004814104964a1c2e28f6d09b60164023800b0006036c7a392e9087e00cc006826100d6030c029823b0105036e12586390cc204d406ccfd30a65030e004814101371ccc176809a804b00944b8882b20a5025e4478811111901be72882711a41011e023917280ab305c2748c7e808f011c02a8239049501ae8bc80970aca3f8c2cf8f9512b63bda02ac4db00aa207486c804709b6015440e85790c7203d430e84d700120f2c572802d00b2002c001834701ce092c029822b046a1f3c0fe85c50126075c06180e5021206dc2979179012e15947f1859f1f2a37fc27480fc80ab136c0644047808e0b748b9804700d60364289805480d7136c02c806b005a02e4063406b818218e407280cb1c95019e037805880ab3db494386390cc242c402a80e5004a392a02ad28708ca015411d824a80ab136c1004047801618e4023828b01b601ac9148531250e3db402c84d700aa1194033853325fe1f140be8f0702e101560ff80470c720a2c06d806b0a62135c7b68661001601541b4806680d7145403540db808e1ffc8b984d70016011c94080db020614cc85884fd068e000c0248111025624740968071131a3ccc4c1412d8012050402c86f3002d04ae004814109fa01640018481025604bc096884109dd04be0a0856505da2452096c46d122647bc488412b813e000a094ceb107be3aaa06dd28101a6011c14580db0c72031407a834904823ca47bb40dba50203260b88058813f21e443989d510e10156072856b144d011e0ff863922e6136c26b870100b2011c02a80c302e2027c40e80930af203240eb4047801618e402380da80ab45cc26d80e709ae1c0402a800b0c72436406dc0a304810156004814100b21c040b88f470126090414188c70252014e02980db00aa2fd2029c05317ed04a68bc8565012e3f8c2cf85aa818b18e400480f280ff124c05940238516008c062821b00fe2252062d1790aca0cb45bc873280af031402b40a3818a028a091c0c50329019e0628066824303143db411b818a1a5208cc0c5058d045e06282b881e7031407940ab818a02aa080c0c520ed03de06281d881eb031428540f1818a1b72077c0c514a103b6062873a81d303140ed40b3818a1882049c0c50ca50106062870c8007000c07640398b320162001c061012600e44609173125a12f403080411252224400191c90062009c81784d7121a1aa448c409380c201040494003800622440778093a16224a2001c09d11d607ac074800301de24a497e892f058a03c4486809309ae281c8188059125611b4969409390ea03c44868093013a23ac077892925fa24bc1628269001205043cd80070a8a02cc93d80b501a2034c94d892d003a007c130841f0bbe3632078c1eb01d2))) (q (q (ReplayFast.packedGroup 6 0x1214036809f00f501b6004924701160474572927300d9026604c8065008212f404081a3016a028c27e85290909026604980290002170a014c0650102151c00490d90052026401d929f041201fc07b8497266500a686c8065010602d403f80271bca16f401480830102137c030806b003902262ed84630111007e7a3802b003d027606880b28123028c070800680fb05cc03e8091130d01c6231861f01e9018604e8070808f0274023402980520182006c00d00c1030e0628060818302740ab40bf813a03ea005c09d0016018205dc09d017502f6030809d0605001e0038060816b0aec03040b3813a1d3a058c09d0fb902be04e8718815b02743d640a9813a1e12053c32f00c1028e04e82cc8143357c030409fa2020182007c09d001d026e93f80608133214403040979ec6018204ac97100c1023e04e931c811b027497c408b813a4c4a044d28700c1021e81a8060810b3dd403040818c76018203dc09d11d101de04e836a80eb0274476407389ae0182032d03100c1008602182710d963f4433a86e303e20084364406399963dfc45f405b8476012a016c02d10e5015e14c812480ab2074030403380b608f2018ca0700c100b604e8061010623a42a1891a802f005c207802d0f663542015c03300ae00c402a802b00c6307202acee909d237ea018c031005e015202bc057006200bc6424057993a00ac778403380ae2684019806480e30b340389039212101c6045909080df187430c858708ca203a036c01d0eb6000a032ce011e1e13a47844063992a13a464e405f9f1a1b3202cc0850c91015e6518335183d012e1258060801b46ec7b1800d01be4242023c7ad00421e12022c06b008d00fe1eb8058806b0f7c02c403387da0162018c3f900b100be1f58058805b0f6402c402b87e60162012c3bf00b100862cf8058800713d4001401f89ee000a00ec4f90005006628c80028023145c001400d80020d82005c00b0179001e000811e800b3c1c2544001800e0d1c05280050bfa000411d80108003020c0138005073e17f4257801905d60004184802100ea00340428545015a07dc00f809880330354065400d801a00467be8060801b12bc17c800106121acc00285fd046a18748ee82eb095e0e7c18387950042187c03782f10106009c09a800d25b201ea006c135010617d401085e10cb6419c1ea84d907a6451c02f802d087e1a2c28c80b7001a004405d400d826a451c21f8009015200343f8867f0e2a007400c8247002e018c032401d865a0c646b340118012055c3d680190022085200cc00300e21f4402b401183da0042002c0010042187c0378083004e16dc2dc809d004a0704002808f003217cc32e801d1eca1ed200ec4630269006600c80dd0bf5001604180611efa009c7ba85b900020c1c3ca80090ce608ec11c801d0112001405c810f00261364025401d80c23df43c782390476020c013867300020c1c3ca8025061202740e085b90b6e0084345807300ee00d44118059006200bc02c800924ae06b4036804a8003493c00085b717150006019802b003a020c0138021000217f42fd85b90bae02d4022808100ee040c02c83cd21e601847be8239007d0206084807f813a0702022c07b158a1a2a000c083004e00841748117026a08c411d8f7d01fe04140e08001008a389203dc65d0cc20da43454075880e044a02bc96112d227544b1402586d2037c3b94019803200ac004824125fa084a00dcf070952137a006cc2117f6308c60486a71849001e1a3801b00c218e40418f75000e137c1fe8024800f018431c8f750012008497e8007003600340518083013a090426f80c1068a17cc17d80610c72002408d8400801b046400682550616154403f40258012018431c8f7d013a020c0038289066e3dd400d84df04c6008405192fd000608ec03a8239004a37ac4b280b100ae05ec025821b00260cb403d809e80971ccc025406d8436004c196859522f100c63d68157052202ea00dc09d000e018431c80830036180c15d82870599006e03086391efa008403086390c960164003800325fa006c8dd84fd009a12f41a38483006201b425c893c80db002400a84b91f6a225a026d17300c1006e030809d20ba008431c864b103a0164041806d047602e411c870100f2007400d801f056a07cc026803e80db018401086390c96207497e813480bf00840048ae505f5012e10d805e800f018431c864d01060d1c0038101010e01b48d1804a80db008403092fd0c720d1c080806d0496192c00380870f42002404180810da61ed40468241054a1cc4200408d8012003411c877f0801020600c808d028627da003c06100da18e432581010052002408a8081010a001469a8da10e96001c2178d9c8103021c030806d02020d1c31c86d3040a02042fd868b1f12008404181c10e69020604380610c721b4c2f980811eed021e03081010052146427b406d80c218e40368f7481030b6488d406d80c201b42448101005213e2037c0e9044d01b604184de805318e40048123015d008631780810ba201b403791930c7a192c97e8569010600242f08087003200a40428089000a00840a189f71a6a35d46d08da51b0a001c13781cd012901be15f84a506a60204973837100dd0206174806d0702174425280810106025c05f861d0a9e493c88d4097a2de020428b87b480db) (ReplayFast.packedGroup 5 0x34003800300de012c18380a1026e02fc1e4802880070014043800d0102028400180412116002c0bc82a302f6041c014801f2122033c1b4810b1bcd001e0028081014202340098052800b002c038800700b6001c018806d0e0200141e8800f003603043198011004a39746958eb704e202ec1a380af0152171c034401b800e00c40368701000a0f44005801d0042381c7108e3119e6012c00d4021800e00c40368701000a0f44005800d067a00d46778e051c3e209402182710bd2012c707821d0532072c01e87bb0eaa3d5470b84291c5e03c471b401d800e00c40368701000a0f440058e351c46382467a804b1c26009402e401980da1c0400580191c0e38847188cf30037384414c81cb00421de200cc00b005e00d47144017801638e471a803f1c59004601c805101524bf405640058062001c00980d30009003e018800700160122003c007006200a47a390670055001e008800f000d004600780950089003e009801d228e000c00481e1109204d2001c00b00260034001802702f6017c00c801100b1002e0058017003601cc01d800f07a2032200dc01303b9005e00980170076077200bc0131f9212a2009c00d0c2e187c05080850946004c047807e8027185c04284a30076028430d800107b6006c009870100da012c02d85630b1601540bf804701a6025400b807900ce00dc0d3807d1b8638e47438f011a5e3ae46d180331e1204340c280eb0182085c02b40558c3e213c00640478c36185c00d804b0b1602840359091000d006e30b80850076187c02a808901e9004e30b808500760322006c0a50012006c009803101e600342a3919500ca158a00dc0e301c201dc04b4013801a00c400981350112030a009c00d0012002c2b480310106029402d870100da02e4025801b14ae014c05580470516004c05d8cf51c26388c02e8e08808f02940068009009600c452b80ab0172006c029806d0e02016c00585690002020c03d8047005e38446798e211c0e018470d407b814a0024018800d0096006c05c806d0e02016c00585690002020c02980ab008e383470a8e031c3a33b4030cfbd052e0734010401b8c3a4c0c975400d80620154064804d0002020c0528091001a01ac00c809d003500360528091010601840d0800c80e301cc29a404b8466012a036c23900950196115804a80531004064400b8016020c03f400b8102002c04d8029014e1c040be402980ca0204005809b0a5e01ea005c06d00ca00a404084df001602640388fc900f501c605e84a88017003c0cd800b026a42447a380710039022e05a808a81331c0403dc01f019101b6032803b097a068c04c80e7016a)) (q (ReplayFast.packedGroup 3 0x4bb431b80110029003e001804d000e00140048015097a3dfc23f92ed0c6e003c8bc8011935602da007c00305e6001409392e31fc21f4443d400d8006001403a80b12205001e02684bd000e0474001800900c60052005c0030012020c4918939220604742b280078106022c0bc4005805a000e00984a9000a021c00180d31e0e001a001c00d00260014040800b061203bc07680870012000c1a8809304fe09242a380cd0052012c2c485c5001e006400b400f8006001404080a1015a3f2c057400b800a021c0048003027a013c00580cd0051002e0018009027a013c003c005011200a2001c00b02f204c400280810012) (q (ReplayFast.packedGroup 1 0xc02684bd0012002c00380051efe003c00891792162000c004804d010612f400a8005001a3dfc093887101ae029401188648023000c002847f0012) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29545 : (runProg 6 (evenMask 217) (s29545,get4 s29545 0) p29545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h91 h94 h98 h104 h107 h110 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s29545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4456 u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z902 84),(R Z5303 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z6752,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u57 Z2940 57),(R (R (R Z7390 u77 77) u104 104) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4749 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5433 u91 91),Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R (R Z6858 u98 98) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,(R (R Z7610 u98 98) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4843 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1268 121),Z5596,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2403,(R Z6961 u28 28),Z2403,Z2403⟩,⟨Z3665,(R (R Z7825 u104 104) u116 116),Z3665,Z3665⟩⟩,⟨⟨Z705,Z5000,Z705,Z705⟩,⟨Z1649,Z5768,Z1649,Z1649⟩,⟨Z2658,Z7112,Z2658,Z2658⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4543,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z943,Z5344,Z943,Z943⟩,⟨(R Z1920 u117 117),Z6780,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7439 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z288,(R (R Z4785 u12 12) u76 76),Z288,Z288⟩,⟨(R u7 Z1143 7),(R Z5457 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6879 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3417,(R Z7673 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z447,(R (R (R Z4864 u12 12) u76 76) u117 117),Z447,Z447⟩,⟨(R Z1337 u94 94),Z5656,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2461,(R Z7009 u98 98),Z2461,Z2461⟩,Z3818⟩,⟨⟨(R u71 Z751 71),Z5048,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1717,Z5825,Z1717,Z1717⟩,⟨Z2680,(R Z7161 u116 116),Z2680,Z2680⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4651,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5365,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6812,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3079,Z7503,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4805 u12 12) u76 76) u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1184,(R Z5489 u91 91),Z1184,Z1184⟩,⟨(R u43 Z2244 43),Z6898,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3475,(R (R Z7742 u28 28) u98 98),Z3475,Z3475⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4891 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1464,Z5684,Z1464,Z1464⟩,⟨(R u57 Z2518 57),(R Z7056 u77 77),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R (R Z3992 u12 12) u76 76) u91 91)⟩,⟨⟨(R Z807 u76 76),(R Z5215 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1788,(R Z5864 u117 117),Z1788,Z1788⟩,⟨(R u126 Z2818 126),(R Z7276 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4304⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u117 117),Z5395,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),(R Z6834 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7561,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4823 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,Z5530,Z1222,Z1222⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z6930 u77 77) u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3546,(R Z7797 u98 98),Z3546,Z3546⟩⟩,⟨⟨Z623,(R Z4955 u91 91),Z623,Z623⟩,⟨(R u127 Z1583 127),Z5705,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2607 u98 98) u116 116),Z7075,(R (R Z2607 u98 98) u116 116),(R (R Z2607 u98 98) u116 116)⟩,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩,⟨⟨(R u65 Z856 65),Z5258,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,Z6725,Z1825,Z1825⟩,⟨Z2878,(R (R Z7322 u28 28) u77 77),Z2878,Z2878⟩,Z4376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4489,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z906 84),(R Z5317 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1871,(R Z6764 u77 77),Z1871,Z1871⟩,⟨(R u57 Z2947 57),(R Z7409 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4771 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R Z5441 u91 91),Z1121,Z1121⟩,⟨(R u121 Z2115 121),Z6863,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3376,(R Z7633 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4847 u12 12) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1280 121),Z5615,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2412 43),Z6975,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3691,(R (R Z7835 u104 104) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z714 7),Z5013,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5774,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2662 u116 116),Z7119,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4561,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z997 84),Z5349,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1924,Z6794,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7461 u98 98),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z292,(R (R Z4789 u12 12) u76 76),Z292,Z292⟩,⟨(R u7 Z1149 7),(R Z5465 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2187 u98 98) u110 110),Z6886,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3428,Z7699,Z3428,Z3428⟩⟩,⟨⟨Z460,(R (R Z4877 u12 12) u76 76),Z460,Z460⟩,⟨Z1353,Z5660,Z1353,Z1353⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7017 u104 104),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3825⟩,⟨⟨(R Z780 u12 12),Z5197,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1725,Z5835,Z1725,Z1725⟩,⟨(R Z2691 u20 20),(R (R Z7178 u28 28) u77 77),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z4244⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4668,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z5374,Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z6817,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7513,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u20 20),(R (R Z5495 u91 91) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 Z2250 43),Z6904,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3498,(R (R Z7749 u28 28) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z493,(R (R (R Z4898 u12 12) u76 76) u117 117),Z493,Z493⟩,⟨Z1484,(R Z5689 u117 117),Z1484,Z1484⟩,⟨(R u121 Z2541 121),(R (R Z7060 u77 77) u98 98),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4004 u12 12) u76 76)⟩,⟨⟨Z811,Z5235,Z811,Z811⟩,⟨Z1803,(R Z6410 u28 28),Z1803,Z1803⟩,⟨Z2829,(R Z7294 u77 77),Z2829,Z2829⟩,(R Z4323 u91 91)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z4736 u12 12) u76 76) u91 91),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1076,Z5400,Z1076,Z1076⟩,⟨(R Z2024 u104 104),(R Z6841 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3318,(R Z7578 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4828 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1226 84),(R Z5562 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2310,Z6934,Z2310,Z2310⟩,⟨Z3613,(R (R Z7803 u98 98) u104 104),Z3613,Z3613⟩⟩,⟨⟨Z654,(R Z4960 u91 91),Z654,Z654⟩,⟨(R u127 Z1595 127),Z5715,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2613,Z7081,Z2613,Z2613⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨Z873,Z5270,Z873,Z873⟩,⟨Z1829,Z6731,Z1829,Z1829⟩,⟨Z2897,(R (R Z7335 u77 77) u98 98),Z2897,Z2897⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4505,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z910,(R Z5324 u91 91),Z910,Z910⟩,⟨Z1888,(R Z6768 u77 77),Z1888,Z1888⟩,⟨(R u121 Z2952 121),(R Z7418 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z265,(R (R Z4776 u12 12) u76 76),Z265,Z265⟩,⟨(R Z1127 u94 94),(R Z5447 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2128 121),(R Z6867 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,(R Z7641 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4853 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5640,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2431,(R Z6982 u28 28),Z2431,Z2431⟩,⟨Z3726,(R Z7849 u116 116),Z3726,Z3726⟩⟩,⟨⟨(R u7 Z722 7),Z5019,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R Z5779 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2667,(R Z7131 u28 28),Z2667,Z2667⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4576 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1002 84),Z5355,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1937,Z6800,Z1937,Z1937⟩,⟨(R u57 Z3022 57),(R Z7469 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z296,(R (R Z4794 u12 12) u76 76),Z296,Z296⟩,⟨(R u71 Z1165 71),(R (R Z5469 u91 91) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2196 43),Z6890,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3445,(R (R Z7710 u98 98) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z473,(R (R Z4881 u12 12) u76 76),Z473,Z473⟩,⟨(R (R Z1363 u28 28) u155 155),Z5666,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z7032 u116 116),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,(R Z3914 u91 91)⟩,⟨⟨Z788,(R Z5204 u117 117),Z788,Z788⟩,⟨Z1732,Z5845,Z1732,Z1732⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7239,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4268⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4686,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,(R Z5378 u117 117),Z1038,Z1038⟩,⟨(R u7 Z1990 7),Z6822,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3204 126),(R Z7539 u98 98),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4814 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,(R Z5506 u91 91),Z1210,Z1210⟩,⟨Z2259,(R Z6920 u77 77),Z2259,Z2259⟩,⟨Z3505,(R (R Z7754 u28 28) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4925,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1498 u77 77) u94 94) u125 125),(R Z5694 u117 117),(R (R (R Z1498 u77 77) u94 94) u125 125),(R (R (R Z1498 u77 77) u94 94) u125 125)⟩,⟨(R Z2556 u117 117),(R (R Z7066 u77 77) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),Z5248,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),(R Z6715 u77 77),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u127 Z2856 127),(R Z7300 u77 77),(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4740 u12 12) u76 76),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1088,Z5410,Z1088,Z1088⟩,⟨Z2047,(R Z6845 u28 28),Z2047,Z2047⟩,⟨Z3323,(R Z7590 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4833 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,Z5574,Z1235,Z1235⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6940,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3637,(R (R Z7809 u98 98) u104 104),Z3637,Z3637⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4975 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5741,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2623,Z7089,Z2623,Z2623⟩,Z4060⟩,⟨⟨(R Z887 u20 20),Z5290,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1833,Z6739,Z1833,Z1833⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z7343 u28 28) u77 77),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4516,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R Z5336 u117 117),Z935,Z935⟩,⟨Z1899,(R Z6772 u77 77),Z1899,Z1899⟩,⟨(R u121 Z2957 121),Z7428,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,(R (R (R Z4780 u12 12) u76 76) u117 117),Z270,Z270⟩,⟨(R u7 Z1135 7),(R Z5451 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R Z6872 u116 116),Z2151,Z2151⟩,⟨Z3390,(R (R Z7650 u28 28) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4860 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,(R Z5648 u117 117),Z1317,Z1317⟩,⟨(R u127 Z2443 127),(R Z6995 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3757⟩,⟨⟨(R u71 Z739 71),Z5040,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),Z5817,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2672,(R Z7146 u98 98),Z2672,Z2672⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4627,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1010 84),(R Z5359 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6807,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7481 u104 104) u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R Z5483 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u43 Z2210 43) u171 171),Z6894,(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,⟨Z3469,(R (R Z7725 u104 104) u116 116),Z3469,Z3469⟩⟩,⟨⟨Z485,(R (R Z4886 u12 12) u76 76),Z485,Z485⟩,⟨(R u84 Z1438 84),Z5670,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2509 57),Z7044,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨Z800,(R Z5210 u91 91),Z800,Z800⟩,⟨Z1738,Z5855,Z1738,Z1738⟩,⟨(R u126 Z2812 126),(R Z7268 u98 98),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4288⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4701,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1050,Z5391,Z1050,Z1050⟩,⟨(R u7 Z1996 7),Z6828,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z3256 127),(R Z7547 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4819 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1217,Z5524,Z1217,Z1217⟩,⟨Z2282,(R (R Z6924 u77 77) u98 98),Z2282,Z2282⟩,⟨Z3522,(R (R Z7766 u28 28) u116 116),Z3522,Z3522⟩⟩,⟨⟨Z615,Z4942,Z615,Z615⟩,⟨Z1556,Z5699,Z1556,Z1556⟩,⟨Z2576,Z7070,Z2576,Z2576⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),Z5253,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,Z6719,Z1821,Z1821⟩,⟨(R u127 Z2860 127),(R Z7308 u77 77),(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R (R Z4356 u91 91) u117 117)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4745 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5419 u91 91),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2055,Z6850,Z2055,Z2055⟩,⟨Z3352,(R Z7594 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4838 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1245 57),Z5590,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2346 u77 77) u110 110) u125 125),Z6950,(R (R (R Z2346 u77 77) u110 110) u125 125),(R (R (R Z2346 u77 77) u110 110) u125 125)⟩,⟨Z3645,(R (R Z7817 u98 98) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),Z4995,(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5761,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2652,(R Z7097 u28 28),Z2652,Z2652⟩,Z4080⟩,⟨⟨Z895,Z5295,Z895,Z895⟩,⟨Z1837,(R Z6748 u77 77),Z1837,Z1837⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R (R Z7360 u28 28) u77 77) u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,Z4428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4464,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z903 84),(R Z5308 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1868 u98 98) u116 116),Z6753,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u57 Z2941 57),(R Z7403 u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4768 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R Z5436 u91 91),Z1112,Z1112⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6859 u98 98),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3372,Z7614,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4844 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1270 121),Z5606,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2405,Z6971,Z2405,Z2405⟩,⟨Z3670,(R Z7828 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z707 7),Z5002,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5769,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2659,(R Z7113 u104 104),Z2659,Z2659⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z947 84),Z5345,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1921 u117 117),Z6781,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7442 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z289,(R (R Z4786 u12 12) u76 76),Z289,Z289⟩,⟨(R u7 Z1145 7),(R Z5459 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2166,(R Z6881 u116 116),Z2166,Z2166⟩,⟨Z3422,Z7675,Z3422,Z3422⟩⟩,⟨⟨Z450,(R (R Z4865 u12 12) u76 76),Z450,Z450⟩,⟨(R Z1339 u94 94),Z5657,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2463,(R (R Z7011 u98 98) u104 104),Z2463,Z2463⟩,Z3821⟩,⟨⟨Z758,(R Z5052 u117 117),Z758,Z758⟩,⟨Z1718,Z5826,Z1718,Z1718⟩,⟨Z2683,(R (R Z7165 u104 104) u116 116),Z2683,Z2683⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4665,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5366,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z6813 u104 104),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7506,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1196,(R (R Z5490 u91 91) u117 117),Z1196,Z1196⟩,⟨(R u43 Z2245 43),(R Z6899 u116 116),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3488,(R (R (R Z7743 u28 28) u98 98) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4892 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5685,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2524 57),(R Z7057 u77 77),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨Z808,(R Z5217 u91 91),Z808,Z808⟩,⟨Z1792,Z5866,Z1792,Z1792⟩,⟨(R Z2821 u117 117),(R (R Z7285 u104 104) u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4308⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4724,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u117 117),Z5397,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2021 71),Z6836,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7562 u116 116),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4824 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1223,Z5540,Z1223,Z1223⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6931 u77 77),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3547,(R (R Z7798 u98 98) u104 104),Z3547,Z3547⟩⟩,⟨⟨Z625,(R Z4956 u91 91),Z625,Z625⟩,⟨(R u127 Z1588 127),Z5709,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2610 u98 98) u116 116),Z7076,(R (R Z2610 u98 98) u116 116),(R (R Z2610 u98 98) u116 116)⟩,(R (R Z4039 u12 12) u76 76)⟩,⟨⟨Z859,Z5260,Z859,Z859⟩,⟨Z1826,(R Z6726 u104 104),Z1826,Z1826⟩,⟨Z2884,(R Z7332 u77 77),Z2884,Z2884⟩,Z4379⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4491,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z907,(R Z5319 u91 91),Z907,Z907⟩,⟨Z1876,(R Z6765 u77 77),Z1876,Z1876⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7413 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z247,(R (R Z4772 u12 12) u76 76),Z247,Z247⟩,⟨(R Z1123 u94 94),(R Z5443 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),(R Z6864 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,Z7634,Z3378,Z3378⟩⟩,⟨⟨Z387,(R (R Z4849 u12 12) u76 76),Z387,Z387⟩,⟨(R Z1282 u91 91),Z5630,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2425 u63 63),Z6976,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3692,(R Z7838 u116 116),Z3692,Z3692⟩⟩,⟨⟨(R u7 Z716 7),Z5014,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5775 u117 117),Z1659,Z1659⟩,⟨(R Z2663 u116 116),Z7122,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4562,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z998 84),Z5350,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1925,Z6795,Z1925,Z1925⟩,⟨Z3018,(R (R Z7463 u98 98) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z293,(R (R Z4791 u12 12) u76 76),Z293,Z293⟩,⟨(R u71 Z1158 71),(R Z5466 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2188 u98 98) u110 110),Z6887,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨Z3430,(R Z7705 u98 98),Z3430,Z3430⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4878 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1355,Z5661,Z1355,Z1355⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7020 u116 116),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3854⟩,⟨⟨Z782,Z5200,Z782,Z782⟩,⟨Z1726,(R Z5839 u117 117),Z1726,Z1726⟩,⟨Z2735,Z7211,Z2735,Z2735⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4679 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1028,Z5375,Z1028,Z1028⟩,⟨(R u7 Z1984 7),Z6818,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7516,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u20 20),(R Z5497 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2253,Z6905,Z2253,Z2253⟩,⟨Z3500,(R Z7750 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u43 Z509 43),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5690,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),(R Z7061 u77 77),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4008 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),Z5244,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),(R Z6614 u98 98),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2832,(R Z7295 u77 77),Z2832,Z2832⟩,(R Z4324 u91 91)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4737 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1077,Z5401,Z1077,Z1077⟩,⟨Z2041,(R Z6842 u28 28),Z2041,Z2041⟩,⟨Z3319,Z7579,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4830 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1227 84),Z5566,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2313,Z6937,Z2313,Z2313⟩,⟨Z3632,(R Z7804 u98 98),Z3632,Z3632⟩⟩,⟨⟨Z657,(R Z4961 u91 91),Z657,Z657⟩,⟨(R Z1600 u91 91),Z5730,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2618,Z7083,Z2618,Z2618⟩,(R (R Z4043 u12 12) u76 76)⟩,⟨⟨Z881,(R Z5273 u117 117),Z881,Z881⟩,⟨Z1830,(R Z6732 u77 77),Z1830,Z1830⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7336 u77 77),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4506,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z915,(R Z5325 u91 91),Z915,Z915⟩,⟨Z1893,(R (R Z6769 u28 28) u77 77),Z1893,Z1893⟩,⟨(R u121 Z2953 121),(R Z7421 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z267,(R (R Z4777 u12 12) u76 76),Z267,Z267⟩,⟨(R Z1128 u94 94),(R Z5448 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2131 u107 107),Z6868,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3385,Z7642,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5641,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u127 Z2435 127),Z6983,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3727,(R Z7851 u116 116),Z3727,Z3727⟩⟩,⟨⟨(R u7 Z723 7),(R Z5032 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),Z5781,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,(R (R Z7132 u28 28) u104 104),Z2668,Z2668⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4581,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1004 84),Z5356,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6803,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7470,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z297,(R (R (R Z4795 u12 12) u76 76) u117 117),Z297,Z297⟩,⟨(R u71 Z1167 71),(R Z5470 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2198 43),(R Z6891 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3446,(R Z7713 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z476,(R (R Z4883 u12 12) u76 76),Z476,Z476⟩,⟨(R u84 Z1431 84),Z5667,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z7037 u77 77),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3966⟩,⟨⟨Z794,Z5205,Z794,Z794⟩,⟨Z1734,(R Z5848 u117 117),Z1734,Z1734⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7255 u28 28) u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4272⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4687,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1041,Z5379,Z1041,Z1041⟩,⟨(R u7 Z1992 7),Z6823,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R Z7541 u98 98) u104 104),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4815 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1212,Z5519,Z1212,Z1212⟩,⟨(R Z2268 u12 12),(R Z6921 u77 77),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3506,(R (R Z7759 u28 28) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4926,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1553,Z5695,Z1553,Z1553⟩,⟨Z2560,(R Z7067 u77 77),Z2560,Z2560⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),Z5250,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),Z6716,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2857,(R Z7301 u77 77),Z2857,Z2857⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4741 u12 12) u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5412 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2052,(R (R Z6846 u28 28) u116 116),Z2052,Z2052⟩,⟨Z3326,(R Z7591 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),Z5575,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2332,(R Z6941 u104 104),Z2332,Z2332⟩,⟨Z3641,(R (R (R Z7810 u98 98) u104 104) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4977,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5745,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2632,(R Z7090 u104 104),Z2632,Z2632⟩,(R Z4064 u91 91)⟩,⟨⟨(R u84 Z891 84),Z5292,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1834,(R Z6740 u98 98),Z1834,Z1834⟩,⟨Z2908,(R Z7344 u77 77),Z2908,Z2908⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),Z5340,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1902,(R Z6773 u77 77),Z1902,Z1902⟩,⟨(R u121 Z2961 121),(R Z7429 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z271,(R (R Z4781 u12 12) u76 76),Z271,Z271⟩,⟨(R u7 Z1137 7),(R Z5452 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6874 u104 104),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3412,(R Z7663 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4861 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,Z5650,Z1322,Z1322⟩,⟨(R Z2449 u107 107),(R (R Z6996 u28 28) u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3795⟩,⟨⟨(R u71 Z740 71),Z5042,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),Z5818,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,(R (R Z7147 u98 98) u104 104),Z2674,Z2674⟩,Z4228⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1013 84),Z5360,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1960,(R Z6808 u28 28),Z1960,Z1960⟩,⟨(R u121 Z3046 121),(R Z7484 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4801 u12 12) u76 76) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R (R Z5484 u91 91) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u43 Z2215 43) u171 171),Z6895,(R (R u43 Z2215 43) u171 171),(R (R u43 Z2215 43) u171 171)⟩,⟨Z3470,(R Z7728 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z486,(R (R Z4887 u12 12) u76 76),Z486,Z486⟩,⟨(R (R Z1443 u76 76) u91 91),Z5680,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u57 Z2512 57),(R Z7053 u77 77),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z3987 u12 12) u76 76)⟩,⟨⟨Z804,(R Z5211 u91 91),Z804,Z804⟩,⟨Z1765,(R Z5857 u117 117),Z1765,Z1765⟩,⟨(R u126 Z2813 126),(R (R Z7270 u98 98) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4292⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4704,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,Z5392,Z1051,Z1051⟩,⟨(R u7 Z1997 7),Z6830,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z3257 127),Z7548,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4820 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1219 84),Z5526,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2285,(R Z6925 u77 77),Z2285,Z2285⟩,⟨Z3524,(R (R Z7768 u28 28) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z618,Z4946,Z618,Z618⟩,⟨Z1558,Z5700,Z1558,Z1558⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7072 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5254 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,Z6720,Z1822,Z1822⟩,⟨(R u127 Z2868 127),(R Z7309 u77 77),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4360 u91 91)⟩⟩,⟨⟨⟨Z194,(R (R Z4746 u12 12) u76 76),Z194,Z194⟩,⟨Z1103,(R Z5424 u91 91),Z1103,Z1103⟩,⟨Z2056,(R Z6851 u104 104),Z2056,Z2056⟩,⟨Z3353,(R (R Z7595 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4839 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),Z5592,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2347 u77 77) u125 125),Z6953,(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,⟨Z3649,(R Z7818 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z4996,(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨Z1637,Z5762,Z1637,Z1637⟩,⟨Z2655,Z7107,Z2655,Z2655⟩,Z4084⟩,⟨⟨Z897,Z5296,Z897,Z897⟩,⟨Z1838,Z6749,Z1838,Z1838⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z7372 u77 77) u98 98) u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,Z4440⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4485,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z904 84),(R Z5315 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6755,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z2945 57),Z7404,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4769 u12 12) u76 76) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R Z5437 u91 91),Z1114,Z1114⟩,⟨(R u57 Z2100 57),(R Z6860 u98 98),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3373,(R Z7616 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),Z5609,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u43 Z2406 43),(R Z6972 u28 28),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3689,Z7829,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z710 7),Z5005,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5770 u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2660 u116 116),(R Z7116 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z950 84),Z5346,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1922 u117 117),Z6784,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7446 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z290,(R (R Z4787 u12 12) u76 76),Z290,Z290⟩,⟨(R u7 Z1146 7),(R Z5461 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2183 u98 98) u110 110),Z6884,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z3425,(R Z7683 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z458,(R (R Z4866 u12 12) u76 76),Z458,Z458⟩,⟨(R Z1340 u94 94),Z5658,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2472,(R (R Z7014 u98 98) u116 116),Z2472,Z2472⟩,Z3823⟩,⟨⟨Z774,Z5054,Z774,Z774⟩,⟨Z1723,Z5830,Z1723,Z1723⟩,⟨(R Z2688 u20 20),(R Z7172 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4666,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5369 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u110 110),Z6814,(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R (R Z1976 u98 98) u104 104) u110 110)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7510 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1197,(R Z5491 u91 91),Z1197,Z1197⟩,⟨(R u43 Z2247 43),Z6900,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3489,(R (R Z7744 u28 28) u98 98),Z3489,Z3489⟩⟩,⟨⟨Z491,(R (R Z4895 u12 12) u76 76),Z491,Z491⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5687,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2525 57),(R (R Z7058 u28 28) u77 77),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R (R Z4000 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),(R Z5220 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1794,(R Z5869 u117 117),Z1794,Z1794⟩,⟨Z2825,(R Z7288 u116 116),Z2825,Z2825⟩,(R Z4320 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4734 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u117 117),Z5398,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2022 71),Z6838,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7567,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4826 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1224,(R Z5547 u117 117),Z1224,Z1224⟩,⟨(R (R Z2293 u76 76) u107 107),Z6932,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3550,(R Z7799 u98 98),Z3550,Z3550⟩⟩,⟨⟨Z652,(R Z4958 u91 91),Z652,Z652⟩,⟨(R u127 Z1589 127),Z5710,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2611 u98 98),(R Z7077 u104 104),(R Z2611 u98 98),(R Z2611 u98 98)⟩,(R (R Z4040 u12 12) u76 76)⟩,⟨⟨Z864,Z5266,Z864,Z864⟩,⟨Z1827,Z6728,Z1827,Z1827⟩,⟨Z2885,(R (R Z7333 u28 28) u77 77),Z2885,Z2885⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4492,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z908,(R Z5320 u91 91),Z908,Z908⟩,⟨Z1879,(R Z6766 u77 77),Z1879,Z1879⟩,⟨(R u121 Z2949 121),(R Z7415 u98 98),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z261,(R (R Z4773 u12 12) u76 76),Z261,Z261⟩,⟨(R Z1124 u94 94),(R Z5444 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2119 121),Z6865,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3380,Z7636,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4851 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,(R Z5634 u117 117),Z1288,Z1288⟩,⟨Z2429,(R Z6980 u116 116),Z2429,Z2429⟩,⟨Z3694,(R (R Z7844 u104 104) u116 116),Z3694,Z3694⟩⟩,⟨⟨(R u7 Z719 7),(R Z5017 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z5776,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2664 u116 116),Z7127,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4563,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z999 84),Z5352,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1928,Z6797,Z1928,Z1928⟩,⟨(R u57 Z3020 57),(R (R Z7466 u98 98) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,(R (R Z4792 u12 12) u76 76),Z294,Z294⟩,⟨(R u71 Z1161 71),(R Z5467 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2194 43),Z6888,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3441,(R (R Z7707 u98 98) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4879 u12 12) u76 76) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1358,Z5664,Z1358,Z1358⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7023,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3866⟩,⟨⟨(R Z783 u12 12),Z5201,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1729,Z5841,Z1729,Z1729⟩,⟨Z2738,(R Z7217 u28 28),Z2738,Z2738⟩,(R Z4256 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4683,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,Z5376,Z1032,Z1032⟩,⟨(R u7 Z1986 7),(R Z6819 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7520 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1208 u20 20),(R (R Z5499 u91 91) u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2254,(R Z6918 u77 77),Z2254,Z2254⟩,⟨Z3501,(R (R Z7752 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4901 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1496 u77 77) u94 94) u125 125),Z5691,(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R (R Z1496 u77 77) u94 94) u125 125)⟩,⟨(R u121 Z2547 121),(R Z7062 u77 77),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),Z5245,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,Z6713,Z1814,Z1814⟩,⟨Z2848,(R Z7298 u77 77),Z2848,Z2848⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4738 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1079,Z5405,Z1079,Z1079⟩,⟨Z2042,(R (R Z6843 u28 28) u104 104),Z2042,Z2042⟩,⟨Z3321,(R Z7588 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4831 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1228,Z5567,Z1228,Z1228⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6938 u98 98),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3633,(R (R Z7806 u98 98) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z663,(R (R Z4962 u91 91) u117 117),Z663,Z663⟩,⟨Z1606,Z5733,Z1606,Z1606⟩,⟨Z2619,Z7084,Z2619,Z2619⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z882,Z5275,Z882,Z882⟩,⟨Z1831,Z6733,Z1831,Z1831⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7337 u77 77),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4507,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z5328,Z917,Z917⟩,⟨Z1894,(R Z6770 u77 77),Z1894,Z1894⟩,⟨(R u121 Z2955 121),(R Z7426 u98 98),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z268,(R (R Z4778 u12 12) u76 76),Z268,Z268⟩,⟨Z1129,(R Z5449 u91 91),Z1129,Z1129⟩,⟨Z2136,(R Z6869 u104 104),Z2136,Z2136⟩,⟨Z3386,(R Z7646 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4856 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5643 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u127 Z2437 127),(R Z6990 u116 116),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3729⟩,⟨⟨(R u7 Z725 7),Z5036,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R Z5784 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,(R Z7134 u28 28),Z2669,Z2669⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4583,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1007 84),Z5357,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6805,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3033 57),(R Z7472 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z298,(R (R Z4796 u12 12) u76 76),Z298,Z298⟩,⟨(R u71 Z1169 71),(R Z5471 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2204 43),Z6892,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3447,Z7714,Z3447,Z3447⟩⟩,⟨⟨Z483,(R (R Z4884 u12 12) u76 76),Z483,Z483⟩,⟨Z1433,(R Z5668 u117 117),Z1433,Z1433⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z7038,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z798,Z5206,Z798,Z798⟩,⟨Z1735,Z5850,Z1735,Z1735⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7265 u98 98),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4276⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4688,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,Z5380,Z1044,Z1044⟩,⟨(R u7 Z1993 7),(R Z6824 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z3254 127),(R Z7542 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4816 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1213 84),Z5521,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2279,(R (R Z6922 u28 28) u77 77),Z2279,Z2279⟩,⟨Z3519,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4935,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1554,Z5696,Z1554,Z1554⟩,⟨Z2563,Z7068,Z2563,Z2563⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),Z5251,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z6717,Z1818,Z1818⟩,⟨Z2858,(R (R Z7302 u77 77) u104 104),Z2858,Z2858⟩,(R Z4348 u91 91)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4743 u12 12) u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5413 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2053,(R Z6847 u28 28),Z2053,Z2053⟩,⟨Z3327,(R (R Z7592 u28 28) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4835 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),(R Z5582 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),(R Z6944 u116 116),(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,⟨Z3642,(R (R Z7813 u98 98) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z689,Z4989,Z689,Z689⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5748 u117 117),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2634 u179 179),(R Z7093 u116 116),(R Z2634 u179 179),(R Z2634 u179 179)⟩,Z4068⟩,⟨⟨(R u84 Z892 84),Z5293,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1835,(R Z6743 u104 104),Z1835,Z1835⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z7353 u28 28) u77 77),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4539 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),Z5341,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1908,(R (R Z6774 u77 77) u104 104),Z1908,Z1908⟩,⟨(R u121 Z2962 121),(R Z7436 u98 98),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z284,(R (R Z4782 u12 12) u76 76),Z284,Z284⟩,⟨(R u7 Z1139 7),(R Z5454 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6875 u104 104),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3413,(R (R Z7665 u98 98) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z440,(R (R Z4862 u12 12) u76 76),Z440,Z440⟩,⟨Z1328,Z5653,Z1328,Z1328⟩,⟨Z2454,(R (R Z6999 u28 28) u116 116),Z2454,Z2454⟩,Z3799⟩,⟨⟨(R u71 Z748 71),Z5044,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1706 u98 98),Z5821,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2677,(R (R Z7150 u98 98) u116 116),Z2677,Z2677⟩,Z4231⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4640,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1017 84),Z5361,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u110 110),Z6809,(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z1971 u98 98) u104 104) u110 110)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7491 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R Z5486 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,(R Z6896 u104 104),Z2242,Z2242⟩,⟨Z3471,(R Z7734 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4889 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1447,Z5681,Z1447,Z1447⟩,⟨(R u57 Z2515 57),(R Z7054 u77 77),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z5212 u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1771,(R Z5858 u117 117),Z1771,Z1771⟩,⟨(R u126 Z2815 126),(R Z7273 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4296⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4711 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R Z5393 u117 117),Z1054,Z1054⟩,⟨(R u71 Z2016 71),Z6832,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7550 u116 116),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4821 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1220 84),(R Z5528 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2289 u107 107),(R Z6926 u77 77),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3525,(R (R Z7774 u98 98) u116 116),Z3525,Z3525⟩⟩,⟨⟨Z620,(R Z4948 u117 117),Z620,Z620⟩,⟨Z1559,(R Z5702 u117 117),Z1559,Z1559⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7073,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R Z4032 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),Z5255,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,Z6722,Z1823,Z1823⟩,⟨(R u127 Z2869 127),(R (R Z7310 u28 28) u77 77),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5431 u91 91),Z1105,Z1105⟩,⟨Z2083,(R Z6856 u98 98),Z2083,Z2083⟩,⟨Z3355,(R Z7596 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4841 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1253 57),(R Z5594 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2401,(R Z6957 u116 116),Z2401,Z2401⟩,⟨Z3661,Z7819,Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),Z4997,(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z1638,(R Z5764 u117 117),Z1638,Z1638⟩,⟨Z2656,(R Z7108 u28 28),Z2656,Z2656⟩,Z4092⟩,⟨⟨Z899,(R Z5299 u117 117),Z899,Z899⟩,⟨Z1853,Z6750,Z1853,Z1853⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z7373 u77 77) u98 98),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,Z4447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4487,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z905 84),(R Z5316 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z6757,(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u57 Z2946 57),(R Z7406 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4770 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R Z5440 u91 91),Z1118,Z1118⟩,⟨(R u57 Z2102 57),(R (R Z6861 u98 98) u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3375,(R (R Z7625 u104 104) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4846 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),Z5612,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2408 43),Z6973,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3690,(R Z7830 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z713 7),Z5009,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5772,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2661 u116 116),(R Z7118 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4560,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z969 u91 91),(R Z5348 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1923 u117 117),(R Z6788 u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7451 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z291,(R (R Z4788 u12 12) u76 76),Z291,Z291⟩,⟨(R u7 Z1148 7),(R Z5462 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2186 u98 98),(R Z6885 u77 77),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3427,(R (R Z7695 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z459,(R (R Z4876 u12 12) u76 76),Z459,Z459⟩,⟨Z1352,(R Z5659 u117 117),Z1352,Z1352⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7016,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3824⟩,⟨⟨(R Z779 u12 12),Z5196,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1724,(R Z5833 u117 117),Z1724,Z1724⟩,⟨(R Z2689 u20 20),(R Z7176 u77 77),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z4243⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4667,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5371,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1977,Z6815,Z1977,Z1977⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7512 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1203 u20 20),(R Z5492 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2248 43),(R Z6901 u77 77),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3491,(R (R (R Z7746 u28 28) u98 98) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4896 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5688,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2535 121),(R Z7059 u77 77),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),Z5223,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1797,Z6030,Z1797,Z1797⟩,⟨Z2826,(R Z7293 u77 77),Z2826,Z2826⟩,(R Z4321 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4735 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1075 u117 117),(R Z5399 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2023 71),(R (R Z6840 u28 28) u98 98),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,(R Z7568 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z334,(R (R Z4827 u12 12) u76 76),Z334,Z334⟩,⟨(R u84 Z1225 84),Z5549,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2295,Z6933,Z2295,Z2295⟩,⟨Z3551,(R (R Z7801 u98 98) u116 116),Z3551,Z3551⟩⟩,⟨⟨Z653,(R Z4959 u91 91),Z653,Z653⟩,⟨(R u127 Z1594 127),Z5714,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2612 u98 98) u116 116),(R Z7080 u116 116),(R (R Z2612 u98 98) u116 116),(R (R Z2612 u98 98) u116 116)⟩,(R (R Z4041 u12 12) u76 76)⟩,⟨⟨Z869,Z5269,Z869,Z869⟩,⟨Z1828,Z6730,Z1828,Z1828⟩,⟨Z2888,(R Z7334 u77 77),Z2888,Z2888⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4504,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,(R (R Z5323 u91 91) u117 117),Z909,Z909⟩,⟨Z1885,(R Z6767 u77 77),Z1885,Z1885⟩,⟨(R u121 Z2951 121),Z7416,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z264,(R (R Z4774 u12 12) u76 76),Z264,Z264⟩,⟨(R Z1126 u94 94),(R Z5446 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2126 121),Z6866,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,Z7637,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4852 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5636,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u127 Z2430 127),Z6981,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3696,(R (R Z7846 u104 104) u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z720 7),Z5018,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),Z5777,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,(R Z7128 u28 28),Z2665,Z2665⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4567,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1001 84),Z5353,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1931,Z6799,Z1931,Z1931⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7468,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z295,(R (R Z4793 u12 12) u76 76),Z295,Z295⟩,⟨(R u71 Z1163 71),(R Z5468 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2195 43),Z6889,(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨Z3443,(R Z7708 u98 98),Z3443,Z3443⟩⟩,⟨⟨Z472,(R (R Z4880 u12 12) u76 76),Z472,Z472⟩,⟨Z1360,Z5665,Z1360,Z1360⟩,⟨Z2487,(R (R Z7029 u104 104) u116 116),Z2487,Z2487⟩,Z3868⟩,⟨⟨Z787,Z5202,Z787,Z787⟩,⟨Z1730,(R Z5843 u117 117),Z1730,Z1730⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7227,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4685,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1034,Z5377,Z1034,Z1034⟩,⟨(R u7 Z1987 7),Z6820,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3120 u128 128),(R (R Z7523 u28 28) u98 98),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4813 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1209 84),(R (R Z5504 u91 91) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2256,(R Z6919 u77 77),Z2256,Z2256⟩,⟨Z3503,(R Z7753 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4922 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R (R Z1497 u77 77) u94 94) u125 125),Z5693,(R (R (R Z1497 u77 77) u94 94) u125 125),(R (R (R Z1497 u77 77) u94 94) u125 125)⟩,⟨(R u121 Z2548 121),(R (R Z7063 u77 77) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),Z5247,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u107 107),Z6714,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2850 u63 63),(R (R Z7299 u77 77) u98 98),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4332 u91 91)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4739 u12 12) u76 76),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1082,Z5406,Z1082,Z1082⟩,⟨Z2044,(R Z6844 u28 28),Z2044,Z2044⟩,⟨Z3322,(R (R Z7589 u28 28) u98 98),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4832 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1232,Z5572,Z1232,Z1232⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6939,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3635,(R (R Z7808 u98 98) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4963 u91 91),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1614,Z5736,Z1614,Z1614⟩,⟨Z2620,(R Z7085 u28 28),Z2620,Z2620⟩,Z4056⟩,⟨⟨(R Z885 u20 20),Z5285,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1832,(R Z6738 u28 28),Z1832,Z1832⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7338 u77 77) u104 104),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4508,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,Z5334,Z932,Z932⟩,⟨Z1898,(R (R Z6771 u77 77) u98 98),Z1898,Z1898⟩,⟨(R u121 Z2956 121),Z7427,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z269,(R (R Z4779 u12 12) u76 76),Z269,Z269⟩,⟨(R u7 Z1132 7),(R (R Z5450 u91 91) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2140,Z6871,Z2140,Z2140⟩,⟨Z3388,(R (R Z7647 u28 28) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4857 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1316,Z5645,Z1316,Z1316⟩,⟨(R u127 Z2441 127),(R (R Z6993 u28 28) u98 98),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3756⟩,⟨⟨(R u71 Z736 71),Z5039,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),Z5786,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2671,(R (R Z7135 u28 28) u116 116),Z2671,Z2671⟩,Z4224⟩⟩,⟨⟨⟨Z35,Z4584,Z35,Z35⟩,⟨(R u84 Z1008 84),Z5358,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6806,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7473,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4797 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),(R Z5481 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2207 43),(R Z6893 u98 98),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3449,(R Z7716 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z484,(R (R (R Z4885 u12 12) u76 76) u117 117),Z484,Z484⟩,⟨(R u84 Z1435 84),Z5669,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2507,Z7041,Z2507,Z2507⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨Z799,(R Z5209 u91 91),Z799,Z799⟩,⟨Z1736,Z5854,Z1736,Z1736⟩,⟨(R u126 Z2809 126),(R (R Z7267 u98 98) u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4284⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4696 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,Z5390,Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z6826,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z3255 127),(R (R Z7544 u98 98) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4818 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1215 84),Z5522,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2280,(R Z6923 u77 77),Z2280,Z2280⟩,⟨Z3521,(R (R Z7764 u28 28) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z609,Z4940,Z609,Z609⟩,⟨Z1555,(R Z5698 u117 117),Z1555,Z1555⟩,⟨Z2570,Z7069,Z2570,Z2570⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),Z5252,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,Z6718,Z1819,Z1819⟩,⟨(R u127 Z2859 127),(R (R Z7305 u77 77) u116 116),(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4744 u12 12) u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5415,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2054,Z6849,Z2054,Z2054⟩,⟨Z3351,(R Z7593 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4836 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1244 57),Z5587,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2345 u77 77) u110 110) u125 125),(R Z6949 u28 28),(R (R (R Z2345 u77 77) u110 110) u125 125),(R (R (R Z2345 u77 77) u110 110) u125 125)⟩,⟨Z3644,(R (R Z7815 u98 98) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R (R Z700 u77 77) u110 110),Z4991,(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z5750,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨Z2651,Z7095,Z2651,Z2651⟩,Z4072⟩,⟨⟨(R u84 Z894 84),(R Z5294 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1836,(R Z6746 u116 116),Z1836,Z1836⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7356 u28 28) u77 77),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4540 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u20 20),Z5342,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1919,(R (R Z6777 u77 77) u116 116),Z1919,Z1919⟩,⟨(R u121 Z2963 121),Z7437,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z287,(R (R (R Z4784 u12 12) u76 76) u91 91),Z287,Z287⟩,⟨(R u7 Z1141 7),(R Z5456 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z6876 u104 104) u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3415,Z7669,Z3415,Z3415⟩⟩,⟨⟨Z446,(R (R Z4863 u12 12) u76 76),Z446,Z446⟩,⟨(R Z1336 u94 94),Z5655,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2459,(R Z7007 u116 116),Z2459,Z2459⟩,Z3800⟩,⟨⟨(R u71 Z749 71),Z5045,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1713,Z5823,Z1713,Z1713⟩,⟨Z2678,(R Z7158 u104 104),Z2678,Z2678⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5363,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),Z6811,(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,⟨Z3071,(R Z7502 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1182,(R Z5488 u91 91),Z1182,Z1182⟩,⟨(R u43 Z2243 43),Z6897,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3472,(R (R Z7739 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4890 u12 12) u76 76) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1461,(R Z5683 u117 117),Z1461,Z1461⟩,⟨(R u57 Z2516 57),(R Z7055 u77 77),(R u57 Z2516 57),(R u57 Z2516 57)⟩,(R (R (R Z3990 u12 12) u76 76) u91 91)⟩,⟨⟨(R Z806 u76 76),(R Z5214 u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u43 Z1773 43),Z5860,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u126 Z2816 126),Z7274,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4712 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,Z5394,Z1070,Z1070⟩,⟨(R u71 Z2018 71),Z6833,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7559 u104 104) u116 116),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1221 84),Z5529,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z6927 u77 77) u104 104),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3545,(R (R Z7789 u104 104) u116 116),Z3545,Z3545⟩⟩,⟨⟨Z621,Z4950,Z621,Z621⟩,⟨Z1564,(R Z5703 u117 117),Z1564,Z1564⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7074 u98 98),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R (R Z4035 u12 12) u76 76) u117 117)⟩,⟨⟨(R u65 Z854 65),Z5256,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,Z6724,Z1824,Z1824⟩,⟨(R Z2874 u117 117),(R Z7320 u77 77),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4372⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4748 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1106,(R Z5432 u91 91),Z1106,Z1106⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6857 u98 98),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3357,(R Z7608 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4842 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1254 57),Z5595,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u43 Z2402 43),Z6959,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3663,(R Z7823 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4998 u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1640,Z5766,Z1640,Z1640⟩,⟨Z2657,Z7109,Z2657,Z2657⟩,Z4100⟩,⟨⟨(R u84 Z901 84),Z5301,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z6751,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u57 Z2939 57),(R (R (R Z7375 u77 77) u98 98) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4448⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29545 ok29545)
