import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s28843 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15435874315) (lf 155653) (lf 155653)) (node (lf 11879637129) (lf 8486421118188385828936) (lf 11879637129) (lf 11879637129)) (node (lf 42336164282380) (lf 1130500274633703462) (lf 42336164282380) (lf 42336164282380)) (node (lf 8121139288) (lf 7453367395972985421850) (lf 8121139288) (lf 8121139288))) (node (node (lf 1400971) (lf 1117018059967332376) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 8855419056655101018196) (lf 16040452267) (lf 16040452267)) (node (lf 1098997070630109380) (lf 1130525565414785092) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3178801) (lf 101166210400294) (lf 3178801) (lf 3178801))) (node (node (lf 14295670931) (lf 8043618180232095678508) (lf 14295670931) (lf 14295670931)) (node (lf 16711622837) (lf 136354743648356) (lf 16711622837) (lf 16711622837)) (node (lf 14967062734) (lf 7969741112153366380552) (lf 14967062734) (lf 14967062734)) (node (lf 918820095219302428) (lf 999906875724578884) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 35736342700049) (lf 12080300084) (lf 35736342700049) (lf 35736342700049)) (node (lf 117111478853827) (lf 1130494776001740822) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906676941) (lf 909804097522712588) (lf 15906676941) (lf 15906676941)) (lf 981894679258415176))) (node (node (node (lf 1597575) (lf 1116978477548142616) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 119860189937736) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 1130500274902138922) (lf 7449731143) (lf 7449731143)) (node (lf 3227907) (lf 8781415878990712094752) (lf 3227907) (lf 3227907))) (node (node (lf 7527046280383705464964) (lf 8412490002516081475612) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 131955623329876) (lf 11879702701) (lf 11879702701)) (node (lf 48934106505241) (lf 1103512764146368586) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260743) (lf 909828291207708714) (lf 3260743) (lf 3260743))) (node (node (lf 18143619768329) (lf 94565114232876) (lf 18143619768329) (lf 18143619768329)) (node (lf 1126004372998078618) (lf 1103472077786349576) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15369789635) (lf 972878683709308936) (lf 15369789635) (lf 15369789635)) (lf 1035922481624170540)) (node (node (lf 123158188531856) (lf 131953475846196) (lf 123158188531856) (lf 123158188531856)) (node (lf 8412634141899923931268) (lf 1130494776270176282) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080995317645164718) (lf 7969732112650693017622) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 112159515033676))) (node (node (node (lf 1122437) (lf 954873077803057176) (lf 1122437) (lf 1122437)) (node (lf 26391299309604) (lf 131954818023496) (lf 26391299309604) (lf 26391299309604)) (node (lf 13758963857) (lf 1130511270421233712) (lf 13758963857) (lf 13758963857)) (node (lf 3162383) (lf 972865486348402720) (lf 3162383) (lf 3162383))) (node (node (lf 1433735) (lf 8043681221830785957916) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 15435874390) (lf 1466419) (lf 1466419)) (node (lf 123709622493385) (lf 828744803935240200) (lf 123709622493385) (lf 123709622493385)) (node (lf 3342703) (lf 1071957878195994672) (lf 3342703) (lf 3342703))) (node (node (lf 120409073868947) (lf 11543593004) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356162593) (lf 1103500665089097736) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074083391570215076) (lf 7969903241739952013320) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1116991672963498036)) (node (node (lf 10773348923200854310916) (lf 8412697184591615311930) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259987013) (lf 1130494776672829472) (lf 57729259987013) (lf 57729259987013)) (node (lf 679987) (lf 999900282413105174) (lf 679987) (lf 679987)) (lf 123154631229526))) (node (node (node (lf 1368199) (lf 1080980466318344216) (lf 1368199) (lf 1368199)) (node (lf 3288719403) (lf 9150621000632472748108) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 138003206307928) (lf 6107603027) (lf 6107603027)) (node (lf 3211553) (lf 792723701350400036) (lf 3211553) (lf 3211553))) (node (node (lf 11879456905) (lf 1026906484061798428) (lf 11879456905) (lf 11879456905)) (node (lf 12148170917) (lf 125359358771296) (lf 12148170917) (lf 12148170917)) (node (lf 1126021967331868874) (lf 8781343808202534502408) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 125351036649479) (lf 122058139484230) (lf 125351036649479) (lf 125351036649479))) (node (node (lf 87971467575436) (lf 8412634130898297126964) (lf 87971467575436) (lf 87971467575436)) (node (lf 5033730115) (lf 1130500272888872972) (lf 5033730115) (lf 5033730115)) (node (lf 66528037642343) (lf 828755799320117260) (lf 66528037642343) (lf 66528037642343)) (lf 1116994971498381370)) (node (node (lf 1368103) (lf 8043735284817523802176) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1103475378200330276) (lf 58829979639883) (lf 58829979639883)) (node (lf 1728691) (lf 972859989864153110) (lf 1728691) (lf 1728691)) (lf 14630871130)))) (node (node (node (node (lf 286739) (lf 1138794) (lf 286739) (lf 286739)) (node (lf 12416491657) (lf 8043735289215570313288) (lf 12416491657) (lf 12416491657)) (node (lf 13758980237) (lf 1130511269750145062) (lf 13758980237) (lf 13758980237)) (node (lf 1121531563521802424) (lf 8191327230915257237530) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 42334217805837) (lf 15435874328) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 9150593983432754987092) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641470535) (lf 138002265882694) (lf 52232641470535) (lf 52232641470535)) (node (lf 3309873) (lf 101166210678822) (lf 3309873) (lf 3309873))) (node (node (lf 14295670917) (lf 8412580083304722071596) (lf 14295670917) (lf 14295670917)) (node (lf 12953526453) (lf 9150666050922397696102) (lf 12953526453) (lf 12953526453)) (node (lf 53332622901280) (lf 7453250292487068925960) (lf 53332622901280) (lf 53332622901280)) (node (lf 85771235967004) (lf 999906876395864132) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 87046200935750735069642768) (lf 9150566944242804670516) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182403) (lf 134702523662358) (lf 125908377182403) (lf 125908377182403)) (node (lf 1957999) (lf 6493947550754970746902) (lf 1957999) (lf 1957999)) (lf 1035937874518523976))) (node (node (node (lf 1335443) (lf 94563771711512) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 1026930673317609544) (lf 102816082665643) (lf 102816082665643)) (node (lf 1958095) (lf 134701583482922) (lf 1958095) (lf 1958095)) (node (lf 3318163) (lf 101165807747104) (lf 3318163) (lf 3318163))) (node (node (lf 385041) (lf 7379508363183486566428) (lf 385041) (lf 385041)) (node (lf 132504104607919) (lf 1117012562409111638) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287332377) (lf 1130534362850115672) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195211) (lf 7453340383171314171946) (lf 3195211) (lf 3195211))) (node (node (lf 1269787) (lf 119858310889516) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1103475376321282056) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 7453340364479616499720) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 11543085063)) (node (node (lf 2886000675) (lf 8043645209526441345082) (lf 2886000675) (lf 2886000675)) (node (lf 47834058006599) (lf 138001058578458) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129789796400) (lf 828755799991205910) (lf 62129789796400) (lf 62129789796400)) (lf 116557292945492))) (node (node (node (lf 11074117765) (lf 1035937872303685656) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 116561923440716) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079625) (lf 1130522265537675312) (lf 16175079625) (lf 16175079625)) (node (lf 3293455) (lf 8191264183819008819232) (lf 3293455) (lf 3293455))) (node (node (lf 1187857) (lf 112160655638556) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 16107044950) (lf 12550840499) (lf 12550840499)) (node (lf 1117015867454554312) (lf 7453160220494521352200) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 94567328481304) (lf 96764003139632) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 8043618171440365453450) (lf 8412553066105004310580) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362469408) (lf 137997836943368) (lf 4362469408) (lf 4362469408)) (node (lf 61029942616103) (lf 972852293282758664) (lf 61029942616103) (lf 61029942616103)) (lf 864793392365174842)) (node (node (lf 125905692565667) (lf 123157785346106) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259986953) (lf 138001058627616) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007267) (lf 7453367393773962166294) (lf 2007267) (lf 2007267)) (lf 131950455947350))) (node (node (node (lf 9740205138888510980100) (lf 125351037157400) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 9150666036628746534988) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 138004682702958) (lf 14295916691) (lf 14295916691)) (node (lf 3227941) (lf 101166076461092) (lf 3227941) (lf 3227941))) (node (node (lf 1450129) (lf 8855473069064303984668) (lf 1450129) (lf 1450129)) (node (lf 12819308695) (lf 9150666047623862812768) (lf 12819308695) (lf 12819308695)) (node (lf 1826911) (lf 7453205256490795139080) (lf 1826911) (lf 1826911)) (node (lf 9329000472) (lf 111063023288394) (lf 9329000472) (lf 9329000472))) (node (node (lf 6375612447) (lf 954862082821095476) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 134699570216972) (lf 15235326147) (lf 15235326147)) (node (lf 62129454227529) (lf 7453277316283856453644) (lf 62129454227529) (lf 62129454227529)) (lf 954868683447631936)) (node (node (lf 1324114368627269638) (lf 12885606464) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 120410416455883) (lf 134702523777060) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007253) (lf 7453223280784909303834) (lf 2007253) (lf 2007253)) (lf 123154362876000)))) (node (node (node (node (lf 1106053) (lf 16644137080) (lf 1106053) (lf 1106053)) (node (lf 96768164659336) (lf 1008916274136924232) (lf 96768164659336) (lf 96768164659336)) (node (lf 15906480269) (lf 1130514568285077542) (lf 15906480269) (lf 15906480269)) (node (lf 2056379) (lf 7453223284083444187168) (lf 2056379) (lf 2056379))) (node (node (lf 81000834017453136398098442) (lf 1117024657037197336) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35737416605713) (lf 9150611997831264501844) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287348821) (lf 16442523718) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277119) (lf 909818389160575014) (lf 3277119) (lf 3277119))) (node (node (lf 116560313335940) (lf 109962706092076) (lf 116560313335940) (lf 116560313335940)) (node (lf 1531963) (lf 16107044970) (lf 1531963) (lf 1531963)) (node (lf 123710025179297) (lf 792708305905909768) (lf 123710025179297) (lf 123710025179297)) (node (lf 810742500255236140) (lf 122052770775110) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 106113677893777) (lf 123157382692916) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111478853765) (lf 1130514567211335702) (lf 117111478853765) (lf 117111478853765)) (node (lf 110620845065368920025317422) (lf 7453178242589612261398) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1080973870792310856))) (node (node (node (lf 1089541) (lf 98961818288152) (lf 1089541) (lf 1089541)) (node (lf 837765199746654346) (lf 1035937872572366920) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13893214409) (lf 1130522265135022122) (lf 13893214409) (lf 13893214409)) (node (lf 3227913) (lf 101165808025632) (lf 3227913) (lf 3227913))) (node (node (lf 647215) (lf 810733701947621404) (lf 647215) (lf 647215)) (node (lf 106114751766673) (lf 123152416637014) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769417) (lf 134706147213416) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277145) (lf 7969903260431649685546) (lf 3277145) (lf 3277145))) (node (node (lf 50031738707987) (lf 8486529189186280128556) (lf 50031738707987) (lf 50031738707987)) (node (lf 1432179870104141854) (lf 138001058430984) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 57181383442468) (lf 8191237149027105013768) (lf 57181383442468) (lf 57181383442468)) (lf 918833289358835764)) (node (node (lf 15235063971) (lf 7822320309438543102010) (lf 15235063971) (lf 15235063971)) (node (lf 56630151012419) (lf 1103492969715548186) (lf 56630151012419) (lf 56630151012419)) (node (lf 16175194289) (lf 8781415873493153955862) (lf 16175194289) (lf 16175194289)) (lf 1080980468130512980))) (node (node (node (lf 13221798021) (lf 13422362648) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 1008918473831350348) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069697327304) (lf 1130534360165761072) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 3277079) (lf 8781650066171335786528) (lf 3277079) (lf 3277079))) (node (node (lf 2214731785) (lf 1026906483659030556) (lf 2214731785) (lf 2214731785)) (node (lf 1466531) (lf 125358956118106) (lf 1466531) (lf 1466531)) (node (lf 136354476007624) (lf 6272586614173472079880) (lf 136354476007624) (lf 136354476007624)) (node (lf 109960223064088) (lf 972881985465417790) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 2147721242) (lf 9150449850652492824628) (lf 2147721242) (lf 2147721242)) (node (lf 106115288670369) (lf 1130488178260787212) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720846502) (lf 6272586616372495335436) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 981886982408585274)) (node (node (lf 15369347237) (lf 8855473085556978401338) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745161) (lf 137999447277600) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023651) (lf 909809593067552790) (lf 2023651) (lf 2023651)) (lf 1106006))) (node (node (node (lf 13490004101) (lf 704536) (lf 13490004101) (lf 13490004101)) (node (lf 7449468967) (lf 1026937269984608340) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 1130525565012131902) (lf 1744981) (lf 1744981)) (node (lf 3260711) (lf 999889283538534436) (lf 3260711) (lf 3260711))) (node (node (lf 1237139) (lf 10469851164) (lf 1237139) (lf 1237139)) (node (lf 855785096216887446) (lf 8855473108646722584676) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 105784551419033653416149022) (lf 738665110377365512) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 136348502523928) (lf 1071975470918910040) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 4228112407) (lf 954862084163272756) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 134699570495500) (lf 1613893) (lf 1613893)) (node (lf 61030076801099) (lf 972878683977744396) (lf 61030076801099) (lf 61030076801099)) (lf 1035933476740448320)) (node (node (lf 1433767) (lf 9150611986836148224064) (lf 1433767) (lf 1433767)) (node (lf 927853687049044106) (lf 134701180829732) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147479) (lf 828759098794573850) (lf 8121147479) (lf 8121147479)) (lf 125353654567012)))) (node (node (node (node (lf 1597573) (lf 981870486713761816) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1117002666804428872) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 137999850209318) (lf 5302214727) (lf 5302214727)) (node (lf 3162371) (lf 7969741125347505913888) (lf 3162371) (lf 3162371))) (node (node (lf 112710479093893) (lf 7379472334386467536924) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681342992) (lf 126458065109076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287348809) (lf 1130522267282505802) (lf 53332287348809) (lf 53332287348809)) (node (lf 3342661) (lf 8781559997477323096102) (lf 3342661) (lf 3342661))) (node (node (lf 10256524826167014998022) (lf 8043735273822407524396) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911276699) (lf 1130480481410842632) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913040483) (lf 8781442887394336833544) (lf 6913040483) (lf 6913040483)) (node (lf 900814492802809900) (lf 8781650096957661364312) (lf 900814492802809900) (lf 900814492802809900))) (node (node (lf 105563922071696) (lf 126455917625396) (lf 105563922071696) (lf 105563922071696)) (node (lf 125907840311429) (lf 137998776467478) (lf 125907840311429) (lf 125907840311429)) (node (lf 131957436235982) (lf 7453205264187376533526) (lf 131957436235982) (lf 131957436235982)) (lf 13422911560))) (node (node (node (lf 2483134469) (lf 12080021528) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 1080973869248757832) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174932169) (lf 1130534359763107882) (lf 16174932169) (lf 16174932169)) (node (lf 3178765) (lf 8191237162221244547104) (lf 3178765) (lf 3178765))) (node (node (lf 1433745) (lf 8043645193033766928412) (lf 1433745) (lf 1433745)) (node (lf 16174817457) (lf 125351439925334) (lf 16174817457) (lf 16174817457)) (node (lf 103971162662587912732344344) (lf 630578721601978376) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3342697) (lf 909828291610361904) (lf 3342697) (lf 3342697))) (node (node (lf 85232590957989897410068490) (lf 9150620983040286703660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575599) (lf 134699301781512) (lf 12953575599) (lf 12953575599)) (node (lf 130307497435301) (lf 972852292208869384) (lf 130307497435301) (lf 130307497435301)) (lf 1026919680415924276)) (node (node (lf 8338730055520019054755) (lf 8265096210403906191418) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 137999044902938) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 974931) (lf 882806692101259286) (lf 974931) (lf 974931)) (lf 14227767307))) (node (node (node (lf 319495) (lf 1008922871206674456) (lf 319495) (lf 319495)) (node (lf 1062946280693907596) (lf 8855464088253328293964) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080987069697294480) (lf 16845832262) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3244315) (lf 828755800930730020) (lf 3244315) (lf 3244315))) (node (node (lf 10805715085) (lf 8486511165991677591580) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 14630600794) (lf 1482805) (lf 1482805)) (node (lf 51683154083914) (lf 693629114103578632) (lf 51683154083914) (lf 51683154083914)) (node (lf 9060401176) (lf 972885284000301124) (lf 9060401176) (lf 9060401176))) (node (node (lf 10805813403) (lf 8265042163909842763828) (lf 10805813403) (lf 10805813403)) (node (lf 869299194036617376) (lf 1130494775330652172) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1108016365720846502) (lf 7453223273088327909388) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1035930178205564986)) (node (node (lf 125906229502117) (lf 131953878499386) (lf 125906229502117) (lf 125906229502117)) (node (lf 118760746287240) (lf 134700912672800) (lf 118760746287240) (lf 118760746287240)) (node (lf 2056403) (lf 7969903249436533407766) (lf 2056403) (lf 2056403)) (lf 1035947770391609434))) (node (node (node (lf 352267) (lf 1117015860944044056) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 1117009263874195540) (lf 12819243183) (lf 12819243183)) (node (lf 5906276420) (lf 134703328313412) (lf 5906276420) (lf 5906276420)) (node (lf 3195179) (lf 828759099599880230) (lf 3195179) (lf 3195179))) (node (node (lf 10403111059) (lf 8412526040109193527340) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974287171734) (lf 1117018059967381604) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123160269373646) (lf 828753600028393480) (lf 123160269373646) (lf 123160269373646)) (node (lf 774704907143184412) (lf 909831583300108350) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 53330676293663) (lf 1008905279020646452) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042086981) (lf 1130488178931875862) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830449360938) (lf 7453367388276404027404) (lf 58830449360938) (lf 58830449360938)) (lf 918844284475113544)) (node (node (lf 11879637157) (lf 12885770304) (lf 11879637157) (lf 11879637157)) (node (lf 1679437) (lf 134701181108260) (lf 1679437) (lf 1679437)) (node (lf 2023655) (lf 909828290133966874) (lf 2023655) (lf 2023655)) (lf 126450951569419))))) (node (node (node (node (node (lf 286725) (lf 15436177510) (lf 286725) (lf 286725)) (node (lf 12416508041) (lf 9150503904843137646664) (lf 12416508041) (lf 12416508041)) (node (lf 5167939596) (lf 134702523793446) (lf 5167939596) (lf 5167939596)) (node (lf 8121024600) (lf 909811792090808346) (lf 8121024600) (lf 8121024600))) (node (node (lf 1663115) (lf 15301640216) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 119860995244116) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 134703328591940) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211569) (lf 909828290939273254) (lf 3211569) (lf 3211569))) (node (node (lf 12147990661) (lf 837764095804915756) (lf 12147990661) (lf 12147990661)) (node (lf 1581241) (lf 1080990361923174502) (lf 1581241) (lf 1581241)) (node (lf 1843297) (lf 747672311913824264) (lf 1843297) (lf 1843297)) (node (lf 981870490002604060) (lf 107759119417412) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 53330676293657) (lf 8265123228703135580212) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907571876035) (lf 1103475377260806166) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676909) (lf 8191327223218675843084) (lf 15906676909) (lf 15906676909)) (lf 1008916277022687304))) (node (node (node (lf 1204363) (lf 10469212184) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 9150593976835685220424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 138001058709546) (lf 7449862223) (lf 7449862223)) (node (lf 3252619) (lf 7453277327278972731424) (lf 3252619) (lf 3252619))) (node (node (lf 7527046286980976582794) (lf 774704904928591900) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751783085) (lf 136353669906516) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882073) (lf 1130534361910591562) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293511) (lf 972878685991010346) (lf 3293511) (lf 3293511))) (node (node (lf 48930482233367) (lf 1116987273641639980) (lf 48930482233367) (lf 48930482233367)) (node (lf 1126004372998013082) (lf 1130493675550572552) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15369789603) (lf 999900281473581064) (lf 15369789603) (lf 15369789603)) (lf 94567328989228)) (node (node (lf 1335331) (lf 136351522422836) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 1130496975293464602) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407076245678) (lf 828753600967917590) (lf 131407076245678) (lf 131407076245678)) (lf 1080976070084001868))) (node (node (node (lf 11074084997) (lf 109956934729752) (lf 11074084997) (lf 11074084997)) (node (lf 26391299309580) (lf 136352864600136) (lf 26391299309580) (lf 26391299309580)) (node (lf 16175079629) (lf 138000521019440) (lf 16175079629) (lf 16175079629)) (node (lf 3211535) (lf 87967910117408) (lf 3211535) (lf 3211535))) (node (node (lf 1695879) (lf 900805694495195164) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 136347495776342) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930389) (lf 7010438362724686807048) (lf 136904298930389) (lf 136904298930389)) (node (lf 3252619) (lf 7453340386469849055280) (lf 3252619) (lf 3252619))) (node (node (lf 837755303000948874) (lf 9150666019036560490540) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4362584112) (lf 1130522262853320712) (lf 4362584112) (lf 4362584112)) (node (lf 1099008066820014244) (lf 8191264170624869285896) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 12080701492)) (node (node (lf 11611185315) (lf 981886980462428218) (lf 11611185315) (lf 11611185315)) (node (lf 40136939708425) (lf 1130496975696117792) (lf 40136939708425) (lf 40136939708425)) (node (lf 64877763379250) (lf 101165136936982) (lf 64877763379250) (lf 64877763379250)) (lf 125353386082390))) (node (node (node (lf 1122313) (lf 1117009263874179096) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 1080976068272013388) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 138003608961118) (lf 6107619411) (lf 6107619411)) (node (lf 3244321) (lf 855785095276511268) (lf 3244321) (lf 3244321))) (node (node (lf 1187977) (lf 9150611967044938924060) (lf 1187977) (lf 1187977)) (node (lf 12416622757) (lf 126458870415456) (lf 12416622757) (lf 12416622757)) (node (lf 1126021967331868826) (lf 828750301493461000) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 125353386082328) (lf 12348883014) (lf 125353386082328) (lf 125353386082328))) (node (node (lf 2214846491) (lf 918833287144243252) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 134702523580428) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243913) (lf 7453250294686092181516) (lf 62129454243913) (lf 62129454243913)) (lf 12483354682)) (node (node (lf 1324083581831888902) (lf 9150539929242110165056) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 99739700883462732043010058) (lf 1130496975964553252) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224480056518695862450) (lf 6272613645666841002010) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1026943869403299936)))) (node (node (node (node (lf 548883) (lf 16107266160) (lf 548883) (lf 548883)) (node (lf 12416589961) (lf 8265096218100487585864) (lf 12416589961) (lf 12416589961)) (node (lf 112713566560397) (lf 134701315047462) (lf 112713566560397) (lf 112713566560397)) (node (lf 1121531563521802424) (lf 972862188887408666) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 80999653353768227677749252) (lf 131948912394264) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 123159530176596) (lf 1450033) (lf 1450033)) (node (lf 65427317907527) (lf 134704670638150) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162431) (lf 1071957877524906022) (lf 3162431) (lf 3162431))) (node (node (lf 98966516678788) (lf 9150449846254446313516) (lf 98966516678788) (lf 98966516678788)) (node (lf 136902151184565) (lf 131956831289446) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510329888) (lf 7969759126551875895304) (lf 6510329888) (lf 6510329888)) (node (lf 1080949681804935196) (lf 111057654333510) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 87046201075363972919820304) (lf 119858847760436) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747322053) (lf 1103489670912180246) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129856929895) (lf 828747003898052630) (lf 62129856929895) (lf 62129856929895)) (lf 1035937874786959432))) (node (node (node (lf 1597587) (lf 1116987273641295896) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 8855464086054305038408) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 138000118366250) (lf 14966972619) (lf 14966972619)) (node (lf 3326211) (lf 909828290536620064) (lf 3326211) (lf 3326211))) (node (node (lf 647185) (lf 7527082315773431414812) (lf 647185) (lf 647185)) (node (lf 12953460909) (lf 14630469718) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865737) (lf 134705073422430) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293515) (lf 7453367404769078444074) (lf 3293515) (lf 3293515))) (node (node (lf 50029725442067) (lf 1008900881645305900) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244511) (lf 1130496974085505032) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876069) (lf 882780298453483528) (lf 1876069) (lf 1876069)) (lf 11543863340)) (node (node (lf 11208532131) (lf 864793390150582330) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 1130507970409906202) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584202800) (lf 765694404723032086) (lf 7584202800) (lf 7584202800)) (lf 1008922873824018516))) (node (node (node (lf 13221601413) (lf 109958276907032) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 13690912844) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101141137) (lf 1130525564072607792) (lf 15101141137) (lf 15101141137)) (node (lf 3162391) (lf 909815092638990368) (lf 3162391) (lf 3162391))) (node (node (lf 1140957193) (lf 9150539909450900865052) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 16643981398) (lf 12148170915) (lf 12148170915)) (node (lf 123159866671304) (lf 7969669054559328321544) (lf 123159866671304) (lf 123159866671304)) (node (lf 98965375057944) (lf 7969903263730184568880) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 981886983751221386) (lf 837768493851426868) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691389105) (lf 1103512759717183496) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273252903) (lf 999873891047030792) (lf 57731273252903) (lf 57731273252903)) (lf 900822189384204346)) (node (node (lf 125906229436579) (lf 9150611983537613340730) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745221) (lf 1130507970812559392) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007251) (lf 8191237156723686408214) (lf 2007251) (lf 2007251)) (lf 131950724382806))) (node (node (node (lf 9740205143286557491204) (lf 126450683002904) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228243499) (lf 131955086458956) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 1130511271360757822) (lf 14698569923) (lf 14698569923)) (node (lf 3162407) (lf 1071957877390688292) (lf 3162407) (lf 3162407))) (node (node (lf 1204243) (lf 126454307012636) (lf 1204243) (lf 1204243)) (node (lf 12819259559) (lf 131956428636256) (lf 12819259559) (lf 12819259559)) (node (lf 53332690034775) (lf 7969714090555602108424) (lf 53332690034775) (lf 53332690034775)) (node (lf 131948911722503) (lf 1071967774337515594) (lf 131948911722503) (lf 131948911722503))) (node (node (lf 2080595991) (lf 8043735278220454035508) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 137998105100300) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 792710507210866700) (lf 66527500738633) (lf 66527500738633)) (lf 981890277923356679)) (node (node (lf 10847144907794593103878) (lf 119859653066816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410282221763) (lf 138001058660388) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007221) (lf 828753601236353050) (lf 2007221) (lf 2007221)) (lf 1080987065200279648)))) (node (node (node (node (lf 1138821) (lf 810733698323546136) (lf 1138821) (lf 1138821)) (node (lf 101166211170440) (lf 1026930672914841672) (lf 101166211170440) (lf 101166211170440)) (node (lf 130305886822541) (lf 1103500667102363686) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056429) (lf 8781388857392947822624) (lf 2056429) (lf 2056429))) (node (node (lf 95118293082253) (lf 16107044888) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446957) (lf 125358553464916) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106603593) (lf 16845176902) (lf 48934106603593) (lf 48934106603593)) (node (lf 3309887) (lf 91266445000742) (lf 3309887) (lf 3309887))) (node (node (lf 954862087519223940) (lf 918828889097732140) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 34638576115739) (lf 16643981418) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321377) (lf 7453277314084833198088) (lf 15101321377) (lf 15101321377)) (node (lf 837764092583575559) (lf 130849266532422) (lf 837764092583575559) (lf 837764092583575559))) (node (node (lf 123705863938193) (lf 1026919678201331764) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907571875973) (lf 1103500666028621846) (lf 125907571875973) (lf 125907571875973)) (node (lf 13503521126143398363182) (lf 7969687076654419230742) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1080973871060746312))) (node (node (node (lf 872488965) (lf 1008905279020367896) (lf 872488965) (lf 872488965)) (node (lf 837764100167843978) (lf 8855473093253559795784) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15101190349) (lf 1130525563669954602) (lf 15101190349) (lf 15101190349)) (node (lf 3260681) (lf 1071957877122252832) (lf 3260681) (lf 3260681))) (node (node (lf 81605370723245044590002182) (lf 9150395794262824747036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607917) (lf 1117015860944044118) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287234073) (lf 138004682096744) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277151) (lf 8191264189316566958122) (lf 3277151) (lf 3277151))) (node (node (lf 85231410240267290920763402) (lf 1026915280154820652) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1432179320012783646) (lf 1130507969201946632) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 55531914428452) (lf 882780300735184904) (lf 55531914428452) (lf 55531914428452)) (lf 981883684142137396)) (node (node (lf 11476983971) (lf 8265042167208377647162) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 1130514567479771162) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177905) (lf 792716002487304214) (lf 16175177905) (lf 16175177905)) (lf 1117009264881107028))) (node (node (node (lf 1105927) (lf 13690830872) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 123158993305676) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008919579920498832) (lf 138001461477438) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3293463) (lf 1071944679627227168) (lf 3293463) (lf 3293463))) (node (node (lf 3288473609) (lf 85769021210652) (lf 3288473609) (lf 3288473609)) (node (lf 1466515) (lf 1035947768177016922) (lf 1466515) (lf 1466515)) (node (lf 1117015867454554312) (lf 6493947543058389352456) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 109960491499544) (lf 104465953521726) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 17594132414476) (lf 105565196386356) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115624272048) (lf 1130491476795719692) (lf 106115624272048) (lf 106115624272048)) (node (lf 130857387704486) (lf 7453178237092054122508) (lf 130857387704486) (lf 130857387704486)) (lf 981886982677020730)) (node (node (lf 12148056197) (lf 126456320278586) (lf 12148056197) (lf 12148056197)) (node (lf 14564270277) (lf 1103492970118201376) (lf 14564270277) (lf 14564270277)) (node (lf 2023635) (lf 972859988790263830) (lf 2023635) (lf 2023635)) (lf 1138774))) (node (node (node (lf 900799099506311300) (lf 14630469656) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 1035944469373567060) (lf 7449600047) (lf 7449600047)) (node (lf 48384216547396) (lf 134702925938750) (lf 48384216547396) (lf 48384216547396)) (node (lf 3309863) (lf 909817291662245924) (lf 3309863) (lf 3309863))) (node (node (lf 1269907) (lf 9150666010240467468316) (lf 1269907) (lf 1269907)) (node (lf 1107989974287270054) (lf 9150621013826612281444) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12913153249393756454942) (lf 7453223270889304653832) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 136348770959384) (lf 122058139566174) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 6375596055) (lf 9150539922645040398388) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 137998105378828) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076604459) (lf 101164465848332) (lf 61030076604459) (lf 61030076604459)) (lf 105562445267008)) (node (node (lf 15503581351) (lf 1035933474525855808) (lf 15503581351) (lf 15503581351)) (node (lf 981897982156300426) (lf 1103492970386636836) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7986798679) (lf 7453277323980437848090) (lf 7986798679) (lf 7986798679)) (lf 1080989263955099748)))) (node (node (node (node (lf 1138823) (lf 1026906483658555416) (lf 1138823) (lf 1138823)) (node (lf 58827831877675) (lf 13422477384) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1103512761730449446) (lf 6375989323) (lf 6375989323)) (node (lf 3187075) (lf 747685506053357600) (lf 3187075) (lf 3187075))) (node (node (lf 112711552966797) (lf 7527046286976412385308) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124826914795126800) (lf 1117009263874359380) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769431) (lf 1130525565817438282) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162439) (lf 828759099868315690) (lf 3162439) (lf 3162439))) (node (node (lf 84023517438318590189256710) (lf 9150539918246993887276) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 1130485978969063432) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181475939) (lf 882806691161735176) (lf 7181475939) (lf 7181475939)) (node (lf 954857688331354156) (lf 1071975465952804952) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 123156108116112) (lf 1116991671688314932) (lf 123156108116112) (lf 123156108116112)) (node (lf 125908377182341) (lf 1130534358420930582) (lf 125908377182341) (lf 125908377182341)) (node (lf 131957436235950) (lf 720658410730946582) (lf 131957436235950) (lf 131957436235950)) (lf 981896878281670732))) (node (node (node (lf 4630618117) (lf 981890277923356696) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 1117002666804592712) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079631) (lf 134702523875376) (lf 16175079631) (lf 16175079631)) (node (lf 3195149) (lf 882793494874718240) (lf 3195149) (lf 3195149))) (node (node (lf 1695889) (lf 8486367050803601473564) (lf 1695889) (lf 1695889)) (node (lf 16174686353) (lf 1117018059967332438) (lf 16174686353) (lf 16174686353)) (node (lf 103972048106303450790821912) (lf 5682272789415183171592) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3244399) (lf 972878686393663536) (lf 3244399) (lf 3244399))) (node (node (lf 102814874558611) (lf 126455380754476) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 137997836664840) (lf 12819325103) (lf 12819325103)) (node (lf 1099008066820260036) (lf 999873890375745544) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1035926879670681652)) (node (node (lf 1351717) (lf 1008908577555529786) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 1130534358689366042) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974899) (lf 101165136658454) (lf 974899) (lf 974899)) (lf 14228217940))) (node (node (node (lf 581639) (lf 1026937269984591896) (lf 581639) (lf 581639)) (node (lf 1062944631225090188) (lf 9150611993433217990732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069563076752) (lf 134703731900490) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 3277083) (lf 7453250307880231714852) (lf 3277083) (lf 3277083))) (node (node (lf 11879456909) (lf 1008892085552283676) (lf 11879456909) (lf 11879456909)) (node (lf 3557179428) (lf 131956025983066) (lf 3557179428) (lf 3557179428)) (node (lf 51683154083866) (lf 7453178234893030866952) (lf 51683154083866) (lf 51683154083866)) (node (lf 119856096296984) (lf 107764488405060) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 88521223397517) (lf 9150485879449511854132) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115221553312) (lf 1103475376589717516) (lf 106115221553312) (lf 106115221553312)) (node (lf 62129454243941) (lf 738667311682322444) (lf 62129454243941) (lf 62129454243941)) (lf 102261695397899)) (node (node (lf 125905692565637) (lf 136351925076026) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 137999447556128) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 8191264178321450680342) (lf 2056371) (lf 2056371)) (lf 119856096428122))) (node (node (node (lf 614411) (lf 15033171992) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 14227783764) (lf 16040468655) (lf 16040468655)) (node (lf 14564368595) (lf 138001863196740) (lf 14564368595) (lf 14564368595)) (node (lf 3244331) (lf 7453277330577507614758) (lf 3244331) (lf 3244331))) (node (node (lf 14161207443) (lf 810742498040643628) (lf 14161207443) (lf 14161207443)) (node (lf 1107989973884518550) (lf 15301689444) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15034212570) (lf 7231871349203642138632) (lf 15034212570) (lf 15034212570)) (node (lf 810733704162213916) (lf 909831585313407038) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 35736342732825) (lf 1026919677798563892) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926090784102505085681668) (lf 1130491477466808342) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175177957) (lf 909804095509413900) (lf 16175177957) (lf 16175177957)) (lf 954873081225707592)) (node (node (lf 12416508069) (lf 9150666030031676768320) (lf 12416508069) (lf 12416508069)) (node (lf 42336231399437) (lf 137999715991588) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 972878684917268506) (lf 2039929) (lf 2039929)) (lf 126453166194790))))) (node (node (node (node (node (lf 548869) (lf 131950724382826) (lf 548869) (lf 548869)) (node (lf 12416589989) (lf 112163608428616) (lf 12416589989) (lf 12416589989)) (node (lf 13758980293) (lf 138001058676774) (lf 13758980293) (lf 13758980293)) (node (lf 136905708437720) (lf 84669375234074) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1155085) (lf 1080990361923141656) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 8412724220483030745172) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 138001863475268) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244337) (lf 972878685722574886) (lf 3244337) (lf 3244337))) (node (node (lf 14295474309) (lf 9150422824656682041388) (lf 14295474309) (lf 14295474309)) (node (lf 16711688377) (lf 1117019159479009382) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018337) (lf 6494019600652427411464) (lf 53332690018337) (lf 53332690018337)) (node (lf 1026906486276390940) (lf 909834883848290372) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 53330676293649) (lf 8412697181293080428596) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111747289283) (lf 1130496975025029142) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906480301) (lf 999876090070286348) (lf 15906480301) (lf 15906480301)) (lf 1026930675263766600))) (node (node (node (lf 1335435) (lf 900814488306286616) (lf 1335435) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 123158724870216) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695947) (lf 1130507971483648042) (lf 1695947) (lf 1695947)) (node (lf 3285391) (lf 7969786161343779700768) (lf 3285391) (lf 3285391))) (node (node (lf 7527046286980775231620) (lf 9150359765465805717532) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460911) (lf 1008926169741606998) (lf 12953460911) (lf 12953460911)) (node (lf 53332287332425) (lf 134704670769240) (lf 53332287332425) (lf 53332287332425)) (node (lf 3342663) (lf 101166479114282) (lf 3342663) (lf 3342663))) (node (node (lf 48929945346057) (lf 11543429164) (lf 48929945346057) (lf 48929945346057)) (node (lf 1126002723126591642) (lf 1103473177297993736) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15504007363) (lf 101164197412872) (lf 15504007363) (lf 15504007363)) (lf 1080958477897957420)) (node (node (lf 2617548835) (lf 7379562422871689527354) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 1130500273828397082) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1974385) (lf 7453232285785140805654) (lf 1974385) (lf 1974385)) (lf 13691314252))) (node (node (node (lf 13221568645) (lf 1008916274136809496) (lf 13221568645) (lf 13221568645)) (node (lf 24741830492172) (lf 8486457149184428113996) (lf 24741830492172) (lf 24741830492172)) (node (lf 15101173905) (lf 1103492971191943216) (lf 15101173905) (lf 15101173905)) (node (lf 3244303) (lf 1071944679626948640) (lf 3244303) (lf 3244303))) (node (node (lf 1695919) (lf 8412634117704157593628) (lf 1695919) (lf 1695919)) (node (lf 3959840803) (lf 868438) (lf 3959840803) (lf 3959840803)) (node (lf 136903762026697) (lf 7231799291609604079624) (lf 136903762026697) (lf 136903762026697)) (node (lf 3187075) (lf 7453367408067613327408) (lf 3187075) (lf 3187075))) (node (node (lf 981870491076804746) (lf 131952938975276) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4362584096) (lf 1130525561388253192) (lf 4362584096) (lf 4362584096)) (node (lf 1892455) (lf 8781559980984648679432) (lf 1892455) (lf 1892455)) (lf 12080734260)) (node (node (lf 12148056227) (lf 119859250413626) (lf 12148056227) (lf 12148056227)) (node (lf 57730333745223) (lf 1130500274231050272) (lf 57730333745223) (lf 57730333745223)) (node (lf 2023669) (lf 7453340372176197894166) (lf 2023669) (lf 2023669)) (lf 125353654517846))) (node (node (node (lf 9739988966106397196292) (lf 14227767320) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228259887) (lf 1117004865827848268) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 16443179112) (lf 14698586323) (lf 14698586323)) (node (lf 3277089) (lf 909828290805055524) (lf 3277089) (lf 3277089))) (node (node (lf 11879587985) (lf 125354795368476) (lf 11879587985) (lf 11879587985)) (node (lf 1098979476296319140) (lf 1117015860944126048) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1126021967331803290) (lf 7231844327605877866504) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 125353654517784) (lf 130854232637510) (lf 125353654517784) (lf 125353654517784))) (node (node (lf 2214846487) (lf 9150503893848021368884) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 138001058463756) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755017) (lf 765688909446594572) (lf 66527500755017) (lf 66527500755017)) (lf 12483387450)) (node (node (lf 10847144907794593103878) (lf 116561118134336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 1103478676735262756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2040053) (lf 7453205266386399789082) (lf 2040053) (lf 2040053)) (lf 1026943869671735392)))) (node (node (node (node (lf 548899) (lf 16644104312) (lf 548899) (lf 548899)) (node (lf 828759099600830600) (lf 9150539933640156676168) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15906480325) (lf 137999849930790) (lf 15906480325) (lf 15906480325)) (node (lf 136905573990584) (lf 999883786651680794) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 81000833945388945089052676) (lf 136347495776280) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416622125) (lf 8486529211176512684116) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232641372183) (lf 138003205521478) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211583) (lf 7453340380972290916390) (lf 3211583) (lf 3211583))) (node (node (lf 116558702723204) (lf 105564659515436) (lf 116558702723204) (lf 116558702723204)) (node (lf 16711622837) (lf 136354877866086) (lf 16711622837) (lf 16711622837)) (node (lf 6510280736) (lf 765686710423339016) (lf 6510280736) (lf 6510280736)) (node (lf 1116978478555529244) (lf 999917870841004102) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 87046201075363972919787536) (lf 1008905279691817012) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840344261) (lf 137998776188950) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129856929871) (lf 7010456384819777716246) (lf 62129856929871) (lf 62129856929871)) (lf 109960223342664))) (node (node (node (lf 1597603) (lf 11543085080) (lf 1597603) (lf 1597603)) (node (lf 6862972516324592599178) (lf 9150611991234194735176) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 1103492970789290026) (lf 16040714443) (lf 16040714443)) (node (lf 3178761) (lf 972878685319921696) (lf 3178761) (lf 3178761))) (node (node (lf 385055) (lf 8264952078723155656732) (lf 385055) (lf 385055)) (node (lf 11879686289) (lf 1026943867054456918) (lf 11879686289) (lf 11879686289)) (node (lf 48933972287513) (lf 138003608305758) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178841) (lf 909820588183830570) (lf 3178841) (lf 3178841))) (node (node (lf 50031738724379) (lf 9150593961442522431532) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893935505438) (lf 1130500272620437512) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 57731139018789) (lf 7453367386077380771848) (lf 57731139018789) (lf 57731139018789)) (lf 864790093830291508)) (node (node (lf 11476967587) (lf 9150449853951027707962) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 1130511268944838682) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584153648) (lf 7453250300183650320406) (lf 7584153648) (lf 7584153648)) (lf 1026937272601968724))) (node (node (node (lf 1351813) (lf 1080973869248479256) (lf 1351813) (lf 1351813)) (node (lf 130303739125901) (lf 9150566957436944203852) (lf 130303739125901) (lf 130303739125901)) (node (lf 16174882961) (lf 134701986414640) (lf 16174882961) (lf 16174882961)) (node (lf 3211543) (lf 972865487422292000) (lf 3211543) (lf 3211543))) (node (node (lf 2214731789) (lf 116558702215196) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 9150593986731289870426) (lf 12148170899) (lf 12148170899)) (node (lf 136354476007636) (lf 8191029983444245594120) (lf 136354476007636) (lf 136354476007636)) (node (lf 102263909990424) (lf 909823888732012592) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 1286173) (lf 9150422829054728552500) (lf 1286173) (lf 1286173)) (node (lf 106115691389089) (lf 1130534357481406472) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808136231) (lf 7453160222693544607756) (lf 61029808136231) (lf 61029808136231)) (lf 918836587893719098)) (node (node (lf 12148121765) (lf 125356808634426) (lf 12148121765) (lf 12148121765)) (node (lf 48933166948361) (lf 1130511269347491872) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007219) (lf 882787997316579350) (lf 2007219) (lf 2007219)) (lf 136348502523990))) (node (node (node (lf 9740205143287027277830) (lf 131948912230424) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449468971) (lf 136353133035596) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 138001460543550) (lf 14698569875) (lf 14698569875)) (node (lf 3211559) (lf 7453340379872779288612) (lf 3211559) (lf 3211559))) (node (node (lf 1812127763) (lf 1080949679992946716) (lf 1812127763) (lf 1812127763)) (node (lf 12819161239) (lf 136354475212896) (lf 12819161239) (lf 12819161239)) (node (lf 53332690034767) (lf 720650714149552136) (lf 53332690034767) (lf 53332690034767)) (node (lf 131950455947288) (lf 999917876880851032) (lf 131950455947288) (lf 131950455947288))) (node (node (lf 4228112411) (lf 8265096207105371308084) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 1130514566540247052) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642313) (lf 882806691430170636) (lf 66528037642313) (lf 66528037642313)) (lf 981890281211904064)) (node (node (lf 1368227) (lf 9150593972437638709312) (lf 1368227) (lf 1368227)) (node (lf 120410416439491) (lf 1130507971080994852) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023543) (lf 7453232287984164061210) (lf 2023543) (lf 2023543)) (lf 1117015861950873696)))) (node (node (node (node (lf 1204357) (lf 837755296490422296) (lf 1204357) (lf 1204357)) (node (lf 101166882275464) (lf 1035937872303800392) (lf 101166882275464) (lf 101166882275464)) (node (lf 1062962225558880396) (lf 1130525563401519142) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007277) (lf 828753601639006240) (lf 2007277) (lf 2007277))) (node (node (lf 112710479126669) (lf 16643981336) (lf 112710479126669) (lf 112710479126669)) (node (lf 62125695672337) (lf 8855473099850629562452) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426882133) (lf 134706147213382) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 7969903258232626429990) (lf 3350935) (lf 3350935))) (node (node (lf 116560313417860) (lf 112161729380396) (lf 116560313417860) (lf 116560313417860)) (node (lf 34638576050203) (lf 136355548954736) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272225) (lf 7969786148149640167432) (lf 15101272225) (lf 15101272225)) (node (lf 837764098019508268) (lf 8191327257303536304202) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 123708011454621) (lf 125356405981236) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377247941) (lf 1130525562327777302) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507192058063) (lf 693636812966674454) (lf 132507192058063) (lf 132507192058063)) (lf 1117002667811340360))) (node (node (node (lf 2483101701) (lf 1080962874132037656) (lf 2483101701) (lf 2483101701)) (node (lf 837765199679471754) (lf 9150620998433449492552) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16174932173) (lf 134701583761450) (lf 16174932173) (lf 16174932173)) (node (lf 3293449) (lf 7453340377673756033056) (lf 3293449) (lf 3293449))) (node (node (lf 1187979) (lf 8043618171436002656284) (lf 1187979) (lf 1187979)) (node (lf 132503030833297) (lf 15033172054) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769369) (lf 630578719320277000) (lf 66526963769369) (lf 66526963769369)) (node (lf 3318163) (lf 909820590197129258) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 9150611975841031946284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575611) (lf 1103489669972656136) (lf 12953575611) (lf 12953575611)) (node (lf 57181383196708) (lf 8781532959386884407304) (lf 57181383196708) (lf 57181383196708)) (lf 1008905281906409524)) (node (node (lf 12013887651) (lf 9150485882748046737466) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 1130522264061280282) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507124990128) (lf 7453277321781414592534) (lf 132507124990128) (lf 132507124990128)) (lf 14227767303))) (node (node (node (lf 73735) (lf 116554004594712) (lf 73735) (lf 73735)) (node (lf 792728653582860428) (lf 8486529206778466173004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080977173958426768) (lf 134703329247300) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3162395) (lf 828753601907441700) (lf 3162395) (lf 3162395))) (node (node (lf 3288604689) (lf 1116978477548617756) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 8855473103149164445786) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 828747002958528520) (lf 1794139) (lf 1794139)) (node (lf 112159514787864) (lf 107764488126532) (lf 112159514787864) (lf 112159514787864))) (node (node (lf 1946370060) (lf 7822320306140008218676) (lf 1946370060) (lf 1946370060)) (node (lf 106115624272032) (lf 1103472078054785036) (lf 106115624272032) (lf 106115624272032)) (node (lf 135255434215590) (lf 6272613637970259607564) (lf 135255434215590) (lf 135255434215590)) (lf 1008908580441292858)) (node (node (lf 15369412773) (lf 12483117114) (lf 15369412773) (lf 15369412773)) (node (lf 13490495625) (lf 1130514567882424352) (lf 13490495625) (lf 13490495625)) (node (lf 2023603) (lf 999881586957139990) (lf 2023603) (lf 2023603)) (lf 1008926172358901850))) (node (node (node (lf 106507) (lf 1026943867054456856) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 116555346788436) (lf 11879702699) (lf 11879702699)) (node (lf 5906276434) (lf 138001460822078) (lf 5906276434) (lf 5906276434)) (node (lf 3326247) (lf 828755801064947750) (lf 3326247) (lf 3326247))) (node (node (lf 1466515) (lf 136349911810076) (lf 1466515) (lf 1466515)) (node (lf 1107989974287270038) (lf 126459138850916) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12913148743045081579550) (lf 738665112659066888) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 1105944) (lf 1071978769453793374) (lf 1105944) (lf 1105944))) (node (node (lf 6375858207) (lf 116560312827956) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 1130534357749841932) (lf 55530505183301) (lf 55530505183301)) (node (lf 60480320979018) (lf 1071957875780075532) (lf 60480320979018) (lf 60480320979018)) (lf 1080969471201902599)) (node (node (lf 1892519) (lf 126456722931776) (lf 1892519) (lf 1892519)) (node (lf 981896882577490058) (lf 1130514568150859812) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16712130791) (lf 855785094605422618) (lf 16712130791) (lf 16712130791)) (lf 1117018060974129252)))) (node (node (node (node (lf 1204359) (lf 1035913683047514136) (lf 1204359) (lf 1204359)) (node (lf 32438747488291) (lf 8265123239698251857992) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449731147) (lf 1130534359494672422) (lf 7449731147) (lf 7449731147)) (node (lf 3195139) (lf 8781397864592202580000) (lf 3195139) (lf 3195139))) (node (node (lf 6346382602072256233604) (lf 7822194192156302082076) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91882494649641645491191824) (lf 14227947604) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287348761) (lf 134703731245130) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211591) (lf 7453277332776530870314) (lf 3211591) (lf 3211591))) (node (node (lf 10256777031044682629126) (lf 116559775957036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 102816351084699) (lf 1130488177992351752) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181492323) (lf 101164197134344) (lf 7181492323) (lf 7181492323)) (node (lf 981879286095626284) (lf 1071978764487688286) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 123158188531868) (lf 12080463924) (lf 123158188531868) (lf 123158188531868)) (node (lf 8412670172896167502018) (lf 1130491477735243802) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1080995317645164718) (lf 828752501456273430) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1008918475777507404))) (node (node (node (lf 4630814725) (lf 1116998268757737496) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 13422641224) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101173961) (lf 138001058758704) (lf 15101173961) (lf 15101173961)) (node (lf 3244301) (lf 8781532972581023940640) (lf 3244301) (lf 3244301))) (node (node (lf 1433739) (lf 9150449837458353291292) (lf 1433739) (lf 1433739)) (node (lf 132504104607889) (lf 15301640278) (lf 132504104607889) (lf 132504104607889)) (node (lf 103972048137830297584074776) (lf 6124994647185017716744) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3285391) (lf 999900284157935664) (lf 3285391) (lf 3285391))) (node (node (lf 120407060603027) (lf 1080958476085968940) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935583406) (lf 1103492968507588616) (lf 105565935583406) (lf 105565935583406)) (node (lf 1099008066820260004) (lf 74773770584072) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1080962875676033076)) (node (node (lf 55528894341157) (lf 1116994970223034426) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 1130493677161185312) (lf 1646665) (lf 1646665)) (node (lf 811091) (lf 909828289865531414) (lf 811091) (lf 811091)) (lf 119855827861590))) (node (node (node (lf 1122439) (lf 1035944469373550616) (lf 1122439) (lf 1122439)) (node (lf 1062946280693858444) (lf 125358016593996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 138002266783818) (lf 1728595) (lf 1728595)) (node (lf 3293467) (lf 765702103586127908) (lf 3293467) (lf 3293467))) (node (node (lf 1187981) (lf 9150593952646429409308) (lf 1187981) (lf 1187981)) (node (lf 434226) (lf 136354072559706) (lf 434226) (lf 434226)) (node (lf 50033282596890) (lf 7969687068957837836296) (lf 50033282596890) (lf 50033282596890)) (node (lf 123154362794008) (lf 111063023042630) (lf 123154362794008) (lf 123154362794008))) (node (node (lf 10537361549) (lf 109963242962996) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 1130496974353940492) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 828753600296828940) (lf 66527500755045) (lf 66527500755045)) (lf 102263910383674)) (node (node (lf 125906229436549) (lf 109964048269376) (lf 125906229436549) (lf 125906229436549)) (node (lf 50032947060803) (lf 1130534359092019232) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859795) (lf 909809595080851478) (lf 1859795) (lf 1859795)) (lf 1080983766665396314))) (node (node (node (lf 1155211) (lf 1035953265466703896) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 8265123246295321624660) (lf 11745452199) (lf 11745452199)) (node (lf 14295916741) (lf 1103492972534120516) (lf 14295916741) (lf 14295916741)) (node (lf 3260715) (lf 855785095410728998) (lf 3260715) (lf 3260715))) (node (node (lf 12147990675) (lf 9150395803058917769260) (lf 12147990675) (lf 12147990675)) (node (lf 12953526453) (lf 9150666049822886068324) (lf 12953526453) (lf 12953526453)) (node (lf 123160269373646) (lf 747672309632122888) (lf 123160269373646) (lf 123160269373646)) (node (lf 837755301926486044) (lf 909834881834991684) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 53328528777241) (lf 1080962874132316212) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681079912863791333380) (lf 1103472078725873686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175177933) (lf 76972793839628) (lf 16175177933) (lf 16175177933)) (lf 954873081494143048)) (node (node (lf 11208532105) (lf 131954281152576) (lf 11208532105) (lf 11208532105)) (node (lf 5167988804) (lf 1130534359360454692) (lf 5167988804) (lf 5167988804)) (node (lf 66528373178456) (lf 101165405372442) (lf 66528373178456) (lf 66528373178456)) (lf 1080990363466727526))))) (node (node (node (node (node (lf 286731) (lf 868363) (lf 286731) (lf 286731)) (node (lf 11879620745) (lf 954873077937373256) (lf 11879620745) (lf 11879620745)) (node (lf 15906480331) (lf 1130507971215212582) (lf 15906480331) (lf 15906480331)) (node (lf 136905708437688) (lf 909811794104107034) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 42333143932933) (lf 1117019159478976536) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040583343) (lf 8486511196778003169364) (lf 16040583343) (lf 16040583343)) (node (lf 48934106488855) (lf 1130534361507938372) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260721) (lf 999900283486847014) (lf 3260721) (lf 3260721))) (node (node (lf 14295670941) (lf 102266124582956) (lf 14295670941) (lf 14295670941)) (node (lf 2039993) (lf 15435907174) (lf 2039993) (lf 2039993)) (node (lf 6510329944) (lf 765686708141637640) (lf 6510329944) (lf 6510329944)) (node (lf 1035913685531148316) (lf 972885278631592004) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 87045020344130017658339344) (lf 981883681927544884) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840311491) (lf 1130500273559961622) (lf 125907840311491) (lf 125907840311491)) (node (lf 1080994217999302828) (lf 6272586621870053474326) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1026930675532202056))) (node (node (node (lf 1597579) (lf 954857684640038936) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 8486529204579442917448) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1827023) (lf 1130511270018580522) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 882806692772347936) (lf 3293443) (lf 3293443))) (node (node (lf 253969) (lf 94568469331996) (lf 253969) (lf 253969)) (node (lf 16174686383) (lf 1080983764853276758) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769429) (lf 1103512765085892696) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162443) (lf 1071957877793341482) (lf 3162443) (lf 3162443))) (node (node (lf 48930482233353) (lf 8412697176895033917484) (lf 48930482233353) (lf 48930482233353)) (node (lf 9224227823600260169882) (lf 1130494775062216712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15504007331) (lf 1071957875511640072) (lf 15504007331) (lf 15504007331)) (lf 1116987274916986924)) (node (node (lf 2885984291) (lf 7527136375461634375738) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 134702523695130) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129856913457) (lf 7969741119849947774998) (lf 62129856913457) (lf 62129856913457)) (lf 13691347020))) (node (node (node (lf 1155205) (lf 1026930672914726936) (lf 1155205) (lf 1155205)) (node (lf 97318390292645) (lf 9150539935839179931724) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174915729) (lf 1130514568956166192) (lf 16174915729) (lf 16174915729)) (node (lf 3260687) (lf 7969903254934091546656) (lf 3260687) (lf 3260687))) (node (node (lf 927837190414745734) (lf 918820093004709916) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1482931) (lf 1117024657037197398) (lf 1482931) (lf 1482931)) (node (lf 136904298930377) (lf 675614715594063880) (lf 136904298930377) (lf 136904298930377)) (node (lf 3219847) (lf 909823886718713904) (lf 3219847) (lf 3219847))) (node (node (lf 981886983818403978) (lf 136350985551916) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 35738289045536) (lf 134699302060040) (lf 35738289045536) (lf 35738289045536)) (node (lf 61029942616135) (lf 8191327221019652587528) (lf 61029942616135) (lf 61029942616135)) (lf 864793387331960839)) (node (node (lf 15369281699) (lf 9150593969139103825978) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964745) (lf 134702523744288) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056437) (lf 882787995034877974) (lf 2056437) (lf 2056437)) (lf 126452897726550))) (node (node (node (lf 79791760533807327459983364) (lf 123151745466392) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 13691076684) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 134706147819630) (lf 14295916739) (lf 14295916739)) (node (lf 3293473) (lf 972878685588357156) (lf 3293473) (lf 3293473))) (node (node (lf 1319057) (lf 1035913683316555804) (lf 1319057) (lf 1319057)) (node (lf 12819308711) (lf 15033253984) (lf 12819308711) (lf 12819308711)) (node (lf 1126020317460381850) (lf 720650711867850760) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 126452897726488) (lf 972888582535184458) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 4228128799) (lf 112162266251316) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 1130507969470382092) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642341) (lf 828759097855049740) (lf 66528037642341) (lf 66528037642341)) (lf 918839886428602432)) (node (node (lf 1324114368157466630) (lf 1116998268757917760) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 99740291233317385788735498) (lf 1130500274499485732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007269) (lf 828752501724708890) (lf 2007269) (lf 2007269)) (lf 1035951068926492768)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643981323) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166882275492) (lf 116561655005256) (lf 101166882275492) (lf 101166882275492)) (node (lf 13758931085) (lf 1103492970520854566) (lf 13758931085) (lf 13758931085)) (node (lf 2056411) (lf 828752502127362080) (lf 2056411) (lf 2056411))) (node (node (lf 81000834017446539126980612) (lf 868376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688749) (lf 8855464092651374805076) (lf 62125695688749) (lf 62125695688749)) (node (lf 1777753) (lf 138003608223814) (lf 1777753) (lf 1777753)) (node (lf 3244351) (lf 7453367402570055188518) (lf 3244351) (lf 3244351))) (node (node (lf 116560313417874) (lf 9150485875051465343020) (lf 116560313417874) (lf 116560313417874)) (node (lf 16711688377) (lf 1117024657037197418) (lf 16711688377) (lf 16711688377)) (node (lf 15101321433) (lf 8781415865796572561416) (lf 15101321433) (lf 15101321433)) (node (lf 10470121500) (lf 118754235842630) (lf 10470121500) (lf 10470121500))) (node (node (lf 87046201075363972785569808) (lf 9150593965840568942644) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 125908377215173) (lf 1103492969447112726) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129856897103) (lf 693636810684973078) (lf 62129856897103) (lf 62129856897103)) (lf 109960491778120))) (node (node (node (lf 7158066364012550996100) (lf 900818886352863256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 125357748158536) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 1130514568553513002) (lf 16040845519) (lf 16040845519)) (node (lf 3211529) (lf 999900283084193824) (lf 3211529) (lf 3211529))) (node (node (lf 647199) (lf 8412526031313100505116) (lf 647199) (lf 647199)) (node (lf 16174686381) (lf 1035951066443415638) (lf 16174686381) (lf 16174686381)) (node (lf 66526426865689) (lf 1130534363252768862) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227993) (lf 1071950177185087530) (lf 3227993) (lf 3227993))) (node (node (lf 50031738740763) (lf 123156845821996) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732417495893935505438) (lf 134702523547656) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 57181383442500) (lf 7969876220142187741192) (lf 57181383442500) (lf 57181383442500)) (lf 900818890849321012)) (node (node (lf 12013838499) (lf 105565599039546) (lf 12013838499) (lf 12013838499)) (node (lf 47834057990211) (lf 137999044624410) (lf 47834057990211) (lf 47834057990211)) (node (lf 16175194349) (lf 7969759134248457289750) (lf 16175194349) (lf 16175194349)) (lf 1080980467862077524))) (node (node (node (lf 1613957) (lf 1117002666804314136) (lf 1613957) (lf 1613957)) (node (lf 97318390243469) (lf 119860458373196) (lf 97318390243469) (lf 97318390243469)) (node (lf 16175079569) (lf 138000521297968) (lf 16175079569) (lf 16175079569)) (node (lf 3227927) (lf 999887085186564128) (lf 3227927) (lf 3227927))) (node (node (lf 3288473613) (lf 1008892084881113116) (lf 3288473613) (lf 3288473613)) (node (lf 1532083) (lf 123159932829786) (lf 1532083) (lf 1532083)) (node (lf 136354006204616) (lf 675614717875765256) (lf 136354006204616) (lf 136354006204616)) (node (lf 105562444922904) (lf 909831590682116158) (lf 105562444922904) (lf 105562444922904))) (node (node (lf 18143888236557) (lf 7379562419573154644020) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691323553) (lf 1103464381473275916) (lf 106115691323553) (lf 106115691323553)) (node (lf 135255904018658) (lf 5903651734897633214476) (lf 135255904018658) (lf 135255904018658)) (lf 102263910219834)) (node (node (lf 11611185285) (lf 1035930175990972474) (lf 11611185285) (lf 11611185285)) (node (lf 57729259970569) (lf 134700912394272) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056439) (lf 8781532967083465801750) (lf 2056439) (lf 2056439)) (lf 136348770959446))) (node (node (node (lf 9731907717) (lf 136347495612440) (lf 9731907717) (lf 9731907717)) (node (lf 4228243495) (lf 1008922871206690900) (lf 4228243495) (lf 4228243495)) (node (lf 981901281160872082) (lf 1130514569895690302) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227943) (lf 909817289648947236) (lf 3227943) (lf 3227943))) (node (node (lf 5570256915) (lf 1116978477548781596) (lf 5570256915) (lf 5570256915)) (node (lf 16577454247) (lf 1035953265735155812) (lf 16577454247) (lf 16577454247)) (node (lf 52232909938767) (lf 828752500516749320) (lf 52232909938767) (lf 52232909938767)) (node (lf 131950724382744) (lf 118759604682840) (lf 131950724382744) (lf 131950724382744))) (node (node (lf 6375596059) (lf 8412670159695316156468) (lf 6375596059) (lf 6375596059)) (node (lf 1017928978064244931) (lf 1130525561656688652) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 13282196222757368004680) (lf 909828289194442764) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 1026926277485690944)) (node (node (lf 15503515811) (lf 123158187999296) (lf 15503515811) (lf 15503515811)) (node (lf 8043708269824413548682) (lf 1103489671851704356) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147495) (lf 7453250302382673575962) (lf 8121147495) (lf 8121147495)) (lf 1035953267681312868)))) (node (node (node (node (lf 1335429) (lf 900805692213133336) (lf 1335429) (lf 1335429)) (node (lf 101166882259080) (lf 109958277021768) (lf 101166882259080) (lf 101166882259080)) (node (lf 1695823) (lf 134701315325990) (lf 1695823) (lf 1695823)) (node (lf 16779215084) (lf 7453232291282698944544) (lf 16779215084) (lf 16779215084))) (node (node (lf 95118293049477) (lf 6641602571436743295004) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446929) (lf 9150621005030519259220) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106603545) (lf 138004682096710) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195205) (lf 8191264187117543702566) (lf 3195205) (lf 3195205))) (node (node (lf 1237015) (lf 954857684774584364) (lf 1237015) (lf 1237015)) (node (lf 32438948806682) (lf 1103458883646619656) (lf 32438948806682) (lf 32438948806682)) (node (lf 123709958062240) (lf 792708308187611144) (lf 123709958062240) (lf 123709958062240)) (node (lf 864785695783780396) (lf 999917871512141912) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 123708011454609) (lf 9150620987438333214772) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747289221) (lf 134700241584150) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507192058031) (lf 828750302432985110) (lf 132507192058031) (lf 132507192058031)) (lf 13422878792))) (node (node (node (lf 4630585349) (lf 1116991671687872536) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 126457259802696) (lf 1417261) (lf 1417261)) (node (lf 15101190345) (lf 138000118644778) (lf 15101190345) (lf 15101190345)) (node (lf 3326217) (lf 882793492593016864) (lf 3326217) (lf 3326217))) (node (node (lf 1187975) (lf 7379562406379015110684) (lf 1187975) (lf 1187975)) (node (lf 12953460881) (lf 1035953265466703958) (lf 12953460881) (lf 12953460881)) (node (lf 66526426767385) (lf 7453115184498247565320) (lf 66526426767385) (lf 66526426767385)) (node (lf 3228009) (lf 8191327239711350259754) (lf 3228009) (lf 3228009))) (node (node (lf 85232590957989897477251082) (lf 125355869110316) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691405487) (lf 1130511267736879112) (lf 106115691405487) (lf 106115691405487)) (node (lf 125909316706469) (lf 909801896486158344) (lf 125909316706469) (lf 125909316706469)) (lf 1026919680147488820)) (node (node (lf 15235113123) (lf 109963645616186) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 1130525562596212762) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974947) (lf 7969786155846221561878) (lf 974947) (lf 974947)) (lf 14228185172))) (node (node (node (lf 188423) (lf 981901273039798296) (lf 188423) (lf 188423)) (node (lf 1062946280693907620) (lf 1026932872340865100) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069697327248) (lf 16443179078) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3195163) (lf 7453232293481722200100) (lf 3195163) (lf 3195163))) (node (node (lf 9731940489) (lf 119857237147676) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 126458467762266) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 7010456377123196321800) (lf 52232909840411) (lf 52232909840411)) (node (lf 116557292929048) (lf 909834889216999492) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 2147721228) (lf 900818887292551220) (lf 2147721228) (lf 2147721228)) (node (lf 106115624206496) (lf 1130493675819008012) (lf 106115624206496) (lf 106115624206496)) (node (lf 135255904018598) (lf 7453205258689818394636) (lf 135255904018598) (lf 135255904018598)) (lf 1026922978950807610)) (node (node (lf 15369281669) (lf 9150666026733141884986) (lf 15369281669) (lf 15369281669)) (node (lf 14564270217) (lf 1130525562998865952) (lf 14564270217) (lf 14564270217)) (node (lf 2056419) (lf 82470351978518) (lf 2056419) (lf 2056419)) (lf 1026940571136852058))) (node (node (node (lf 221195) (lf 1035951066443415576) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 1080980466318360660) (lf 11879702695) (lf 11879702695)) (node (lf 5704925252) (lf 1130534361105285182) (lf 5704925252) (lf 5704925252)) (node (lf 3162411) (lf 7453250308979743342630) (lf 3162411) (lf 3162411))) (node (node (lf 1728659) (lf 7527082324569524437036) (lf 1728659) (lf 1728659)) (node (lf 1107986675349635222) (lf 1080989262411546724) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123710025195727) (lf 6494001586253917896712) (lf 123710025195727) (lf 123710025195727)) (node (lf 1138712) (lf 130854232637544) (lf 1138712) (lf 1138712))) (node (node (lf 1318945) (lf 981883680853770292) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 1103466581167652886) (lf 55531042054213) (lf 55531042054213)) (node (lf 60480320978986) (lf 7453340366678639755276) (lf 60480320978986) (lf 60480320978986)) (lf 12886007872)) (node (node (lf 15503515811) (lf 1080969471202246720) (lf 15503515811) (lf 15503515811)) (node (lf 981897982089117834) (lf 1130525563267301412) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040055) (lf 882806692369694746) (lf 2040055) (lf 2040055)) (lf 15301959780)))) (node (node (node (node (lf 1335431) (lf 1080949679992307736) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 8855419050058031251528) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 1103478677137915946) (lf 6375989319) (lf 6375989319)) (node (lf 3219847) (lf 7453250305681208459296) (lf 3219847) (lf 3219847))) (node (node (lf 7526974222789667537028) (lf 8264916049926136627228) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11216124835161333678096) (lf 9150666041026793046100) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426882121) (lf 138002266128458) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227975) (lf 792726999885283370) (lf 3227975) (lf 3227975))) (node (node (lf 10134634630) (lf 1035922479141011500) (lf 10134634630) (lf 10134634630)) (node (lf 1126004372998078634) (lf 1130491476527284232) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15504023779) (lf 909828288926007304) (lf 15504023779) (lf 15504023779)) (lf 1008900883859898412)) (node (node (lf 1008911880453062800) (lf 9150666023434607001652) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7822338331541218279556) (lf 1130493676758532122) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131957436039342) (lf 7453223278585886048278) (lf 131957436039342) (lf 131957436039342)) (lf 1035940073810214988))) (node (node (node (lf 9463472261) (lf 12885426200) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 9150666034429723279432) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174915785) (lf 1130507971886301232) (lf 16174915785) (lf 16174915785)) (node (lf 3293453) (lf 909815090625691680) (lf 3293453) (lf 3293453))) (node (node (lf 1695883) (lf 105563585773596) (lf 1695883) (lf 1695883)) (node (lf 8855301943827497320592) (lf 1117019159478976598) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103972048137830297449857048) (lf 6493929528659879837704) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3309935) (lf 101166881767472) (lf 3309935) (lf 3309935))) (node (node (lf 120409073885339) (lf 1116987273641803820) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581121) (lf 1130514566271811592) (lf 1581121) (lf 1581121)) (node (lf 1099004218327990436) (lf 1071931485487415304) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1080962875944468532)) (node (node (lf 10773132750418740527108) (lf 12482953274) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166964805) (lf 1103473178908606496) (lf 48933166964805) (lf 48933166964805)) (node (lf 811059) (lf 972878684648833046) (lf 811059) (lf 811059)) (lf 123154362794070))) (node (node (node (lf 1237127) (lf 116555346771992) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 8855473095452583051340) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 134704671424600) (lf 5839167571) (lf 5839167571)) (node (lf 3178785) (lf 7453277329477995986980) (lf 3178785) (lf 3178785))) (node (node (lf 10805715081) (lf 123155772080156) (lf 10805715081) (lf 10805715081)) (node (lf 434212) (lf 9150612004428334268512) (lf 434212) (lf 434212)) (node (lf 122610245001371) (lf 693629116385280008) (lf 122610245001371) (lf 122610245001371)) (node (lf 123154631229464) (lf 118759604551750) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 10805813389) (lf 8265060178308352278580) (lf 10805813389) (lf 10805813389)) (node (lf 4765294659) (lf 1103478675124649996) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 7453232280287582666764) (lf 57731273498697) (lf 57731273498697)) (lf 1080966174479351866)) (node (node (lf 8412526040113556504708) (lf 112163071557696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979623499) (lf 1130494776941264932) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 8191327228716233981974) (lf 1859763) (lf 1859763)) (lf 14630838362))) (node (node (node (lf 1269899) (lf 1080989262411497496) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 8486484175180238897236) (lf 12819226795) (lf 12819226795)) (node (lf 14564368581) (lf 1103500669115629636) (lf 14564368581) (lf 14564368581)) (node (lf 3309867) (lf 882806693175001126) (lf 3309867) (lf 3309867))) (node (node (lf 14295474323) (lf 7084387488397454164012) (lf 14295474323) (lf 14295474323)) (node (lf 1515701) (lf 131956697071716) (lf 1515701) (lf 1515701)) (node (lf 15034212558) (lf 7453232278088559411208) (lf 15034212558) (lf 15034212558)) (node (lf 900805696709787676) (lf 972885277557702724) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 53330676293661) (lf 1116991671688151092) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681115941660810297348) (lf 1103473178237517846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175177901) (lf 7969903243938975268876) (lf 16175177901) (lf 16175177901)) (lf 109960491614280)) (node (node (lf 12416589991) (lf 136352327729216) (lf 12416589991) (lf 12416589991)) (node (lf 5167988748) (lf 1130496976098770982) (lf 5167988748) (lf 5167988748)) (node (lf 8121139304) (lf 7453340374375221149722) (lf 8121139304) (lf 8121139304)) (lf 15436144742))))))
set_option maxRecDepth 524288 in
private def p28843 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f0c14180610c223e547d4833d05da30f45b2833f04763f9420b872b1ffb039c0634f95850618441738f949fcb01e411d80cf1fc93e967f08fc31f723e927fdc0eb01da3e445d14ff980ca000408c4ff781160a6431d8ff58d8e1a0a7f9c0831fcf10940634fe19fc207ec7f34ff18d86193a7f7c64f0d8619127f3c2831f163f8403e82b100c2087c308833d018e0cfc1ad82ed1f6e3e6411b8fe69fdb18a43444fe78c1e3f9c79a8feb9fd22edc0b98b789fd305ac0b78b949fcf3f9c61e4005800a0eda7f3cfe3082e3f9406986130c1e07f40fa8b1d167616d45a484251e86169c2a38ad49fcb099c7ce805700b62e327f1c07700f22e8a7f0c28300fa0ac4309861104ae0cf41738f8b1f320d6a7efcba502d62e1a7eecba302d62e127ccc07d02be3e627edc6c50c951a1e03280b30d0e18b27ecc48d02393e961738c229f271af432d4f8b8c2203647ca42b18c2206cc11a421f9f163e4c5fe8c1d034a016410f82370c26184415880a7015a3e945ee8fbd18a2095c13f833d1f9b0cfc7e64fd7816619147eac6230cde3e8a158c21f0562314413c86111f770aac19e42b19f262ff460e81a51f7601f410f86130c220a2c12b827f046a00a47c88bbb00ee0ac47e980d517ba3ea463442b18c2209fc7dd807d046a007c1588417018d3f4e1318fd180b23ece7d980b29f9f188c33781e28c4b18943354fa182d604627c9cfbb1f422f741588f931f93057c0cc4f939f423e4a7dbc15b028d3e867d08fcf16993e867e48283183a3eec10f824f18a2092c61c81a904c23edc7d04fcf841231a27e6c2991eba078a7e5c6c50cd53f260bb8fbb043e093c308833d1f8f0c0c1ad4fc58d8e195a7ddc21f1f8609e4308833d043e3eec7e1c6130c22096412e808104fe3f0a158c21f0c26184405a80b9067a0ac406e825904ba3f0e0d682349f831844307850109f603140ca833c9f7f10ac280469b8d8a1a6a7dec61104f20d3c19e421f843e31a27d9cfb30c91051e308860f00fe051a5cdc5db0b9e017c03082f6843f3ee461c8fbd1f522f7410f8c5105d20b9c5cd8c1d00ae06a413482050416078c5fe8b4d0cd600d406881210c3618b40324fa98c220d3419e421f9f7230e410f823917fa08ec5ba807d04c23ef4308860f17ba3e941048b4d1f7e05340a382e905ce2eec5cd8c1d01da06a47d44fbf84c201e4308833d05d20b9c19f8b9b183a04840d480d51f4a01640c3865f0cc6186c31186410cd618c405981e500da0eac64b4fbd817202f47dc8c39043e09e4628823917fa08ec5ba8049013a0a0c60e81a904be0ba45cd8209169a3edc0af8bdc9f6f01640f1866b0c3618b40698fa51f52048400080649f530164090811903c6194632886bd0ce13e2608c80650e53192c312c6c50c59087e7d48fb9187201e430887290e56241c4a0821f1f120cfc7db80b9018a09e462886251f272f741a68c689f133e243088fb918720cf41418fa90bb6173c5cd82f71f260c1c4a38f2710593ede7db8fbb869631a27dbc33f1f7230e430889071282087c39480791f523144307830306b63cd46578f971f3a325c7db8b9b091a24927dcc6111f5702047d54fb78192017c62880cf01a62dd45a6807d007e01cc063843101413ed620483f29f273ed407580ed1f253ed602b8611067a097c141811d183a194c0d48fb383c63ec631486729f5f146c2ba4fad8ce602cc31486489f3f18443078f9e9f5709fc1184fa99f522eec0b58fa09f533e945ee8fa78c22183c03f8159028d3e96308860f02c605945dd8b9b00fe3e7a7d1c1a903c53e867c48b9a9f3f03e40a54f9d85323e6e05986810d0f1b1432046258c22183c06a82990d021a1c30d86250c8219940598f97195e13f4281818b029a3e6c0a38bba9f3705340a78b751f33011c04e4f97883e325a7cac35b06793e4e7c88bba94d307545344f918c22183c7c7c07f02953e3624f89249f170b9c6344f8985d231a27c3c5d70b9e15427c2c611050e0cf27c1c61306720ae42da84290b453e062f4838b09013dfe0be85089efb04b40a84f7b8bee181e2f283050c0d3de619e80c509fd3dbe2fb8f6e9eef17943034f75830614227b9c18306893dc623184da9edf179418786089edb039c1ad46058bca181215ec61106420c8c16a822e85530af415480c69ed700a401585289ed302540c981609ecf175c2e486169ecb09fc116445b84fa08ba228c4510176116a7b1c01500560e7a0d7c1af035a0c927b0c321064a02040d6827f045d29a62f5830905c92986078810a94b32964534855b0ace2982534ca690aba297a52cca5b14b2158452a4f5f85363d763358f5b8d8a1a02192c61106491a2e362868a9eb302ec0cd4f5780ba037c0394f558d423d4e35e86509ea30b241724f4f817e030c01741b1835e06c42f14f4d80ba039c7a5c3d700e53d2606f81989e8f10bc063460b8bea182a7a2c0df03353d0e26a8f351e713d06078810c8c1b17943064f3f8a263cf621384589e7718444ea4f39967e135c5a24f378bd607542a141dd81060d940ee4f358a263cce21384fc9e63017407183d500e50776202842507dd072e0ee81cb005d3cbe1ef84d89e5b06cc1164f2b87be1372794c4370896031a793c5f11e4b128c3004f2388ce11a40174f218c0216ec16d45ad852616b278fc4eb08c61362120c2930481) (q (ReplayFast.packedGroup 6 0x8242da855112762e4459f8c9f0b4e1524442812117aa3ea413f8c2f1f163d7a49dd025128a24ec3518fc2928b40945818b0b0b4e274410d8c368c37187c1488fe104961cac10f86130bae173c2da85510c362fec58185a70a92095c5f18f8b1275186e2eb85c70c2614f4108861b1606095c4a285a70b1630dc11c893a928b020c4a28239047e30ac5ae8c370a9a035c01f8af1014214b42058c269607184413f89f386060cf230dc1a500b2099c309902f193e23a40f2893b0b4e19ac12b861b04fe1a04818829b01aa2f52474c23704723ee461747f981ce1aee28a81a08c3f3f8410f824b0e56187c5cc8b808c3f1cac12585cf043e175c2ac861f0c2616d4474461f8e56173c2eb821f04960a447ab8fe10d76015c2ac807904ce06a47d1866d0c3e19e411186130b6a27e481982931926153458146bb8c2240dc35d8fb7185d1aee02b821f04ce183c2eb85cf0106156481d80c504fe0fdc5ff8c2b005610842a68f9113e61fe40f48fdd0cde188c32286bb01660a5c2c8503b8c220cf281bc611170a3ede13f833c9eaf3f843958303189127de307808307e610245b548e99832169c60685471605222e06a80d3163d0a46125872b043e222c7ab88e90ae63edc06a8291069a40f2148cfb7111623a40d4821f0ae6016403d824b04ce184c7d1866d0c3e19e41118291052a16d44fb4fb7843e23a42b990371eae222c20e807b0496099c395903b02ca05ac820823b207a0d3430985d70b9e16d42a889f905262c0c2a48b731f6e2ee2820c1a900b240fe11186790c3e19b47d1503d8c26175c2e785b50aa240cc5ed503b83523f4a474d0371eae222c02c821f083a01ec125826711d23ee481d903d1786059405986450c4619bc81f8b2b041230dc5f18549034a079281fc05902ca02cc32286230cde190430d862d024201940018c370a92079281ec21f04963f8420e888b1eae40dc474903b1f723fec02c82671f520d3405c80c5033205340ac807b0c1e3f745d180b30c86187c32b813509ae1404619503b9f72032406a80d3019e2f0c5958b5d069a017401f807300fa028421e81a094bf03cc7c848e9a06e3d5c4458059043e107403d8fe10496099c30982371f8623a412b8209186e2cac2d380d31f3605947ee8fb7178523a67e1807d206e222c10f841d00f63f84125872b0c26184430785d70b9e09fc11a90310052068c7c890391fa603545ce85b50aa22f6c2d3854915aa23a458183df0136297a81cc16502d62e7281bc88b043e107403d8fe104961cac3089037170a020413f8235206200a40d18b7b1f2203545bc81631fa540de2b98b98a06b19e47fa829a9733184c2eb85cf0b6a15445cc90338b4e15245814f578e563f846244b5784722d5a4fec0411ead222e3958c05043e1cac125832911162f041a686130b6a30642d3834513f9222e10f872b04963f848198bff0ae62e0402b841d00f6099c30980d502ca16d460c85a71f3608e45ef8209164e048444550339702015c20e807b04ce1844040827f046208d411b80291f222e840b59031178203547cd85a7183140c62ed85cf1f520bda817cc11205b1534644502b8d8e18ea7cdcf9b053540a62a38c18a04f033c3518b58a04b15342a48c92a0472e842a48bb8a043037480fc0490139407605986450c4619bc0f4501b80f201640d48fb5044619b480cc6c70cf1405e0ca835aa02b01647da4f8b8c223e2c5814f5f98222cfc7da80d31ebd404e0b1814f01660234808c6410d8a18e2807c07d007e02724e8c61113a523a6308860f15aa274409688e8923f017c02080728d47109448f4629883a108464440058cd619cc30d86290c5a1a8c002500d8c46402e32280b2a01302cc32086450c36188c316869f000b001403450078d861a7a802c6730d6a1a8a801c05900b63032800c1a304693f7e1748c629f6b06a40f24ad3884e3e5248fc07d0c1e3ed2125cad30192247c1258b2d01a23e7e5e28c3d15df0d347e4424b8e56087c48f824b15a6032461e803f1802308403e86130bae173c2e382090aa2313c5f3853d04ae152457780a09f17086c4e84aef881e10246208c470a5a15cc5774c498bb6173c17b4ad3923e01f43958c01043e40041258c2115a603146248f9f1fbd31260d4827100b231247d28ba51fca09c402c866f0c461914059816f1f2a312a569c72b1802087c48f824b184206a403e90011fca09c402c86110c1e176c2eb85cf067a0c0c5cd8f8b05ee078c0638fa50cde2e943118645016605bc625842b0ab2310c623854d0ae6273c0978ad2849701f4308827f0462092c19e8303041d4006308807700f22e946108f9104fe3ffe01482349fbf3f94138805901661914311866f00b218440f18fa30346308413f82349f3f01f47cf8fdf1fd73edc5e24f9f82c605945d28f9f170d31260f28b658a92313a48fc72b043e175c2e7855118023f0c7dc8c21035209c402c81e30cde188c3228b6100ea3f9430785db0b9e2d9405980c9019a032c5e28b2d1e6a3f8462582f7170e0c0c10481a117ce313c28a823d0a923124242891e9fcb10846214fe180be3f06078811e96cb183c5b28fa5174a05bc0b18c4b1e6a2f127d2c07f1f3d3e56307850096cb2e1c7ef816502e6051c5e28fc118951cae30882830e560cf418182ed06b6183c79a8fa71fd51cae10f8fa51fc2) (ReplayFast.packedGroup 6 0xa045fa50cb8b3e16c462150c98d462dba84bcc7116ce135c84b507598662d7426b9074a18f16c4610507da0fa31ba4fbc9f717a1431663690c38c1e1844860c315138942fe18a90a78c22429a85ecb9509ae2e424fbc14f192e10744fb50bba0da30941368c76a173123455550b781661904362862d00d142d61fc83f2a1670154090811aa16307847ee8bba87cf15cc1f348d78c1e135c46b506d84d641b2857c6410d8a18b402a90ad806e0f0c03450ab87ee30ba854c2e718c5429e2b989d4a14b0f2480449f793ee3222804c0552011428e18a89aea14302cc323909f8d7a1a44199509d824240fa84dc121023118a63148c970832328a84cc6410165425e3518c6ea12b07d42d148ff86820c5447f5093a0e20994612509181663e6c32086c50d0241ac612823917d9423e7f18ba303523eb2846c41f175d422e20f8c6ca1130abc1185087a10e09c41398c06a10f30741378c76a10b1a8c5ba5083868227aa840c05500ee3eca83fc60f185e135c56b50698a9a41a27d6cfad03c941f62b98ad8a0f3015483c507b862a0cb2036c05500d941e601a8064a0ef048406882631f11413e61c904f17f941d63518c2ea0e73cec610468780aa1a1a838c26b04c230fa837c055006e0f3c033506d84e630e2835c341053d41a61e183b69f1301547fc86b50ce6078c00480031f113fe602a86350ca63fe27cbc4231f2d419e35e86908cb303b40b58079062a04cc08c8ff10cb14196324822120c71ad433f504f835a413a830c05f023d416e0b6807720b5417e13a8bfe8d4b1a54352505d80fa18441248230a0b70cb409986930d6a1972808d0110165416632180b2a0af051c5c0505598420c5461f505381023f0a828c3830395413e3088081048e08ca0c3c623030d41361738356a0970154065808b00ce412630f863c823303b408c504788c613ac26d50458c22410e13c833ca08301e411045958b2a175c2e7854e9f8718447e1503f80aa03440b2818702323fc4331503d8d7a19f281dc67f0d6a18fa81cc07d01b6093c80f50279f7a2e927e1c1b304fa08d27adc6bd0c8d3cee2d8859e960f1184403c4af08e91d6e32480b28d573ef47e142c59f4a2ea2158c2c305b907861628b070d5607847d288070bb6173c30982fb05ea07c415881fb04ae250233bc6771eb60a620f0c1e1160e2e943558bab04ca0b142ed85cf03e22e8417982ff0eb6086479d899d20030b0c18b475b80b22e8c7f181a9207d078658382c50eb607845d0475b900e0ac44a0861304ae07ec5d441e1960e1aac0f0875b1eaf0c0c1a948078c26020403e82590e451d6e5d08b07174a1aac5d58265058a184c3088f57173a201c481875d0eb6400433786c30cf608945d18235035a09747fec0d91f91201e7ab8b9d0d563eec02f8ba1160e2e945d582c5100e032406980cf03422c745a8891f00fa3ca2403c05904ca409c1958809200219cc35a86491ffa201c0594ffd882e3ff2800c0590c224002813c0590c221dcc14c86850d8619bc800cfa303c640045d14fbb8bb6173c17d4f57960e2e943558bab068227e2355cb070d563d7c5d24b07858a2c1a588c34b17512c1e58390030c223eec4a04b078b8e176c2eb85cf0c263d5c4a082af1622409c17981f903ea2ee429e8b070ab62bea813c5c70bae184c1028307177214f4589856715f50b161628f3aa01f07e41794f578bb6173c7d282f51f4a176c2e781ff05f527ce0ca83568d57400c7ab89f318790f96637841d18ed0b16807832920720c5c16283e51f4a409a1f2c2370c1e18445d18081046608c400b802d035a06cc05c80c504be09d414083f7173e2e845d28bbb176608fc02c81e300f610745a8867301421ad41fc86ab07ca0d842078baca07340e42e385d70c2640f45cf904105fe40ea820c5c70bb6175c30982e5207540f65d48809046e08141818ba513f208ec149834116a22c445ce80d90092028422181a0a07726740de853d15f540e67d28329204d40de0fd82faa05f3e942ed85cf05e9409e2e385db0bae173c30982f505f60c1c0fd81f5162614f458385ef15f615742ff500f94be18445d59003201e0cf2812cf9906b5052603f860f0c2203cc0ae8148a01f0c0c5d45003850e3fee13c824a9fdf27cc1ad4f579f4a176c2e786110516092c14389f3067a3d5c17b4f9981b23e627eecba30ae62eca79ccf3916393d7e7af828b04963f6614384291fa7175c2e78bf49f6f10a40634f8b84c2098c5ff4f83a0062ffc61581e90a9630da7afc28b04960a1c7c28f5783ea3e0c2cd4c4980ae30cc6158ffb02e63f6260cc41f18192fee06b900e97eb15542d149f38c2227ca5f1c34d1e912e6616182da970340e45bc816316f52d5e3628676927724ec5ab8b5c9607020413f8611046a068c7e949d18c1e0fcc4fb83f9006602320f5c1a90a9a07aa4a2c6c30cdd23a64748bf4927708fc11d8be28c47198c30fc6c30c61186e2108c0c8523015c0598fef0239092e395821f0c1e175c2e7824b04ce3f84148861b18222e04813808300ae1564606842118922c0c5ff80790c3e2f047d480c507ee00ac7c88ba102d603b405986450c46193c08e848d0a02305230fc0790842015c133861302ca16d460c85a70a8e3e2c7cd461b9fc21cac2ed85cf05ee016430f82911fc2087c12582670e56184c2eb85cf0c36))) (q (q (ReplayFast.packedGroup 6 0x30e45ff8c2504e22724809900d0d1127260978c3917fe09c419980830c1e03141fb836521ad1a263278c49170a0ba461145958666020c0978f9702de01dc02a860f0b2a031412f83f706ca1a2482982771856309c61080370786034c85b46898666020c3078595018a0fdc016825f0c221a2413a82331392274635190de939308dc09785cf0c1e0ccc2eb855901060fdc1b283f31f2e05bc03b80550c2202cc32086c50c5a321c35189d113aa274c2c589d90886272427589be93a301dc02a80b30c821b1431c80830c1e0fcc1fc812d012227445ac902d8a9a4072643c055192e42b46434689825e30e434480cb20e91656199812f1f2e05bc03b80550c1e404c2ca9053185641b405981dd215e309a809c0830c2203240659075046a007c7f34595825e0ca4843860f0666020c7cb816f00ee015430880b30c821b1431c85950d123f3e11a802d0ecb10941fb47638066023a344c12f1f2e01dc0b78329210e015405986410d8a18e42e7860f0666175c2ac80830c2230ac5ff854d13a604b483a8425006642d40464595810601dc3078611187208c411a8237005a06b41fa8bfd07f2102401a808f16e90cce26b859521ba135c3448c2f0b2a097c0978f9702de01dc02a8315066609dc62380d321410cce26b8689185e0c542ca825f02de30440d4805506663f3c3474689825e3e5c03b816f0b2a097c02a84d704ea311c06980bd1f863044651902d2039165609784d719463e5c0b7807700aa1a24617826d0b2a1d8c637876501661914361864f0cde42f486c476581a2034c8698bd48ec730bc30883150eca1d8c06380e92025165609784d719461a24617826d1f2e05bc03b805521c602cc06880d317aa311c7de8c6f062a438464486110b2a327c2a389d2a1c704bc26b8ca30d1230bc136816f00aa1914361864f0cde438c6378fdf217a3042871c6490d6a1afc651826d1f2e0c546448ca321c216942c98547193d438630889d50bae173c4ec858b0a9e274a344c12f09ae328c7cb816f00ee1a2406980cb188e41745b650dda00631ba85ec72b05da3ef485e909b17a943661368fdf18211a2602a861101021a227efc0551f451a267e182351822068c1388fb2825f01dc02a860f025e1a247ef8083085a41cc1fb8c8f18660d94640803707861a8c5b780cb1fd2097c13d82851896305411d81a9044201a486ac61f0cf53fa6041842d0c1e0fdc01086218c42167a7efc68900ee015464d8fdf04be09ec14282870502312c60a8c711866034c0d4816d191e10647d6854b19593f7e2148689193601dc031859f0b62312c10e8cad18663f7c0b68fe918e20ba417682149fbf09842d18545191e324e06984192149321614f8f5d1f4530367ef8fe898130d2c631468980ee05bc344825f04f60a141438c0918da30fc60390db18e930263448281050a09ec12f80c5017a135c0b7812f00ee183c86e83f30d4610141fb835d21ae437c604843f21aa303463d83cf192530361e483c31909302602a85990a8a302460690d91885302602a841f201a302286fc0d301962d82604c0550d3e19bc1db83c31f6a302286bc16f00ee015483a8c2b184e032c019841f21ad4376142827b04be311c6088c9f1912436e069841f0a96429286cc1a90c2216642a281e50cde1b0c4ec867b0d1e0884149832ea1af0f0c85b50c787864022344c4d702de01dc02a8611218e10a42cf85a50b6208748688c6f185e311c19e80d304c20cfc14f86890d6a1924059841f1911434630790d0a1ab18444db50d39f7a311a863c4d7025e183c214859f0b4616c42a2821d218e433c868c08307ee008431050cf8852167c2d8821d2026433c06380611fa5433e62386130c22433a863c16f00ee30ac83a90c7186e107c0658265214908763088081046a007c10e50cf80fa2db412c823b0e29404e6238c2f0652184c30880e701ba2f541ab8b6d04b218ee11d88fe8c43183c04190d307e508763098611010208c411a80c7035a433a098c0eb023d04be0968131043a04bc31d80c1050e1884638463b972a184431d8c71067a0cfc84e8bd71f52318a31dc611062a1884619801f003608d2097c12d025e01dc02a863b2026097c13d82870502425c612908b187e032c019823b2022022a809c4290c1e167c809808307e60fdc22390ab8042031a809c4290b4615142cf85b10c76135c10e8131025a04bc03b8611217a31bc6238c9f067a034c19f909d17aa40c48298c2f1912098420f90a48c77135c3078611062a404c00f801b0042030406182352155087602f821d0c423f7c63846218c26184418a8c3301020a041188235035a10a4868421d80be404c10e90d718d9087602f901309ae04c4096812f00ee0154307841f21aa10a486b909718de032c019808307e60fdc1fc835d011a18f431d86c30d8e1884321800f043a02ca86bc4290bae173c14385a305da155286ac05f0c1e10a48668c2f184a020c1f982870b3e434e22380c6a027135c18a9013185641cc64450d18b3e031c2d890cf81ba0972839c61101020a0411a802d0c1e10b41fb5013862a135c096812f00ee0154307841f2026039c21490cd185e41d404183f3019600cc06383f9011a097c8085013883e135c03b80550c1e10a48668c2f178641d404183f301a200cc1fc901304be099483950cd8852175c2e780811f86) (ReplayFast.packedGroup 6 0x31625e4c2790c220cf41a58fbd179140b621488c1043e184413c833d0696301403b805504e240b282fc16f02c62f5a4fbc2691f45230609588c113ee105c82f49f79182183c4fb89cf18e127de460812b02de27dc82fcf3b18da27246038c8d8c1e175c2e7854d18f7156456b49f79182301c03b8055084a10a46378c6d210e27241b1854d01661914361869f076e0f2463a48c18256183c82f84170a0241b21f9c60f082e13f409581290c52020c1f986a303ba3cd4287843d02c231ec4fb8c8d079a2302836c41720d23e5c6578421056941a620b8f3aa0bf04ac307861120da41a407489c50fbe1f84063831520bd41a60b6807700aa41b479d908720d202ca46bc14f11ad41a6095860f0bae173c2ac82b520ea41a279dc27b1e7541b621490871fde04ac30785d70b9e15648369029983a40a456b506d8256183c83690758a9a2b5a836c16d00ee015405990698256183c30890c1136d417636386a8a09f020413a80c6a027020c1f942b58c1e175c2e78611192e156456b89c515b21f7c2c5831515b630ac13a82b4a01b015405986410d8a18b403480031f590ad6308808104620ad4063500981ca066a7fdc35103313fbe06280bf0256183c2eb85cf0c22325c2ac89c515b22b5c18a858b1856422456d4fe797fe16545ac4fcf96ce16546124c8793920a1c308833d0c1e3cd47f74c818c1e32025fac5d70b9e097c5fa4c819e6a2f2a5c0c12902c62e041768bca98ef183c79a4c498c1e309e04183f6981b2e6c0634c0980c209dc0634b758c1e3cd45e1859516a52b4e61c859516e9274e2eb85cf13a527661a089aa93a709ec5fa48b78106183c21583f706ca13f41f98329025230ac6138421078630e43518fe91e6a10f45ae816104f62f0c1ab814f18420d0445b412b95a604aa4e8c1a31f591d8e02a8762939f109c28049b78c8a1b0c3378c3901023f0c60e8329210e015482781a503c51a4620c90cd185d15c6132826f18010876140821c8513183c097c42f0a0104ae09782890256323c2b886910d1231c460685c3995e170c136842100ee01540d487638a9a3eb2344c69100ee05b4344469181964322344ccaf04da183c64784210106015405986410d8a18e43448c4b0d4610942058b6e8d1332bc647842104da015405986450d8619bc4db8caf04da323c02a81eb182915c60978289195e04ac6478421010601dc6198fc3182a09c42a686910ae231c40b686888d230a24619812b01a6404c13a8c4a8d131a248048c8e8d13183c64783c303ba3202095c12f051232bc2eb85cf0c22326c09580d101a6032c5eb8c4b16de3ef46388595186615cc18a8c8f0a9e32b42a389ce8c3b15344e7459584ea4172095c289193604ac2ca8c708b8742a460a4595825e0a24125861104f2302419e457180ee015430880811f8609fc7dc8c15046a0cf411b827103460cfc0f186730cd61ad436286490d0202cc14c816318963ef45eb412b825e0a24657812b20a642fc6194333844e0024099412b825e0a24657841d00ee05b402a82730166190c3638679182a04ac6198573062a06a4113412b851230540978caf083a01dc0b6805504e602cc0958c4b0666169c65643dd8ae2170a199c08104e602cc32286c30cde18447cd82370466068c0f1412b8102190c363861d0c821b1431c828900ee0154308827520ba08c411a8b6f046e068c019876301160f74095800e851304bc199859505121a4434480cb212e0a0c4df872a8d131654097833305121a444e4826d01063e5c0b7807700aa183c05986410d8a18e44e8872b187e1a2484b440b8476102a4e8c333051226de13b89be8d2305bc03b8315136e09dc4e880830c1e26dc06283f706ca0d7413b826b04323e5c02a86130c2202cc4e986450c8e192436186bd0d6a1a7c34886bf065e1a8c12c890713b2164c624829318852766308861313aa162c2da89d8989301542c983b705260f0c62049b7936e020c03080c91fcd26de13580610432183c0418f9700aa184c30880b30c8e1af434889bf065e1a8c0ee8425189209641f980c713b2241c2208293188226dc1e18c4293a73e5c135805501661904362863918a2020c30790850d1308ec212840ba16a1d8a144c595066604bc20582890d12032c84b827913a11a2609783330b2a102c14480830c1e03141fb836506ba097c7cb816f00ee015405986450d861a7c7fd812f139201546368c0720d231aa144c21906520c5414485cf0bae1564308868913a627542c582a713b11a262e785d70ab230743448c9688170ccc20589bf13a1102e2ca812f081631dc6438f9700ee05bc4e4826d00aa02cc32286c30cde07ac1258c06990f092c6364c77937e0cca205c12f066616540b78077062a102c30889d50b9e175c2ac89d30b162764624c42521a1102e20580cb2109102e60e81a904d6183c0418f9700aa02cc32086430d8a1b1c3168679044226fc6288c8704760d945ba840b07e926fe3078083084a03a485583f68d1318444e9854b1965165609786110b2a1a248298c2b184a0a0c19e872b05da0cfc7de8b85178603b4246909d025a26fa344c12f0b2a272419980831f2e05bc03b860f0d123124062825f04fe09d41fb8c6d180e30fc1b2854d01a6431c6354c498d120ccc30780830c223f3a4e4c21f18ed1a262ca8333025e3e5c0b7807700aa)) (q (ReplayFast.packedGroup 6 0x7ae2148f3a82e302c430786111756309403f8fff029504ae0b88175172a3e945db40b18162032406880d3025607ac7cf90de856b0a1c2148fa9181907ae09580b101a22f22095c2b5025602c406581eb0c1e0f745b389c90d4641f21eec6110c1e04ac86082b5825602c406981eb0c1e0ad486f8c51184201f47e18c0107ba2d9456b43dd8162034c15a81eb21be01f46108fc31f0d0ad609580b1019607ac06885d70b9e2b4c5ba8fcf056a414c13b8c33137e122c61b854f0a8e41fa15ac0b101963f9c0f58ad302560f7464682b487bb04ac0f5860f0bae173c2ac90751fdd07ae2148f3b0162034c2058c3f062a1844095860f0192437c03e8751018e0a1460080d1178a029c054807700aa176c2e782f31f460c0c354867281630f741f9824b07e607ac20b83dd0c221624143833d0b46167c19f85a5136e3fa40fa83290162321c4e289d3183230524e9c05519092716623841b189526de1438589065208747f48c2f0836321c61948b7868226a21f9c1eb082e183c1f9908b0a0231c241dc14d03310fce4e283f28d531ad40cc865d029a04da344c23b12010fce0f5841707ba04ac3448f970d221aa421083f3191d1aa630789c9195e13f479a850f06ae2f746548341024e20ea348cfe518a11a260f583dd043a3094615841f0d2222dc619421d882e0872205c21d184107ae1ee81eb049607ac14384290b4607d420544f5850e0cf419f80551f4619ac3628681053e1694214859e88173f640f5c12b136e43144db868913a601dc02a84f507ba07ac82990930166190c36386a90c821b1431c812b0c1e2dac4e483e718de020c351842508162d9a5b5c9b7138b1844307812b218126de34484f507ba07ac829812b0c1e184c61c85b5186e23062d38ada8d13274c03b805509ea0f740f59053212602cc32186c70cf2195c1428689118210a42d1854518da429463a48c1850a018409580770c1e184418a875302720024110823b08523fa42d180c7219e151406e8b7319262daa344c28520a610a42d185451856429461b41eb91820f74095861303d626dc60e41eb83d6274c03b80551182421c1ee812b0c1e184c80e8c9715b2162c2da8ada83d7274c03b80551182421c05986450d8619bc34489c5062a301c0f589c8938b04ac307861113891a262e788c10bae1564095860f0d12301c83a89c88d1304ac46085cf0bae156430790291182274c84386890b9e175c2ac812b0c1e41d403b84f51f2a32bc86d8cb28d1323042e785d70ab2274c03b8055210e02cc32186c70d52184405f80c5084e10943448b8104691a2661c86890a9a41fa460c9d307ba23045c3907118da01dc02a80b30c861b1c33c865709ea04ac3078611062a1d4c09c8137001205341108237047608e45c680551fad2e1e4e988c108520f7410e8c2a93a705b40b18c8113a5230646083dd20e213d4095807700aa183c30880b30c861b1c32b8679170e301c18a8753027204dc004814d044208dc11d8239171b2d648108bde970f1914361866f1fbd230621490cd17ea30940b688c1079230da5c0c1a3210113d61ee84f5049613d41ee82870852168c2eb85cf0aaa0b9c61e44f587ba13d462149b78b6a183c56c85d70b9e2b6c2c58c7a89eb0f7461f816d170204ac4db905309e92e061ee84290256183c308821d20aa271227ac4f5184126de2e785d70ab2183c600907518a113d603b805507ba41c405986430d8e195c10c812b0c1e184482a8751027203ac07684f4918301dc02a80b30c8a1b0c33786410d8a18b45ff80690006078a327c60f15b5170e7c58269180113d608f8b8687bb04ac30788c100c209dc1ee841709e90f7646083dd02da2e047de8c7713a50f76460827720a60184145812b0252183c30883dd0b863ef419e833f05da193c865821f136e03a44df80c700fa1f6c0b085730e062f540a78b6c936f2f0c5c280e9024203b4063903f00fa053c5ae464f80ee0154615848904da02cc32286c30c9e2e322e1c3dd1182414c095848a89eb03a43f080c68917431461544898852325a1eec8c120a604ac30783dd09ea3cec10f848b091214042e144f587ba2304829812b0852087c2458489084e170a245c3dd118209dc1769053025601dc02a8b85137e09b45c880b307ce417432144898c1e42e21eec8c104ee414c095807700aa122479d90bb0166190c36386a909162e6c03b80551182414c13b84891e7642ec05980610256183c30883dd062a1d4c82f44899182414c03b8055091210a485d80b309ea109c63844f58c861b1c35484291182414c21386888913230413b9053025601dc02a8429217602cc32186c70d521224245cc25139226fc1f38c6e891301dc02a80b30256183c30890c107bb191c35e86b3118209dc829812b0c1e18444db84f5137e271456c848b091230bc18983dc9737190c36386a91182414c30785010d1304ac03b8caf18661a241f38c9a971b2e3484d8bd087cf0d8c1f345c38b8630ca4e9c16d02de31c2460c8c113a641a413c89bf0c51274e460861104f20cf41a58b9b0256183c81689d301d226fc79d80c71822087c04087db0ae62ffa4e9c8c10c2209e419e834b18b240b4460861104f20cf41a58b9b0256183c2eb85cf13a6087c2ac854d0fb2417e07480c6a05b23047de902d084e417a816c8c10c2209e419e834b205a) (ReplayFast.packedGroup 6 0xf8403e812f00ba00fc3218594825f183c79a8007025e2d122e1c16d067e41ea1f0c315023e15c40b680770c1e184c30882590cb2170c11d80cf12021c4c48184d707c2305405981a920c91966003860f0c223ce43448b188c8f0c543078f35000e184c3088b2d1896135c2ca820904ae2f9c480823d1f322d82278c0e70c1e3cd4214857102da001c2eb85cf0c262cac6108bff1866017402c841b09ae1654278807d007e190e039820904ae1554050843f0b3113c60038b2b0c1e3cd461980e700ee2d7406780b30c82190c32386c50d8e1af431c86570d6619640cd85030a2a13c46188483185519660678077029a04d410480011276022a314c429023e15c40b68077000e183c30883570c522c9c5ff8c01178201740718315068203543a389ab13520f7c1f084d7134e02cc60a864109fa1b14281843d0cbe062c0a78b59008e01ca314c4290c1e1404314463b800e184458f863b163118a602c811f06ae15c40b680770c2218843148659062a1a7c33584d717ae0d0406a89ab07c202cc32186c70cae19e4058823917ee0824631466b807e0d5c2e3860f0bae184c308859513520d0479882090a822f345de866b17b51a7e01f85c70c1e175c30986111896135c2ca8f31041231042a08be7189e19ae29689c08cb315c40b6807718422f0c61980d5083602cc32286c30cde3e0a314c6130c2209640b08629062a196433584d717ae18ec5b7466b8c1e18444d48901068208ec5a946598c1e18445e28b611896053c26b88b48c53183c6108b5d178630cc0a7834109ae22e2310c0070c1e18445958b2d163e3ce418a88b68c3b15542cc45c38c260964307861116c22dbc26b8901127608242cac5db0b9e0bca27ac05d1f81122e02c865887ef001c79c8b45163e430c595859502c2235c58c414b88c63cba08fc611023e020413a8235003e052c1f9c0e906bb109c063414b83d6052c2e785d70ab2001c3078b27169a2cec79c9074858b4044047411f83d6047c8584221854a031a0b8c2a7018d047e0f5811f0296001c2eb85cf0c222c9c5998b3f169a0c542b985590c3a2cea0a5c5db0b9e082c179412f89ae001c307861121822cca08fc0071656082c61140b1844200240d481391822135c60a400794be001c16280070c1e18440588083023e3e940a5802b07ee0314215833d20620cfc0b8411f86ba02c6058811f000e092c0038fa50c1e1844143833d20620cfc09781718c1e184403f814b01d6051c0a68fa502e20fcc84e817317ad0fce5bd8169172902c608f8171014e02b400380b100aa18445d08ba507e602047dc827f046a08dc19e81a31f990fce0588171014e02b400386110d5213d45d1417194be001c1628a5f02e20d7608f800701622e845d282630916092a0b8ca5f000e05c4162c2e701622ea20b8c0070bb6173c0b882c51f4a2714822834b05ed0b1606980d1000e02c48138b9c82e3001c30785db0b9e18440b8825f067a0cfc162807f1f4a051c0a5903105ee053401480eb069608d42e189be858b1844003825f067a02c45d0826316222e920b8ca5f023e001c19480b1174a2ecc5d08171083610746438bb682e302c45d9807b000e01540598b030c8a3f545d1411f800e02c42ed85cf0c2209e419e834b058a0bda003c0b1000e297c5d5400782e202c43078629000e018482984890c420fcc30780830162184408f866b175d047e30780830c22047c1ae866b829600ac3b2435d816201543078ba516f23f8c5dd80d3084202cc32286c30d3e1094624835d06ca2eb41e183b5091a14045db411f884a3124015811e8c43018421682850c41001e30786290162001c1f9cfbf0255001e3078629010602c4308800707e62eba003c1710c52176c2e789b70ae2122c058805517762e945d090230842034c2128c4906ca2eb41e1900d000a001c0f2448b816201542169073189200ac1b28f91175a2e945d78ba1174600dc1e180d300d218b4362866b09163ed2314c76310021a8c3b186291003414c52f86a88c531d8c0b890870ea218a4058860f17762ecc5d088010a9a01ec0588ba501a642945dc47638162183c308876308162eba3b1c60f0c22102c3b149c581a2034c7f590de8ec710a40b880b10c1e2e945d9826500f61d8c14285a30a8a2ee4649880182ce04ac79a8b9c8ec705c40588ba50c1e14040588ba100f609940958bb721b62ee2244d071212630820b8c0b103c2183c30881eb09122eac4e4807f029600ac0b885730eca31ba0b8c48902e209d4612448983d61224829827714be1d8a244c4890d47176c2e789b701622eba244c4890c1e14042e781eb0bae1564843848901620154307812b138a020c1fb802b06ba0d947c88bad1776408c1e18421076e200434f86c30c8a02cc06586a316a127162e781eb0912176c4db85cf0bae15640588bbb17421aa4074854d010209d43ff80c68d5302c48584489891203140f590530d521d8a4dfcb85213a2f0a3b1c0b103c22eec4df8fdc891302c421380c5017e078430786110ec612245d7814b005208d46158573137e32223b1c0c5137e02c409581eb210e176c2e78763136f3e9417d4763882e031405f80b103c218445dd8ba117663f7403d8595046a2d440d180cb0ec51d467d28fba8d533e942ed85cf03fe0bd2245c54b1771102e03f83f381e6052a1eec69b0c59)))) (q (q (q (ReplayFast.packedGroup 6 0xf961f282268913144427f43f79eb213fa1f2d03d0cb50a5e35a8692851309bc02c816d20f63e8c33786c30d1d09de14482770b9e176c27a82f6851304bc13bc0b10c2209e41a5833c82631b1432a40b1816204c4817414980ea033c11f8039011504c605881311f4a176c2e78149043b080c17d41eb8d861b1c334866f0d0607040f2818b8ab60a6a0a4cfa500fe001c2ed85cf16663e9c1ab81491f860bea0a4c007165a2c7c1a0800716562cb430981491632096411d890c8263001c09881ff04022cc20c0c02b074904c63a880b0825f001c598412b80ba171c2ec807307c204441eb84808163001c058812b163a080c5d4412b8162001c097812b0162414c3078613026206040c5820303fa095c62e8f35062a183c3088c3d18c6135c480823917d5062e0c08315026204ac0589053000e07ac0c581fb1661062e0038b2d0c1e184c3088b2304ae062a0f5c0071e8506060589053000e2cac1018c22826302c4100800703fe2cc2095c12b0162001c097cb330406314a095c13106ae02c482986110256311c5ea8c2f0682428a095c0b102620d5c097818103d6010407190530c1e184c10e807d040607f40958257014209dc21e84fa84ef02c40988357025e038c10185cf0bb6247c17a421d862a414c0fe90a70c2609643088c5117ba24ec47f41eb82da0d5c82984891fc6184c6108c391786107406a834103fa16d461b85a70eea42420c0c0b1050a10a484a412fa0a6001c307861116562cb458f8621025e0c5410e8341050a10bc4d589a90b3e2cec1ef89a7169210fc20789a507822cda098c0b1000e0a240588007030207ac09880b10402414c13b8061000e18445a68b2b0ae60c543ae83f2826302c400381310513080459941318162001c098818184022cfa098c0b104020fda095cc6309ae430c61140b18c1e060479a818101622ecc03d811f02562ea45dd8ba5000e2c742e385d70c2608241f08b9f0b6a2ee429e8bad0b4e14b457f412b97560f945d48ba1174a10a45db908d0256001c58e85710b8e175c309820907c22e7c5dc853d175a14b40988289019e2d4401f84f08513069402c8fad1f36151411c82890b4504c65d284290c261694098859f052e0a54140825712110f965d08ba5176e42345d5812b000e2c7402c85710b8e175c2e78613067e0d4c10483e1173e2eb42a0861b16a200fc7a68bb5177214b45d785550a96120c55b428985022e8a0c0c0b1174201645d9807b023e2eac2b88ba503c218445ce8167068203540c0828921622eec040841d0166190436286811f3a41ac11b858b13a208ca0c0c11f01622eac5d08571174a2e7406a8bb300f6059c02c8bb7211a02cc32086c50d0241ac2d281311776169c5dc413180b210a42cf85990502151484740b1823e183c0588c6f02623cd40c0828918e2135c62980071666171c2eb861304120f846358541219a2fb461f860f0c26309412b8239124e14b463a43e1808a3cc2098c0b1023e31bc5e5813107ca272461f80d502c6301c131805900ee31d42a4901c830331c426b89c9187e184c2da8c750b4e193a098cc53180e0a245e5816300ee31c420d90cd000e2ccc2148c3f01aa016413180b30c8a1b0c3378c2502620824848413184c601642d285990a8a3ed2058c60f03023cd4058811f0262328c6238c110bae173c3098646826318ec0c080b1023e04c41f08595182a175c2e786130b6a15443218cac8b2b175c2e786130b8504c62b8816d00ee001c2ed85cf169a3074657805d00b2135c2ca820905f62ff47a481a5029a078c33986b50cba04c409a46478b6a154464f86438b4e1524585463b823e3d5a2e1c5b50aa2170a30dc23f019e3e722e1c60f09ae193c56c858b15ad0f8662584d718a2300430785d70b9e2d9463d418b847224020c0c11f06ae02c42b8816d00ee183c0c08c11188e2f5402c834101aa0f840c58c9b0a02105c30d418b800e2cfc02e8bd502da01dc30786111f2e02cc4f589af0c8204b436288bf0cbe01040b0818b01ae14147a58c988303047c058860f0b86273c0c0461b80b2020430880c5046208dc7ce45598a06035c01f805d0316053404f843d00e5060608f83570162183c31d86430682156460e861b182a135c3b581808c87183c3098bdd17ae135c2da88c117b515663218059083a0d5c0c083410bae173c2ac8c8f0a9a27d2321c0d500b215c40b68077195e3e5c05985950c8a1b0c337820903c606945fe463b800e183c58f8f392105187617f810a8b870d5c3078c01178a1a4402c8181139e312a279c05903c906062b8816d00ee183c26b89eb10e6060c0c084f301663d6c359421d800e18445a68b2b163e15cc18a89d88163047c3098611016202041408231046a007c0d6825d043a03647db421d823e02c43098081050218441188235035a097400f8237043a15c40b680770c3a170c0038b27163e222c02c83411f3918760038b2d0b87035c7db412f8c2609640038b2b0c762cb2058c11f0c1e04bc617831507c2187479a8007167e00fc18a857102da02c4363868d0b8613c621480df00ba01cc27881a0816301dc32b8679016218a611b8f988c3b30bc62386130c2209645b6823b120d0f866178315188e0d5c5ea834107c113c62eb85cf089218721f0c611135d04be08f860f0bae173c30984290c523cd407384f10c8e) (ReplayFast.packedGroup 6 0x23fc0a6855100ca00dc747890181ba103c050455181da04840b1862d0262154409a48ff808e037404e48b584c2058c06a81211169196e0d380350446435403244d989da13622b8c7291c2e035413080b30cb6357c11d814f0ae223a601c81a71003022c81d82228cb7385c06a81631d06035c03e826100f208241748e571b4a08e40d380570446406432d90588e5302cc394880091af0ba46d248019d060ca46af88d71cae0d3417482091b4a33fc0738033019e08ec0cc81a1029a022c31e861f00ca049440048d7819e08ec0bb8079034e19661a2865888270da41b385e284a701241298413014122d67fc871320c63d4c111863300060192394cc11181e18a2329c0650e521c4a327c2530c2d18860df832d8cd219ea059c32d016622d20f2c3150c4102ce0f2832d0166194c7548ea11ac6387c1a08def029e235c72d864f1a121b0c6d680f1009a0b8c0b0810a8c9f358c70f83411bde053c32788d784c61dd60678039047e1dd2059c32d0ca637bc0f28d631fc202ca460c0e708a522e61b9847281673aa41788dad00ee05b407680b31a1200cc06782631f12049475888b903d23ec428a863500d20ef4265847f1d560f3c75a48b99d6a152c75643a980b2078c3388fb11ea618d43ad811d00d20ea475640b384c608240598e5a8ca70cb40d4826303ca194c6a9823b116f088c33d89450e8d194e0d4826305f2089c1118315047635da0f2c32d03ca22d22e1c1210e2507960f2832d0b8634243298e1f0d861a367f08dac8ca730b405886288c9708dc32a80a08c53011c32945c3865a07942e186291a5238d43618fe11b8918c611390190d1918a60d482630e8e19b4338901920ce089c18a8de50682059c19845c38352098c2acc7470cda4064314822283cb0cb445a85c3065a079470f8ea91d4237bc03b80d502c60d0413180590412396c0d281e30ce23ec4332875b082e192c759855909fd079631881e51bfd18c60d482630e8e19b480c822704460c5431845c3865a170c45acec31be63a74445c26b10770c540d48621844e0be633d894503c50bc617885d505f1170e05885c30c4119ae0f49005076d1886616866a8b870cb413181a90e8e19b480c8227044608e431083150b850cb66f68e8d1cee39ec18a826b02da0cb46af823b044a13c684f867c865b37b4746816d1cee09ac18a8e7b1076385c1a0832d0d1a4064113800920b6053406e84f0907737b40b6831502be0364135819909e20cfc33e90670659200628a8e948cb3098432c477580ea3fda30dc0750c35156603e8558858b01d4162476b80b23eb2095c04102551d9613189d2800b016c00243e584d60f921f3c07b07cd1d8e03a904a8d8f18447b046c582ca42ca361c16520ed1b06134901a8d7f001c79c46bd91d202c2034c05500d1019602a806480d70154035406780aa019a099c0770265078e02c81e2811f01d4047422380f2088a09ac077026904e603b81388773016c1dc43b780b60eda045c07501150ed602d83b48777016c1dd413780ee04da0f3c05903cd07a602c81e8823b015c08e411b80ae046a1f1c07b07c5023603a808c812301d4048422780f2089a112c07904491ade36186b68d5f1b0c35746698d8619a235cc6c52131186636286188d4f1b1435346958d2a1b0235ac6950d711a6634a86988d631ad435f46978d7a1ac2332c6bd0cc918ae3638696801f18ac00746198c32003a0c3c0d100aa061a3a8c31502da09ac196474780b227da389c0ed00ae3e8222dc08108b51ace0408f648c17179430546a981ce3cfa1f7c08307dd029603e80a4814301f4050453d8bce14f21f8c08307e10fd604183f4846b020411a422d810208b2117c081045d08c604082308d4702047964233810208ca190c6110641138e30784e289cb183c27244e78c1e139a270c60f09c101ce02e8072813f01f404f409d80fa0272051c07d014514ee2f3853a8a87179c2a1453f8bce14fa2a0c5e70a8112062f4848085cb17ac17246098bca1822193c611064d0c8e3088322863f184418f414580fe05120a1c07f028509de1ed82768d3f17d430246938bd63d42348c00716891a3e0038b428d13001c59f467f800e2cea33cc007165919de0038b1a8ce7001c58e466f800e2d22335c03f0ca7057c329465d850e3eda32dc05d082e031c1438e9908423a4232cc677044518c63188ece8c4318847674657824e06220c3c18700c9195620886168ca7036403e809f013a161430b464f8412396a325c41f1d5907ae02c867b03d619e2324c23b1add191e1048d588c8b099432241e59bf206a403c8265041237a411c81e50445191606a83410531079633c86c70d0619ec361866f00b209940f2864701aa1912323c26505320d04322ce4b0a9638fa321c2230cf219fc36386b50d0618fc14c808b067e20ea320c23b047235621f2c07902da0c541f28132866701e433286610d7a1b1c33e8657066518ee7fa86788c6308e41048e6c8c4f39b41048ece8c43098c1048e6d1df608e480d83af8a963be2059c0cf00b2069401c81e30ce61ad432486270ca602cc007811d075e3ab22e1cde9041237e22cac54b1ba104660b68059023115c672b82091d051546076816b01a618b431886c50d86192c33190b31e3e062227ac515033913c603c807d044e08940d38237203e395a1d8c3b11d8d)) (q (ReplayFast.packedGroup 6 0x5ac38981251d9613d40a681eb046e08f472f804d13823b147668269079e27120f5c033019620020c5ce9d1ad2082472f823d1d9a1b042a58ec681230eac059857104c613bc06a80911bde354c0d4823b044619ec30f82e91b22062c66d8033024201920c5c0d51bde06a41318d530476088c1048de9007207ac70340918122062c17486c31b59062e13181a9031600cc2c7418b85d23534090865b1ab20b8c13180d500ee058c6a680ed031600dc6bc81210cb635643218d81046e0be40a6855100da0f246bd42f9809a042c08a802908fe077c6bf838f07a2212a0c5c12100b201943168fdb1f961ae43629015076635ea048c0d50122358c684814f0412062c01c8e5a8317098c1048eb51cb6069411f808b0c7a18fc33489451fda07040c584f2812313b4314809105f226a2048c629006206a406a826302460be465b8d410476053c474803b044633cc696906305c611fc31f8111012200ac1fc83d3073d0be617c814f0076035411d81a904c6088c831863f07fa024217cc2f90c8d13b613184ed135203541748d4d0476053c47482091b3d13b60d480d504c6016427682090c821ca4360814f1af6152c6c044ed81da01dc06a8cb70476053c27682228c5306a406a82630b1e32dc32381a904c608e411181eb1b01163e06a814f04762002277c57104c60eac059858f1bde354c6f281a90476033c3148cdb01ce13ba314c20917c637a40a688e88b1f15c41d580b3023a358c70f858f1a12192431487f9869a04943fc8eb08c93163c68480cf0b2a18a61748dac8b2b00cc329458f819e098c1048be31cb605340d2823f0072022c31e863f0cd225147f681c109e60a6c2ad8eb48ae337b42b88e76875702cc32486890b1e39ec6f98e9d1a2618a471186b501a2058c03b83ab0b291c4e03b83b181da0ec21d5c0dd04d206a402c8031006e3b1420780a1046e088c360867b2032187c82c806d07563b1a1d8c26903520164032862d1f961ae430c83b120291ad609082e91b6918a662286288b2b09a44df80648b1f192434480b30b1e39dc6168d0905d236b431486c31c3d163e481864901661ad42c78cdb05d21b0c6c8458f8d6a240c32486890166163c17489b702423774174804701ba165411b8713014116562ca86c09213035406e81a900b2098403c82230d82242433d90190b4a187c82c806500da105c01b83bd075611542078efc936f0ba402380d501ba190c11b80a1081e10444e48dc91bba26dc83749c9808e0ba43218237013a053406a89d113923c124e9c03700c9274606a89b720de31f430b464382c603540d4805904c201e411186430d8219ec80c8ddd1fe2416407686c507663c2a4e4c0370aa201924e2c9bf00d12706171847f022200a40ef85390c2d26fe32c862c936f06a413088b4934f179430b46b58c921a2408e8bb10c523792324c6491cf63a74134803f01ae01cc1f08209077a3b147668e5f1d8e14b401e854b06be1b0480a82370cda028431583f906f9192601f80d70c9239dc131807307c208241de83d71d563ad472d8eb11d5a00f429681a50a960d7c279866d0cea18ac35286b506fe0ee424a856e8c93240c32482091c0e37a47018239124f152c36049038ae237b2325c52d03811926031858f81ba02cc2b8811d0c922cf4344804701aa058c0d4805904c201e42c7875b20c6192c111458f967a1a24023864b082e06a436089090a8a16942c78d450d7b0a1c2d04649808e082435e44ed82c619f480c8f930cca416409a8189082e1354276850309f2350a08ec571035201e405983290c92034c08e892701ce240a483c065006635ba32cc1a90cb1240e08e86490ae202cc0d484ef120635bc1a682e90342353409285151afd240e0d484ef0ce335bc17486511a99190e06981a904c21b0411189090cf6158c48144ef81a6098403c823b0066190a08ec9071c56037448380b30ae219244d382e91b32049472382e91b3203b40b5804701a606a402c826100f21d1c33686711f623f1480c8f530eb6088c08e8417046e02740a6813509aa13bc724850f09f1269e4838571016638ac17486511b31241e32489070165247e0d881de921b01a4312c6250e8d241e483800718b618a232dc0d304c208e432d490781b22bba45ac62d0cb33f2c0f146498ae206a403c80b3065222d43248d570476033c32c46498c92033c4864649835201e41948649123e32da324c9070c9226ba483c20917c6053439448b58ae2241c2b888b50d122cf431448b581b202cc03e805d007e01cc45a8209134e26be36089ab9dd2152c76e48b5807e036435ec8b5046e08e435e80a093530ba466449a7846e0284208843f0862031c7b382872006154c30b8c9d20663282486ccb7121a08246b749a58822028249dcc5d18b6185a493cd57123f08ec32c47298352190413082230d821ca44748d8103d600f41f08d78921b06a41308641116d241e4838ce89213098481a8222920f241c17c8e10920f082471542f98352098411c82f891af3d9c29d471397222e3c32a46518e8e194438946bd8d7a2fcc32a48b58352098417cc2f904451ca6739854b1cdd0be60d4826105f115c63948e1701aa02cc2b88cff116a357c11d814f0066022c31e8e830c3e019409088d6916b22d474149038c3e01b247fc61f00c922d61748da50242011c06a88b5046e) (ReplayFast.packedGroup 6 0x9a408f83af1aa637a47008e07007208f40e0463f833205340af8cb705f233cc1028d1e8c630d3c69485c3862a18c42e143af840e039408f888b0c7e094e6bb8e6d1df608f41d786c0823f082c020820701ca094c08f85710bd202a2135c20b19b506fe6bb82f91cd902ce03680b319fe06fc70b81211fc236920dfc0b319fe30446078091037e032c0548d5e837f3a0c048806d016633fc0728351037e357c33d814d04d63a341748671034109ae13582f90c8519c628a8da5024a3a520dfcc11181e02a209cd019044d02a64748f9880db024403680c9015230b461781bf1a12032c09c8d62837f024407780a980da032404881bf000e032c0548bb11aa604e602381e4815301b40df80cb015204e43a8883b0ce235da3a8c04700da06fc0688007027202a406480910ab22f4c0f2455983521562320c413073d079632c8616837f02440f281be84a70d3c7e441c18a5a07020f2c139012207943208fe104a5196612889a48ca703346b74627869e0eae13c83e483cb04e403680a9012207940d4862683cb082c76781a901520792036c09100da0eac32c8ea11bde0ba46d682051cb600d4329465980da3a8403681390756024432c8ea88cfb05340a78e1f0cf703947fd465984de081472d81a5116a41e2328c2c705c90eae03680911a1203be1058ea080db04e404880ef00da0eac13486590c5a241a1d5c20504d226fc83c806500663562036c62520f201940368031006e194406d8e65049e0eac0504651840a39bc1e48e728667412404640ef8272024407781bf01d20ccc320c65119920ba468f44d9829e0be41028cf286670ccc3208269041613640a78e2a8c8309a41a7820b1e92053426cc2f9040e3992199c333116e017403e84d902c605bc1968e4889b3017413c807d018e105c151448b82c605ac6cc4333866622da1f2c62906790cce1a781a100ba09e403e803f018e10dc03942a384d206a403c8fd084a7194448140ef812203a404880ef037f046466d413786a237e208cc20b1bf103be09c8269035201e402c809104a60a8c3208119037e34a4674831507ca0ccc11380ef031219f480c8f9320b2136409b41bf84d20be4103820b1cc9046613481a9029a053c6748e3500820c54113867b1fe219a408c8d9901e2081c0858e1105b200e411e81be854709a40d482a30916189e0f28d28891709a417c888b0c4d0a8e13481a9029a20046948315044e19f4833875084a704e413481a900f2016404882a304a619044848d29196e0c54245807d044e332480c805f20b2105c0638d3704f610846a2490982720244400c88b1001240e1058dbc84a704e413481a904a634a465b8315044e19f4833815f0ea3170c0cc4253827209a40d482530c9307946bb425384a6057c324425382be094a151c091023e04e43a88b3d196e0a8c474c2510c2d1d463a888b7841635ba400c20b1d9d1d460d48269029a2fec11b88b68e5309a41058e651dd23b5c296803d03811c4e1558bfa8d8b017c0634649827209a40d4807900b2024402e86491aee0c540b682272032416420b80c706461b32324cbfb05563d22320c16d02c638d2151c14d008e0272129c09103320a8c1a88d6f17f6347a09cc0911bda39dc0598cff04a6357c09c82790c821c4c32480e904da3a6406580330d891c4e1a58e828d8b0194317902b011608dc35ec5b1057d19260488e770166094c6af81391bda192467f46b58a3214ca32dc03300c9192632080cb05f2395c1028e828c8305340a78e1701ca18fa09cc0b319fe094c6af80cb1cee37b474681390c8118f6062845289df039422a819f8b66185a09ccded1cee02cc67f82531abe032c019809100ca053c70b80e5029a3a340b6831504d6032c02a80770c5a04c45ab868b0d72089c1128009046e04e426a84ef0b860afc2d88e9908463a5c289819e8b870cfc3a844ef882e09ec74c84231d2e144c27c42538122036c03e80b319fe37b46088e77181e18f470b80d10c921904746827909de00d401b8e571d1e094c30b44ef81a2058c02a807700ca18b430f8fdb0b86017c0638417201609b42778e988c83190431680650002000c1f24641862a09ac0988b570c820024113464981b60534023809d04a219222e1c5c31b4919266088c0f0c2d191e2be86168c7b057c31e4643840a395a320c31502da04ca31ec63d012118fe1a781988c7b3a0c06d8ffa8c530b3c192458f8afe096a059c0b31d050cb613c83f28383069c111832d038115c6086811501ea0b922a8c35f076902ce1058091812202cc75c44f5883e1daa277c05f0cb913b68158660816702440598ea0876300cc0a7818683d710bc35e411d850e3d1a059c0911bf215c40d48263016608ec048811d029e163c0f5803b1a3e0f8476b40b3812237e40488d6f023a15c404880b31a3e0ec409084ec87630ec4276cfe11b790ece311818887630374023816301aa242411b809d01420534207855113a63b5a1d5c40f1dad02ce03e811d02c603542b88263012202cc06b818b80ba01e402c87471f621d6c20b80c7050e3bac2108edc812302cc1d580911cf637cc74e8d6900ee062c7118163019a0ecc68986b500660ba41d88db4876735a473d82691be6388c0a780cd05f2082472f42f9847a23a20c5ce9d035237cc1348d69188a311c1a6818b1a26032c01982e91b6a))) (q (q (ReplayFast.packedGroup 6 0x12c424c87cc97c70ef45ee4bdf88ca13e25eecbaf09a12f6e1de8baf09912f5e01080110afa15ec1d04bd588fe134a006c0c3004200321f1c36307c52f4e061805d0c1e13f434841e5837a14d2006c57d07e1000e006800303c92f462bd853a86fb0df45e6c62b0c5d2f2e159835a9793160c30b4bc58bee0c045d54bc380c2017c02e8d011b4e048470c4bc180be01746a38ccd090e34ea5decd21024633025ddcbb70c2d2ee60908e2e976f030c05b84590afa114a5dac5b104292ec61868110975f0c1c4834bad80be01746dd8d1d024238a25d5c06100be0b1c17b4ba980c22e9628f8554800b0014279476b86be0efc1da46c18902044234ac03f01ae01ca2c8c0bb03410a561b685e2835301ec2b981a90ed613cc3608675052a1a542c84ba1a0c20bea5cfc08902ad2e763088616973717bc2fe4b95898a3e025c8c377171b146c297421f843e0a1c2cd4b8782c2011c0504b858a3e14ea5c0c5190a5d1d4629e853b00a21d421c9c58b0a3a15d21c1c383072600ba0c0c01503012dee67c8e7f16f30f0c74041d980fa02042c181d904b52dd60e6825496e73a946b9823b1d7d2dbe11f8d6096d7020c03f84e48763058c1d84b678af6185a5b0c08300fe117423084e70e391d6e26084808d6301f404082b3166d164e03e807f16c1107620e85930d621d6a5b2c51b0a612d860ca816096b3129c2e14b53810601fc59d4b5188be125c23a4b4d84360f7c72d4b498a36086c5a2c3df0af12d0e23084a908e92cfe03e8b3d80fe058259dc46509cd2cde2bf8258966700cc113c419044d2cc60e6825a965b17ac30b4b2b88c211d2593c04b014106d60da81b70bc52c8e07484568c3301640d28618963f0c6c0a14b1d81ca031a58dc47f0a2a132a58cc275048e2c460d6822c9617010c0394a338ad6159c5194a2b8ac215942ae8a2a9607159c29a4aff8a3614ca577c29306852b4e26b83e2956f013408849f7810209fc06349d9882202842bf845693a7014401749d1834e08f482049c98a4a27162fc85e2938302ec05c859e8c77098414c863b2081088e13081a70472088a4dfc4210a8e0eda4dbc08908050c6619e831907c926be19a89ab859e0c7a4d4c32d06b5269628c85309277117c2488474924f0aac1ad4909839a0b92483c5f71eed04560798142821f045400a810e920717dc30248e9890222de2ee853a916b11947c0488b88ca120241dc0dd08ad0e9e186860c873b0e7400c83a69003175c30b47f981ba02823a8c365073d1ca616483248d770ae42da468d8bba14f429d805106ce0e7a33ec3950a8119ee27484e28ce3159c2ff4653892a11d2324c19506a9190e25a86008c7f04fc27146318a4600ba313c2b906b5170e23a85718b7218022acc1830a1913d62918521005d13c623284e089df17c430044ed8326031a26cc1d505c9122e260838f09010eae1948344875317b4300435d85560d4a17cc17706ad054e0bf81528547109c22780c684d7146c2bc425388c21372128c07b083a1ae2127c04b013d089e1b183c903cb0edc0f1c3dd00d106c6073835c827300dc06983cf00d104de01f809e823f10a42ce40ef8b0a1052054c08b09da0622053c5e3036200bc29081de812303cc0ac814280db024403680a71cee03bc68480a91c3e04843464119818a1152054c0a91d4102ce072824f1f9102a60778d09016630bc61680cb0152358a059c0ef1a1237bc6178c2d0232358c019811f1b5a0ba433e8ea904de081472d81a503c602cc3368fb1082e40ac31a808d00d20fe41de84ee823f03bc6848def0232358c019807702d603b408f81370ff23aa209bc26f0751047e0d282051cb50466072815f1ff502ce03b805904de05b47d940a780da024405981190192029c06880cb023e355c023865917a6001c30b411f823e001c0e08d6e823f04dc08f8d52826f0d4413481a9023e04dc6a682e90c9104de09286bb1afd047e1348558814f029c08c8091023e347c08c80b30122081c09b86530c6104de08c80c90082024432c893a823f03241058ce9019a32dc023820b03c9029e0538df9014e02cc04886270271029e048826b0232029c059809106a2047c1d58269035234a418a8226823301b408c813704a237940908fe11b21094609b8119016601b41288fe10916094c0908ddb05f20a8a129c269035201e427a42519fc2094c6cc812504a2391a1d7c03500d10be620f8dd084a7049c0908dd904a3143c0c5c42709fd04de05982690122062c09b8df901ca06640a6815f040a354c17c8de8831702440598251075602440598251027203941348199029a057c445818a844f13c4113425184d206a41a783510b863b3a127c35103833e640af804704a2093c2b881bf8bd2185a0c5c205037d04660598091038204646748d1f19b609a40c5825301d2079659e868903c9094e26c8cb68317011c0268cb704a633ca08cc0b3012204641038269041604e40c5807d075d18c66ab8e111c9638fc11e892683170384105818a89eb392c71f8e490a9605bc27a413984d206a44d58ecf202a0c5409c866c831709a4715816303150ebe6b78e2b1cca094e0a782f8838302cc13481a90122039408f8cdb0c6218fa08fc0b30122081c10589fd07c2047c0af81c104a6222c3948de9047a354a0e0c0e504f20d3c0d08449057e08dc4d7411f840e) (ReplayFast.packedGroup 6 0x2c3247fc5690ac615b457948a1946e162c51e489d8bf2147c2a747e3909e158442447c98ab615a42b38a348f7b28b45158a268de3017406b811c826f035c09b46e7913622841bc889c8db31194271461d8bc6104c2cdc527005d116e0d9845a8b331664062859a8b67125c24e84a31511137e2f785fe88230f1466743b388c211ca148c4df028905ce0b9848d02350946149834883530f3c63c418782ca061a029c26704a1002647f8662800f0ef41d98007176e1a245f383bd0d7e2f6a003c00705222f7c02e800900a61454673405380ba014c28a8ce480a701741e0851519d90026003829100ba0024006c7e31a39002630e800705220ecc02e8689001234ac69e805d0cfe0ef40068cb50822185a006c05d0cfe05a41de80cd0076185c060805d003e014c2d9857f0b5e0034688822f1a7e34dc1318d07084615240d440538186030405b805d00a6007c22a83f90b0a101c1178d371a0e106c13482c5047608f4688820519e100265ef8291000e0ecc30e80610db21bc426180090dce152c24687c70f9a154c2b685af0f9100261de868907661afc36c80090823030c05b8411183a1152004c00700ba002465c46f197be0ef400e801102220c3426746d987661b6435fc4e90186017c02e8021003a183c33b8c491f22123435f87bc80130a44003805d1a66033403a83b30522001c30e81690dce123420f805d0de2081468b826300122fea378c03b019a107c0b483bd0186030405b806100ba014c00f8b470cde084467a819f0c2e11541fc8585045e3434134823d05891b9e02f805d198a0f04667461d800e0a44030805d19fa33ec1e08d02800f187400386d98d12185a30ec61d05222fb230ec6e7006e0f3c36c8bdf07660ef402f801d0022375c0b98bb70de2140c72180d10242019431986650312053430e408f847e023a378c515176d1b9e14886d918f2001c1de8bbb05221b6476a8bdf00be371c00e80110a2a38dc0908bd30dce1bc42618bb08dcf15942b6856b0dce1bb43718c0d8af62e125e9c2911e061b665ef8c0d0a2a1b641e483c305222f4c0908e3a981b001c1de8bdb8d122eea36cc3b305220f0c1e48bd3091a1b625e9c05f1b990a466068bdf077a008400e801108fe2f4c1d1811105c614f42eb8bda801300241484c0d877a2f5c02e812f1819303e0bf850c97bf0ef45ef8007181e0f0c1e483c7185a3092607cbdf00be303c6e983d11bad303e5ef8007077a303c0928c22981f2f7c1d98c0f090a1b62607c007077a308a5efc05d17be34e45a0868f077a35241e08c0f1a5d2f7e1de805d18222f7c5eb8c2b078a19bc30b4c2b877a30445ef8be780ba19fc30b43cd879a3bfc1e88f02879b0f345f34bc18aae322c1e68c788aaf0f0c1e483c71e0d0ece1d98bc10aae0ef41e183c7185630b65ef8c7e98570f1c1e483c3000e0ef4612c61717ae3c1a2abc3b31782001c1de85571847322c78783cf1dfe303e5eb8616980309a480a455797820f441e685570766300428983bd1c86303c7814bd7818602dc2068bd708a9303e02f8dd702ca04840688c9100c23a4c00380c3016e1b0c7648c0f08aa30862068616981f017c6eb80611d2616c478982711f11300678683d11e212f061d98bc1077a030c05b805d181e11546108c23078a0f2c6958bd71802017459c8616984730846118c01077a2f7c05b80c308aa2f5c30b4c2380ba34f41df8d32984302dc1de80c308aa300402e8b411a720ef430b8d4917ae0f046974c1d80221fe460ac57f0c2d303e1d9805d181e305460ccd391a5e0f046a44c15981e304602e8c111a560f2c69e4c1180ba0efc1e28d32981f0ecc5e08c01077a1034606cbdf0c2d30060618f9497fb3fb414c4bf7824605940c64be3847a34125efc021002217a42f383a2978301746a38d3b078a352a1d9c557077a017401080110766143c3488d3b1a960f045e08d3097b711fc5fe8bd388fe2f6a344c01d002217ac2f4811084ef09dc34443b38aae0ecc1e183cf0a1e3c421d9c55717a6143c1d94bdb804200441d18581073d0ece00383bd004200441d98bc10a2a38e25e0c47f17b50ece5e0805f003a00440688bdf1e023b846ea847f02ca044408682e3029a0ecc7384bdf877a0f245ef847f1e112f7e7848007004200445edc3a3073e16045fe43b3876641e25e0c007077a00840088bc108fe0e8c1cf85e70b02185a5e0c05f0a1e14546e581211c71155e5f185568fc734941e08d1a8aaf1f8c5e083c90aad2f065e980c30f7e13fc5e047e397a62ebc3f6805d0fc62f7c3d584ab17b634e477f8be7879e3c3a5efcbe30fc6030c5f38f0d17be12023f1cbd3175e1fb41de87e30f5612ac2648bf68fc72f4c5d787ed180211fc1ca87e30ad62f9c7874c078b760b725f3cbd3175e2f9c3f64c01877a030c05b845297cf127c3df4bd58a1e13fa5e9c503175e2f9c5ea83bd17a62ebc26883bd00ba2d045dd4bff8a3e14f25fec01d00222cb40884bfb84c6014c7d94557878e155a5fbc0c309fe3c325eac3bd17a62fdc5fd83d1079e2f546458bba97ab2f4c5d78bd518f22eea5fdc3bd176e32445e9861697ef0ef45d783c307920f1c5fb84d11e0d2fde1e38baf077a2f541e48557818613fc78b45538aae17442a94bf59b7204847134bed97da2fce1e783c31dc52fb676a83c91db52fae0cf821497cf)) (q (ReplayFast.packedGroup 6 0xde444d88ef0b7b14cc2de851908e6239c247869e913714cc2de88d308e51b9e4b0831712922fb413686e707b6232420088e48dcf0f6c44d86e707f922ae455840111a23422455c9d11189188644b896107b622c445588af08030de41358401047a289a136c961062e09b431083db15720f6c4908c250c2229942f282cf0bee0a5621283f106d60a52490c91312660de423b845f12412ae62fd8cfb1a1a02242008379157134364e88a5699f7244c499837908f21254490462187b6258447d426d92c209b418b862114ba02240aa812919f518861ed862094bb29744e8c1bd05bd188649b8621122909b613689618ca62f7a310c37907f9021e043826a84db0c5c1ed8d0d062225844b3808786f23ebc1368401144e022404381a70c4227424b0c3db12c13436135896192c223e4612c08907fd258e4b18c250221172e27185cb0c2d308e16783350641264e2fc8bd292930c5c21283f1005a25241174245811209124b1c0290056308a47dc8fb1326258c1bc808908010c5e0898c81062e343268fc1f50aa9345e09481549a1b0abc12b8259039e037404f4d098c0216e43018f2108e614b4472431782260c5c115842507e20084015836d0ea2020c1c1853b0a860db40ed802e99eb06ec16d4c5188da05042714c47866a3d5a468c49511a130e661c8476862f08641ed8c470c22269c18b4a17891e240a18bc21902260f6c18b826b18a2285c5328ac306f2117c23b4a1799ea12542558449142d314613585c314ca25c61bc8478862f086404183db18a23424247851701ce1094224831712e134262e18abb1a07117c23a4c518432340c67a8c5115bd2ae657c8c7f1571340e2e18adf12762aea680c45f19ff0de42394cfd8c220b3c4e44cfb89c60dac5ef4cf5894e1254558826b1559320609f8c8099e7074412b411382261024157825899e303a41ab488d911a128451d4ce9887e1342673c0831e4612041b28ce581fe00ba666c5e9173933262128c26998b05f4286479580321e123c6c30305e11e16079810a8637001c3ca4317862e09ac0038784862f001c3c6411382260c5c04d831b198a2adc088825d002e09d411a4cc5805200ac11a80c5184d326e56c83db19362b9a65ccc750af132de2578600996b12bc44744418882031a659c49b14e132b610c826a990b32142218ae0990b129c30085f1157931462488aba982304a412949d5934e2c4a4e6c2af04b9270e0fa8552930f00ac00c8110930b109429d836d184d252e0d08160862f044c18d821907b60c5c4c2894b04d632b44b7812d1399261610c83db129609ac568431786360c5c4c288f1043227540969000930b044c18d83170562270a4b7cc110af10c5e089831b062e252e0db8235018a309c329c36d0ca5252613a8c50836f06dc642431784320f6c4b7894b04d60c5c4a48985025a22ba4a5c94b130e22c40968252973715845cd431b98960c6a63dc3710a75312e3088c4a8ca70d9429d431b9932044c10c83db0ca631ec18d46538ca62a72657c42d0b3d234e24a88d2995b09ac4724ca98ace180a651cc070bfd328678f8ac8990f147c6434c9f82fe055a297c5190ab614ba64dcf1f158931761558c5c993317945ce4c97953a24ec5624247842a091c1094c878bea153a61fc4a9187d2c7656e8b0d14862b2c1d684eb1e19194e56c84610ca50ab60bf85088227044c04183eb01362c7415684e308da325c12e81ad009a321a64bc275046a310e00b8110855b2c741f483eb027a026c62182ad04b9310e0418c42855b325c156904e992f007c0608234988706b40e78c86963b026c1f483eb010604fc115816109c603dc2f08321163a00440884b1d805e2c746214c93893613ba647c5fd191b17c44c0411382263202644c2ab04b9321e11a80c1005d32160d6853c9903138c2e58c7098f731ec63e8c7f892a13ba63ec26b1601194e5628653162531ee1358abc98ef076c2a04c758b7e0b72638c60f0c2d31be0dd82de98db10142a14c6b83a2150a62ec1d104b91dee003877a98b305fc0a84c47953a0c6e1358a9282270c6c623811298a7060c4094c51850216d2625c5e70c2d06ce0d9827d0469311e00a8142822703cc0894c45894a129c2488a18987f12942488842863b126c42a431b88120fa41f5860f0106050418e831b0456185c61f8971005e03a4621c1cf04b9310621182c4987f171402f806105f525c611480c692df25bc1358970987b11d461cc5c105b930de140859e862f15e42df851b062e2522619c4a5094e256a58dc4a7095220da054c0cd0151137e2ae84de8caf034432b476587a62c6a095c0e302551bc606987648aaf01f4378408f8072023a1e6c5570799276606e89d8946715745194b1d84f22c721f3c41907cd0ad607382b48ec700cc3b14c3181f241824d2c55b1349196606e86588d7f017433f860f01861afc2808690985f0b2418f46a384fa1a8a616cbe7184a0282615c04903bd309600b8019184708bc06283f0983b15340014c118b7a13725fdc13f09c92fb609f84e30bc20c925f3c0b9017608bc01683f097bf10941f84bdb827e1b625e9c2cf05e52eee2fa86068c0b131424085d30c092ede2ef85549763034c0014af38bc20bda51ac2c90641028e06e80a28c8b08e43224a2b885a0016140859c8007000c0024a2786f22bfa2f9c5f30be2) (ReplayFast.packedGroup 6 0x79421584fc83cb0b644ea81e5010e2f6c1ed8a29132a0cec6578c8714ae0e4c56b8f1f1581295e6508ada9453179c30883db0c2e16041fa836b06ca33f447b8b1507262c324eac08703ca2f6c57589d507b60e4c4ca833b195e321c57149d58bce184430b858107ea0dac1b288f715d926562fb82cf063e0c8422d813b1741258e2c08395170924fe57d837914cd24f62f38581173923be14988ee83cb2b9c0f28c9691e30a4c2d548ed86520d0a46dc51f0a7d15065f689630b0215020f2cc9b08ca236c47681e509c604a4478893d060a265249ec93f13a22be2478cc9b17b623c246dc1e519362f6c23284e302522b9446d8407193123b604388ed12270e541c7845091db021c64d846503ca12044768b13098a1142476c1e50c2216044ea48cd847e0b7a0f2c08719362f6c23284e302520f6c54988f706e2079446683fd14ae299448948cd94c624f446688ec83cb0dc41c58a2915f607944a04a9399360f6c5498ab106e20ff45334ab19936119447b4a9388ca0e5447b4a398a0e13ac5624a299472159c2b68a2894732bdc2b58a38950f04a46114a85838e3c8a532c1bd160529762f885fe94a3160429d4985872a0aa62c08984810f021c154499598b227e2495c57f173923e61b28bde91b7294446d88cd12551e562688480810f021c5ed846509c61e5447c8bde932708042a949698bf2149c2f1494f837a251a06dc04701b60272154c8f90551252622d831e926f148c29d4401859e1004079832492670c94190827f045d24862be8b9c91f717c455548f9810e15f466648f78902123c47148ef82fe0d22473c46509020d9402783a091cb148c0e3853c91c7301c30048e18af62582469c523039214f2468c1ef0aa5233e2fc81f505f523360448154918b123c24046538af6194a458c5e50c220b3c2fb85e28feb22c454341138af6194c1fa4087810e1fd408980871189231e78f8a78918b0f6c5418a8b11873c7c53d48b1893629ca18bc46108be2aa2136c57b04d9044e04381130afa0aa2089cc9911620c5c043811304da2bec455c99d12822c4c4558ae6862f326418b88b1810e1fd2457c05107450c5e043826d062d22b609482190649226e1b985c1894a0eca2dbc1f513250c5e089808707b6226c45685b7062e31f22dbc5c115c2129c30085b704a615e409482190c5122b65678add15a224a4455c4a7114706f4790489b932a262c135831784320b3c18b4897892a2ad23fac4250886404a089c08702260aa223bc37908ed1dee63a85748b9706f45b24401859e051419243ff8b8a17242a7431798220c92154c425202509b63298cc8810f09b42bf857d062e021c466808704da15f41ed82a9184a2922154c57f1239021e136857d0af615fc1ed8317010e0aa447088b11146226c46342a98afa15ec2bf82a911f6274449042a994ae3094499408787b60aa43bd840104da15ec2bf857d062e0ffc04382a90b960f6c45543ff8ef60ffc154477b810e0aa4136857d0af62972154c26d05521fd43bd4305859e26bc19a85f7060a116c17947f586f20f6c1fe477b8afa15fc48a42a98af615fc49b4087855209b42bf857d062e09b42bf83db062215ec2be889711f2021c47b431792c62fb2154c3db04da15f42bd896708022652136c7f50552020c18b826d18a210fc3bd85e707d6184431884050a7617742ef85d103ae029a318c5430a7a0e6431847f5862e09b415487f4915332cc542489f85720d4a44cc49b12d11fd64ba8a9d123a2a4c0de8b650fea326455147f58ad610fc507454198a204fc27185dd0bc21b1c2a0839902211c362ef86c68dcf0b3c2dec5f905ed0aa662582a88b1312542558a1085f317e468f42a984da110c17c82a904da0c5c37387f50b1232042de45898fea0f6c45487f507d2326404183db0e1a22f47d7858911891fd66408c9911c51b9e17c86110dce27522dec8b1114623bc0de85bd06ee10fc46146e785f20aa4136831707b61b9c45483db1132274444f87f506ee129423c4899915a3ebc2c485b50516314c1a446e78c22269c58045cb975e238a17cc2a904da0c5c2e586e70886314417c88db094e34223fac43f11311b9e2e582a904da0c5c22183db0dce1fd4454ccad17d91fd66848495094e233a373cc5111ca0be609f8bed09c6178417c45cb8552184437385cb11611b9e154826d062e0f6c37345cb827e172a373c6e70a3615e410c88c917da10fc45446e7859e3144457813f17da0be6190827f188608ba154c26d05520be42218baf15ca24ec56142f996b2170c24a844315610aa618b826d0dce23441ed82a904d608644d782f913a22ebc48542f9859e239c5d7843f121e0ddc23c84a5088624b2154c3e90c22020c469894918460cd44d381290fea054415482f892932ebc4f848d3859e0f6c46988e785be0b742df8579043208f411c8155068604a4194832691a72ebc49a48d184da1b9c46885c185be0b742e085bb08ee14b42ff48d1990a09b2373c6e71339231615485b482e30aec0b846e7918a265437383db04d608644d7843f129e23262b58b90918b0f6c4ca8faf0b1216d4221828b069205fc0bd88328dcf2ebc4d14621892a25e2136c94917da09b431088cc87ff02241ed83fe8c4309b418b83db1492309448e426d92922fb418b826d0c421b9c46388a311362584470489b837a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28845728872836f025404c81af0592040c1cf85c10af604a44bf81b7094a226c3d2899918f60eca2e0c2c9073e04a439e8add13d6288449485c115b51cf60db889b13be29b453589150b8315b42d641b79312281204cc9770c22214c04c88f712fa1cf41c381b71322214c04c861111ee25f439e8387036e25dc04a897510a6026430888f712fa1cf41c381b706e225dc4c585c112ee25720dbc581036e0b24192813b10ae0c043494857978a072a429c85714a6025442b8a4910ae293c7bd8857140a12944ef8a4b10a613ac7ba4857812a215c54588b9143a0dcc433899a91731184512837308e6219e24984ad10cd215e1fc809512ee22e4164839f0252215c5048a63a08e29ea51cc49909662152504c09507f225dc45c82c9073e04a442b8989972a262242bc0951ef6282442b89e0941328841b984a5133711cc22f8aaa917326444c5897508c222e44ae4989913628f24bbc2d90a81215e5048ae510ad1cf604c85810e7a28e22a0cbaf0a8125ae00b80290221231e5298b95159d230e5c3870d817613fa2a0c095035e062c2a0457188560fc22a0c13f0a8213920d7c571035e262404a896b18fe25da0d7c0950ae21c344b9893d12ca263c230899b035e3cba386c571012a1c344ba84a7012a15c459589748e1b02544b68c7f12f10b5e2bd86050e1a0b5416b83828ae324f42b88add1186231c57684911595231e59588c3812a2a2454d8a4707be231a2b8c8c314fa15c460845bb83fa0f622b8c4a70ae2129c23983710c0216ec2f78ad70a3e298a608c09515052a9625785c294fb025453e8c7f1549230e49e88c3182230962538b2a98230b3c573846114a60f7c7958129064a086465c4c078af62ffa4acc57b0a85230e6038959012a2a741ef88c2980f02545244b9b83060d224acc095151522e625288b8873f25643638933002e00b41cf853e84a7094c53683df16252e562308f2a95f7005c016839e95630114108496f87be25ba4e2c5e70a3e2712533ca25159e299c25583b2950b075c2a14a6794a60dcc5124a398a762666291852115f526364c689828133160400c8099073228a24c6c4a9095a288a4c2c4b510c925662ef8523126525564aa895b131e12944b9495592b230cc258895492b32564255896c930721e442784a510c525f605a80bf08b1257e03f801b17d916262c48c4516b2218c2d98a788b13260c2c4897c836f06dc4af8afa930729bc544849f141525fe03f8025126525f6511849315651cf605b873c90670cd43a1d06105e11cf60618458812b02541ca838f0c2222c42284605926606dc192436f8a3a162c2bb41af89d625fa04ac7e1035e18140d7861111ee025422842a9931613ac4c040958c2223dc2c08985082a04146038095172a11640618a390a7506be1678743055206bc19a810501fe0c8403f815912fa260a0d7c1af020e1d0c15489a3020a03fc5b3873d0bc217542ef82d5131a00bc41989a10ac20dbc4cc4833934620cc647498d816e030c22b436f8aaa153c1b781f3195d1cf60d782a9020e1d0c4d1883316ce041407f873d131a25f6291852112fa299a4c6c5e70c220ea42f1495f818208ba39ec5dd15621cf2419c8311066128c4bc473d8bc217742e9845d035e1d0c08382a912be268c418853f0d8e01fc39e49838a7e0d541028356906312d424d883092bf260c4af8f2b131925f67a780b708ad1cf639e8ba9038e2a1241ac97d1e4e20d239ec73d17362662542c1d71e451cf60eb873d1509301e2c085dd0bc2119c33e86c702ba28a23a1c1af0af614ec2a185df0a46148436380ff020a041c03f8743005d2fb6190832301022a1a5d0c07f01020c8a5b3c0b503422cfa57dca87005e2b4609d893295272a4c25184b714212a4e422849f10cd2a1e16a82d7005d28e62c0852114ce01f4514ccc9082923a60eb853e855316041548a289163179c5b341af835e1f862328bdb027e1f7e2738393885613fa0f2c36507e106be4748afb035e0e241cd81e50fc22b743ef80ff08fa00bc29188b083cb079451c838f072a0dc41c984eb08c612647978a0494730e3c51e8499158907961ca8371147207941c9ca57072a292a0f2ca8715a106be57d81e5035e2b745558873093a14340c1830513d506be1c981051526123c24085dd08ba2e8452587d10fa63cac7918129035e14fa5d0c4eb093a3cbc4294a93958a12744474393952628e45d08a8714960f7c5658ac907262eec5604a87950e411a5d0cad117421432568c4eb1e3e14241ef89df0306214a549c61111ee29b458983df1e3e2b2a0f2cafb03ca160420a8a930b02184456884eb134e2b2a5d0c9e9030621c2549c09900fa16043ef8a9296b3126c2588a1a8b7304a430085b909b92bee471849b15ef12d44384ae589661562570c4990a0d2b462c084150a0e123c24085dd0bc20574363867c9573179c3088b6691d32b9c56788e906e20e545298a5787be0ff2474cae7159e079430888e915da2ad423188f715d6295c52983df09ba0e4c0948ae30a3e14fc0dd86c705820b6a47bc57b134d23a65738acf11d22bac49e8a5307be0e4c571851f15ce23dc22e85e11e562ac609486c70a7d23a62bd8c0d15c617bc4744a938a76299e291852119c9298e67a853e94af1604514c41502ba1c3629d870d0a8523a6300848f11d127560fb855483cb) (ReplayFast.packedGroup 6 0x3e34488470d947a18fe24f8ac48c0f257424f89808b7312ac2dc44dd804613722fbc5f7092a12bc41445f7922e128c41345c194ea128c42f45b9896e2152203c4070c2d124e53c8863094228321fec84f092621ba182c91b1246125c415417987fa05e418243fd8b720c141fe8c8f0ad60254224895c8b730c1430183050ace16a2182c3fd0b72240c182809509860ff42dcc9a3129e0b7a2bcc2151616083a252c55f16110ff60838304873f0c243134305859e1704182839f153a17dc2f58921111e2b6449f83b2873f170418285790b721294303892907fa0e7c48a4607860a17042bc85b90c0e0ff41d9837713a2259c21f895c8c0f0c142e085790b7212942dc88a3131516e62f5892112e218042f88a4a8af317041828579123a0c1445189748af3223c54185eb1242146c52483df0af208642dc83248bef267445189408b83170418245f584820b922e0cca90b5318042cdc5f1159114761bc870c860b0b3c18244dd80260442239c943037a267a182c305175e2a8c239859b07fa29b2239c13f1266226c4b54305812a0c142218b13012a2a8c58a879d087a290a1cfc44301290c36187835a860b0c14239830d012a2a741d98377087a28f2186c473165618442e08aa1061a17d448e851d15310c3626a85e5073e04a448e89e514f6118c26e863f037606f44ba830d05c911ce30880950b8211cc3da86070bea10f456c87b90bee2b542d48a1e8bef24a428e85f68f731ee448c47d5817614023dcca810a3a2eec53f47b5827e0c8419b87b488e7184404a85c10f722654194833b0f6a27ac4948aef154e117c2398377087a287a3dcc6110b822654194833b0f6a2a0448c8aef13c11ed64bf8095027e24cc7b4801f018e0fa427b8bfa8e1b0ddc50145a986ee157c5c6459b8faa2aa22bbc30906a914762ad858b0b5111162228433018d09ae2518aac813314742bb409584d6026404a828d957a3c9c441426b90a60266167809915ce0a3413587e101321c3455a85f10bfe19c42b58aeb087e2892292c5250b350a365d7809915d909ae135828d10891e9629389d484d709ac422473d92d200ba154c4a310f50a3604c8897151509ae04c84ef15690266146826b096a126c04c89d1105109ae04c828d02f3228c2778924813305e4146809904d620c204cc09904d61354154441d86060cd43d243db8606227a04cc0990fc20a346498aaa851b0a345d783db184604a420e43db975e0a341ed8129175e10768238aca87b7215c190428d908a2ebc3f08adc84d7041c04c4241838a074c01741858bf207d42928554813302640bcc9af08b61cf41818832813321145d78099030a129c0bc88ab1192090441c83fd12ba259c21f8ca91341090649489d1131505e60c284a70c0615741208b2b10e62b5c0c185f902f109064f58b43107d061648e818512ea06f44c28f20830b2a0c44d812914c505e61a283290fd10266422813f0d8e05e4253818512820264451899c830b21140bc84a7027e0c9410c826b07b6139c22e847482f304fc192821906420ca436389e50f7224743da8a9d013225d40de82410b9609ac1a283430aba06140bc828d083a1362429cbaf012a2c02422cbaf15da2ebc422886710a617842a0485390a6129609f84a490a7214c5d78aec911f04fc44d485390a621145d7888f10cd226e363809890cf219c56e488f975e04fc51a88578652215a433cb431129215e44a8f7313fd214e164873d135e0bf422d8832908b2ebc5514839894e3c841d9852d0c0518e635386388b532d942d4823909b11fa617f87a48fab340452647ab8b0e185a3d2c2cf12922f4a3cec56917211c365678ab514a6118c1ef870c8e7b00a4568470d89ba22b413545f797762b5a180c5f706023dda31fc2410ae623c2302c29317350aa615489531eea20e22e0c57d134d150609f87df0c7d136628d8576894b25ac499444188621102237c13f16750ff61bc83b2873f18444998325005200b423781b4869b0584129c047022106be51c8a07093a210204ac541012a04fc1648253035e025216bc8671422125c42241af859204fc3638693064a28d40d782d711861c340d042d789ca30b45f3894a84a724cc00f84a4835f04fc1a68b8701762f9c27f8bfa827712cc506409985fe1a4a04ac93d05ae094c2fd81af0592026404a83fd0af604ec30287ab0f3a1f541cf87e887fb025416b82530bf606bc1648a8b15d60ff453489ee87fb24bc5738293118e04a44768a3485af24f412985fb035e025416b82c9153a129c1fe8a6913f10ff62ac888e85af025412985fb035e0b2416b8a83094e0ff453489ea87fb156443942d7812a094c2fd81af0592040c4bf8c2514921edc1ef89990b820ff2129c253175e2c4a129c25315ba25dc26c898a84a7094c576897709b22642129c25305ae06bc1648a6885af0c14129c93d0132025439e81af102227fc40689471546094c0948a3505ae0ca45778b148e7b25dc04a873d09b225d239ec97708c213644b382a91e5d136616484d882770b244bf8103133215ec16b8bd1027614f226cc30d09b104ee09d90508b830dc40dbc1d50a7d026604c81af059229a449e81b6894b0b242c086050276040c4bf89990a7614f41c381ca836f02540db8a8b036e02645338aec873f04a45ca41b7812a06dc50789e515ca21920dbc1b713d6)) (q (ReplayFast.packedGroup 6 0x188a4c6ca611b19262e1b18419076d262601980669223049c0918cba8c47033466e8d930066059409086230319130e2618f6e91bf24440448a04917f005445f48d9817e2d4c280463b834e08e431d48bf80560e8245dc261053d207646c881d030622ea41fc0410221208e41189ef107e05f445f48239046237c0bd887a9047060c0bf882286db0db427384e30a7e26161b28570930715ec35d49818d2a08324bfc4f7084a13822fbc4c312050db62ee84e309ce0db42b843058bee0c124a0c5eb128125de791848092eb07544b840bb8572301c2da85430852168c05d8285042201141ea807292e30bf4328483b881220ea4b5c54d0a923b8a4b4c2631761003e352800e92cf015485b476b883e1daa4afc41906c60ed232bc50502d2195a4aec1bb00c20174109495392a61f4464986dc8b2b032c2ca49559b822ee469147c389be1f0a311c62300cd254e5d7880c8f7f0e3c5e846dd8dba1efa492c5610bfd24862ef85d105ed1fb624784ee8dbb2ebc3f686dd094617c45d786010fd9245e2bf82b30b6923a62fc894b0bbe0bea469c5f9175523360308552918f15ec448c38f170903be04d80ee90cf004c4af48558b0631aa33ec5810cf9023e067808e90a7160c4694833919a0d22414c04f1ec60432400c04100e51f8626085168f7314ec47283828a6f039c7db44d384520c8a15ac2d305a217e45d4851f030a0e0c47488448277179c2bd813b03aa1ee209dc0030886000c1cc857b11ca200415a813b072a1cbc2a1853b0bbe174407f8479005e017c060833d105111e603e8083082904ee001839902760f3600e81108277000c1cc857b11ca04ec29d85dd0a420f3423c802f0316248a23cc07f0106139a1e6c13b181a11e209ec3cd183104ee001892f0276177428f853708f204f449284e688f3162426989530fc104ee2bd853d0376200409d82f906e211e2414d03705e911e64a984788277255409d8b9910cd209e0fe82f6873315ec1cc8a84856b15ec2f386bb1ece185c29d840f080a0e5446380b109ba0ad2400c0030bce24821f2c07f010202f41f2895e800715ec2f3800303a21ee6400853c81af035c050472f8a420e2429d4653832a189a089c20703f209da001c57b11ca2ae4001877f022630345ff851f071206ec32988270f720b7c36584b70e5d209e3a08b990ec11ee679087448ea3032c599465399ca01844a54113822615ec3dc85e70ea215ec21d85e71066185c3298c488f7315ec08989168eff15ec1cd8a848ea31aec42981950876228c1ab44b18ea212c425a86d28ea31b7c25b87828d1b139c28040a7814e1bda255c1bb1731124e7de80b082270ae42bd85e70c2e183c089882684db177c2e882f4814f128c25b877e800715ec2f3868d000624dc5428c0d0a8614ec2eb85df0ba2148425587510b6a10ec2d180bd0182029c44887b907fa124c1368855096e281a3a8c57b0006303448b84ab8af6000c29d85d10bbe150c55c82b9054e07e4102882884db12bc255884280071d44001857b087616d432088a30bce09b405886168ea30ae42bd85e70c2e175c3a888268f731ee44a9c4ad0c01000e2bd8641122e2ae415d8b27123a000a320c51f05f1000e2bd86410a6e081c0fc82050ea213242c48eef1dbe3a8c6b88d211dce3a1420c83c90a96032c13480028c8315ec2f3853d0bae177c2e8804f0c81214e429819101ba24624a5c5f90aa925262ed82f2925f013c088463d846a02e431e45f3a02602c2256c5f3095903f60b080fd125d250616389c8927f39a46b9823d1d4919e67af8678925f01fc01748e19d362dbc72c48c38106230a136c26d0ca615c42bd868d11c21382494c18b09c924962bd8c6c924704f42e0491d84ea08c248cc8c70c2d23b627f84e48f731ee4476491790a602ec2da49018176214a478ce671ae208fc75d48ed95460ecc56e48c9835a08ca463ca5f02c1230e1b2802e90cf219c4d984ab1371219e253886691730acc12e47b98f7229b213fc27f046922b662480b087df0dac1f748aba0c20bda451c2870b45217e42f8946912311b409e8891113715c4273489189c2138c1f8813d1e9d1f8627d87e08d8736fc6908ebb1d0a1b0c716485390a616d2447c0fd039511e623c8aa2911b2d645494867896226c207dc2f701f6178a432c0b90679217e589821b13b5215e07e802e859b0b2c166802e908b0b4442245cb80c203042e5404b8096240205dc0b90176168a429c42908a52116169802e9073109c22948338c2e16d47c280b0906311940ae84e6827726344c1813b151120a619e82f2904f411405847e1963a2bb23dcca4306e62a8a0d7cc3f035d1e7643984eb10e11c3607a80f70bc5181e16982f28b97017c19e82f08b8311b427144ad8bde2b02249c495093e128c224884082f302542218179012a10f4249870d02f2123c2498095087a240c4468ac2892705e42498095087a12b4083879d0b822b2424f8a408b83181c2b385ca895b02540bc843d095a290c56584a11129124e0bc8493095a1704589449382f21f840bc8493142e251a249c179095a124a2e0ccb50b81124e24987b91346172c58a85691485124e24987e18fc2125425788708fd3128c43047e190ca128c53d44ad942e05e2249c48f074e1ee41fec49307fa12b424b8a188f7310f404a47b5953e224424b8ac68f3b) (ReplayFast.packedGroup 6 0x22a230cc837037a22022e0c4a7095e21da29bc4f30ace157429b457795222a7c2ad8a968a6f12bc44244f38bce17a427985610ace2a32279c5e70bd22a3c2ae8a94897f0a9c0f88214882312bc43443f38f3a21ea1f3c309113d0eee61882fa86fb17a407dc2f701f641821abc11509cd0d2e1158324866f034c83c432f83a2160c29e40d7872a120201fc03f01ad012602487f8861b013c24042e98b02150a171c0f30b810a8e17f8650853b02041408536851f2afc4438497152d07ce2108c1c83d700dc1b083fb06fa063e065806882370a0411a4117860607d4107408b81ce145a032c2870b3d00e61f0847f1fc200e41818053977a049c0908dbe80733f840bb847f0a2e109c02980cd07c20cfc28185e9031e198c330865f0c3e3fc4815818d03e607ac1478117173a045401c8065011619e4058408b822e17a45968177019a0f840298fe1067e140c0c786630cc240ac0c681f303d60a3c23f8517084e197c30f8b9d022a00e404540ad8052042a032c47f01d217a45ce8517084e0ae422a83f9011a00040328b2d011720545cc881280cb1a3c82b86770cfe121c08d4039973a00e404683f900ca03a415c845480cb00e40458237029201d41518065015a334c6898d110d4603b41b1861919ed045e14781f3031a05dc23f8517084e17a4309811706ae0cd414e42a39b6e32fc1e38db2853b11fc28b842708fa045434642978066022a147c17708fe145c07f808502c217a40f984271f22045c7e3425f81da046a0f5c25f03d6033419f850300a6063c331861f131207cc330902b02ee11fc28b842707c202141b885e9102e1b4408380ff02c220bc7c8811713e60a3c426844f13ee212c0568afe851f2c0c53280390115097e066833f0a06014c0c7866303e61abc0bb847f0a2e109c1f085e908e212fc347884f022e0c320f5c0cd067e140c029818f0cc6187c4c481f3031a1abc32f8fe102ee11fc28b842707c2021403a847103d612fc665805705c61a3c2f48847109e0e544d388f7052e160c4268d15051e20920f5c47f0a2e109c02785030bd211c42fd8847102e1b4c36883950712339448c857b03d6213422a87e3138223420f9c18d067e140c02980cd031e198c30f8fe108fe013c1f08075077a0e041c7898908e2140c19f818f0cc61abc1de81eb0892199c7f68945200e197c14e859305461bb4375887f19ca3ca40d1825f05c612fc2ae84f3110a0a7c0f982a519ed0a8e2c984710a060ef40f581770896145c15186e30dc23394794825f05c612fc2b0887d054a07bc2a9811d06ad0b8e6658d391a82059420c86b88547159c2ad84bf1a72262c6a0429d9036207c2b38f6f104107ae6678d4911be34f20c6c40511f1051e386810a81f303b409a406580720192056c03902922f8c045405387e60f840a6814f028e03e41de8177067e140c2f4847f0a2e109c08b834b06222e7419b835b17ae0ba4029807f01e62c7c0a282a305221354056818d03d6104466341eb819a0cfc5fb81230cc61984333900720ba3fb40f58871090e089468341eb9a263414688841906c60f9c24383bb1a3215140f5418d819a01d46658d391a823454685805702ca106411d82611f3902b6174804f053a00cc06682e3024e0f1c5fb8065031a36cc6d58635015a08ec5fe42e3806603341718065031a18d405681651fda36dc6d7823b05310b8e090810b1b6e36bc171863b1b410a7601982e9019a198c333861f1fda019409381211b5e36dc112c23b04c20a62029c2e9077a2f5c0668503065e15dc02b8165031a198c33086670cbe187c80c8fed0cb610342138cd3044a334404082a311f2167c66d805319c1089603a823b04c2089435c829d0b1a16942cf8ce0869705dc23f8517029a04542f480f9077a03341f0814f028e0fcc2138117067e140c1ad82e90aee0cbc0b2818d0cc6187c32d834b19b115de4888cdd0242364a1f9c17707e611fc28b4009801206321f9c1770bd203e41de83e1029a053c0a38427022e0d5a1e2c3a10056042a1a5c34b078e0f1466f434b99ba0f24705432f9976364c1e38d8e828f051c33941178c2e103414b40f982ee03e408b8576852f067c0748454822f11fc07c8101029a0f842388117066a0452137c30b0c19045e0a7850320c20cfc31181170612362a08bc0cd0246265207cc99902ee11fc28b842708fa013c0a780cd07c20cfc2818471022e09bc07c835706b60ba414b8cbb1b12364c4c486330c6a199434b8fed031a12fc056832f071e112c6ca829904760a7c11f8d870ace0b7c39b89f6865f1034213850111b2239c2734297809e05343c240f98a060cfc06683e1009e11fc13781171332103430981770a2e109c0a7814d0bd2067c0748455070203e44c486330f0a0cfc332818d02ce0a5c1a5898c852f1b146c5426f829a1e144c840f982ee145c28180f906961e1466a40f9867e03e4137811514c232ea137c31110ce09ba07cccd7198603e4085426f81d2109c6048167031a199c14b832f04be09bc1f9805f1979045e23f804f029a0f8419f850308e21e1408b48df890e12e246cc58311bd045e0b28117009e053c06689910c4623640c64999829e05341f085e9173a04543398616932b2fdc46cc6630c3e1abc4c484b9090e3362362c33f0cca06340b38df5067223643624991829e053408580f11222))) (q (q (ReplayFast.packedGroup 6 0x1a3400d807d004e008c00980250ada15843ce807d00fe05540b086fa82ab041c37f870703aa0e3c46d4039862211dc0f0868d0046004c0a6812d021604340ec80b1069215847be815500721b5404486c8807302c426a83b302fa00e44ba824a80730764390871f0e2e147c01c81b686931c9433b83490f4502c62c080b088ef07843f143b382f605420f0c003167e000c3ed81e084971dcc3b68767068e1d220f0c0030496078408983b309fa19fc23b839f0ee61db43b3876f16921d2223bc39f0e2d0ece001824b03c2044c33f808300fe13f42ba8477122a1c8c38e86c907661c5223bc4770b1e12c223bc08100fe1e6c3a686d508ee04b40bd8de28b1f01f403f80890b7e163c374875d02f604b46a745bf80fa020436d86c502f635522c7c089010601f45a483df0d9a05ec6ab45758e061bf438287010e122d2437c44fd80fa02042bf8b308963020c03f87d70eae1b943f883b3825a05ec1ef8de4868f086c1a441e18046004c085857b049607641a3870f0cfe020c03f81e1122a1c8c38a83df025a2ecc59641e18cfe020c03e83b308ee02240f0875d07be2db459641e1825a086c0f08b2c88ef1d3410d87a0876719fc040807f06921d340968ba316590d26041807d010201fc0448d631aa20f7c096875c868f19fc03e80810e061e6c38e80890d8a2d74596424b8046004c085868d088610fc12584b1068e1b4c66286fe868f1a34221843f049612c42b583470e0a331437243478afa008c00980b10219092e34687830aca15ac3f387e503aa301a089c0230026042a036c2d90046004c036810a81630e5423c406d967e000e001806d0d1a1bbc79387ca80db01b439481770d1a159c2b6856101621b943c387c5094610f428687e4816302c4369878b0f02147c5288371072a092c3be40b18b021b42036c003016205dc346802300260ecc036873f0ace158439c873b0a3e0cbc38884770e5a0a4c1a3406d800601b416e82c30c52044a036c68d000613f4394817700da15d41a487670f4615843cf851f065e094448a43498d1a0f7c3b988050ac21fec1a4851f05260cbc39145758d1a1db43ee85610fb2147c19782510e3901b62ba84fd0d1a000c041808100fe163c402806d0ac207d43fd458f8d1a000c2c788e309461f2a2c7c68d000602d40bb80bd010602042b0858f06921dc428f832f057e1c5c74e821b0c521d222c7c5a70ef515d600184fd0e5205dc36786ef0db61b5437483df05ba0d242df85a70ae913f6009802301620ecc23bc195021511862c18c5c87671a3405881770766118436f8f270f81118637b84b511c50ece39a86cb096a1432001c0b1016a000c0d0819b08c20ecc3a244618d6202521d9c3b3051602d400181a10d621a3403e8081060611843aa871f173206ec11c88e088c3324c3e943b3816a000c0d086b10e5202fc041807d010201fc15c830309fa3a6c75c8df11d7a359c26b871d0ea608f45cc434786921cb2001c0b107661bac22180030e62163c145872902ee020403f83470646118423b871b0e2111de041808106921db43b787170e921dcc0de8b4c868f0ecc05886eb00061cc42c7828b0c520ca40bb8347068a1cb21a3c477068e1c5a2c7c07d0102163a398c013004a1e12375c0030162004c01287310dd6077a398c003016201f404082550c521c6c38882b10e291c6e3a2847785ba0b0c16f81bd0ead118639882b10e990ece15c80130162000c01286b103be02d422480730606085a001c003057215ec05f80bd0b6a19042d14003816a066422180b10d1a17ec2248002849712bc1d940b1817e02f401385eb0cfe02c412584610af60cf4456861688c31ca405a80b103320684083824b0d1a1c6c2b5846108921df2230c729016202d40d0824b08861a3455286db0daa118423b424b8e5202c405a8199020e1a34125871b0ace1bbc3ee8b070f611c6e37287d7160e1eb2125c729016a02c40cc81070d1a092c367876d160e1da2125c0b1016a066408381d902ee1a3412587b104a21c6a125c24b04a2202a125c6c916c2201a089c68d0eae159c3af40b192e225d40dd80b50e86066c08380b1022615f43fb87bb1012289c3d34113816a1d0c0cd810712ea1ca4346824b0ace1bbc3ee87eb16861ec2058c9710bd6020c08980b11659092e37287d70fca2d0c3d640b1817e02f404180b10cf2092c0fe8fd28227044c30b474392e20bf433f874312ea1fd23a1c023069e07e43a147f5832a1ca40bb80b50fea11242bc81f50fee1a342b5855d0f151fd634687f50ace1f5c3ab8f7d0e091fd63af87dd1efa1c2a3f1c68d1016159c3fb472996d6144c39447db96a6006c03e80270046004c012879d821a03f40884785855e077a39bc4eb0a0d1ca605f808300fe23b2375c07d01022cda370c58112fa1b461c684788d8b1d4c10d87da8c53020403f86288d5f17545db468d975e204233fc08100fe1ca233bc725100a086c3af46318b0218c2339c57f134d199e015846b0287050c273465f8b060e6c63b465b81be2c2a0f3c5e50bd2133a0d2c1a503cd194634d86ac87bb0f744af44098812037421284548c77065428b462387ba01aa127c0dd081e093a2e0d02b011915de2f385e50bd215da29bc5e70c4612bc2e084490a6e21f42b0887e8b8312bc25385c10aba21d2311c5e70bd213cc22487f50aba) (ReplayFast.packedGroup 6 0xc0c36f838f0636014c155806100ba004400f859f020e001e00e80110216014c184831b0572030c060897111a6168440683ab1dee014c030805f0f1a0c2418d8971069e234c1d58011016e0c6c02982ab013a1bd402e8271000e2eb46b981f31a4909c6030805f00ba0a1a0f9c27103e50dee1af837a8b3f077c10943ab83aa014c15c869f0b3e0eac34fc55d0ace1ff22cfc053057207543f9431b80c2017418d821489bf1604596445f8afa06fa18dc30300a50c1e2c181be80a70c1c18d8953060e014c24784c709821f343d9845f08ea1eca183c7d10fda014e029830700c2154c06180c10b3d014e02987fe860f014c003805d060e1e5c3ff86f507b2112446685b1031a02dc0d086dd00a6001c3bb818309be12d424e87cc89bf01745e18ceb1c82391c712841912d10c1e003869f0dae1e22029c4df060e014a26fc4df10191b5e224895286372ebc18d44df8bde137c36b89250dcd1b5e26f85ef00ba180436f83d90ebe112436e84b50dc60e3c36b46e7800e017437687910fe60f641c78cb70f5d0eae2b087ee8753026c2c2825c8333075410940538dea0074008819900a611c408840538dbe241c3bb805f00ba0ea43d985cb00a60eaa1d4c6df00be01743db83a90692172e2608952875302dc02f86df0342130403087150b961204373838f095a180425187c30f8d066648383a90f9a241c0cc83a916a21eca1d4c199175617b430084af09461ea20ccc0b70752041c0cc43a98dbe241c3bb80c300be01741a48bad09821b740c18d9707521f3424684ff12a90ea602f805d0692123c1d48baa8757018402f83ab05e11d7e25384490db91d76511856915d11d661c68a508eaf17a42c48ca48eab19fc19e431d89520c723a9c1b304b111b6236846b005d1d367298e430a9a386a3a4c4d111cd1d1624a87e88e87121412f473f940229141bb8a5483e7032c0f9473d89d6286a043c08709e11cee77b896b1d111ce65868b150ab62c0239acf5504bd15461e185508c472234511849d109d15462a880370c45194e18486528e6722344378a1909662aca398c0d70bba19f233dc1d1055e2564127825c8ccf0cac77745db8386073c017408b8116066428b45d5825219ea0dac5d50b9a176c2f081b4857b2e8415e465d81ce1972139c17504e515de1f58666844b033c11240bb8af602ea0bcc52b02f10f8e20c83e284f703a413d44f389e615da396c0cb1311063e019818e8e53109441d4725885a30da391c4830ed50f9601383e4895b17ec25647218afe22e204fc15f013d1c761eb80fc8e3705640a247178b9e175c2aa85988c7b039c35f865d00063ef47af8c4e87fb06b431e422781a6089a1f2c01307c90b5e16b83fc8663042c087804f1115097e0b5825e852f08ec14b427384e60cc2335c2710cd5092e1e0824a8e2b174c5794711820a03fc292470f898a240a385c57f037d1c2637e80948e0f0adc0c8835a8b1b163448b47059352192226dc1f103ea1672096c12d09b51c0e217859e8e0307d43c646fd8b0a2e7237dc5e717911be62c182ab19e51bde04584548dd73a9c6ba823b1d81162e5868b150b162c4a335c4210a9a19aa2dcc4cd0892133a2c6c429113e189c073858c85af0b5c24f85b885af0b5c25184af140d0b5e4208495108506be0d782d7141621642508a6e8dd30bfc08746db81ca0682143ce151b46048467c411d850e047436d83030dcb0adc1ad4287885e13fc143842f0dbe11242cf46df800e1e5a36dc28702c210bc19e813f0a01177e0b28188823b2cf408e41878242061a1c1c5df05a60b441c18bd08a5316cc2948f6b002e042a174c38d05d11b56027898707451416014802d15f618c41d144b9883e141424183b50ca212e21bfc52d00d62f341bf41e38786078a20dc41b15a5078e0f1895e8da70b1c4a0873c828b03cc0a2409f81b2011c04f44a590460674716432b865623fc252856b0aca2bc2252c8ff15fa14ac47f84a48da313d429f46cf8afe073c4e646cb8f72239427a838315091b1602689708d7b3b4c75283151bf91a360e682a285fb0b1c4b882fd201e0d4a2d9c02b0032042a254c5b3095212bc25a8a6e88ef11dc6b58d5b04723592254c5b3156616cc2548a78863b0c7443c8863092221ba18ec31d112e216218ec4a7063919de2e985e105e90ace15983528693014c1a445bf8bbe1744179458d850e031a23bc4771d3e08f47304477847e08ec72e427b84f61af2195c7bd14661f2451f422380f2015401a8239034e01a4316863516ae3fb4111904108ee0a64195858d0d7111de13084768b1f0f244df457581d209ec7db41b5836a08d227ec5fb09a112c62148bd48827104c4e94281850210b451583f1005a08d4495822e88ef08e414d41e99eba07a215dc2bb01c6085a1d9c2e5009a04321a4ce2d19c604946cb424b86be26fa0f0ccb11922153460b41d980a20e920dbc73104b505560aa85490a9632520aacc1b0a8e302a005c00b076903f60718800808b0384022807280db0ae410b401b83ea0852001c00300da006c07e87db0e65006e00180230026006c59f810a8037006c23b81e100061a3403e8023002601fc33f875f0ada15843a5875903aa236c0b0838f021903f623b803983aa0a8a00dc1e100da000c00d807d004e004c012803902aa1cfc07e870a82ab00e423b806d0006)) (q (ReplayFast.packedGroup 6 0x85a115c19501e605820f7c1ef04551886184861c845708ac0dc44af8e8a29dc257886c894f16043b8449b894e126c4b644a7894e226224dc4a70c4109ae24d84b504d5126e434849b10e919ee00185d30f4a01822e1c38f12b1166e04b86ce80230b340e28010859b0b9408182cc8b2b15fc33d456d86e61cfa2b0c585037d157634a8216892b03a415f4399870e2942173c70d02190a3610b82e70421011624a828d008a0e3c3208399000616542ae8480808b01142b68561051a190451b4045808a170c2cd860109462b222e1c045112516a6260875b0b2a157623381c788d2071a24ac4950ac215743b685c2892b16a40228705092916a65528495808a218402285a9092a21b22d4c0450b511b4e00384e08c870c0c15590168b87170c54c41c783ae071c01745958a7e1774240453d8a42148c2ac44fd8172031422b44ed80ca0bea1edcb231eda115a022c04508920a3402283db0af613b439786410876110c5ef80fd09fa228c2da81f904ee06fa27ec8ad037d13b62bd853d0bae06fa1edc28d0bf619041c1c4ad05ae1802136c2b913060f6c311835a808b0a342bd8003008a13b42ca80ff0b2a0114146857b071e0e0c79b826c87071654022828d00060e0c463838f073213f22cac55d0bf60c743b444bf86920fcc25f44fd92b20f64104857b0a7625641ec85d1104d12fe6c18d471bbe16547044399891e1da2022c28d0bf604ec2ae804507362234369839910a228dc51285ef0c85111e40e817b02fe21da1cdc57b057224044c143998aca23ac6078ae284db03c4085804d0006150c29e839b09e901162fd828d027615ec27e87710dd20a342bd88e5073209b4078828d0af617ec09d84fd0ee201140ea810e84db000c37a4045851a15742bd84470a8614f4022826d03e212fc349833c897f0a342bd85fb027613f43b8810e888f0e6418189830852111c03984bf0b451dc61ca88b701ad1bd601784f5070e2f42371c9170c460aca21ac447086a02da369c9f50aca27722aec64105190aa67b5870c851b1574369828d0552112437a455d8ad6157436982a9051a12b42248a151e4a2122208c6e3082229c23b6c76d14e6128c42e476f8c22017a3b6c4af092a21aa3b5c8771e4e2aba369c76b0da61db42f7876b0c86220a3b6c76b05522bd23b5c2a90aba222457184b50ed312b43004767896a126c435475f87020f32399c33507b51c4600a80a08deb28bc2b28af488571b6421586d68dbb3f8417841478a52051a36bc46506ad1a267f082f68b1b0ce42b3c4390e65095e115825686770cec05b455982121bd2227c44f09df10ec05b42d980a22ac2154c28d0bf6163436b82a905b21c44277849f0d110b660fa85f90acd0aa616c86d7051a163415485fb09de123c2ac82d70cba12042d9804f08860e822acc00305ae18c417c44ef8dae13bc2ac46d7851a163422482a88b1b000c18182b90b1a045c00d8043060607d42fc81850dae1b740ef4733889a02da2b3c2c705fe159a388c9570ad625ea154c2a913d2324c4f74559957a15ac50d42a98ab20aa457b8ab48553126c154455989de21c42ac8ab48dbb00a416888aa8acf1b741798865208615e2146c28d0e22159c5644711851a159c27784a311251c167938a768deb040401746ed832e33c2373c33506a91b8e251849510b51b7e19c80aa83ef07dc4a545b7866a0c0c2db46dd8d26074c16780030bf207d417b80f10a4a155236bc2c7048203c417b4241848225c2369caad1e4e21d2368c0f302191b2e164830912111afe04d81608c770aac4c08c888c3b06542c9861d0c751a96385809482af20cc0ab452f86e214ba08cc0b902311a7e7c7816088df239c237468992b620bc25189568ceb28b442384a3142519ae4da82b112b511b6236895a81c3084c070820e808b084c022820e81c30384039465d8bba0be2236c1bd121d088615b8220800f001c23645db800e176a318c0070e21188e003865c8c3b001c382458d800e16320b8c00702e117d600386d08707001c1c14505800e1412292c0070a49172e00386d28b3f001c7f94413800e104a2bac0070ae913d600384f48443001c110451d800e25da14ec007053913b600386ca888b001c4614441800e223a1e6c00719c90b3600382cc876f001c22243ab800e2112196c0070881090600382408637001c5434289800e2fb2138c0070c6107ce0038ce68397001c30e41b1800e27da0ccc00709d9031e00381b08187001c19640c1800e072a05bc007018d02ae0038f28805f001c0174061800e3c8a02fc5eb0c8d0176506851d1459014e00385f48043188c399401f870a120200ec09f02be042c08780f71f010046003810310ad001e5d78007002202dc010801d074a1a2435f8c20803b014c00880b7003a0444184806100ba0662003c05306061b7c1de831b00a60aac060806100be017400f80071b76368c6608dc31b720d7c2a58037045e36a460086751f961a9431683b7015601a2003c6df00ba0c6c0f98053077a0ae406180c100c2001c68d8d1d19f20d7c33588d30b42349a003c1f312ba1bd400381210636014c030805f0f1a234c1a7880d075638c2003c053000e0c6c155833f0182018402f805d003e1a4c6ce8e5519de08b40908e591c1e0d3c0ac8e630512379a0f9c011079a02de05b86df00ba172c1ec40b780a6) (ReplayFast.packedGroup 6 0x23d44a389ff02f60bd218bc30b062e15942b64373821214721b4c495042d0d9e4e5821b12690d56306831c868f06ec29843178aca15ac546430b86162a441b9837714b50c2e1ba8377148d0c265658d0315450bf60be817b13d90bde030877285cb2d944d28b0485c30c5c23a42cd8ab624e2120cb0f16ca2bf2052c58b1de9008e18480a5001a008c32485930dbd008e052897105c20c240068023014a25c47bd81c504821d1440884ad000617fa011c2cd05ca008c36f835303f20bc217aca6d173e23d209ec13d128d090600686f508d21d6a052c00d06123dec0528627113e0ce4226819b020e133418e8eef0006159a0cfcb1314da2a8c5138b00814b02940838f7b099a0c740cf80450481096e27d825a84830c2434481cd9ef611020cfc0a506123dec083873e814b25c405283091ef60c74266868903aa0b9c3c440a5814a0cd44b881cd038a0c2416581f9033d0296184897105c200342f580a504820e2c7c085d30bb217742dd80fa848304040528971039a09042e781d50bd61eaa120c30912e20b8417a906105ee07e40fe8679048202d405f84568483071400685eb08260f62052c10106121a244b881d5001a123c262847b014a0c2c2f6824105ce0bf2120cb530aee090217ec4fb0bfa017c2cc82fc86170c24344897105c2003417a8339022a09bc185800306590c2e27d83090616017c779430b895a17f2052c00d098a11ec080897103aa07342f580a50b9e1eaa17ec58b1e3902964b881cd03a60294184868905c2075419f811520c209bc17b81fd06160b9c17e430b9eb20f6a17ec4fb00da0fcc6c28d4b1c9e0ec470642f59fc20bd2173c0450e7109be3ef84e284b7017c776419f86b230bc3c1822e827b162c37540c1865a161a036cd251c6204846e1405f95da2b742758aca80a310a4591402788fe20a2006c309004e003408189fd0dca01ca013cf7b033e09bc02f800d00da0304184861d004e0e1c370825a804f00340368309020e1874010868f12e2014402f83a3004e00ac1b383b30ccd0306036800d12ea041c1ce406d80720034310800d020e0b5c02f8309027a1a2419586cc80bf01b4006805f033e0b9c18580c080bf09bc0068107001a04ec03682d7073a1a3c02f406d80da003408382e78ca6132a0cfc00d020e133a036c00d06121874137810705ae1a3c596857d036a17ac04a806d07fa04f42be861d033e16bc1ad83530322056419c88390b3e24a451e873d1e2a3c642b98eb6801b0c24173800d0e9e0adc06f835a8597308c19a827798620bc20dac6b11795030623f860c801b25c400682e7059617ac36282c7020206d423e844301820e841f382b906d219e42f182ef0429030645883890cde000c06041b5801a0b2c0da844305ce0d54240888b074e174c17e833508d209dc1a34355801a0b2c28a839e801b0034173810106aa14e41c480c1165a000c337435585ce00340da847f074e1a24195866f165a10342c3400d85ce0b2c00684810ba6182423385dd0bb2222c1708101021206ec2f580fb035601847a785010dee137c0fc801b04ee1e1c3c989a50f1509de09e80a70de500360da82e70596117c080833f0bd614541ad83550dce03a413c81150b3e41840ea81f904ee1df4006879888bf40e481242cb85ce0b2c7bd84d100421a3c22f839f1eb22302165c2e70dfe0b2a1c2c66700430e1401041b5836a0b9a37fcf7b09a11b3601085990eee3c6a1c2c88d0709152674281251b4512ce25985490a963b92259ce810a8e3a2a006c4b3001a2fcc5fa44b3801a12cc1e783c31c8638141d88d7c85cf1b3417389fd073d0b9e17386cd00db0c2403646e39c9a35240908de085cf1b3417382090cb6189a173c3090dc609bc16b868f0d9a17ac1f382b903aa074c10a82cd00360bbc7b582e68dc73dec26746b18d621b8a1a3c78f0ef21d2c38c86ff068e1e02366c6cd0bf60b5c26780450f130c2477747858056006408647838172066a3bec6170ef70edc2c3473d94421cf45124777914229023b6c4270a2d1bce37984a10f9d1d3e0848072896735b45fa8e27076237da1c2c38509661264437438590f2128455942cb88a225f42348481070a040416580528daf16040df46cd8d9a123c13782d68d9b0c247bd84cf08821a2616385f90d1117562ea8ed88d972254576817d11e91a964378ab302fa235233ec32b1ded0b96172804d1e8111062c584408bab34841e18ede8b530e3c2d444b78e9e128c366449f896e127c434455d88ca15741b284e68b970b3c2bb83aa836f15fc040807d036e0962156c2ad0baa316212bc02d055e176c2bf82568abb119444d86d88a7b17c43744505887e04ea27ac10501fe13d2220c5991de102c633e80b10a7910ae30886a4852f032c14b42a1804a0a82138c271073314841cc437f806a0dfa1d9c5eb0b950b3616383b28447098411141e3806e078a150c0170a090a3e3b6828e84b7110416641b58612042436582ab036a06cc2ae423584ba096c1508234836b24240e6820d0d2a01cc5ba80b903690fc636b83f1022a10aa1d2c04f074915760e6855d16e91dce37a875a8ee324741074755817a1d52165c2cb0ab11d1616385f905fe1a260fa86888e7f0c742668eee8e0b123c301446986121784234846700a51bd61c085588c07011430146e9808a17fa367c1d10556)))) (q (q (q (ReplayFast.packedGroup 6 0x1b46158b731059050e00a80d90606065c1a7857913fa036400a8339032e02dc1818f7b032a0d3c0f681430876199c16b821702fa073c2b08256802b0c0c14c80d90dda0c0c0f48073002a4184178820106a507a606c830306ba3dec0f482b90656319430b82a505721dea0f4c30306ba07a4178820d20c200a400a81de83d30c0c0f6817d85ea085a0adc4170b423b8c2108ef68287145406ccf7b0606134401080d90286056c17b866682b70ce40a68303067e0ae431387071d7602dc0ad8d210d2a196c6b88e670e421dd40be82611d45056e20b8ebb0b4a317c19f815b1d4630540bec3351f55056e0698055029a01e4378826111763a14341868105da40ac35c8dbf052e05ac6b8815b1bf5050e18183ad113e199a06ccf7b00421344181833f01b21a546b8814306720cd47a28e2d019a091c2a285f903ea0b44742817d046e0aac75d826303d105f6181833f045a3a8c60089450d0a089475d82071cce3bbc11e804502f9091e26880211e8a189c33341438606008426886951ae20eb433385a505723aec067814281b33dec01084d10606036433382b906e60d6a0a1cebb067e3b441ac82650f063d641fb829f1dda1a0434582730b463bc206cc3030bf207d42db82d1075a036475182470d65036618181f51d0a16dc19f8747128a1a1406c82d31fc204540858331008e050a06cd0090336036475d82251ae10eb61818298830f0e3c27a853a80034274000818683b7214c01781db04e10e9e2ee865f00c109562ed82548747160c0e885e70df218ec8298616820706543738649175e040a10fc5a9021e405c15280aa81f7179c07d41038206162c10f86d687072ebc3208581072a041c49b858b0b3208cc5218acb161a217c1d68eae856b163444f40fb8bf20ad40fa851f113a1c5c07d41c78c82041c0e3437d8bf20ad444881f50a3e184c1be41c78b160266589885f01322c32037c1f50bf20ae408b801b0af20b4403781de81af183c232857b0e5e1dfc1d589c50705007e00f8731038e035a01cc5f900710b361668942873f07d400882d3156e20fc10943838572240435d417d925a20ac0be88a486ff017c57688f5112a2b2c24e8f7e86e7039c0cd42a3820a17a4151820e858f102c15582b7069e2e1a032c065085e10b4270892320c21c520a2c2c703da0bc419c832c8207405c38382a5028a040a1b4c5dd0bc203ea1b3cc3105fd0b1e08280ff058e00ba1a3c01f020a0f3217bc5f903ea0b4c35788aa85a70b4c07882f68617243c2af89388613267c2ad89968603263c58d8972804b009401742ff88ca09ba17bc1f50b790bd602681de807300e42de41c383da070c10740e184260104070429983ea17e4380860720c1095e030825683d307a414c42d180520b440f688aa85cb1d7c28e41d581e20d320a2c46503a9040e0a281031f1d0b86008804505c2011465142e1991a17fa16ac3030369045e15c81168593038c22a4257861a0f142404025804a095a0f7c52703dd007e233801e8547004448f41ef85aa07ba13bc33f088d0076023801c848317943ab422b879e0dfa111c0d3044507562c9897f016d074e32083a0838b111436941b9859e0eec190419f82821572081c711020505160ca8b86820f0b3c19a89af08b609da081c19504561a7a045c5b307e1014e02e8ed880231d14008403981e222aa008c3010072067c3b780108073004401c868d033e022c029810702f22aec058c88116a22a42029c19f00220a8c0e282ff0d1a0b240a281d30cfe001c36380f300a60fac270808b0b16166401c878503160bdc33e40238c221582008c1b9033e02c4045802305fe00e4151810303760714120844316ce0c7400881d5058f001c1f5818b09c107561708aa28373041c0584109875a213a058c0b1033e17ac084860f0c8d0426058819f087e110c17f808b0042134412d40b18162022c18440b1821206ec0cf80b101160902084c19f058e0bfc3468023021215dc5a981b90ab10426045858b0b32008c0cf8109087a067427d805f0d963942084c10905fe1a3401180e103e20da2058c1d50161090658082e70481067e5d782e5020e00e404582a30376067a05ac0b500e50b965d7802301161a3417a426b87c2085a02ec30b00b90906172824082e32aec548893b15bd04061b38af881171a3401c808a814f10e40b8408b8e8a1da40458373091e09ac22480a70202011415181c503a60184240837117022e3431f8a3084d71da4022826b074e14641a382a286e717ec1c184ad011617ec224831d0c010afe022873e84ef09dc190414389f612fa045c7450c06011417f8023011601fc040867f096e1d5435e408b8116074c0e281bb0c060e7c0228061118a0dc437a8535020317ec24f86748117180c01182ff073e041c24782c70d260424080814303720afc05f83a30eaa4184280867701161204135852f10050afe17f8603091e0e7c0838693021204040a1802306e61bd444680e101fa07c410b82bf0faa022a0a1c4651116050c1b2844507e207b41c580e0874f1d9c3b543a38f96128c377439f8e8a0e7a0dcc1ed041e247482185bf03710e8602284ad0bfd0e7e30185fb082212bc14785ef0ce10da607e83688307060c0bd88dc828b051449942fd907a0bf445e43099596225455184970611090e0448242871312bc3da42f5912a) (ReplayFast.packedGroup 6 0x36e008811081b30a446f540d781c603a410a409b9fc20a1a004c0090d7e01fc07981d104e100260048011013600ac00c838701de14541b586c08137002404d85830bce10cc30b86ab1159002606c80090b22035c1cc80da81af039c06b40db81b21b840ed80090b22309c004859109fe248a06cc50500a619ca06bc0ef071a1162060c343051631bc1d440bb8be6185a05ac187027502b627a853e8157120c1df87230d421a5c25e40a58cb2185a051c36107f6106c31c808c813b11fc4974017802e02b2045c557023901ee26a84fa80ef004400a40738bfe17c450d406f802602d2032cbd10a422f7a030c05b00f61064805405d82c203cc41f405982460494676405791921844458804d035a00440ef40538bae0cba024c1bd0d6900e6327804880630f242b7400b9fb61a6c246841f001605ca003c053000e00545ee80570a8a17e430582d100423a1412d8c5f00b20b4c01c8331059e053403086d502222adc1298ed90062399c6b8805d07f2019441f8d2080cb069406585c10cd9018618680610f29015e5ee8007002a0194010805700de096c62f80590a8201cc36a866b01fa1752039c30d06ce0bc419e8865054e01cc0d086c280cb2f74481406186ce07147bc82f0800f001c029c5fb09a22234032400780c2005402982af0afe001c0fe869504b9001e5d784d100420abc75d857f046e096c2d281f503e207b469080d300de166c0038541067a3b44132829b0d0a187c03b86d51db2175401b806880ef07b4003854103e620c43a9406f8042134403b8ede80a72ebc01084d103ea014c10081fd0d2a3bbc478830b1269014e5d780150042134412d81f503da022c04e82f51cce01bc051839d00a5028e26884650e920d9c23784e701220d2204ec4d100421292045c02109a23b7c03b834705ea1b5473385d508da28b203bc02109a2067471682fd0d4a060c084827680c307d4483805789a20e1200ac001002a015c181821e80af0c0c02b82b506063dec39f8045099a0c7407d844080af0c0c1c7837d10aa028a00fc8c90ee1005600a81d3000100561818001002a015c7bd8061003e0384036c0e316150186267861d021d015e7bd830309a200841368f7b06061904220401f8606000400a82cb1ef6007c1d1821504260ae415b81d70c82040c04e83830b66022c2cc858b07ea349c7458ef71aea3b94775854b0ea10056000830303da07d402b820103fa029403883a1002a018480b810e80c307d47bd8303063a133403081b50881018603b806c802b0ba41d08f7b060616a41c785c300c217d400a80f306d902960fe81f50d2a118422d830308c2041c7bd83a1017616642c5885f1d4d015e000805706061b3c0fa80a380ee0e84036407786060ad2036cf7b0606071a02bc0011ef60c0c02b84cf05ae043c30e813b057e0c0c0fa81cc80af07d41d081f500023dec181801f0746015c09d810280af0c0c00083a3020e1a8c7bd81f500ae0ae40fc80db0b32162c7538e6b1aea08f44a340578002007c0f8844f06060e8c08386a31ef607d41c180a30b3204f200fcf7b06061344010801f04b6035c2284009855607441d440018606002400080570dbe1b7202bc001001207c405540019ef60c0c0008057063a133441f80f701e63bbc022826f04b501960228eee80af002400080710606015c0c281f5075600e202bc5e9001200040388f7b0606015c15582b904020b2c7f082f10c2e019405282a5065a0b1a032c34f040e042c08a871300520bfc359837f008a37f46b98e31127e053c45340578606002402b86dd0672159c1818009000203040388065038601da032c0c100ae0c0c7bd85e900b2083c36e833905960a8c58885ed00da0bfc032815d074204f2036c6e900d9030602b8303001200047bd85e91fc2248416580710216045438682ff0bda1ba41bf4057801200042f4807103da018402b82eb05de178c03b852880f30e842c5405783da01c402b807787ae0b9202bc3031e8a0d62000c303000217e40fa801b05a20aac17a821280033dec181833f00ae01e403b831d099a3484087814d0dba0d3c7f08e2d000236fa052c1450b0d01e602b82b905563dec18181f900ee0c742668eef1cce01140b882cd037a0c2203bc5e900ae0a9415c82ab0012030430b406f8c3220aa036c3030029015e1818057042901662e9836880af3d5c19a833900123dec181833f03da0bb402b831d099a3aec6908dbf021e053402c80011c59016606983bd012200740c88dfb1ae202dc03b816b0066105c4b3826704c23bc408d8ea280af0c0c1ad85e91eae0bbc17581ed066a00247bd830301220bfc0be8217036a013403085e30a520b942478769002b166427d805f0149002600a83030012036402b892700de07d419c8fe10b7a17343be4057801207d400a80d90606065c1a785788013005406c8f7b0286015c00482b71001002602b80090606038c2bc405780120cd418182150572088419584171d12084c6928e3100b22c640688ea500f21d1c1348945201605940b18dc3186237f2004c303124e0cd419c833f05da1a8c0048695040207f402b82bb09dd015e1958d731c623a940ad8ebf1b8639a4130805702ca186a004c3350606249c35182ed03da0ce428181cf067e0ae40fc832b1c6234946e1806d1cd2034401a81650011073e227832b042e)) (q (ReplayFast.packedGroup 6 0x2d2054c9790a7a2ebc4c740a5866a0acc08340a38556311a050c0a1008a29744dd40a1975e271a04dcb47011b32441e18c82810b20cc64f40758e0a131444a406b898e3dba032c0650af6179c6384065975e112409d844900ca273c2218517004e15ec46b40658af6110c4b0857b0bce185c032863d092616d2033c26b12b101962f3857b18e2110c21d80ba80b702f405f85a280af12cc39d404f8c2e173418f403b93fe2bb40bf88f480731a5402e4031808e03cc0ae810a803300b400c81de801f18940c7400b80163a02006c10f021a0134349400b809e39fc01c8e850062003c281800d077e00ec238848101ee015c6d1848711be1ab434d8fdb0016257c12f8e8701b23a0a02bc03b009e00e424080f720c1013e01c8e8500620034740824f1aba063474183e119f20194033403980ae00e473f8031049e357423f804f001e143c74385151c2a003401386d1021a10146f582e31d06053c26b88188073003c06b8031007233e402b8e81001a0f0c4284057801e130401dc03101c100e640084c101c100c60188d5d1806301432a803b1cfe00c46ae815f1c2a05746f58163008e053400780d71806301405080a5046e140c0068c03180a39e406a81890cc619a401c86171caa093401e8e751d12069c325403b806235740af8e1502ba37ac0b18047029a003c01d83e119f100ee281800d1806301406881890cc6187c01d8e55066e029473c403b881e300c6028038806301ac6f5805b1c2a015c67c80cb007639fc007814d0a06003406b8c03180a01d4742847f07a6143c30b8e87081a05a41ce81891d0214ac458866308aa3a2402286b7085212cc018407580fe032c0a68503001a035c74083c70e5a18bc319902b0cca062432b81671d0e39f421381b1018639d414b8e7880d7016c042812902c1016e01d8e7f029a003c0ac8deb00b600340b585130a2a3a1c74287430c9a3f1407c84d509ae0774741405780760f8473f403b801e140c006803b0196033467c8e150e3a144c7428e871d123a0402280aa8077003c01d8e851fc2368c38e814d0a06003467c85151c2a177c04d86628077016c01d84871d0100ee007848f0c3a053402b86a100763a0202bc14d001e140c0068f530cca097c2ef8deb02b2385201dc35f077e00ec281800d18061c8c1dc83b512be3a1c2a280af08423a0c2898e8b1c2a177c0548661046e40ac13d808d1cf20fe411d82811ce9003e6018c05001e101c744800f084a035c22b806b1aba028c0a680db1cfe01d41de800d1d020d7c0718e850e3a33e439687630c5a08dc34d89bf1d1616c473c823f0476395402b8e7481db126c180406b801e10946018c05008e276430b400f81b639fc03a83bd001e3a0c03580f1008233e474480fb021a011c02680ed1ab903ee06d8e7f001e01ac0208cf9006e3a0c03a83bd001a053407d8d5d0e5a032c1fd833281f701ac078800f0022094a035cda31d0601ac0718e8481db395429681ea80d7036c73f800d0e3a33e474084190aa23a042468e8700ea3a0406d8e7f0e3a33e401b8e89077a01ac316869b131612c425940e3891e003c1aa406b99f2003403540db80ea003c1e983551d090106078804101b5028e00780e08137187c8378e8880eb01d400781af1d0901d600784ca80cb121c02dcfe11b45003e007809b031613c2007c00f17be01d4742871d19f20034238805b1cfe003c06b84251d123a041af822b1caa115c0328c05005a004438582f48137003427d83f31d0d01d6007842500b6123c44583ef0901016e0c6800f01ae3a04741836300ea3a241ea8cf9077a11fc7428471001a011402d8457084e10a47438e8b0906163c32884ba80b72ed402d4075801e035c23f84530852016e744860d0aa612cc028c0451619003e740800f1d0a11c4006805b1c2a01d473f888b077e0d7c25c80511d0e10c427c407580b638540078e8508e200342028e8306c60f8467c83c70972062c7434067878e01d202dc00f00b60e2c033407587ba1cb2033ce85001a0f8467c83c710a1016e742800d1cfe222c79a871b1fc23a1c6f58da3090a1cd4391400f87f211c40068c050e3a11fc67c8e7f006e003c7408b7b06f61a6431b872d00ce357406981c11cf1003e73f871d19f2003c70a40519d020efc50d84831e663a1a007cb7901a200dc00680671d0218bc315837a801b003c67c80e30136385406b85150336053404d8e150a2a00346ae800f19f200cc0658c03180a05646f587651cfe2fac02d83bd031e3a2410a8e810c5a18bc1af869b205626fc0468e8b07f2014202dc00d1aba003c67c80330196035c79e84591d0e1094051400f8e3a0f8400780410022027a007c14d0136385402d85131d0e3a141f08e7f01fa01040ac843d002237ac7448e8102de000c391800f0d3a20fc4c38fc501d60b8c1fa80fb0269016e1f080fd008200447448e810006027c0078e850c1a12a2007c09b1c2a05646f58e7f06be016c742800d1aba00ec03a82e51116068c79a8fe11d0e368c39180ed001d027e087810b01ee1202006c09b1c2a057c04d8e1501ae040c67c819b0a2a152404f843d0019040e04d8e150d2a04dc21e8f4481f7135c741400d808e057c7fe800d14c103be078809c81c73f842a4409b813633e47f08da302461c7474240e18022043a04dc06302ee026a051c0a31d05) (ReplayFast.packedGroup 6 0x2d1c6268bf918e6034c132807d01ce1aa42898457077a0fe4034862d0c5e187c353902b011e2dc43948c9d192201840f183e302da3dc203ecb47001e2fe46398063007a2f6400cc167001a313413280d31922006403480db0c6a108420c8fed196232743228a2b186900f603e8b35007a2c82031c00f001a2d1c6268bf918e632440698035004e1aa40638513077a13f403483f9081e18bc5b8902b011d009e5a38035001a313413285e70bd22f640b38027083232741b284050749009e5a3800d189a034c06d8063004d02061a080d480c70f1c077400f801e07ec2e285c90aaa17941708b0d0b3201160aa81e0806f152c586400f801e2cbc01b8c6518ae01142a2854718ce015e21482850b39011662a8c570bce17a42f58045130e0762022c00d1876034c62a840500c62ccc62d4037801a0852007c00f001a30ec5978c6718ca04e4316869b0496315a007c00d042a10a4142800f008a00dc2ce404586e2102439483d90a2a319405380bc801f06ac2f385eb001e0bd400686150e4a096201bc54518ca003461d8b2f18ae316c01b8226801f0dc430a84150bce17940fa8c6516c6316c1fd8a58801b0114040800f001a179c2e485c50bca15542d8832a808b015c022408180ae02ca007c057001e011610081ff165d003e1ff800f001a01cc2f385e5008a0cac0aa82af161a15ac4984045813a020402b8045168d02061ff80570bca041c586406398aa103c5b14057801a01cc2f285e900ae32441e380c480af17a400680730bca0f441e484cf1915006603180810119003e00680730bce17a42f58237001e006410388af0169003e11b800f00ad01f601b803517dd015e02b800d00e6012e03e804b016b026c040c08103522ce2040c3c107922cd203ecb7116d20f2458b40578402082c2e285c90aaa00342f385e501023192007c00f046e01f4068800d00e6179c2e485c50bca17a402b8c79079e0f2c59c8c8b040213242aa832b088602d2068c07d192103162678ca480fb0034039807d07920f0c02b8c8280fb01f4059cb47013b082c632407d801a01cc1e080e900ae200459a405784ea00342f482a1045d003e00680730bce17242e285e5001e015c1e4807d04021554040c32b008a2c342d8815480fb2ca411e8b2080af2fe411e8c34801f2fc411e8c28801b003c006800318c9003e0068081000601f41de81ff0416305c5a38c35001e2dc2014cb99014100362f485eb021e02cc10581ff005200340848057164a17242e285e5018a2ce2014c00d0166042402b81ff0b9217142f28029177e03145e740518a960142014c00d01660424093812101a2015c10281ff077a17942f485eb130e04445c98b7d099a00d41d7862d026200a4079815d013a2d3c21e8b8b0a5a07ac5ef8b8e80532dfc068814d0b8a17342f485eb069a05845bb802901d6058c099831105f6243413c8b83049208b2088c5e90bd630c40ea40578bd217ac5ec8117172e30c402b41098bca0396170889480af03c402b40c58a96155402840b38bca319400680b3017a029c100800b018a046c58640c5808a319205ec5e5017902ce00685e518ca02cc05380bd808a2252059c5c90b8a08042aa40a79fc20422006c0e5014e0444006842907fd003607280a70bca31940228111018a22541de8b0d0236002c1008b2f0ace171c2f485eb09e602cc0068fe1021e2d8c5d38b89029a063c092862d02622cac05e411b8a96315a088c0b718120442053c3510db607fc2e485c50aaa0b8405385e70bca043622482e6814f029c08640ef8bd62d1c5ec8ca5024203bc5cb410982122e2208bc12104162d1a088c5c50b9a09e4179410d8bca16642c58cb082132cbc0908bc6820f2c9459c854d1695040e0bf850a8203028446e8f7d159903f64e581bd129903ee1b88c3881f32ebc06c40f785c22ebc4f140e3874e07240f740df85820c9a013c0270d0d036e013896681ab009c7ce40cb894e0194674406d8aea154a033c0cb15ba01b451080670e1e2a0a065c04511f617fa036cbaf15ba180c43984a11555019e4398b511555016e02d823d047e307a02dcbe104762f9202bc34d021d000600880008087104455d402785c22ebc407401f8606405a00dc303020d001e39980068027044c00a4007800e004c00f81b50036045a00fc3e11819006e02185f901a9004e00382b90035001e0da82b9000e085c10a81ed003e004c02d898303bd007e003812f0029001e15c801f004e083c1eb8006804f2ebc00f80d903fa10e402b88a3113d007e5d780d900da1a540da801f175e0ae419f8067041e001c013804501962384080855f136a086c51d40279d7e35cc7528b73044a1a0c8158e6905c224d40478149121e0fe40a68375004e3b6a06cc2e11619007e22d801e814b00bc18d834a80b31b8c02c80d880df27ec5748c9f11e5001e10080db03fa25c47b7806f032a080c05281b506a61a8c003807d000611dc77787270e3e12d43644007850607f41f089590c46159c395800680df036c037820306a501be7a280df089201ba06fc0df050613bc7a240dba09a0d6a06ccccf024e366a06bc011017503560ef830305a103366e78d35024238f2065c90f0abe24d2006c0f30122056400640c38a4e07da05ec16b01f102ee41a899e816b0ef418b4073975e290c0228072815f0c0c1ae40ab8af6))) (q (q (ReplayFast.packedGroup 6 0x2bfa086c13d071e0f4c481810c827b17dc06c807d00660194064407d81b201f4084413b816e13ac05e407180ca110c224810900e2038a09cc05d00ad03b605480ed0a1901ce24c8072826f15a4039406789c6019a09ac4e500cd04ce273806682630fb4033412b87d6019a093c4f700cd04960a08066824704fc033412188d6019a081c60f00cd032e5d780ca800f004400340ab975e02aa075c0bf0ae9021e4b180d880eb0144072405f8022018a022c0e3037a2452012c2db00c5008e05b811f067e0094011807315c20112012c4e9010e017a011c08b00b6042408f8023018e06dc28d8075004a019c5a28219080101d62478f7500e90096232888b061a0e040cf8024808b01140758103011d045e08b808a823f10ac08ec0c502370ac4031411788c63cbc063405b85aa016c2ca411197b6019a087c17b01c902160bf808482130b84580403585c200d207ec2e101f900ee170803a81330b8404c410785c211ca02fc2e100bd0406170875c81ff0b8442f40fb85c21d0207cc2e1102103ce1708ac681df0b844de40eb85c22aca074c2e11359039e17089fa81c70b844b240dd85c223ca06dc2e112a10356170897281a70b8448d40d185c2250a067c2e11259033617089fe81930b8458a40c785c229b2062c2e113b502f61708aca816f0b8457640b585c22a8a059c2e1120902c617089d6814f0b843b0409f85c223d204ec2e111f9026e17088b2811f0b8446a408d85c2232a045c2e1162502061708179127a2c0203ec55f00e501c6044807306ea100a037c4d3016d01a6170894680c70b844d140619246019a02ec46500cd016e5b380aa806f18c401b4027804e0d1202bc4e100cd015636c8066804f0ca4013405182f6055a027c6110df5012e31482cf0c22038c4e24047975e011617089e6800b001414a4043800a24aa020c005039500f60028616806f00142f1403593460b0c4ed4031800a1c2200bcd0f1c4204846d8401585c20e2c01a84790e1e004421e801709f6017c018830318c60052018c011008610f4387801700760e2c2d9803514520104023809f091e017c2848100802f0044021843d0b661c3c44a838b006a11e43078367002a00ec0ce80170ba217e43ac89a3006210fc01b4031806203cc17f4031871611e4008810b0bb601c421f85990b16384c72980cd0a5a2c0200bc011008610f41c5803508f2183c00a819d0e1e00ec232804106ae0fa400b83670b6600f442a843f0062012c0228f7904fe0cf4171827904a9012e00281f50366136c2c582a904aa07fc719404591d22c342cc858b0e9a39140288e1c80630014008860f002a0d9c01880470db2172c0a38f79119d00f60088043087a0e2c01a84790c1e0054387803b087e1c3c008803c8087001401a8c71087a1c3c27d805f002200d407f81bf02561a42020c005006a2e7201ec03711fa02a405d895111de22ca01bc70f116a13042478465007a00dc4fd883300dd00f6496890b055a229201bc70f13a209444f88c6f05d100d638782e10b022c04170870f0b0a00d44a78011134500d600882df134500ce2b18072804f07d42fc81b8803b0dd42248072801f03ec42a400d86ee01ca005c6fd000b001400583ff001a18542da800f0bca17a41c4828f008a080c6338c3b0b4e3192007c005001e32940058ca719160ffc2a380f880170014005820905c2002c002801d0406009c6098ca50b9217142f28c8b0aaa00da013c005001f0f5c007401d800a00342f285e90c2a17ac00e825d021e0174182829d004d0076002848f001e17942f485eb021e007402080330a2e0c72007c035000a17a42f58039001d00d64fe80048067002c00285c50b9a022c10e400b800a17242e285e500660f5c6328c5f18ae00d400585550a9614dc5864035800a00cc63283d518aa0f5c62f85e70bca17a40fe8be90a5a010c20880b08067001401983e118a900ce63280730782315a002c0050bce17942f48033006a01cc01e8bc1073a110c2c48c8b0792090201ec1e7006b00142f285e90b72001421f85e70bd217ac1ec8181125d00ce00285e50bd200cc2dc8b40806700142f285e9063a112416b400f8bd217ac0874005800a003c0fa8056804f003402d8b5f16aa08e45ad4005800a179c2e485c50bca153c173400f801e018a002c00f000a00341464005800a003c006801983ea0842002c00f000a2d1c5fc803518e600cc28a8bd91922009c00c4033807a003c6558c7302ea2d1c5fc8035001a313413280d3194a32441e3841f01b5001601e800f000a114427e83bd023e0182002c00f001a1854002825d081e00cc04d8072806700f42cc800f00d100161fc803d001e171c30a80330096013c002805500d30ef4030c00d168e31345fc8c73195632c4069803504ca05d421180da80ab00f4007800d08b2032406e8b47189a2fe46398cab16e232c402a803504ca05d411f8c40809700cc007804b017211641de806104fa018e006821080c316640078060809700f42cc8033001e003411880630192039c06e8b47189a31cc6588cab17b211dc02a826502ea108c040403387f200f4007800d082e10c4039804b168e31345fc8c73195600cc067823f00aa09940ba82c480c716640078459077a01860068b47189a2fe46398c35044632c201ec5e90bd6137421384e9001e0034031803d1906) (ReplayFast.packedGroup 6 0xbc00080210076027c01b80c7006a0d1400e89b6805300a40228068805300bc0148034806f001405e8015004202dc039802f0002027c60780cc8043008400880630002003c09e403580020332010c01100d200844e8810880430004072802f0136036c04e8071004100be02f803d027900a60088025813e008e072802182f6094402880ba803b027c03480c70112008400080cd0652042400e80b7048a08640a98129062a004406280df004900860348109037a017a003cfe100b1000600380230bf20004051841c80030c0c000802300820014010810300ba17e40c5813900aa020c212811501222c8c3188359006e0bac4a54021860604ec03d8c6300ee000c7794001804619040208005002a25f4181800109a200846304023808201e407c8022803f00bc0928026801b017402d40058022018c05a800500c1002603c8098800b001c004800d01ae007c004800d05620014058401f8012007c00680dd01ae034403a80e6801b02d40068057006a031c0088009000a00a4084806313a201a2014c011003e02d402182e9037610f40144043817a0b5c681402985be00a201ac009003e027c02b80cd000a01a41498089048608641678aef0652345c193401f806a010c06680c7008a01a40458aef065201f406282cf003d011600780568087004408d8031018900d600480c8805302a404d817f01d9002605a801100c630e400480f7001b010c0234009816a017c006806700520024063857f06e20de4084854309560312004c009087e01b2014c011001a00d4033804500d60194014406b821201ac01440458022003401a8371037625640848379037a245422180ce806b01a4281801306e200d40dd81bd12b2042201ac03505b50036037800d06e201a4008808d00c6021404f400d810201940848379001a01bc008809300ca042416f84430089024e21f80e2811b004405480cf13a20b7c08481bb12b10206037801101a6023403a80d480df02d4007806f00fa24ec077407d8022046a037c00f0022018c15880a100ca0424035c4490019019e30888b10079013e009804e80c30c7461e405b822a009a025cf2f0115010e5a880e4804f04cc2b88066801f010c002c2cf001e001408480cd013e022c025821909b2009c03c404b800a033402d809e804f03940bd8026801f017c00784710086012a007c00f0169012e05a80c90116001404f80cd059e012c06c836f0432016e18f8329021e0d12027c2b1016602840748605016101260418132807b0044031810913a20014034403980ba01540998481024e0792018c0050101007e190831f0252048c10c896e8027001404a400b985a3da409581b105110016045801100c6007c32180cd000a048c05e846302523cac063800b06520302005c9ab000a048c02781090432022c28d800b0025001630880050b0a00f2002c04f000a042416783250116086428d8013968a031a002c611001600c400980670ba617840024031803e190c1f2803902c201240c9803080930c8c19082290bc2066409380668073007c32183e5012e024c01c812700de007c32183e5012e00e40938093067500e6030806702420292018c1270675007e01c801f0062031c05b80bd009204cc1c980668093013c084845d00ba02d42488cfe807300c405b808b018e0f7c78f80bc803f048c07280b7027602f424e850680370c9418c83228027048c09a4007807200440318039003e004402d8303000e006c03c859918d2004a00dc01b00220b7c15880b30c8203f200fc049003d016e01c80af066a015e008811c8093004401c80630072015c15582b900920a94158805b0e06227202dc10913a216dc059405780ae004401c8303069e012402d81f50bf2252403b4057860601ac02482b7057201f422a80bf01d6264c02b407d860601243f0839e80db0034084406b854a01ac2c983b680d70a940088113076d016e07d8ba10562029a024c03900220ae414580790092018c15885ab01610126155801a807301ac261830f002201240ca85930072015e09780768093130c07040418606001a011c30300ee001c2cc8c688033008c00c81f5000601b416c40198032190401140198212012409b80230082006402b8109026e004421b810b01ea03c42fc81f509da270a02bc3810046000c06183cc8093012400c80410022008c05d844b086e000c15880b10bf207d419d81b88093008c0018049117e149417c4049803200440848371020e008c061840f081a0424005837101162bfc0dd82348083010400c804908a20e5c20289130212040409b802301e619ec03980570e6e03ca024c391004619ec1b8804100b6022c00a8a57018d010601184291385006601180190cba0124020800303ea154c2cb8434808307d42fc8003174a154c35788bf0852165c7e98040809307d42a985b105b100661c780150032008c1c8867b0022042421c844906e2012402dc18d00ad0126045851b0a66295c022401987aa008c1578019071e04241b881bb15fe022a011cbaf021a008c48982e680472ebc06c810d0046012403e839507350126008806305aa01a41b8838f00920422011cbaf021a047c5d7810d01b20dc402d81090022018c0668023027b0ac4062405b813e0dc41ca805b018e26dc034402380c6008c0248068823f004408f405789fe015a083c08b020e)) (q (ReplayFast.packedGroup 4 0xc1a000c01100020334007800300ca001c01280688007000c00480070016003405e80b7013e01cc607400d800a017400a800f0f7e170c2918521009a007c006400b800e01a405b809f11de0322003c003000a003c02e80150156018c0008007009e0392003c00500060174072800f091600540098009001602ac00b848101221db41648019000d005e002847f001e0074001805d002a02b2009c0030012002c002800f00ba005405580550266009c0988985005a00ac240823320c212240728161170e00fc4e0864100f203fc00b400b800a017400080130222048c0828039024e14440998b8702c2002c05c801a803b06ec16f8062802b01fc02440098006040c00786d70009000e00a806900420024031801d0006001400780ab00ea023a004c01500d2032400480bd018e2bbc194825102ee118c002808b02963cac274813b02521f8408c82bc803b118c007806502760072010c01500d202f40078117027601942d680c8803b012c0634015803a0054034401d801e032c002401580120054018802301b900562d68005002a003c01980868013003c00280c50012019407c80bd027602ac231812d013d002600786410011003e0008029000200bc04f80210076054401a802f0042000400e8069001e031401d834506260b7402f401d846e) (ReplayFast.packedGroup 0 0x175e0014007800100a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28843 : (runProg 6 (evenMask 217) (s28843,get4 s28843 0) p28843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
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
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h74 h76 h79 h84 h91 h94 h99 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s28843 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4707 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1002 84),Z5658,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6408,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7371,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4892 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),Z5765,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2183 u110 110),Z6620,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3545,(R (R Z7590 u28 28) u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u74 Z476 74),Z5227,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u91 Z1424 91),(R (R Z5862 u63 63) u127 127),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),Z6814,(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,⟨Z4080,(R Z7800 u99 99),Z4080,Z4080⟩⟩,⟨⟨Z775,(R (R (R Z5389 u63 63) u107 107) u127 127),Z775,Z775⟩,⟨Z1740,Z6184,Z1740,Z1740⟩,⟨(R u126 Z2815 126),(R Z7025 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4484⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4749 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,(R (R Z5686 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z6452,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3321,Z7433,Z3321,Z3321⟩⟩,⟨⟨Z296,Z4931,Z296,Z296⟩,⟨(R u84 Z1209 84),(R (R Z5787 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2251,Z6670,Z2251,Z2251⟩,⟨Z3647,(R Z7646 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z551,(R (R Z5281 u107 107) u117 117),Z551,Z551⟩,⟨(R Z1496 u94 94),Z5974,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2541 121),(R Z6844 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4236⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z5416 u63 63) u127 127),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1761,Z6244,Z1761,Z1761⟩,⟨(R Z2876 u127 127),Z7211,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4839 u76 76),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5706 u63 63) u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2069 104),Z6504,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3382,(R Z7470 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z328 71),Z4994,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1235,Z1235⟩,⟨Z2279,(R Z6754 u28 28),Z2279,Z2279⟩,⟨Z3825,(R Z7696 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z644,(R (R (R Z5309 u63 63) u117 117) u127 127),Z644,Z644⟩,⟨Z1614,Z6014,Z1614,Z1614⟩,⟨Z2611,Z6870,Z2611,Z2611⟩,Z4308⟩,⟨⟨(R Z887 u20 20),Z5560,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1821,Z6300,Z1821,Z1821⟩,⟨(R u57 Z2947 57),(R Z7254 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4596 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4865 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),Z5745,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R Z6556 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3470,(R Z7520 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z366 71),(R Z5043 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u74 Z1322 74),(R (R Z5842 u63 63) u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R Z2342 u110 110),Z6778,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z4025 u76 76),(R (R Z7751 u28 28) u99 99),(R Z4025 u76 76),(R Z4025 u76 76)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5367,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1666 1),Z6060,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2671,(R Z6972 u28 28),Z2671,Z2671⟩,Z4416⟩,⟨⟨Z917,Z5609,Z917,Z917⟩,⟨Z1885,Z6354,Z1885,Z1885⟩,⟨(R u121 Z2963 121),(R Z7288 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4648 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1010 84),Z5664,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z1954 104),Z6420,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z3120 u128 128),Z7392,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z267,(R (R (R Z4897 u63 63) u76 76) u127 127),Z267,Z267⟩,⟨Z1177,Z5772,Z1177,Z1177⟩,⟨Z2200,(R Z6632 u99 99),Z2200,Z2200⟩,⟨Z3550,(R (R Z7595 u28 28) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u74 Z486 74),Z5241,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u84 Z1431 84),Z5866,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6823,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R Z4108 u117 117),(R Z7815 u116 116),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z780,Z5395,Z780,Z780⟩,⟨Z1746,(R Z6194 u28 28),Z1746,Z1746⟩,⟨Z2825,Z7177,Z2825,Z2825⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4775 u76 76) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1051,(R Z5694 u117 117),Z1051,Z1051⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6466 u99 99),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3326,(R (R Z7446 u28 28) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z305 7),Z4940,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1217,(R Z5794 u107 107),Z1217,Z1217⟩,⟨Z2255,Z6700,Z2255,Z2255⟩,⟨Z3663,Z7654,Z3663,Z3663⟩⟩,⟨⟨Z599,(R (R Z5291 u63 63) u127 127),Z599,Z599⟩,⟨Z1553,Z5982,Z1553,Z1553⟩,⟨(R Z2556 u117 117),Z6850,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R Z4249 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),Z5513,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1770,(R Z6256 u28 28),Z1770,Z1770⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7228 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4844 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R (R Z5716 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u104 Z2073 104),Z6520,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3388,Z7476,Z3388,Z3388⟩⟩,⟨⟨Z334,(R (R Z5011 u63 63) u127 127),Z334,Z334⟩,⟨(R u121 Z1268 121),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2289 u107 107),Z6758,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R Z3984 u76 76),(R (R Z7716 u99 99) u116 116),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨Z650,Z5334,Z650,Z650⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6024 u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2620,(R Z6879 u116 116),Z2620,Z2620⟩,Z4372⟩,⟨⟨Z897,(R (R Z5571 u63 63) u127 127),Z897,Z897⟩,⟨Z1828,(R Z6312 u28 28),Z1828,Z1828⟩,⟨(R u121 Z2951 121),Z7266,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4870 u76 76) u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1141 7),Z5750,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R Z6568 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3491,(R (R Z7529 u28 28) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5048,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u91 Z1373 91),Z5850,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2401,Z6787,Z2401,Z2401⟩,⟨(R (R Z4036 u76 76) u117 117),(R (R Z7757 u28 28) u116 116),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5373 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z6074 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2678,Z6986,Z2678,Z2678⟩,Z4432⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R (R (R Z5624 u63 63) u107 107) u127 127),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1899,(R Z6362 u28 28),Z1899,Z1899⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7314,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4658 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4732 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5673 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z1966 104),Z6428,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7405,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z271,(R Z4901 u76 76),Z271,Z271⟩,⟨Z1196,Z5777,Z1196,Z1196⟩,⟨Z2243,(R (R Z6646 u99 99) u116 116),Z2243,Z2243⟩,⟨Z3610,(R Z7612 u99 99),Z3610,Z3610⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R (R Z5257 u63 63) u127 127),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨Z1447,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1447,Z1447⟩,⟨Z2487,(R Z6832 u99 99),Z2487,Z2487⟩,⟨Z4192,(R (R Z7830 u99 99) u116 116),Z4192,Z4192⟩⟩,⟨⟨Z798,(R (R Z5402 u63 63) u127 127),Z798,Z798⟩,⟨Z1753,Z6212,Z1753,Z1753⟩,⟨Z2848,Z7182,Z2848,Z2848⟩,Z4502⟩⟩,⟨⟨⟨Z35,(R (R Z4790 u76 76) u107 107),Z35,Z35⟩,⟨(R Z1073 u117 117),(R Z5698 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 Z2057 104),Z6480,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3353,(R (R Z7451 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z316 7),(R Z4948 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1222,(R (R Z5798 u107 107) u117 117),Z1222,Z1222⟩,⟨Z2259,(R Z6710 u116 116),Z2259,Z2259⟩,⟨Z3729,Z7674,Z3729,Z3729⟩⟩,⟨⟨Z618,Z5298,Z618,Z618⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z5992 u28 28),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6860,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4272⟩,⟨⟨(R u65 Z847 65),Z5522,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1777,Z6270,Z1777,Z1777⟩,⟨(R u104 Z2914 104),Z7237,(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4580⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,(R Z5734 u117 117),Z1118,Z1118⟩,⟨(R u104 Z2077 104),Z6532,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3427,Z7487,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z339 7),(R Z5023 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5827 u63 63) u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6767,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R Z4002 u76 76),(R Z7737 u28 28),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),Z5350,(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1649,Z6040,Z1649,Z1649⟩,⟨(R Z2661 u116 116),Z6920,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4390⟩,⟨⟨(R u84 Z903 84),Z5578,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1838,(R Z6324 u99 99),Z1838,Z1838⟩,⟨(R u121 Z2955 121),(R Z7272 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1148 7),(R Z5755 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z6592,Z2136,Z2136⟩,⟨Z3503,(R Z7549 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u91 Z1388 91),Z5854,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2423,(R Z6799 u99 99),Z2423,Z2423⟩,⟨(R Z4042 u76 76),(R Z7765 u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5378 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R Z6094 u116 116),Z1712,Z1712⟩,⟨Z2731,(R Z6997 u28 28),Z2731,Z2731⟩,Z4452⟩,⟨⟨(R u91 (R u84 Z948 84) 91),Z5641,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R Z1920 u117 117),(R Z6374 u99 99),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3021 57),(R Z7343 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4680 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4743 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5678 u107 107),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z6444 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3317,Z7419,Z3317,Z3317⟩⟩,⟨⟨Z291,Z4925,Z291,Z291⟩,⟨(R Z1203 u20 20),(R (R Z5782 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2247,Z6660,Z2247,Z2247⟩,⟨Z3641,Z7622,Z3641,Z3641⟩⟩,⟨⟨(R Z514 u27 27),Z5269,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1485,Z5956,Z1485,Z1485⟩,⟨(R u57 Z2509 57),Z6838,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4208,Z7850,Z4208,Z4208⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z5411 u63 63) u127 127),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1757,(R Z6228 u116 116),Z1757,Z1757⟩,⟨(R (R Z2872 u117 117) u127 127),Z7196,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z4512 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4798 u63 63) u76 76) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z5702 u117 117),Z1077,Z1077⟩,⟨(R u104 Z2062 104),Z6492,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3372,Z7465,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z321 71),Z4983,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1226 84),(R (R Z5803 u107 107) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2264,(R Z6729 u116 116),Z2264,Z2264⟩,⟨Z3800,(R Z7691 u28 28),Z3800,Z3800⟩⟩,⟨⟨Z625,Z5305,Z625,Z625⟩,⟨(R u91 Z1584 91),(R Z6002 u99 99),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2605,(R Z6865 u99 99),Z2605,Z2605⟩,Z4292⟩,⟨⟨Z859,Z5544,Z859,Z859⟩,⟨Z1789,(R Z6288 u116 116),Z1789,Z1789⟩,⟨(R u57 Z2940 57),(R Z7249 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4861 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u94 94),Z5740,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2081 104),(R (R Z6544 u28 28) u99 99),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3445,(R Z7502 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z362 71),Z5037,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1288,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1288,Z1288⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6772 u99 99),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7744 u28 28),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨(R u74 Z679 74),Z5356,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R Z1657 u128 128),Z6052,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2665 u99 99),Z6953,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z4404⟩,⟨⟨Z908,(R (R Z5585 u63 63) u127 127),Z908,Z908⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z6342 u116 116),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u121 Z2959 121),Z7279,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4632⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4887 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5759 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R Z6602 u99 99),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3519,(R Z7578 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z424 65),Z5202,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1392 91),(R Z5858 u117 117),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2449 u79 79) u107 107),(R Z6808 u28 28),(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z4056,(R Z7776 u99 99),Z4056,Z4056⟩⟩,⟨⟨Z768,(R Z5383 u107 107),Z768,Z768⟩,⟨Z1729,Z6172,Z1729,Z1729⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7010,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4472⟩,⟨⟨(R u84 Z997 84),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1924,(R Z6394 u116 116),Z1924,Z1924⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7356 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4695 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4708 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1004 84),Z5661,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6410 u28 28),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7377 u99 99),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5767 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,(R Z6622 u116 116),Z2194,Z2194⟩,⟨Z3546,(R Z7591 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u74 Z483 74),(R Z5231 u117 117),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5863 u117 117),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2454,(R Z6816 u116 116),Z2454,Z2454⟩,⟨Z4092,(R (R Z7801 u99 99) u116 116),Z4092,Z4092⟩⟩,⟨⟨Z777,Z5390,Z777,Z777⟩,⟨Z1741,Z6186,Z1741,Z1741⟩,⟨(R u126 Z2816 126),Z7031,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4488⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,Z5691,Z1046,Z1046⟩,⟨(R u7 Z1997 7),(R Z6456 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3322,Z7438,Z3322,Z3322⟩⟩,⟨⟨Z297,(R Z4933 u117 117),Z297,Z297⟩,⟨Z1210,(R (R Z5788 u63 63) u127 127),Z1210,Z1210⟩,⟨Z2252,Z6672,Z2252,Z2252⟩,⟨Z3649,(R Z7648 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z553,(R Z5283 u107 107),Z553,Z553⟩,⟨(R Z1497 u94 94),Z5976,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 Z2542 121),(R Z6845 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4240 u117 117)⟩,⟨⟨Z811,(R (R Z5417 u63 63) u127 127),Z811,Z811⟩,⟨Z1762,Z6248,Z1762,Z1762⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7217 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4544⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4840 u76 76) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5707 u63 63) u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2070 104),(R Z6508 u99 99),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3384,(R (R Z7472 u99 99) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z329 71),(R Z4998 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R (R Z5812 u107 107) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2280,Z6755,Z2280,Z2280⟩,⟨Z3854,Z7699,Z3854,Z3854⟩⟩,⟨⟨(R Z646 u79 79),Z5310,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6016,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2612 u116 116),Z6871,(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R u84 Z891 84),(R Z5562 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1822,Z6304,Z1822,Z1822⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7255 u28 28) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z4866 u76 76),Z141,Z141⟩,⟨(R u7 Z1135 7),(R Z5747 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R Z6560 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3471,(R Z7522 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5045,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u74 Z1328 74),(R (R Z5846 u63 63) u127 127),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R Z2344 u110 110),(R Z6783 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z4026 u76 76),(R (R (R Z7752 u28 28) u99 99) u116 116),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩,⟨⟨(R u7 Z707 7),(R Z5369 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R Z6062 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2672,Z6976,Z2672,Z2672⟩,(R (R Z4418 u63 63) u127 127)⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5615,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1893,Z6356,Z1893,Z1893⟩,⟨(R u121 Z2964 121),Z7295,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4728 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1013 84),Z5665,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1957,(R Z6422 u99 99),Z1957,Z1957⟩,⟨(R Z3121 u116 116),(R Z7393 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z268,(R (R Z4898 u76 76) u117 117),Z268,Z268⟩,⟨Z1182,(R (R Z5773 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2206,(R Z6638 u99 99),Z2206,Z2206⟩,⟨Z3606,(R Z7596 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),Z5245,(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨Z1433,(R (R Z5867 u63 63) u127 127),Z1433,Z1433⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6825,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4112,(R (R Z7821 u99 99) u116 116),Z4112,Z4112⟩⟩,⟨⟨Z782,(R (R Z5396 u63 63) u127 127),Z782,Z782⟩,⟨Z1749,Z6202,Z1749,Z1749⟩,⟨Z2826,(R Z7178 u28 28),Z2826,Z2826⟩,Z4496⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4782 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,Z5695,Z1054,Z1054⟩,⟨(R u71 Z2018 71),(R Z6468 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3327,(R Z7447 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z306 7),Z4941,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1219 84),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2256,(R Z6702 u116 116),Z2256,Z2256⟩,⟨Z3668,Z7661,Z3668,Z3668⟩⟩,⟨⟨Z606,(R Z5294 u117 117),Z606,Z606⟩,⟨Z1556,Z5984,Z1556,Z1556⟩,⟨Z2560,(R Z6856 u99 99),Z2560,Z2560⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z5517 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,Z6260,Z1771,Z1771⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7231 u99 99),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,Z4562⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4845 u76 76) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1108,Z1108⟩,⟨(R u104 Z2074 104),Z6524,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3422,(R Z7477 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z335 7),Z5019,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6760,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R Z3988 u76 76),Z7719,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨(R Z651 u79 79),(R Z5336 u117 117),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1637,Z6026,Z1637,Z1637⟩,⟨Z2623,(R Z6881 u116 116),Z2623,Z2623⟩,Z4376⟩,⟨⟨Z899,Z5575,Z899,Z899⟩,⟨Z1832,Z6316,Z1832,Z1832⟩,⟨(R u121 Z2952 121),Z7269,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4612 u107 107)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4871 u76 76) u107 107),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1143 7),(R (R Z5751 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z6572,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3498,(R Z7530 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z387,(R (R Z5050 u63 63) u127 127),Z387,Z387⟩,⟨(R u91 Z1378 91),(R (R Z5851 u63 63) u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2402,Z6789,Z2402,Z2402⟩,⟨(R Z4037 u76 76),(R Z7758 u28 28),(R Z4037 u76 76),(R Z4037 u76 76)⟩⟩,⟨⟨(R u7 Z716 7),Z5374,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z6076 u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,(R Z6990 u116 116),Z2680,Z2680⟩,Z4437⟩,⟨⟨(R Z943 u27 27),(R (R Z5631 u63 63) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1902,(R Z6364 u28 28),Z1902,Z1902⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4735 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5674 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1969,Z6434,Z1969,Z1969⟩,⟨(R u126 Z3197 126),Z7410,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z287,(R (R (R Z4902 u63 63) u76 76) u127 127),Z287,Z287⟩,⟨Z1197,(R (R Z5778 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2244,(R (R Z6648 u99 99) u116 116),Z2244,Z2244⟩,⟨Z3611,(R (R Z7616 u99 99) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u74 Z491 74),(R Z5264 u117 117),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1459,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1459,Z1459⟩,⟨(R u104 Z2489 104),Z6833,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z4197,(R (R Z7832 u99 99) u116 116),Z4197,Z4197⟩⟩,⟨⟨Z799,(R Z5404 u117 117),Z799,Z799⟩,⟨Z1754,Z6218,Z1754,Z1754⟩,⟨(R Z2850 u63 63),Z7184,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4504⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4792 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u117 117),Z5699,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 Z2058 104),Z6484,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3355,(R Z7452 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z317 7),Z4950,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1223,(R Z5800 u107 107),Z1223,Z1223⟩,⟨Z2260,(R Z6712 u116 116),Z2260,Z2260⟩,⟨Z3754,Z7675,Z3754,Z3754⟩⟩,⟨⟨Z620,(R Z5299 u117 117),Z620,Z620⟩,⟨(R (R Z1579 u27 27) u63 63),Z5996,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6861 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4284⟩,⟨⟨(R u65 Z849 65),Z5525,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,Z6272,Z1782,Z1782⟩,⟨(R u104 Z2920 104),(R Z7241 u99 99),(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4582⟩⟩,⟨⟨⟨Z88,(R (R (R Z4858 u63 63) u76 76) u127 127),Z88,Z88⟩,⟨Z1121,(R (R Z5737 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u104 Z2078 104),(R Z6536 u28 28),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3428,(R Z7488 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5025 u107 107) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5828 u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2294 u76 76),Z6768,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z4004 u76 76),(R (R Z7739 u28 28) u116 116),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5351 u63 63) u127 127),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6044,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6926,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z4392⟩,⟨⟨(R u84 Z904 84),(R (R Z5580 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1855 104),Z6326,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2956 121),(R Z7274 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4620 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4882 u63 63) u76 76) u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1149 7),(R Z5756 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6594 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3505,(R Z7555 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5054,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u91 Z1389 91),Z5855,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2425 u63 63),Z6800,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨(R Z4044 u76 76),(R (R Z7766 u28 28) u116 116),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨(R u7 Z723 7),Z5380,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1723,(R Z6096 u116 116),Z1723,Z1723⟩,⟨Z2735,(R (R Z6999 u28 28) u116 116),Z2735,Z2735⟩,(R Z4456 u117 117)⟩,⟨⟨(R u84 Z950 84),(R Z5643 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1921 u117 117),Z6378,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3032 57),Z7347,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4745 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6446,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3318,(R Z7421 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z293,Z4926,Z293,Z293⟩,⟨(R Z1205 u20 20),(R Z5784 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2248,Z6664,Z2248,Z2248⟩,⟨Z3642,(R Z7633 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z515,Z5275,Z515,Z515⟩,⟨Z1487,Z5964,Z1487,Z1487⟩,⟨(R u57 Z2512 57),(R Z6840 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4216,(R Z7851 u116 116),Z4216,Z4216⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z5413 u117 117),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1758,Z6232,Z1758,Z1758⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7200 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4524⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4830 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,(R Z5703 u117 117),Z1079,Z1079⟩,⟨(R u104 Z2064 104),(R Z6494 u28 28),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3373,(R Z7466 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z322 71),Z4986,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1227 84),(R Z5805 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2266,Z6748,Z2266,Z2266⟩,⟨Z3821,(R Z7693 u28 28),Z3821,Z3821⟩⟩,⟨⟨Z631,(R (R Z5306 u63 63) u127 127),Z631,Z631⟩,⟨(R u91 Z1590 91),(R Z6004 u99 99),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2607 u116 116),(R Z6866 u99 99),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4296⟩,⟨⟨Z864,(R Z5552 u107 107),Z864,Z864⟩,⟨Z1791,Z6292,Z1791,Z1791⟩,⟨(R u57 Z2941 57),(R (R Z7250 u28 28) u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4862 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1127 u94 94),Z5741,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z2082 104),(R Z6546 u28 28),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3446,Z7506,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z363 71),(R Z5038 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5836 u63 63) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6773,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨(R Z4020 u76 76),(R (R Z7746 u28 28) u116 116),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨Z680,Z5361,Z680,Z680⟩,⟨(R (R Z1658 u94 94) u128 128),Z6054,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2667,(R Z6957 u116 116),Z2667,Z2667⟩,(R Z4407 u117 117)⟩,⟨⟨Z909,(R (R Z5586 u63 63) u127 127),Z909,Z909⟩,⟨Z1871,(R Z6344 u116 116),Z1871,Z1871⟩,⟨(R u121 Z2960 121),Z7280,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u74 Z2166 74),(R Z6604 u99 99),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3521,Z7582,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z428 65),(R Z5204 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1393 91),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6810,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z4060,(R Z7785 u116 116),Z4060,Z4060⟩⟩,⟨⟨Z770,(R Z5384 u107 107),Z770,Z770⟩,⟨Z1734,Z6176,Z1734,Z1734⟩,⟨(R u126 Z2809 126),(R Z7016 u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4474⟩,⟨⟨(R u84 Z998 84),Z5650,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1931,(R Z6396 u116 116),Z1931,Z1931⟩,⟨Z3071,(R Z7358 u28 28),Z3071,Z3071⟩,(R Z4696 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4712 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1007 84),(R (R Z5662 u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z1951 104),(R Z6412 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7381 u99 99) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z247,(R Z4895 u76 76),Z247,Z247⟩,⟨(R u71 Z1174 71),Z5768,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,(R Z6624 u116 116),Z2196,Z2196⟩,⟨Z3547,(R Z7593 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u74 Z484 74),Z5233,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u91 Z1427 91),(R Z5864 u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2461,Z6818,Z2461,Z2461⟩,⟨Z4100,(R Z7806 u116 116),Z4100,Z4100⟩⟩,⟨⟨Z778,Z5391,Z778,Z778⟩,⟨Z1743,Z6188,Z1743,Z1743⟩,⟨(R u126 Z2818 126),(R Z7034 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4772 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1047,(R (R Z5692 u63 63) u127 127),Z1047,Z1047⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6460,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3324,Z7440,Z3324,Z3324⟩⟩,⟨⟨Z298,Z4935,Z298,Z298⟩,⟨(R u84 Z1213 84),(R Z5789 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2253,(R Z6694 u116 116),Z2253,Z2253⟩,⟨Z3651,(R (R Z7650 u28 28) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z555,(R (R (R Z5284 u63 63) u107 107) u127 127),Z555,Z555⟩,⟨(R Z1498 u94 94),Z5978,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2547 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4244⟩,⟨⟨(R u1 Z814 1),Z5509,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,Z6252,Z1763,Z1763⟩,⟨Z2878,Z7221,Z2878,Z2878⟩,(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4842 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5712,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2071 104),Z6510,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3385,(R Z7473 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z332 71),Z5006,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1253 57),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2282,Z6756,Z2282,Z2282⟩,⟨Z3866,Z7706,Z3866,Z3866⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z5311 u63 63) u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6020,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2613,Z6873,Z2613,Z2613⟩,(R (R Z4312 u63 63) u127 127)⟩,⟨⟨(R u84 Z892 84),(R (R Z5565 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1826,Z6308,Z1826,Z1826⟩,⟨(R u121 Z2949 121),Z7259,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4867 u63 63) u76 76) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1137 7),(R Z5748 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3472,(R Z7525 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5046 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1336 u94 94),(R Z5848 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2345 u110 110),Z6785,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z4028 u76 76),(R (R Z7753 u28 28) u99 99),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩,⟨⟨(R u7 Z710 7),Z5371,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R Z6064 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2674,(R Z6980 u116 116),Z2674,Z2674⟩,(R (R Z4420 u63 63) u127 127)⟩,⟨⟨(R Z940 u20 20),(R (R Z5616 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1894,Z6358,Z1894,Z1894⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7301,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4730 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1017 84),Z5670,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1962 104),(R Z6424 u99 99),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7395 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z269,(R (R Z4899 u76 76) u117 117),Z269,Z269⟩,⟨Z1184,Z5774,Z1184,Z1184⟩,⟨Z2207,(R Z6640 u99 99),Z2207,Z2207⟩,⟨Z3608,Z7599,Z3608,Z3608⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z5246 u63 63) u127 127),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u84 Z1435 84),(R (R Z5868 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z6827 u116 116),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4114,(R Z7827 u99 99),Z4114,Z4114⟩⟩,⟨⟨Z783,(R Z5399 u117 117),Z783,Z783⟩,⟨Z1750,(R Z6208 u99 99),Z1750,Z1750⟩,⟨Z2828,Z7179,Z2828,Z2828⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1070,Z5696,Z1070,Z1070⟩,⟨(R u71 Z2019 71),Z6470,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3351,(R Z7449 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z314 7),Z4945,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1220 84),(R Z5796 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2257,(R Z6704 u116 116),Z2257,Z2257⟩,⟨Z3725,(R Z7667 u99 99),Z3725,Z3725⟩⟩,⟨⟨Z609,Z5296,Z609,Z609⟩,⟨(R Z1574 u27 27),Z5988,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2576,Z6857,Z2576,Z2576⟩,Z4264⟩,⟨⟨(R u65 Z843 65),Z5519,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,Z6264,Z1773,Z1773⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z7232,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,Z4568⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4846 u76 76),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1112,Z5730,Z1112,Z1112⟩,⟨(R u104 Z2075 104),(R Z6526 u116 116),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3424,(R Z7484 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5020 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),Z5821,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6761,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R Z3996 u76 76),(R Z7721 u116 116),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨Z652,Z5338,Z652,Z652⟩,⟨Z1638,Z6028,Z1638,Z1638⟩,⟨Z2632,Z6911,Z2632,Z2632⟩,Z4380⟩,⟨⟨(R u84 Z901 84),(R (R Z5576 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1833,Z6320,Z1833,Z1833⟩,⟨(R u121 Z2953 121),(R Z7270 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4873 u76 76) u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1145 7),(R (R Z5752 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R Z6576 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3500,Z7533,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z398 1),(R Z5051 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1384 91),(R (R Z5852 u63 63) u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2403,(R Z6791 u116 116),Z2403,Z2403⟩,⟨(R Z4038 u76 76),(R Z7763 u28 28),(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩,⟨⟨(R u7 Z719 7),Z5375,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z6080,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2683,(R Z6993 u28 28),Z2683,Z2683⟩,Z4440⟩,⟨⟨(R u91 (R u84 Z945 84) 91),Z5636,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1908,Z6368,Z1908,Z1908⟩,⟨Z3018,Z7326,Z3018,Z3018⟩,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4737 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5675 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1975 u110 110),Z6440,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3204 126),(R Z7413 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z288,(R (R (R Z4903 u63 63) u76 76) u127 127),Z288,Z288⟩,⟨Z1198,Z5780,Z1198,Z1198⟩,⟨Z2245,(R Z6650 u99 99),Z2245,Z2245⟩,⟨Z3613,Z7619,Z3613,Z3613⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),(R (R Z5267 u63 63) u127 127),(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨Z1461,(R (R Z5872 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u104 Z2498 104),Z6835,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z4200,Z7837,Z4200,Z4200⟩⟩,⟨⟨Z800,(R (R Z5407 u63 63) u127 127),Z800,Z800⟩,⟨Z1755,Z6224,Z1755,Z1755⟩,⟨Z2857,(R Z7186 u116 116),Z2857,Z2857⟩,Z4506⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4796 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1075 u117 117),Z5700,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 Z2059 104),(R Z6486 u116 116),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3357,Z7455,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z318 71),Z4971,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1224,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1224,Z1224⟩,⟨Z2261,(R Z6724 u99 99),Z2261,Z2261⟩,⟨Z3756,(R Z7676 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z621,Z5301,Z621,Z621⟩,⟨(R u91 Z1580 91),Z5998,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6862,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4288⟩,⟨⟨(R u65 Z854 65),Z5530,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,Z6280,Z1787,Z1787⟩,⟨(R (R Z2926 u116 116) u128 128),Z7242,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4585 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4859 u76 76) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1123 u94 94),Z5738,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2079 104),(R Z6538 u28 28),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3441,(R Z7491 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z342 7),(R Z5027 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),Z5829,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z6769 u28 28),Z2295,Z2295⟩,⟨(R Z4008 u76 76),(R (R Z7741 u28 28) u99 99),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z5353,(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6046,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6934,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z4396⟩,⟨⟨(R u84 Z905 84),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 Z1857 104),Z6328,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2957 121),(R Z7275 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4622⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4883 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5757 u107 107) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R Z6596 u116 116),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3506,(R Z7568 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z5056 u63 63) u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u91 Z1390 91),(R (R Z5856 u63 63) u127 127),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2427 u63 63),(R Z6804 u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨(R (R (R Z4046 u63 63) u76 76) u127 127),(R Z7767 u28 28),(R (R (R Z4046 u63 63) u76 76) u127 127),(R (R (R Z4046 u63 63) u76 76) u127 127)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5381 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,Z6100,Z1724,Z1724⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7000 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4457⟩,⟨⟨(R u91 (R u84 Z952 84) 91),(R (R Z5646 u63 63) u127 127),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R Z1922 u117 117),Z6380,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z3046 121),(R Z7353 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4746 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1034,Z5680,Z1034,Z1034⟩,⟨(R u7 Z1993 7),Z6448,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3319,Z7422,Z3319,Z3319⟩⟩,⟨⟨Z294,Z4927,Z294,Z294⟩,⟨Z1206,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1206,Z1206⟩,⟨Z2249,(R Z6666 u116 116),Z2249,Z2249⟩,⟨Z3644,Z7637,Z3644,Z3644⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z5276 u63 63) u127 127),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1490,Z5968,Z1490,Z1490⟩,⟨(R u57 Z2518 57),(R (R Z6841 u28 28) u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4224,(R Z7852 u116 116),Z4224,Z4224⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R (R Z5414 u63 63) u117 117) u127 127),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1759,Z6236,Z1759,Z1759⟩,⟨(R Z2874 u117 117),(R Z7205 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4526⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4836 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1082,Z1082⟩,⟨(R u104 Z2067 104),(R Z6496 u28 28),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3375,Z7467,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z325 71),Z4989,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1228,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1228,Z1228⟩,⟨Z2267,Z6751,Z2267,Z2267⟩,⟨Z3823,(R Z7694 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z632,(R Z5307 u117 117),Z632,Z632⟩,⟨(R (R Z1603 u79 79) u127 127),Z6006,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R Z2608 u116 116),(R (R Z6867 u99 99) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4302⟩,⟨⟨Z882,(R Z5557 u107 107),Z882,Z882⟩,⟨Z1818,Z6296,Z1818,Z1818⟩,⟨(R u57 Z2945 57),(R Z7251 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4863 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z5742 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,(R Z6548 u28 28),Z2083,Z2083⟩,⟨Z3447,(R Z7510 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5040,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R Z5837 u63 63) u127 127),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6775,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨(R Z4022 u76 76),(R (R Z7748 u28 28) u99 99),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z5362 u63 63) u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1659,Z6056,Z1659,Z1659⟩,⟨Z2668,(R Z6961 u28 28),Z2668,Z2668⟩,(R Z4408 u117 117)⟩,⟨⟨Z910,(R (R Z5597 u63 63) u127 127),Z910,Z910⟩,⟨Z1876,Z6348,Z1876,Z1876⟩,⟨(R u121 Z2961 121),(R Z7281 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4640⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4889 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),Z5761,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u74 Z2171 74),Z6606,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3522,(R Z7588 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u74 Z472 74),Z5206,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u91 Z1421 91),Z5860,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6811 u99 99),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z4068,(R Z7797 u99 99),Z4068,Z4068⟩⟩,⟨⟨Z771,(R Z5387 u107 107),Z771,Z771⟩,⟨Z1735,Z6178,Z1735,Z1735⟩,⟨(R u126 Z2812 126),(R (R Z7020 u99 99) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4476⟩,⟨⟨(R u84 Z999 84),(R (R Z5651 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6400,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7360 u28 28) u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,Z4698⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1008 84),(R Z5663 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z1953 104),Z6416,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7386 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z265,(R Z4896 u76 76),Z265,Z265⟩,⟨(R u71 Z1175 71),Z5769,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2198,Z6628,Z2198,Z2198⟩,⟨Z3548,(R Z7594 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u74 Z485 74),(R (R Z5234 u63 63) u127 127),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6822 u99 99),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4104,(R Z7813 u116 116),Z4104,Z4104⟩⟩,⟨⟨Z779,(R Z5393 u117 117),Z779,Z779⟩,⟨Z1744,Z6192,Z1744,Z1744⟩,⟨(R Z2821 u117 117),Z7176,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4774 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,Z5693,Z1049,Z1049⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6464,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3325,(R Z7445 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4936 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1215 84),(R Z5793 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2254,Z6698,Z2254,Z2254⟩,⟨Z3661,(R Z7651 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z564,Z5286,Z564,Z564⟩,⟨Z1499,Z5980,Z1499,Z1499⟩,⟨(R u121 Z2548 121),(R Z6847 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4248⟩,⟨⟨(R u1 Z817 1),Z5510,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,(R Z6254 u28 28),Z1764,Z1764⟩,⟨Z2885,Z7223,Z2885,Z2885⟩,(R (R Z4552 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4843 u76 76),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1103,Z5715,Z1103,Z1103⟩,⟨(R u104 Z2072 104),Z6512,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3386,Z7475,Z3386,Z3386⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5008 u117 117),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5814 u107 107),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2285,(R Z6757 u99 99),Z2285,Z2285⟩,⟨Z3868,(R Z7712 u99 99),Z3868,Z3868⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z5312 u63 63) u127 127),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6022 u116 116),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2619,Z6878,Z2619,Z2619⟩,Z4369⟩,⟨⟨(R u84 Z894 84),Z5570,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1827,(R Z6310 u28 28),Z1827,Z1827⟩,⟨(R u121 Z2950 121),(R Z7265 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨Z163,(R (R Z4869 u76 76) u107 107),Z163,Z163⟩,⟨(R u7 Z1139 7),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z6566 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3473,(R Z7527 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5047 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u91 Z1372 91),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2346 u110 110),(R Z6786 u99 99),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z4030 u76 76),(R Z7755 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5372 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z6068,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2677,(R Z6982 u28 28),Z2677,Z2677⟩,Z4428⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R Z5623 u107 107),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1897,Z6360,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7310 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4731 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5671 u63 63) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1963 104),Z6426,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7401 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z270,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z270,Z270⟩,⟨Z1186,Z5776,Z1186,Z1186⟩,⟨Z2242,(R Z6644 u99 99),Z2242,Z2242⟩,⟨Z3609,Z7606,Z3609,Z3609⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),Z5256,(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R u84 Z1438 84),(R Z5869 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u104 Z2485 104),Z6828,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨(R (R Z4120 u63 63) u127 127),(R (R Z7828 u99 99) u116 116),(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨Z784,Z5401,Z784,Z784⟩,⟨Z1752,Z6210,Z1752,Z1752⟩,⟨Z2831,(R Z7181 u99 99),Z2831,Z2831⟩,(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4787 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),(R (R Z5697 u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2023 71),Z6472,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3352,(R Z7450 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z315 7),Z4946,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1221 84),(R Z5797 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2258,Z6708,Z2258,Z2258⟩,⟨Z3727,(R Z7672 u99 99),Z3727,Z3727⟩⟩,⟨⟨Z615,(R (R Z5297 u63 63) u127 127),Z615,Z615⟩,⟨(R Z1577 u63 63),(R Z5990 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6859,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4268⟩,⟨⟨(R u65 Z845 65),(R (R Z5520 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1776,(R Z6268 u99 99),Z1776,Z1776⟩,⟨(R u104 Z2907 104),Z7234,(R u104 Z2907 104),(R u104 Z2907 104)⟩,Z4578⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4847 u76 76),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1114,(R (R Z5731 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u104 Z2076 104),(R Z6528 u116 116),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3425,(R Z7486 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z337 7),(R Z5022 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5822 u63 63) u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6762 u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R Z4000 u76 76),(R Z7735 u28 28),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩,⟨⟨Z654,Z5340,Z654,Z654⟩,⟨Z1640,Z6034,Z1640,Z1640⟩,⟨(R (R Z2660 u99 99) u116 116),Z6917,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,(R Z4388 u107 107)⟩,⟨⟨(R u84 Z902 84),(R Z5577 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1834,(R Z6322 u99 99),Z1834,Z1834⟩,⟨(R u121 Z2954 121),Z7271,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4874 u76 76) u107 107),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1146 7),(R Z5754 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2131 u107 107),Z6580,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3501,(R Z7546 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z405 1),(R Z5052 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u91 Z1385 91),(R Z5853 u117 117),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2412,(R Z6796 u28 28),Z2412,Z2412⟩,⟨(R Z4040 u76 76),(R (R Z7764 u28 28) u116 116),(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩,⟨⟨(R u7 Z720 7),Z5376,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1706 u99 99),Z6092,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2690 u20 20),(R Z6995 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z4448⟩,⟨⟨(R u84 Z947 84),(R (R Z5637 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1919,Z6370,Z1919,Z1919⟩,⟨(R u57 Z3020 57),Z7337,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4739 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5676 u107 107) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1977,(R Z6442 u116 116),Z1977,Z1977⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z7417,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z290,Z4921,Z290,Z290⟩,⟨Z1202,Z5781,Z1202,Z1202⟩,⟨Z2246,(R Z6652 u99 99),Z2246,Z2246⟩,⟨Z3633,Z7620,Z3633,Z3633⟩⟩,⟨⟨Z493,(R Z5268 u107 107),Z493,Z493⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5954,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6837 u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z4204,(R Z7849 u116 116),Z4204,Z4204⟩⟩,⟨⟨Z804,Z5410,Z804,Z804⟩,⟨Z1756,(R Z6226 u116 116),Z1756,Z1756⟩,⟨Z2858,(R Z7192 u28 28),Z2858,Z2858⟩,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4797 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R (R Z5701 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u104 Z2061 104),(R Z6488 u116 116),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3359,(R Z7461 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z319 71),Z4979,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1225 84),(R Z5802 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2262,Z6725,Z2262,Z2262⟩,⟨Z3795,Z7682,Z3795,Z3795⟩⟩,⟨⟨Z623,(R (R Z5302 u63 63) u127 127),Z623,Z623⟩,⟨Z1581,Z6000,Z1581,Z1581⟩,⟨Z2596,(R Z6863 u99 99),Z2596,Z2596⟩,Z4290⟩,⟨⟨(R u65 Z856 65),(R (R Z5531 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z6284,Z1788,Z1788⟩,⟨(R u57 Z2939 57),Z7244,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4860 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5739 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z2080 104),(R (R Z6542 u28 28) u99 99),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3443,Z7495,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5035 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R (R Z5831 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,Z6770,Z2310,Z2310⟩,⟨(R Z4010 u76 76),(R Z7742 u28 28),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R Z5354 u107 107),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6048,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6940,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z4400⟩,⟨⟨(R u84 Z906 84),Z5584,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1862 104),Z6340,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2958 121),(R (R Z7276 u99 99) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4628⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4884 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5758 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z6600,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3517,Z7572,Z3517,Z3517⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5197,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u91 Z1391 91),(R Z5857 u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2429,Z6807,Z2429,Z2429⟩,⟨(R (R (R Z4048 u63 63) u76 76) u127 127),(R (R Z7768 u28 28) u116 116),(R (R (R Z4048 u63 63) u76 76) u127 127),(R (R (R Z4048 u63 63) u76 76) u127 127)⟩⟩,⟨⟨Z758,(R Z5382 u107 107),Z758,Z758⟩,⟨Z1726,Z6170,Z1726,Z1726⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7003,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R u91 Z958 91),(R Z5647 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1923 u117 117),Z6392,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7354 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R (R Z4692 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4748 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,Z5684,Z1038,Z1038⟩,⟨(R u7 Z1995 7),Z6450,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3320,Z7428,Z3320,Z3320⟩⟩,⟨⟨Z295,Z4930,Z295,Z295⟩,⟨(R Z1207 u20 20),Z5786,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2250,(R Z6668 u116 116),Z2250,Z2250⟩,⟨Z3645,(R Z7641 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z5280 u107 107),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R Z1495 u94 94),Z5972,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2535 121),(R Z6842 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4228⟩,⟨⟨(R Z808 u79 79),Z5415,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1760,Z6240,Z1760,Z1760⟩,⟨(R (R Z2875 u117 117) u127 127),Z7209,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4536⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,Z5705,Z1088,Z1088⟩,⟨(R u104 Z2068 104),Z6500,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3378,(R Z7468 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4990 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1232,(R Z5809 u107 107),Z1232,Z1232⟩,⟨Z2268,Z6753,Z2268,Z2268⟩,⟨Z3824,(R (R Z7695 u28 28) u116 116),Z3824,Z3824⟩⟩,⟨⟨Z635,(R Z5308 u117 117),Z635,Z635⟩,⟨Z1606,Z6008,Z1606,Z1606⟩,⟨(R Z2610 u116 116),(R Z6868 u99 99),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4304⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5558 u63 63) u107 107) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1820,Z6298,Z1820,Z1820⟩,⟨(R u57 Z2946 57),(R Z7253 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4864 u76 76) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,Z5744,Z1129,Z1129⟩,⟨(R u57 Z2086 57),(R Z6554 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3469,Z7516,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5041 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),Z5841,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2336,(R Z6777 u116 116),Z2336,Z2336⟩,⟨(R Z4024 u76 76),(R (R Z7750 u28 28) u99 99),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨(R u74 Z689 74),Z5366,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u1 Z1663 1),Z6058,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,Z6965,Z2669,Z2669⟩,Z4412⟩,⟨⟨Z915,(R (R Z5607 u63 63) u127 127),Z915,Z915⟩,⟨Z1879,Z6352,Z1879,Z1879⟩,⟨(R u121 Z2962 121),Z7287,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4891 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),Z5763,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u74 Z2177 74),Z6614,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3524,(R Z7589 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u74 Z473 74),Z5222,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R (R Z5861 u63 63) u127 127),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z6812,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,⟨Z4076,(R Z7799 u99 99),Z4076,Z4076⟩⟩,⟨⟨Z774,(R Z5388 u107 107),Z774,Z774⟩,⟨Z1736,Z6182,Z1736,Z1736⟩,⟨(R u126 Z2813 126),Z7023,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4480 u107 107)⟩,⟨⟨(R u84 Z1001 84),(R (R Z5652 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6404,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7364,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,(R (R Z4706 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28843 ok28843)
