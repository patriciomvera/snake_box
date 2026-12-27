import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s13463 : Store4 := (node (node (node (node (node (lf 155653) (lf 13624729795) (lf 3244351) (lf 1130512368456482842)) (node (lf 99516339626131) (lf 14966972619) (lf 94568469331996) (lf 127552476135432)) (node (lf 3557105701) (lf 15101305037) (lf 136355548954736) (lf 882795692287361060)) (node (lf 1974445) (lf 2056403) (lf 8855401024664405458996) (lf 1974445))) (node (node (lf 2483134469) (lf 1630279) (lf 3424599) (lf 137999850012710)) (node (lf 117658348609682) (lf 1744981) (lf 136350717116456) (lf 5534689831825006821388)) (node (lf 100067236446375) (lf 1008928926440472734) (lf 7822239228152575868956) (lf 15569911870)) (node (lf 3557187621) (lf 136905708437720) (lf 8855392030659290234956) (lf 3557187621))) (node (node (lf 11275411588) (lf 5973254153) (lf 3408231) (lf 138003608223806)) (node (lf 10537312397) (lf 52232775721031) (lf 131953475846196) (lf 1044942875085275148)) (node (lf 1400875) (lf 196819963920422) (lf 100066832859176) (lf 127558247759952)) (node (lf 100617260679318) (lf 3416479) (lf 1130525561388253192) (lf 100617260679318))) (node (node (lf 5435957257) (lf 1062970472097464516) (lf 3449251) (lf 7231754255613330292744)) (node (lf 1302685) (lf 8120901719) (lf 131955086458956) (lf 972859988790198294)) (node (lf 15906218125) (lf 202317723713616) (lf 7896161321232462676012) (lf 15906218125)) (node (lf 137451504287914) (lf 3227927) (lf 1130488178797658132) (lf 137451504287914)))) (node (node (node (lf 1204357) (lf 1613893) (lf 3408201) (lf 138004279803930)) (node (lf 117110136283269) (lf 16040845519) (lf 117658213859356) (lf 7969876220142187741192)) (node (lf 99517413531813) (lf 14832738461) (lf 6715389547731715719196) (lf 1044953871812329508)) (node (lf 3959857203) (lf 1728691) (lf 102266795671606) (lf 3959857203))) (node (node (lf 13221568645) (lf 13826056386) (lf 3318163) (lf 138000118300714)) (node (lf 1946378259) (lf 119311307530437) (lf 116559775957036) (lf 7453151215494289850380)) (node (lf 22542605918217) (lf 193520556769360) (lf 8855256896282189807644) (lf 8191246189211708604484)) (node (lf 3557072917) (lf 3113020) (lf 131956428636256) (lf 3557072917))) (node (node (lf 9887797121270329483268) (lf 1663051) (lf 3375473) (lf 138001997496390)) (node (lf 2080595991) (lf 119311441748119) (lf 116560447045686) (lf 7969732111551181389844)) (node (lf 837765199746654370) (lf 16644907176) (lf 6715425585324827770924) (lf 837765199746654370)) (node (lf 135252212498582) (lf 3211529) (lf 1130484879725854732) (lf 135252212498582))) (node (node (lf 10134659219) (lf 8707854107422429315212) (lf 3219847) (lf 1044917586049024008)) (node (lf 1335331) (lf 123709622509781) (lf 1736788) (lf 882787995705966614)) (node (lf 4228243495) (lf 16175177961) (lf 9150593961442522431532) (lf 4228243495)) (node (lf 4094124077) (lf 3293467) (lf 1130494776001740822) (lf 4094124077)))) (node (node (node (lf 1597587) (lf 5704884293) (lf 3490125) (lf 1130512369127571492)) (node (lf 954862087519248516) (lf 62128917192781) (lf 94569274638376) (lf 7969885227341442498568)) (node (lf 774711505958748292) (lf 794719) (lf 8855211860285916020764) (lf 7305793449980110340134)) (node (lf 12550840499) (lf 2007221) (lf 7896161326730020814902) (lf 12550840499))) (node (node (lf 13221666949) (lf 5436399685) (lf 3514795) (lf 138000118448170)) (node (lf 102265185861787) (lf 119311307415701) (lf 131952938975276) (lf 1044916486805815308)) (node (lf 11342766217) (lf 2916420) (lf 6715389554328785485864) (lf 127556502814788)) (node (lf 134152566751380) (lf 137455329968348) (lf 1130494775062216712) (lf 134152566751380))) (node (node (lf 112161730035853) (lf 13691871426) (lf 3482023) (lf 1130525565817438282)) (node (lf 6375596055) (lf 122609976533143) (lf 131953610063926) (lf 909808493958610964)) (node (lf 102266259726498) (lf 16175177901) (lf 8264952087519248678956) (lf 102266259726498)) (node (lf 8120623145) (lf 3244301) (lf 1130494775330652172) (lf 8120623145))) (node (node (lf 10403111059) (lf 7449747535) (lf 3441021) (lf 738665111048454152)) (node (lf 11476967587) (lf 123159866687700) (lf 1753174) (lf 127553415806998)) (node (lf 1433767) (lf 2023669) (lf 7896026217641687826484) (lf 1433767)) (node (lf 4094009373) (lf 3309863) (lf 1130514567211335702) (lf 4094009373)))) (node (node (node (lf 872488965) (lf 954875284410613892) (lf 3490133) (lf 1130534359360454692)) (node (lf 1252047979033116695) (lf 712787) (lf 117659019165736) (lf 972852292208951304)) (node (lf 10846928735012546469922) (lf 123710025162911) (lf 7822230220953321111580) (lf 1044953871946547238)) (node (lf 12282388643) (lf 2039929) (lf 112162668904506) (lf 12282388643))) (node (node (lf 11275411588) (lf 5436399625) (lf 3457381) (lf 138001997414462)) (node (lf 15944730714125) (lf 9002984002601856041108) (lf 116560312827956) (lf 675616915288408076)) (node (lf 15637749925) (lf 7449665575) (lf 6862999535715749363752) (lf 999907975236288582)) (node (lf 4228309031) (lf 25636356158) (lf 1130512367248523272) (lf 4228309031))) (node (node (lf 1695919) (lf 44535388921869) (lf 3473779) (lf 16846225488)) (node (lf 1826975) (lf 9076798001593970114710) (lf 116561923440716) (lf 738672806421889046)) (node (lf 11611234469) (lf 16108085422) (lf 7822257251347178405932) (lf 11611234469)) (node (lf 34638576050203) (lf 3260687) (lf 1130514566540247052) (lf 34638576050203))) (node (node (lf 1220629) (lf 6375989319) (lf 3383707) (lf 7305658325498614562824)) (node (lf 12013854883) (lf 6375956507) (lf 131956428636256) (lf 1044953871141240858)) (node (lf 1433769) (lf 2023651) (lf 8264979113515059462196) (lf 1433769)) (node (lf 13356277955) (lf 3277113) (lf 1130493676758532122) (lf 13356277955))))) (node (node (node (node (lf 286725) (lf 14161600707) (lf 3277119) (lf 1130514567479771162)) (node (lf 117110136283283) (lf 16040714443) (lf 98966515908636) (lf 7305793433487435923464)) (node (lf 3557138469) (lf 15101304989) (lf 6715371533333206204444) (lf 891802891542118436)) (node (lf 1974441) (lf 2056371) (lf 9150593965840568942644) (lf 1974441))) (node (node (lf 9463472261) (lf 712775) (lf 3490135) (lf 1130525563401519142)) (node (lf 117659959222418) (lf 1531272257522516036) (lf 98967589650476) (lf 6124985642184786214924)) (node (lf 100067236438178) (lf 122609909481630) (lf 7896026204447548293148) (lf 127557845057598)) (node (lf 3557187605) (lf 1121531563521933528) (lf 8855401042256591503444) (lf 3557187605))) (node (node (lf 1155085) (lf 5973352457) (lf 3424615) (lf 16846225470)) (node (lf 14832345237) (lf 52232641372183) (lf 136351522422836) (lf 891789697402585100)) (node (lf 32438747504683) (lf 136905372803241) (lf 102265856147496) (lf 32438747504683)) (node (lf 135252212596902) (lf 3482023) (lf 138004279656456) (lf 135252212596902))) (node (node (lf 1204243) (lf 990904631520952460) (lf 3473785) (lf 7453115184498247565320)) (node (lf 1843359) (lf 6510288981) (lf 136353133035596) (lf 999881586957074454)) (node (lf 3154468903) (lf 24696987758) (lf 116559775957036) (lf 3154468903)) (node (lf 137451504287898) (lf 3277079) (lf 1130496974890811412) (lf 137451504287898)))) (node (node (node (lf 1335429) (lf 5704884293) (lf 3424585) (lf 1130534358689366042)) (node (lf 810733704834072708) (lf 1071978770998051014) (lf 123155772080156) (lf 8191237149027105013768)) (node (lf 99517145063557) (lf 1008927826794610844) (lf 6862963500321660567580) (lf 972868784883220518)) (node (lf 3959873587) (lf 9224480056518695862450) (lf 7822338321638029361206) (lf 3959873587))) (node (node (lf 10000375941) (lf 14362927298) (lf 3408225) (lf 1130511270018580522)) (node (lf 3959660571) (lf 119311307530389) (lf 117659287601196) (lf 666609716033650700)) (node (lf 2751782921) (lf 15101321433) (lf 102265050841116) (lf 1044943978355015748)) (node (lf 11363464594523139899412) (lf 2056429) (lf 1130480481410842632) (lf 11363464594523139899412))) (node (node (lf 94568470126724) (lf 5167996995) (lf 3408241) (lf 1130525565549002822)) (node (lf 4228112411) (lf 122610110881991) (lf 117659958689846) (lf 7453367392674450538516)) (node (lf 95669055742114) (lf 136355549880488) (lf 6862999537914772619308) (lf 95669055742114)) (node (lf 1107986125593821334) (lf 3260681) (lf 1130485979237498892) (lf 1107986125593821334))) (node (node (lf 10403094675) (lf 1062970472097415308) (lf 3375485) (lf 1044919785072312328)) (node (lf 2886000675) (lf 136903762043093) (lf 131955623329876) (lf 1044942875756363798)) (node (lf 7449468967) (lf 132507124990184) (lf 9150666019036560490540) (lf 7449468967)) (node (lf 4094124061) (lf 3162407) (lf 1130496975025029142) (lf 4094124061)))) (node (node (node (lf 1597603) (lf 117111747289283) (lf 3375445) (lf 1130514568150859812)) (node (lf 1237015) (lf 7584096337) (lf 98967321215016) (lf 8191246156226359771144)) (node (lf 810740302977712260) (lf 6510338135) (lf 9150359765465805717532) (lf 882796791798988838)) (node (lf 12148170915) (lf 16712130775) (lf 123157516910646) (lf 12148170915))) (node (node (lf 13221798021) (lf 5973270597) (lf 3375461) (lf 1130525563669954602)) (node (lf 102265051635858) (lf 121510330671253) (lf 136350985551916) (lf 8781316788803793485836)) (node (lf 15637749927) (lf 2916388) (lf 6862963506918730334248) (lf 8191327254005001420868)) (node (lf 1098977826827436180) (lf 7449862207) (lf 1130496974085505032) (lf 1098977826827436180))) (node (node (lf 1216014783430770704) (lf 13826089154) (lf 3506545) (lf 138004280197194)) (node (lf 6375858207) (lf 9076798002144061571270) (lf 136351656640566) (lf 693636810148102166)) (node (lf 1417261) (lf 15906480301) (lf 8855247897879028072492) (lf 1417261)) (node (lf 8120606761) (lf 3162383) (lf 1130496974353940492) (lf 8120606761))) (node (node (lf 12013723795) (lf 5302214727) (lf 3473789) (lf 7969732104954111623176)) (node (lf 12013838499) (lf 136354006221012) (lf 131955757547606) (lf 1044953870872805398)) (node (lf 1958063) (lf 2056437) (lf 100067638165556) (lf 1958063)) (node (lf 4228341815) (lf 3195179) (lf 137998776270870) (lf 4228341815)))) (node (node (node (lf 1409359877) (lf 112163408068740) (lf 3539285) (lf 1130496976098770982)) (node (lf 10256777044239291965458) (lf 14430150867) (lf 123156577386536) (lf 999873890375827464)) (node (lf 819750800968704162) (lf 123160269340878) (lf 8855247889082935050268) (lf 1044953872214982698)) (node (lf 12282388627) (lf 25233924184) (lf 123157785346106) (lf 12282388627))) (node (node (lf 1122436) (lf 5973270537) (lf 3506533) (lf 138002265882686)) (node (lf 10537361557) (lf 9003002017000365523092) (lf 117659824472116) (lf 7231889365801174908940)) (node (lf 128104447385737) (lf 24025874502) (lf 7896017203845363302440) (lf 127556637032518)) (node (lf 4228309015) (lf 3195139) (lf 1130514566271811592) (lf 4228309015))) (node (node (lf 13825851550) (lf 42336231399437) (lf 3506547) (lf 138004682096720)) (node (lf 10671579287) (lf 1777753) (lf 117661435084876) (lf 7969741119849947774998)) (node (lf 11611234445) (lf 131957436039342) (lf 8264979109117012951084) (lf 11611234445)) (node (lf 11584834534455804051482) (lf 3195157) (lf 137998105182220) (lf 11584834534455804051482))) (node (node (lf 46732801187861) (lf 7449731143) (lf 3408255) (lf 747672310303211528)) (node (lf 15235080355) (lf 5570650139) (lf 136354475212896) (lf 747687702258040868)) (node (lf 1974447) (lf 2023635) (lf 102266661453876) (lf 1974447)) (node (lf 13624713411) (lf 3391803) (lf 1130494776270176282) (lf 13624713411))))) (node (node (node (node (lf 286739) (lf 15235342531) (lf 3309887) (lf 137999044706330)) (node (lf 99516339626117) (lf 14966972615) (lf 100066027552796) (lf 7453367386077380771848)) (node (lf 99517145063587) (lf 14832804045) (lf 92369446043676) (lf 7969885242734605287460)) (node (lf 131953073684648) (lf 1859795) (lf 9150666023434607001652) (lf 131953073684648))) (node (node (lf 10000343173) (lf 118211393151171) (lf 3359067) (lf 138004279902246)) (node (lf 117659959279767) (lf 1531272257522515988) (lf 100067101294636) (lf 7231790286609372577804)) (node (lf 1384489) (lf 1585320401457315920) (lf 8264961085922410414108) (lf 891820483728162884)) (node (lf 4094074917) (lf 136905574121688) (lf 123159530176596) (lf 4094074917))) (node (node (lf 42334217805837) (lf 1477229061658427460) (lf 3457383) (lf 138004682096702)) (node (lf 990878240020267148) (lf 12617996333166656897094) (lf 102266795671606) (lf 127552744718348)) (node (lf 1342104577880981547) (lf 16644964585) (lf 7822338313941447966760) (lf 1342104577880981547)) (node (lf 135252212596886) (lf 3514795) (lf 1130534357481406472) (lf 135252212596886))) (node (node (lf 1543675923) (lf 1062962225558880396) (lf 3506553) (lf 630578719991365640)) (node (lf 1843357) (lf 8120901717) (lf 117661971955796) (lf 127553415659542)) (node (lf 4228243499) (lf 24696987728) (lf 8855392013067104190508) (lf 4228243499)) (node (lf 137451504222362) (lf 3293463) (lf 137998641905684) (lf 137451504222362)))) (node (node (node (lf 1597573) (lf 630853) (lf 3457353) (lf 1130496975964553252)) (node (lf 954848892909928580) (lf 6510223437) (lf 131951865233436) (lf 1044942874816839688)) (node (lf 99517413499013) (lf 1826911) (lf 7822194192156302082076) (lf 999890383050096678)) (node (lf 3959840787) (lf 2040053) (lf 7896125297933001785398) (lf 3959840787))) (node (node (lf 11074117765) (lf 14362984647) (lf 3440993) (lf 1130512369530224682)) (node (lf 10404224882845128286226) (lf 121510599237829) (lf 123156845821996) (lf 7969660049559096819724)) (node (lf 2751766537) (lf 15101305049) (lf 8855274910680699322396) (lf 972885277557784644)) (node (lf 99517816152213) (lf 2056413) (lf 1130488177992351752) (lf 99517816152213))) (node (node (lf 112160656171140) (lf 113813212455107) (lf 3441009) (lf 1130534361642156102)) (node (lf 6375596059) (lf 135804250415303) (lf 123157516910646) (lf 882786896194338836)) (node (lf 102266259734699) (lf 136355549880488) (lf 7822230229749414133804) (lf 102266259734699)) (node (lf 3691421737) (lf 3293449) (lf 1130488178260787212) (lf 3691421737))) (node (node (lf 12013707411) (lf 5436465227) (lf 3391869) (lf 7231862342004387381256)) (node (lf 3422904355) (lf 136904298930391) (lf 136353669906516) (lf 1044943975268007958)) (node (lf 7449600047) (lf 679987) (lf 7527091336166825705524) (lf 7449600047)) (node (lf 4094074925) (lf 3227943) (lf 137998776123414) (lf 4094074925)))) (node (node (node (lf 106663500726404) (lf 117111747289221) (lf 3391829) (lf 1130525563267301412)) (node (lf 1252030385236402194) (lf 5839167571) (lf 112161460944936) (lf 1044943974328483848)) (node (lf 810742502000967812) (lf 778327) (lf 6862999529118679597084) (lf 1044942876830105638)) (node (lf 12148170899) (lf 16712130743) (lf 131953610063926) (lf 12148170899))) (node (node (lf 2751602697) (lf 4765294601) (lf 3391845) (lf 1130534359763107882)) (node (lf 102265185853586) (lf 9003002018649834406084) (lf 102266661453876) (lf 7231799293808627335180)) (node (lf 128104447402121) (lf 23891312676) (lf 8264916056523206393896) (lf 1044953873959813188)) (node (lf 134152566636692) (lf 25636487262) (lf 137997836599304) (lf 134152566636692))) (node (node (lf 1433759) (lf 1679437) (lf 3359091) (lf 1130534361910591562)) (node (lf 1302683) (lf 9076798002144061571222) (lf 116560715481146) (lf 8191048005539336503318)) (node (lf 24741897609229) (lf 131957301805228) (lf 9150395803058917769260) (lf 24741897609229)) (node (lf 171527438237736) (lf 3211535) (lf 137998105034764) (lf 171527438237736))) (node (node (lf 14161207443) (lf 6375989323) (lf 3506557) (lf 1044925282630533128)) (node (lf 15235063971) (lf 136354476007638) (lf 136353804124246) (lf 999883785980330010)) (node (lf 11745452199) (lf 2007267) (lf 8855256909476329340980) (lf 11745452199)) (node (lf 11732412989545260630046) (lf 3457325) (lf 1130525562327777302) (lf 11732412989545260630046)))) (node (node (node (lf 2483101701) (lf 116561454579844) (lf 3359063) (lf 137999849865254)) (node (lf 118209782145171) (lf 14295916739) (lf 1376296) (lf 127552476282888)) (node (lf 95668787273890) (lf 123160269340830) (lf 9150395794262824747036) (lf 127556502716478)) (node (lf 12550824099) (lf 136905775456473) (lf 131953878499386) (lf 12550824099))) (node (node (lf 11275411588) (lf 5973352517) (lf 3539301) (lf 16844980286)) (node (lf 10537361549) (lf 9003002018649834291348) (lf 123157382692916) (lf 765688907835981836)) (node (lf 15637749897) (lf 24025874470) (lf 8264952085320225423400) (lf 1044953874094030918)) (node (lf 3691307031) (lf 3227907) (lf 137997836746760) (lf 3691307031))) (node (node (lf 1140957193) (lf 44535388872717) (lf 3252619) (lf 1130534363252768862)) (node (lf 14966579355) (lf 5973401685) (lf 123158993305676) (lf 8191102048734865047574)) (node (lf 11611185293) (lf 16040706222) (lf 102266124582956) (lf 11611185293)) (node (lf 11584834534455803985946) (lf 3162391) (lf 1130525561656688652) (lf 11584834534455803985946))) (node (node (lf 10182836931262867980292) (lf 7449862223) (lf 3473791) (lf 1044926382142177288)) (node (lf 1351717) (lf 190221820510234) (lf 1966192) (lf 1044926384021225508)) (node (lf 1417385) (lf 2023603) (lf 8855274923874838855732) (lf 1417385)) (node (lf 14161584323) (lf 3522875) (lf 1130496975293464602) (lf 14161584323))))) (node (node (node (node (lf 1161964990027153412) (lf 8338874188302428700867) (lf 3547567) (lf 1130525562596212762)) (node (lf 117110136348821) (lf 16040714439) (lf 116558702215196) (lf 882780299124572168)) (node (lf 99517413499043) (lf 14832803997) (lf 6641602571436743295004) (lf 972867685371740196)) (node (lf 3691421747) (lf 1859763) (lf 7896044233139708969014) (lf 3691421747))) (node (node (lf 11074084997) (lf 117661570228418) (lf 3391835) (lf 1130534359494672422)) (node (lf 1269787) (lf 1531272257522401300) (lf 102266124582956) (lf 7305577262904345001996)) (node (lf 2751782949) (lf 193520556818520) (lf 100066027552796) (lf 7969885260326791331908)) (node (lf 4094074901) (lf 2056379) (lf 8855446079352376918102) (lf 4094074901))) (node (node (lf 9887652997286160605188) (lf 1477229060987322376) (lf 3285391) (lf 1130514570432561222)) (node (lf 1302559) (lf 119311441748167) (lf 112162400469046) (lf 7231862348601457147924)) (node (lf 1342104577880973346) (lf 16108036264) (lf 123156577386536) (lf 1342104577880973346)) (node (lf 1107986125593821334) (lf 3178761) (lf 1103463281961631756) (lf 1107986125593821334))) (node (node (lf 1812127763) (lf 1062970472097464460) (lf 3187075) (lf 6051198663690790535176)) (node (lf 15033680028) (lf 8120967257) (lf 123159530176596) (lf 7453367393773962166294)) (node (lf 7449468971) (lf 16175194345) (lf 123156845821996) (lf 7449468971)) (node (lf 4094124085) (lf 3195163) (lf 1130488178931875862) (lf 4094124085)))) (node (node (node (lf 1335443) (lf 696389) (lf 3490121) (lf 137999715647524)) (node (lf 954862087519248530) (lf 7583965261) (lf 136349911810076) (lf 891787498379329544)) (node (lf 810742502202319010) (lf 6510338135) (lf 94568469331996) (lf 127554489401382)) (node (lf 12282405043) (lf 2007253) (lf 112162400469046) (lf 12282405043))) (node (node (lf 11074183301) (lf 117661570228418) (lf 3490145) (lf 1130514568553513002)) (node (lf 87421711769747) (lf 121510599237781) (lf 1409068) (lf 8191020978444014092300)) (node (lf 11342766245) (lf 123709958095064) (lf 6641602578033813061672) (lf 999906875724660804)) (node (lf 134152566751396) (lf 1941725) (lf 1130493675550572552) (lf 134152566751396))) (node (node (lf 112161729912964) (lf 13826097355) (lf 3457393) (lf 138002265931850)) (node (lf 4228112407) (lf 119311441649815) (lf 1490998) (lf 7969876226739257507860)) (node (lf 102266125508770) (lf 16175177933) (lf 7896017206044386557996) (lf 102266125508770)) (node (lf 8120623157) (lf 3178765) (lf 1130493675819008012) (lf 8120623157))) (node (node (lf 14161191059) (lf 5436465223) (lf 3416479) (lf 7305649318299359805448)) (node (lf 11208532131) (lf 136904298930389) (lf 123159664394326) (lf 909809593470238742)) (node (lf 1433771) (lf 24830951474) (lf 7822239241346715402292) (lf 1433771)) (node (lf 4094074909) (lf 3260711) (lf 1130512368188047382) (lf 4094074909)))) (node (node (node (lf 1089541) (lf 116561924366530) (lf 3473749) (lf 138004279885860)) (node (lf 1252047977422446610) (lf 696403) (lf 116559507521576) (lf 909801896888844296)) (node (lf 810742502202318980) (lf 123710025162959) (lf 7527082315773431414812) (lf 891803991053746214)) (node (lf 12550856883) (lf 16577650871) (lf 8265060181606887161914) (lf 12550856883))) (node (node (lf 1188972292932182020) (lf 5973352519) (lf 3424613) (lf 138001863180350)) (node (lf 1286173) (lf 9003002018649834406036) (lf 112162266251316) (lf 7453160222693544607756)) (node (lf 11342749833) (lf 23891312676) (lf 6715425583125804515368) (lf 972886377069412422)) (node (lf 1499191) (lf 25636487230) (lf 1130511267736879112) (lf 1499191))) (node (node (lf 1695903) (lf 44535388921925) (lf 3424627) (lf 138003608223824)) (node (lf 1302679) (lf 9076770979996205891734) (lf 1523770) (lf 6125057705276382412822)) (node (lf 1351112876580175884) (lf 925807) (lf 7896026213243641315372) (lf 1351112876580175884)) (node (lf 171531867422760) (lf 3244303) (lf 1130512367516958732) (lf 171531867422760))) (node (node (lf 7748434236364146507923) (lf 7449731147) (lf 3359103) (lf 7231871349203642138632)) (node (lf 11476983971) (lf 136354476007636) (lf 1835104) (lf 1044942876024799258)) (node (lf 11745468585) (lf 2056439) (lf 7822257255745224917044) (lf 11745468585)) (node (lf 5033746499) (lf 3522869) (lf 1130534358420930582) (lf 5033746499)))) (node (node (node (lf 4630585349) (lf 116561924366468) (lf 3408215) (lf 1130514568285077542)) (node (lf 100066162565266) (lf 14295916691) (lf 131952670539816) (lf 1044953869933281288)) (node (lf 100066833784994) (lf 123160269275294) (lf 7527091322972686172188) (lf 127556636950590)) (node (lf 1482805) (lf 136905708437736) (lf 8265096220299510841420) (lf 1482805))) (node (node (lf 1376393) (lf 5436383241) (lf 3359079) (lf 138003205521470)) (node (lf 86322065875085) (lf 1761367) (lf 1474612) (lf 882782498147827724)) (node (lf 1044928033423917192) (lf 24025546790) (lf 7527091329569755938856) (lf 127557845057616)) (node (lf 34638307581975) (lf 3318163) (lf 1130522262853320712) (lf 34638307581975))) (node (node (lf 5435957261) (lf 1495239061920055308) (lf 3408249) (lf 5460866824533992112136)) (node (lf 14966579351) (lf 6510288983) (lf 1671244) (lf 1044926383081701398)) (node (lf 15906218149) (lf 1974385) (lf 8855274919476792344620) (lf 15906218149)) (node (lf 11584825526706189451290) (lf 3211543) (lf 1130534357749841932) (lf 11584825526706189451290))) (node (node (lf 10182981059645083369476) (lf 13893198023) (lf 3539327) (lf 1044928581165465608)) (node (lf 3020234789) (lf 15101305045) (lf 2031736) (lf 7305793448880598712356)) (node (lf 16174653609) (lf 2056419) (lf 7896161325630509187124) (lf 16174653609)) (node (lf 15235326147) (lf 3211583) (lf 137999044558874) (lf 15235326147))))))
set_option maxRecDepth 524288 in
private def p13463 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9bc32d43bf857e019c04b436781b219021adc27f0ca1046608c816b02da187208cc62702d2191205fc2390c71025617c863a8127035c049805700aa025404980d90bea0ecc2f6409586ba17da049c38306ee024c2f280bf039604ac1ad836700ba03640df8169018e015408c85dd02b602541df86328233019c0df816900ae01541d385f903b20f9408c80e906ba054423743e5818e0fc421483e5062a026a1b3c1bf025605a4063800086b7035430783b30c16015c02a835b01aa0d9c30440bf8bca04ac06a85ff0bca024c1c18377039606f405f80c70ece015c02a83ad07560e9c0b1816b0c5219140a8814d02b60d6c00985d502fe094c31e82670c76096429f460f81b2181a2fcc3a70989179606c862300aa03542fd8057074e179430d81510026094c17c861e8bcb03542fd80930c3a07641c1837703960e9c0dd84c48bc3007401b457383b207d205fc055074e03a407580be88ff18d4202861881bb05940b380dc879b015c02a827706ba197213ec16d0c69000e02b805506b90006000842907e2046400280030f3500061e683e5000109d613e827488df0ecc31a441586ce0d62202c0f108290fa606583e882b70e9c0ad814c87d307d4056840508520fa2213c7b500a510561d38159029d0256033809487fb0a6418782fc87f705bc0a84175874e05d209dc46f07f502f608b80b3017a02c208bc13b0bc2045c09287a90b5a02c41c1837707fa045c0928415025a0f242fc441581620e0c1bb81c287fb05c40e143eb82ba1eda1e2c7af007905d607b817502a104ee03c83c5022e04941b98377097e074c0d484ff0bf20e7c09d85ad025617ec0b883c981de04721e2c373070606c20c6c171023502c6058818d03e6133a058c3c50162179c1e483db80d2035c04f40b1874e0f6c06a80b087b702ec1e4c3a706e60e0c1e481b10af50f261d38589039a045a1e2c3a70b1206ec0c641df878a10620eec1710f210636267837307060e9c2ff80d5031a02d403581b0831b045c0c5c1cd097d05562378426828711bc20a411780fa127206ec35d0c8902fe0a88628817b0e0c1bb81c480fb01f40be84ae80fb01f404cc3a709ad01f608b80bd0bfe02cc2f68153017e18a40a181550c3a1e5c1f8842907ca01f43c780c701ba190418a809880fb02f408b85ff016617b40a980bf0c52050c0aa861d0f2e0fc421483e500fa0ff4203847f00c6025406883b882ab02cc1c18377038a0dcc1c1812f0c1e06bc0818572822f02f408b80b302aa17b205fc3a7017d05560a983a7037a187406a8179025e1e7c0a6860f0baa055431441178bfe02f60f980bc817f053c0a6800f00aa1e3a05ec0bf07060ddc08b80b3017901f60f4807d017e077c0c58189022e02cc1b9838306ee0e9c0e28573036204de06a806b0169045e0a983a70bfa05bc0a640bf817e07cc08b81390c11045e0a9837307060ddc2fc81550b9a06bc08b81c30266182208bc57303521e942f040bf83e602cc1c18377017b0714267407d83d2076c0ee818d031606240a1807d02a617fc2da80bf0baa02f43d940bf82aa04dc307407d8bfe03543cf85d500ba01f2059c0db022d01f63e18153006e0f1c1e4846708d20fac1ed87970c3a01f42ea8155025e183a03ec3a7017e179403e80b70166002402540bf874e02fa3e1c3a70032006c2ea85e5017f01ac05f80b28ea31d442d647c1847218c23dfc62f04fe18b23d3c0530f4e026a3dec3570b291ec630f83390c8d1d363d8875a88ab0dbc1d4874d08a91eee3a484328f73192416886568f2b0ccc1b78795086503d607a833288e311c41d447b7805a012a168c28505a11ed61e98467079d1ece011804a8f6300ec3d7c3ad0046009406247678232019c3b383ee85a30b4419147ad804a00ea000c0370002025209dc02702751eae013803c8f53009401c47a787c211741eb47678ece02523d2c0c104f11e8e06480948f3f02f43cf47a1804600f23cfc3a701611e76034809e8f37025401b83dd87ba119c1e3479988d20f6a3cac47908a90efe1f280eb02320efc1f84117874e1e52087c10f0016045a3cbc0eb02311e5603880b484f300ac025427584f209d43c9c64d04fe19523c8c0ef0235113e1b183c38786113a3c7c3a701691e360fc83ad04520e86142832e85d70e3c17583a08f1703e407d838a878b0f142324789871e0ec23c3c39b0782117a3c2c3910f0911ae23583a8858b088c1624785831e06c23c1c05906411e061ca877a8eff0c9c236c42b07830f0423683a88efb03cc00a477b871a0e8222bc45706dd109623c84248ef30b14209841d88f210720cec3a703c607940ce814a8eef05ec02d477582ea052a23bc3b506c211dc23c84488ee70b743b8c29505451dbe0048011043109fe13f820104a51db61c881ae8227022c00781128ed7015c0734769846e1a523b3c44707c51d960c881ae8ec70cdc07ac3a9086e118423840f381e603d41c5422784fe089a3b0c28104a51d7e18082668ebb0de41c282d48eb7035c073475980d202323abc30104d51d561a983b0874b0e341d24753826e00f209dc13b00791d462dd82f90b810c760fc822886370c7402b831a8e9f0c241d8474d88f211aa21ac46f08690fd61d483f508a211ca3a5c30107611d2623c84768e8f0a7414f80148e8b03dc0ba81228e870b7c14682230489) (ReplayFast.packedGroup 6 0xa240108164809305bc02d402180a6008c0b783a702a2056c1ec826d0136008430f85f10c8e193c2ec865102d206fc03382c300be1e9a010c3d902b60e9c0b7815101d205340a984050806019c17c86570c9618542ee800783ee008412c805f0092001c1ad83d08137003c1c1837704e5024e00e85b10b7a16bc2d581690042096402f84270091008e0118053017a032c06480bf0c3a19142f682d1067218e2029c0530bfe0f64075405387b202fa011c0ed07060ddc04981cb017a008c02981770c3a17b40de8067003a16d411083a70b1202ac04a8527050a0c8c3d782bf01360f8c22383ef04e105de1c18377039603740dc814481bb07642fc405381ba014c0b9c61d0c720ce432241638f621952029c02301ba02f41c183770126072c0ec85f900a605160dd85e880a706fc2f783390bed008e06e80bd012603b4314862f0c3617ac31a8277028a0f941428323057e014c142832305960c7c00e85b3075a0eac318805f0ba602a4011878d04c1008e011804f009a05dc1e240dd822e05cc04980dd04ea0e0c1bb81cb07b2058c0b2c63b05f219020b1c38106ee0f6416c83a703b2100c08c861f0c8e19440df82c30b0d04661d3840305f2046431140dd8c5e0f641b3409382c602f40b2809307060ddc0e1809f0012016c0bc8038816f02dc1d9827c816f0be432e409382c603741d68165012602dc14282cf065e1d3205bc165012603b41c1837705160c5c3ad80b70f5e00e40e1813d0306027c0318643074e07641f480430372189a139c1c3013d059600e85b10b8a1d4416883390b71058e1ae8173003a0e0c1bb81650b5a070c04f800902c600e20b2c28901ba03b41c18377074e059417c86410c4607640e181b90989059600e838306ee16ec31d861f02ca070c1418401013e117400483ed04e300e4092879682cb0a0c2b940dd82ca03741688145828a18b2137c029008304f4020416582e6016c31785fd05120d9a0b1c18306b103b6076816502c61872076c0ed0c51092e19582d6803b007405e416d81520ecc3034147838a06320a2c6350672186a076c1690c3503ae06780d30bea02cc30340bf8196033432040ad82c61e5a04cc61b02b61742049c38306ee070c052401d803a18f404c80bf012602b4191801d0c720b2c121863e815b007405f82850c72026600e827a80870d5c2ce4035875a0eac021825904ce0e9c2cc401d817e024c00e805d00c203ac0ec8035013203b4186838306ee0e9c3dc80ad0c42072c08cc1bf0b1102661428648806b00740308093006a0264076c17100b502661ae80990cb503ae2ed815b0c61011e31a815b0bbd00d600e806100ba02fc02385db02b618c40ec809900c20e9c01a854302661962002c3e707e6001204cc3390c41007600e81d9013102b63dc85f280a7032c075400583b2059406582fb028e051400280ed015a07c422a40478512196a00ec0bf003a0a041298013074e0fec12487c10f7d007608c801d04e209dc327401d823205b406580bf0126014c1eb845d07c200740ba846f0c5a0b4414280470bd5007608c816d019602fc00e826e808f0efc191401d80a602fc04983a702de10140ad814d02a2054c07480470152007432340a9850a016a00ec3d508d20eec1e98467079e18442eb801d0495011e02983d508d20eec1e98467079e02a400e83390c3e17440fb804681530f5423483bb07a6119c1e786130b9e07dc00c80478152011a137c16d0196024c30d87c10c5a0b44142826f0bd5046605f83d90caa0ef431a81750c4e046406580930bc2193416882850bee09be1918067037e0afc3d3426d84de191c136864884df09cc137864e87b30a241aec17306b903ae03381bf0f4d02fe05f80eb04fe192c11c865681d702fc07580610cad09f6311865d0672192a0adc16f02b503ae05f86510c8209f405f865d04ee032c0b6805307aa11a41f383f301d605d431981d907e2051c00280ac81d709f405f865d04ee032c0b6805307aa11a41f9862307b218cc0ec80eb028d0f6605f827d0cba09dc065816d00a60f5423483bb07a6119c1e780bf074e05bc0ad814d02a217740a980e90032092e2ea8047049602a60548006817f17941ec863d04fe02fa2f2c27d07b20ecc13f864d0bc308e432d45d5803201221ecc27d05f219541d9863a850706e430f427d82e60d7413e8657050e08e4325427d82e609f4141835c84fb0d7417c864f050e08e4323427b847218f213ac28706b9024e00180d90126018431e865b0766195a049c093017903761e38628812709ec0498175018e015c02a80d701b2025406e83d904ea076402983d508d20f9c1f9800304fa09fc1e684030baa019c05645d587e210a61d9865087e3076417d8145028e07c41f844038bea0be42f843cd8cba0be43c9427d8c9a0ecc32540dd81ba05d4314835d04f90ef6136865a86b711741de416784fa059a13ac05700aa0d7413a864b079a0d6a04ac6390c8209fc04a43d98f7e0d9e17c863284f702f413d83d906cd059e31481670c890f6604a827b00ae094c11a81fb0c6d09ee13d80bc878f0f9431a427b8baa024c0ba827b018e000c13e805307b2111c20183d308ce0f1c02a81d908511756049846f82ea1f02214c429024a04bc09985e10c2d10a609081b703e90fc6076845487cb0ecc319427d82ca09f213dc00304f6)) (q (ReplayFast.packedGroup 6 0xd0c04c441f84221dc220dc0a7012510660088252882b015c04f4411824e0cf20b1c1630875103e14983f2881b112c1b043b586ae0ed2205c3110efd074e0e9849c880f083c3b9440586ae0eda201c2dd09dd0006095800087d30f9c1f443bf871e0efa1bfc17106fd10060cb81c2824305c409043ff832202fa097c12f03b90fc60f781f10aa90f8e17f80bc870b08e41f841b180be1a740d8869e80bf017c1f140f781ee1dd21bfc13302410dd61bc837506fe0e14099878b02e20472138c27108550fee18280b087f308c434d43f7852e0a8a1f9c46d06510fc6395823f0e75099e183826687df0c1414d80b087db0d5c19d43e98e56090439e43e7846a08ec39a405f847608e439f403d80be00f21f2c69704b619921f1c73b04861cf21f0c3910e9d0f66081833687af10d420f43d5872602621e9c39501310f46046809a82cb0594162413d827a00fa1e7c197017d0f3618380b282371e2c08d43c780da002c0c9808a878b0e443aa43bf85360e5c1c543bd841a0cc21ddc20f04e1056e0ad843a876710d4225836287530d1c04c43a382da11321cfc1bb0df50dce07f833686df0dbc35c82570d690dbe12c825b0dd10d9e37181bd0e190d76176827486b7084419840ed81da058c151435985fe0ba4133433982d2106a195c019006d045e08b83c306c10c8e227811685f7045c0a3833085f303fc19942eb86220bf20efc1df05490b4608c82a2859704bc01140ef82e203bc097811c858708342a242bd81b2016a15dc287045905260b7815901e2052215cc20f0ec50ade12c82570d4904c60b8813103090ad606183b08517065c03e42898e920ed2141c29108ed09f60dd86da84f70d5c199833d04ef0514219421f85fe0ec2048c2ff0165023e0488009011d085e10b800d043d04660b1811884eb0e4c3bd427386220c9a138c435066109b60c880a884d30e5c0e24267853602f2124c3910761089e08481f68433021c06e4203832201f2069c0f10295033e043809a819b054407540cb849e094c0fd87568193032c06480cc8197032c36980d10de9032e06780cb01a61b52066c0cd01961b8a100c10f0222064c05441618f4a0304015816102ba01340f283050f1107fe18383b083fb0814101838a83ef063c3b640df81be027a0fac30507610796046809100da1db20f1c1b5043906fe0fc822e815b06fc05641e1860a02f20ecc1f90431072e009821a839303cc08841c1871a0ec208ac0f3022906fe1f7814103a905960b280ec836f07e410e41b583fe07f41c54067806e0f7403341b383820df40e44113805e044a0d8c2430ed106be230845682ef1184221417588c210820b9c461081505b6230843682d3101c1fb4167886210ba0b2c4310845058e218841882b710c420841538862103a0a8c45108890536228840c828f114421c414588f210fa0a0c44707f1046623a83a8822f11cc1d440ed88b60dba075c45906dd019e03387a281d30e4c17540dd872206ca05fc3a703c502f61c782b681730e3c15e40b7871e0ae2059c38f056902c61c782ba81530e440d8409b872206d204cc38d073d02561c683a281270e9c0f2407d874e078202fc2490005014e1c88764809308041134029805200ea00ec01d0b81010e00e85be808300742de403d803a16ea01ac01d0b71009e00e85b6804b00742d74021837205a4065857300421e5a000c1bd000100861f6845d0801000e00180a70042049403e40218042000c059838306ee0e9c06a80b5001e051a010c00301660e0c1bb81cb014e02c2002c0270ea5000e08b80050006007401085b4800b000c01e817502ce009401081d9019600741d583a70b761714002846907fe00d4099836b008500d61d3854306e60e0c0fa81b7039a07740d7857a804b000c0ba801d0b6604c43d0800302ea174c00e85b30c5e0eb41b983830756010430681af006a00943d780290bc618ac13480b90352096c28b403d800600f4010c13102e20082023c0d700b5010609887aa807b00742e18171082900d6098803c804703bc088402180420472003c01d0b85000e05e8003000e008c11080d901290086005803c8007001c02a801d07060ddc1d380210b76187c00181cb0be206fc06e862f02a2010432940038006008432a8047000d008600380d907060ddc01081cb0006008c00380c700aa0e9c024840502b605340a881530442014c01a4049878e076408c40038006001a011c00700ae0d740b9800700ae0d740118162808f037c2144023800e0364003805706ba02da010c0d7000f008c0b78021000e17fc305816d000e008430585fb06721802003c3a7004605bc0a8801d000e16d40208642800f00841d3802302de05440a6815302b610141c183770196001c11080a9008e01240e5805380820eac1b58403079a1ef40df86248083002c0204047803a16ec01ac01d0b8a09dc04940078042008c1c183770092072c0b183ab075a056c133816f074e05340a9815101d205040038047028a06fc2f985cb03e600d2023c15b0282014c04c80470c41014e19c86490bae011e12c858e800f17dc32d804708fe1934033800680930e9c011816f01360542010c3a7004605bc0a8815b075a0e0c1bb83ab0702099c0248289050e008430386010bfe180c2fd86050b9a026c12c81cb0bce0b640df82c30b1900860118049050e) (q (ReplayFast.packedGroup 6 0xc041e243e5855e02a212ec0330e8d09660bc805a84af035c05240c584b20f9412b825d0cc502d605a80c4895f003c06e441f86a607021adc38d0aa9058e1ad8163083d01a603480a084b30964330448d846a1c4a1cfc39f0b121b6210cc08704320e2405e42fd83d60bf223ec34f04910fd610783f4888f021c2cc40b9810e02e221bc087095e1662212c3510491106e0dd81b90dbd100e201870e870b14440f7855282b708340ad433f867e1a742ad873a86df00cc100433f870a16e434a424783de091a05cc307017103fe22380fe84cb079c2ac424784ca01ec19c414d86de15ec35b825d0ddd04a60a3814d02a20cd41238129067d0e7e0de839e880706f4372438f83ce142a187c48d00f613020b2c2df05320c3c0b2432b80ba0caa1c5c29b01210ce619c81aa83eb0e3c0fa437185fe100a143c30106e108ee14d85aa840710941014233850e0e2c11d823704661a1a143c2870836090411e868e88371c941218682850f0a1c393415382a61d0a18ec09306a610da06cc0d90639100e17780bc87eb0fd420342fd81560bf2168c29505a10fd60b18330850f0a1c39b415783e201141fa8156879f0ed423e83ec86c30d5c1b0419b8336100c27341db860a02ca0a5c3a7032e052c1e7415588361db209dc2ef074902ee23d813b02aa02ec0ed42538502094a12cc68704b21a122bdc36f0dcd003e005800f01190b0e10782c2809b1cfc39a823f0d3d00ae015804c8af3040c1d1412d825a04ac093867486e30dc41bb87548013003c0048110889f0c142274555869e1d2a10ac21507f5119e2bd81f68597063c0fb8785038600bc165425383f6094a213c28f022d0dd6008800d01150c8614082bc863b1dac19042c986f60e240e24287871608fc348416b83060d220a5c38d072a0f4c3c08427038a0dd4164807081f307a42bc40d1821a022406e40398b0e04ba000c5bb0cbe034435585bb0cbe00e4351814b01f20a1414386af0d6605ac11f86a503f208ac12186ad059e000435040f98b760c7432f40398d5603e40b880390d5504d63c5811c80731ac40998039023903ee177834481f3119c35340d18aaa1a9a000c0d1000100e62df85c90b8e03e407d82c70d5a002c121865f026a00e22dfc013045505660068228829701842df40f181e205640a545bf8b76197a2dec05502390c7618e823f0d4916ee09e86b08b67003422c455584721aaa233c2390462197c01486a48497092c16c438b87161a2411c872c871708c411a869885cb119c17285b2859b00bc04642c7859a0b1c1c542b7856e1b3212dc5550da2096c355455584ba095c354417f82fe00fa096c6fd025a19f21b3c55506cd16e611c82310d1914f61a9874e85af0a6c17482d684bf0d440e040ff8a7a03fc2a8415b84be056c19b45b781fe15322dac2e5097116ce17384e68b63040c26145af8976122403d84e483ff0e3c0ff45ad8ce208ec38141cb8016072a2d5c35905fe0ba401880b28b3b1dc414a87788b330c1c058428986220a222c7c3430749152608080ff0a9116260dc86d681b70c4425e407180e2036a2c3c10f004615ee0c7802f015115ce03480a28847108c3b643b3810e1e121d1c35707660cca1b0c36107460cc2234c37d0ed909ee13d81b908d10336066833a88fb054423e4469880a1eec19943df8ec211a203fc3df0f3201fa0fac34f03e9156e11a87308aab06ec0dc86dc84cb01ec15341df83be0e6a04ac3930129098e13283af04c50bb6018876f0119025617680948a8b065405443c183d60f021dcc31107710fa61f4869e813b027416b8535815e0b5205ac0d50169149e384869f02521c6206dc0db0141145e078814e8a27036c038809e89db07b40f3855a898b019404b44af871202a2057c285045101de05780d700ed11d60fc847288b70b9c22d44738326065400a42c985920e2a228c299062a0b1221cc31509750b4e188831509dd066e171847280df0e540cd406d80da01bc1c5419b8336070a126c2d309d1032e3af80cb049a1d82212c2e105ca1392169c2dd09e1080e27682dd09e9034e069820281bf0b5c06f82d288370df43bd441583f208aa1fec0a70ed90db61aa83b085fb11d423542eb852a10e2127c24f0829024e04984f6833b00cc10d816f8026044205dc36d05f9024e04982e701260c441cd846502ce0c9a053c10502160052049c4ff09ee067405d846b084a024c07484e881270bac053816f0125067605d84f108d610941fe841b014e05be0b7819c82a7054c21d40bb8176114425f41918612113a05dc19107fe02ec054441b88360ff2249c0ff092510c61078430881b0a4c1dd840c836b06d410d447f87ee114e0b18336863f0b5416b8285063d01d603a80a2864b114c192424f8502093a23cc0790f0911d621282fc88e70b7c272445382ce114a168c20b05a111be1ab836288db082c3b942eb852e0baa234c27f05a5119e27d82e309d9118605081b288bb064404380a888b70b84277441584fe093c20a82d888b30a1c117445784460fb222ac72f0e7208d434d445183da12ba227c34f0381111e08181010a6911160f68512888700cc01780b0887f040c3b14439841e0b4221bc3a70e9d10c614b82d0885f0c041974429832e0a2c1ca80f70385109e1ca81c28803100414541cf839e133a200c0f70801108e1be80988843) (ReplayFast.packedGroup 6 0x47c164801f86920182009c11f0096002c0098033003e0bfc0208105002a146c1aa81fb00060922020c01f05fe0d1c020401f85fe0ac4054838309ea007a009c04b0016047c1f5801301220dec3bd82ff0702092401b834d002a0d5202fc4cf03a213fa009c0130096002c08f83eb05fe00de19f804904c60d5400382488027012c00582ef02720d32005c04b00161db404d83830326022428d8013006e0ac40fc82b304920da40d8403780161db402580130712017c0aa80b3006e0ebc0b583e903ab0aec1b5416b8016004c02f815502d5017e025809b0eda0e0c17a82af08460da40e040138096002c3b681930136022408f851b0706004c1598213003f0d5412440138016004c0aa8037009a002c00981550689004e025800b0eda064c04d811f03ee014c0a7838304ce0e440cf82f5055e0e6421183b100261e94099835504c6012418d801f05a606f2009c1d50017017c0c1805f0096002c17a8037008607d408f819d0026002c17a81de81e70e841b540138692002e02f818300be047c025800b0ef60ddc1be82c9089e02a41158089043608ca005c11f0096004c08f82c90456017c08f804b02820e741c8802703ae002c07982ab0401075e1648141004e113c1288399033e04442398089005a099c0ee826d0a2e007c06284de803f006c11a801e80bf0a3414f8037068a075c34f841500bd0a7e146854307490a3608f804b07220bd4146810b027202641bb837d01520abc1d882b1045f08bc01a428d80960bd408f83470027050404c837d01520224088801300c1050601982b10401047e0be814103ee1db40c08193023e0d1c13ec12d093907562ae82f48283060402581d502fa0e441a38140845f012419f41eb85c212820eac10d020e012c0be8181068e0754024851b03f60cfa0efc3a503ad0756025817d068e057c01e81d5074a154c0ebc0370099075617a809903820df41f24141800e057c10f40ad851a0a4c270403788b60a7a00fc1d702820f2c05680370656007a0dec68b07f21a4a00fc01f037a1ad2025c22f09f6077c0c181df045e07dc2578181031a08bc0ea842303be080c1798527036210540d880490e6a0b0c1a7826306d616cc02541d5845e07540aa820304fa143c0aa81f7078e07aa0eac27d03be0da40ea4031806201b2126c6730e0e08e4382422f800a077c0c1824d04fa0bac22c83af059a064c088800d045e06c222cc24d04fa0bac0ef836b059a064c088800d074311640d842eb83be0bcc04c837d03060b3213ec18103bd08be11783a10ed509360ef818303020da401c850f03660754126820303d707ac2698485094a07c43c3424d8ab61dea0eac2f305e20cb416683830381072601781c8815b04ac05681d502820f2c19586bb047e1af2055c0ab0a8107ae0f581bd03721b820f5c27d0e15077e0ef84fb000a077a00dc01b0919077e0ef847900a605f40f5824d09e20bac274447981fa0e8c27e41df849a15642af83a509fe13c4274849d052a07440ef8479099d157e1a68559068e0e922acc2f30ab215763b6837d075115661798559068e02642adc37d0599156608682f305e20d1c04c837d050e02a410b808d002201820b7c16f0439154e20a81b081cf015407345158de61c640de85148a1f099c0c7853289f71eb404d42318cde19c4118866c891b19ec33b82310cf108d6095801b803608fc11c87108037123438b401980360064000406184560cfa01bc1d702820f2c01b832b00c21b0c11a86be865f0c9410e8011011a04e404d4325806200cc04d428586561b1411f86c0837f0a4c1924041865e06c414281be806b0d540258262804f01040138231006900ee002803b0112026a27ac2b107fb084c287429f89f60b7c27a4015860a0a7c0ed80bd0426020c00a83fc8a8704e41a343c7825e06343b683c7013514e618883150b4d0c9619283648a671db4054802f0eb114b61078453080d11ce1ca82ca885f11cc04d440f88d61d2420785930a5a166a065c0cb085d14b60f984048a57150c131450f802a02a2187c2f701bd02961be82f70a95028e067808706de10da03bc30f09d501ce05180a500e601da00ac389002900e60c080388a0b07a42824219860e086201cc139007111ce01881e484cf15cc2a280a283d707ac0f881e90a5507ae2ae81eb0a1d094e0438266836b083c10684d881a30e4406881b4842b09fc12982d8802b064c00a821508e5145638d80ad0e310a7e1c4829f053a0ff2132c2650a9a07a42bb426583da0992288c0930a6615f40f4855282bb057429681e90a2105760f581f10abd013e0ae804e8a0f14e428381e90a29155607087768a970e240ca80de8a8f1db404d808508e50b363b680a900120b32257c193095d150e006804a8a7307c40f5854a86330c64260451b88e600540544385870a14e40f8851a817707bc05d40d380aa034a282c1f103da1452055c5470a8602ac282406d80da023229cc19f03da0e12299c1ed03ce0e14049855e8a5f0c542ce409d872e0272164c013001a0442038c071036504d6164813487170e2c0f681e70a650ee60c781f70b0e070a1c5c53903d214ba170c2e1093100560448014867308ec10d838a85fb0a6418a82fc802b020c00a40bb852a01ec19c82a4815707ac0f983b9062202ac05d44c185fe1302285c2e907151306174832e878b)))) (q (q (ReplayFast.packedGroup 6 0x3cc112824a8023004400981ad001a002c1ae834d05920b34174833901f600ca008c013027205e40068125005e0fac097800b07b6038c02d831709820234008806300d608741ff80c902920afc09f803b012e0f741424013801a1db41be83890016026c1ed824b00a604dc01e83c500560e4400980a3070e0d741a6811f009601b401882c3002e1b0437b86eb0d1a1c7438a81b900ba019a025c2e90a1607e419c403d81361db41c8801306fa0e2402c8387001a002c1ed824b0236142c0ac806c802705e4006800b06ba048a006c00b001a0e0c009803d01d214cc134403d8026003401e81810083060c1bb83b8807b003400a800d07061db4003c139000d004e006838301521db4017800b007a004c074876b0832023200ac34d000d004e006838301520ddc1c0800b0006032c13f82f70562009a006c00d002600540c0800b07261084074804b00160e4c0748421059a0e243b5804100c209fc295404b864a05bc2174015801a002c074839301320d1c0be832f001600341c98099068e004c005839301321dac0738139057a011c04d876d04f20e24131827f05b10036006800b072e063c00a80aa806b002c1cb82ca801b00d4009827f001a026c05483eb0236098a006c013002a00d413f800d07d600bc0db8262801b002c3b6838906fa003201ac015001600d4025404182f603543bb4035802a00d40c18181008206b4166404b814a02a2020c00b014a1db201ac015006a0d143b680a9005e023417b82e500221cf434f821d07cd00d6052800a802b004c0058015006a02a408d83ee806b09fc182847d011200d43b58228806b0c14109826106a600d200ac013060a11f400a834b006706c427a833e802b004c182847d002a13d41a2833e8027002c00981f7031e0e5c01980e90a6603bc0e340338016004c1cb818f08ce1e140fb8391006607f402080af05ee01b4299875c8083063c1cb839103fa0a6c041877c8067012c1a28013015a1e1200cc3930751004e009800b07260264025834701d205f41aa830b0381004e025805f02f20064091810b02720bdc03f400d85ee079400680af0452004c16a4019825a017c0be817900160534082810b0a36089402d80d300be05e4096800b029a0414085851b044a016c063820503f2012c09c82a104fe05f402882bf0722067c0198041058e0b3c0d681410032138a0a6c05f02f2012c091c345024505061cd845f08c60f0c0a0815d0f0d05061b28293051e122c1e08596825b0504096804b068905060258345028202a4056c33f015a06c20a0c05f00960d14005817d07220df42a5833f055a0db209fc67f0cfa19ac010868082471db409f8193024504b610b833e823f1db409681930319017e02f849c81f7016407d406585ee0b9403240c5831e02ae29981c48097012c0058393084203a40c082cd071206543b58061001a0b241e8406182f61ddc11480d48097002c0c18181009607dc3c2818f059a0e5c1c8829b0391012e3b580aa8033012c0a680c50032018208dc32508e9035606b82bd05b102ae0c1817b00b603541ff805f015503ee164822881e70f6c2a2809e8087094c172804281bf037c17b804080cb0d3403240df8536111a065c27f01be00441ef40b9849e004412840b3841e13aa056c2b105d9028e0b8811a80b301640c2407f83620764020403b807619a2032c21700990186032807f0989012e12d82b70d95010602680338066090411e869c80671a3412187308027015c3ce400b8026002c002809a80271eb4005c00b01ca002c020803305e210dc00980cf02720c1c04380a907060924067815f014501060258033806605541d280410a8500ce05680b90066002c0598061017b021c1fe40b9815a0c94005821900c3018410e81f9036102ce056800b0166085c0e580870432097405e40ad801602e4101804d00c30d14020c0610016010402580ad0166021c00980cf09ea02a41a1819d0706097a025c00b01ca0bd2020c061001601043bd837706fa06440548087042d0106030800b0096032c0438219008202f2065c0610406085c021847c81670c1c184821680c301840058437015b03941784061830202b40308183059208aa030c06100160e9421b820307d102b6025800b00c20e9421b8203008609241a781f70eda064c39a81830586063409640618096002c21b80e50336010c1b482488097002c183830305e2060c030818100960ebc16480f280c3060c03080a906fa1dec1a440618186002a025c00b075a0ebc1c882b5013501061c0829d006607d410d403b8de208fc375400b809600ec00540378ed608b200fc0ad09f20a3c26e401381320e941be82b10151002e025811f00160bfc009876d01360e0c0c980890492146c00f821306aa060c009805303ee026c025811f0eda007c15881550326053c133819f078e0d2409681eb0a29007e005801300961db401b801f05fe0e0c124813f06d20e2407d8090806f007c025800b00261db417f8383049200dc1b4827c806f047c005801300961db41c1809b05fe058401b800b0026012c3b6838901220bbc1a6401f8096002c009876d05fe0e0c124809b011207dc08f83c7030604cc11740138026060c08f80130096002c00f81410066067410087a500c1007e005804b008202441bd829d0ef6007a030c34f01950106025800b05de) (q (ReplayFast.packedGroup 6 0x11442a7401980220e54003835d0ef60bbc0138009005e0b6c0a58181005600c400c829909c900c62a6857f05f20f5c228401989aa06243ca4009831e00243c28019020e07da017c00706ba00441ca802f052e1dec16d820f05460174209853b083a1142017c3950ef60bbc0088496805704042db4025820214b2011c357009e11341b14007800e0604013400f880e04a420b4009831e008c00780dd0012070c1e481c500aa0282011c18f03ee1e140428022801f003c00cc1c5038616f403440078006009c0178011021e1e0401f802b01d2001c0238025032200640bd80388033011c008810f059e0062003c02b01d21e04008803f0852043c16d838b006200940c8800680571e041e98011007e043c178802b008e00941b481fe808f040425f402b807e043c01580250322126c24c805b092900e61ca838d026a06ca017c011072a039c3b58047038a00bc0d94031881603fa00cc217036a0062015c02b09220404251402787a60d1c008c183009a000c0098027002205f401c4011809a009c001835d002203940be803080730fc407284450a39009e0be804d00c60e5400184010072009c1ab840d00c20992031c0030026018c2c1858506ae0a24224836280c7004c0f681a50ad215ac1998357051210ca026c18300ca05f4031878105de0b6c1ae8003086211c40bb84bf009a159422b856080c705f400984ff0f020b6c0318003086212fc07a81030ac5018e032806181d2018c1e9876b04b2035c030406381c20f4c099806280cb004c27f406380de1182008c17d0021018609981b280bf040c006405d852e03b41fb81a108a5016e10681530779015e1498357022d00f63dd833080670a4c1dd82e308560ca2016c2e3052a0c4c16240198dfe1c0411c82308027000c01e80190b6a004c072801900ae005c238804d09520a5c07a81a1035d0066009805701ca00b401980310032013425384ab05fa120201ec01300ae1e1c07280168057040c2494019896a12ec17e84828027000c01e802b007a006402b8017009a004a01ec01900ae00f200cc01900b6015c009405b803200ac02cc1ed0099006602b809300ae0e6c3c384650032009a011c0230385015e001817d00690106220847b0081014e13180c107f500560018014809f05b40bb84110665013608180f480970d5c1914043800612fa020c3b505820fb201ec0170f0d009e27680268077000c08a40398a220e1201ac1d3097d00ce1d38197080200441bc83be8023065c14580f7002100c6283850503de0e3a017c199023900b61ac823b05360ba41ba809d011500ae17384bc804f03e42a84021804207bc0f6850c804315340f88518802f005c0f781ed0901005e25181f1090500560e784be80270b9c256400d84460032008c071017d003619d82770665002e39082390e3d001e0da8762800b0bc417b83930841000e00380050005001e27d8003800e03940058003072e001c1d9818f08ce07dc006801104ea0f4c09c8013030200e40b781c7059e009a009c00303ee002c00383b3001a00442a183d2801b001c00187850026003406184248027000c0058397000e0ecc0c784670722003411381e300560d1c1e9400d806a000e00380e50016001c006838301520eb41bb83ab0702038407980c10006085413580b880230bdc021400d801a06040058011001a0f540be8346802300340be8007072214f403280cf02be07fa006c0070016004400b800d0306004c054808502de00541ea80de802b0034003801301520e4400a4013800e003400881830592155402b837d0712002400b800b013e004c1ea82f70a6a0c3a009c011001a060c00480070aaa015c04f800b07120df400b80fd06d20f8418f82db002606d419b843b0033059c13940138b4a004c23f400d8022005c003800b001a02a4042802102de0064015c34d01bd0086005819f024a05e409c83d5025e0b9417b80f10e32145438d85130df20084391400d802200c400b800d035a0dbc0c98111005a098c015822101fa002c032827505b606d40178409086a0cda018c011035a005c006836f04fe00aa017c01f048900ae1a3833e801b06541be800b027202640064017800e0c1c043843708ba02a419280bd032a013c05a4011800e002c1c880cf01361db42a3808107120df40088017044a155200bc30f013200561b482b48023001c3b6837d01360204067800b001a02641a380070016151c0bc8011044a038402d4013841a083c2cf4011800e1db41be800b019e014c2a3809b010200340bc827505b60e1c1c480e107b6016c16c8281061a081c1048011037e159c20781e90b3500462d48271064d00361be838905ca0bdc187811b068a0132003c00b001a0d740088013000e089c00a4007802600441c1876d001a002c1ae8041000d004e00883830eda002c006835d0026042400ac1810029004e0068011070602a40058377000609fc009801104fe0e0c3b680a9005e002c006835d000e060c0b78026800f001c00a401386321e7416b4011801600441cb818f001a004c165850b078a0342009c3970189004600680110016060c1ae805e8023002c006835d00260044084834d021a0f141c8815f043e0924196807e8023004400b80a906fa0e24009800d0016038c07980fb0495005e005800d015205e40098195014e0df41c480e300b6) (ReplayFast.packedGroup 6 0x5c15c800709d609ec2644013800612fc000817d034a001c08184a5002612c2000c34300010046008831c804b0044221803a804710840074011871a009a007c49d0006049401a84bf001e00440e6800700b2060425240118022001c0e684d100120b6c00cc311037d00460e68007099a00240e6800706ba0bbc26580250991003e0e6804e801b0bbc004c003097e00240118019033e1dec1bd83a504ea003404880b7079a04f429c831b06ea08ac00d400d8032002413a802b00320024011819f001a003c072808f0021003e00c8009004609d4007401181661b3a007c539063602cc39940098046067c3bd837b074a09d43c08343005a0044007819b016e04f41e6811306ea08ac0908008801f00440168101074a0d0c011819f001a1dec1bd80e501220604007808f021e1b1c1208666802300b408083a50686008c0cf800d0ef60dec13a8781002203940488181011e043c3644011839a00f4266805b0022131c0ed84c8805b00b41d240238032008c3c084d103021e0413a83a500460d0c1378415033e043c028802e80470e940e68023005b0d0c24e4023839a061c1048019001a127c0118335087a05a40d5817d03da006425840238412069417d40198032088c18a83ce803300541af83a504ea1e041a3817d0af2155a00ac27b034a004e018846a801f0e941a1803e801b0e9400683430081003613a800d002a1dec1be807901520e941bd801306e202dc104800f034e06a43b140138afe168c1a3817d0af21582007c58101b600b2006c079001a1dec1be8012801b005400780790ef60dec0c3800d003207840b284e680330034020858f002a1dec03c837b04ea006405b831b082a088c00f82d30e710066273801900b61682006c1a90082163c03c877b06f60f8c072837d0152008c0064041893a01e43bd800f06fa02a40c54015802a013414a804101ca0a84007877b06fa01e40548275030e073424e858f00460174066404d8082039413a801500f61222020c77b06fa01e405484bf07ea09d4020858f09de00cc279404180c6003a00ac77b06fa01e4009c0a9097d003e13a8781001e004c032801500f6148c294804100321492020c00f0f020194009801500f614a413a8523009a1dec020851f050e017c2844015802a1e04264406581ca003c13a87810996019c26640158ef60dec03c878103c20dc40078275099a165400a80190b1900561ab8291062211da009c00f0ef60df403c80a906f61e042ba835700260dc40f084bd0ada036c14140138f021dec1be8079015215bc3c0877b06fa02a413a83f50ae1003e3bd837d00f202a41d282750f020d0c00985710a6e088c00a800f0add00563bd837d01520dec1b881e10029004e03c877b06f609d43c0801306e2078426684cb00b6131a009c77b06ee1e04009806903220192034c781002609d42c8858b00b6139c072806580ca1482009c3a506861dec1bb82750f0201a426583a506861e0416e8223052a004c107853f0252068c075406980f6064428185230446003e16e820f001d019e3c0801909a101963bd837d00f202a425f878100f6132200cc2df0031018e0e6849c80c30cc421a844b08dd005625e84b7002a130c02d8060808308441988163086a0102030c0e90975017611185ae80a3152429b81030a61013e00384d2808f15cc03a8072808b001c2674001800e005400084d3012a0e9409d84cb05b601142644001802a0394000848f012a0e9409d848905b6121c022c223041e14ba000c001004e025409d804509b60fd426c4045804e02641bb8301083e009c04c8377074a0b6c09d809501ca000c00b8045030e011c1ad84b109d613cc08180ba808f009c00180e5002e011409d83a505b60254023843109c9011e02384a906ae017a023c22300f60a5402e82a4808b0e9416d813b086212e2000c001004f005427f40018002095409d8217004e0d4404a81d502fe0cfa013c3a505b604ec04a8255008e085c01384eb0166088c297402784aa0a3c0da87308003005400084b3012a04ec25584a9002711b420b81470779000600a804f0002004c0c185008027000c00a8001004e0114147815a8003039412a8051000601140f8813b011e000403184b90352004c030406381ca000c09d808f008a00041d282db012a07c403d82d1097501861d282db02760254027800300c2060c275406180c212ec105822308721672030c1870416091a027c1f1002a055c027811900c1013e07e81cd00c602541d2813b0132013c16d846905a212e2031c0150006130a030c4a1012a04ec24c846d092d0056003801480bb104c3a4841702a20d5c1db81b90681013e00184ba809b0d5c294403d800e132c001803c808f136c27284f3041e0a3c1b0403d8932073425d40398836100a018c3570e92051420281b9067900be12685ad048608dc337402d807a0ed2015c4eb05ba13ca013c5b10965008e1ab8076803711540de8239047e1ca200cc313037d004e1ab842680230b8c189802d02ea10b419340098036049c0958230800f000c00480070026130a004c0090302004400380130942040425981ed01e9002600380130012008c2804009800e004400984a0800f0e54003877b05de0d740088027001200bc00c818106ba00441ca877b05de002416d8297041e0a8c20b8413028e10741b983350202))) (q (ReplayFast.packedGroup 4 0x4401184f9004e002416d82730856050c01584e0800f001c07280230086135c0f3800d0046012c268400d8086079c006801509f10036013800905b60fcc14984fc8017002c0be800e8017003c00e800b030612c2005c01d004e006c104800b0012000c006801305b612ac256801704460a4c0178244803b002c00d8209000612fc00b843e8037007409e80270016003400980370636006a00ec027001e05f41e9800b001a004c3b5825701b208b40c1801b00260364098804505a60d9a005c027003a002c183800d002602641bd80b1003e1eb40298049005a006e169801a803f008c013801d001a004c18d82d3003e1d02011c183001d00760078027000e0034001801305a60c6c25f8047004e00241ce842102fa0dfc09c8367007600d2005c027060e0034009800b03820c6c01482d30039002e013801300460f4c023809906fa105401480250e8a011401c80310376002a01cc04500fa135c0f98680804b009c01183d30026011c01c80448047009c004839d0046004c1048003068e001c12b84bf004a05f4099803502060184258403b8206129201ac39f07461342012c02700120eac183839d055205f401240318dda08e4378402f82e611c2016c32100aa1e0a015c20b05c60fda009c0e9004d000601380e500060034000801302fa) (q (ReplayFast.packedGroup 2 0x3c0048001000a003427580270006002c003800f00120004002800d00ee010c16d820f054e105c0a383d902fa12c2006c00f0002001c021800d041e00cc17d81ef09150036007800b000e000c006817d0041003600780010016015c2734007804e002416d80070032039427b40078016008c27580e5000e) (ReplayFast.packedGroup 0 0x270016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13463 : (runProg 5 (evenMask 217) (s13463,get4 s13463 0) p13463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h32 h36 h45 h46 h52 h53 h54 h63 h64 h76 h94 h95 h100 h104 h109 h114 h115 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4033 u12 12) u53 53) u76 76) u117 117)
  have u67 := (R (R (R (R Z4034 u12 12) u53 53) u76 76) u117 117)
  have u5 := (R (R (R (R Z4035 u12 12) u53 53) u76 76) u117 117)
  have u69 := (R (R (R (R Z4036 u12 12) u53 53) u76 76) u117 117)
  have u96 := (R (R (R (R (R Z4834 u12 12) u32 32) u53 53) u76 76) u117 117)
  have u50 := (R (R (R (R (R Z4890 u12 12) u53 53) u76 76) u114 114) u117 117)
  have u51 := (R (R (R (R (R Z4894 u12 12) u53 53) u76 76) u115 115) u117 117)
  have u88 := (R (R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96) u128 128)
  have u49 := (R u57 (R u51 (R u50 Z2509 50) 51) 57)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u59 := (R u63 (R u57 (R u51 Z3029 51) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u72 := (R u88 (R u80 (R u71 Z368 71) 80) 88)
  have u16 := (R u80 Z758 80)
  have u24 := (R u88 Z1182 88)
  have good : Claims4 f s13463 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u65 Z1698 65),Z3609,Z6268⟩,⟨Z472,(R u71 Z2018 71),(R (R Z4734 u12 12) u76 76),(R (R Z6854 u52 52) u95 95)⟩,⟨(R u50 Z879 50),(R u126 Z2388 126),(R (R Z4901 u12 12) u76 76),(R Z7541 u104 104)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R u121 Z2959 121),Z5387,(R u96 (R u88 Z1223 88) 96)⟩⟩,⟨⟨(R u1 Z41 1),Z1765,Z3719,(R Z6432 u104 104)⟩,⟨(R (R Z541 u67 67) u76 76),Z2136,(R (R Z4766 u12 12) u76 76),Z6884⟩,⟨(R (R Z968 u67 67) u115 115),(R Z2452 u127 127),Z4956,(R (R (R Z7789 u52 52) u95 95) u104 104)⟩,⟨(R u28 Z1290 28),(R (R Z3120 u92 92) u128 128),Z5714,(R u28 Z1290 28)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R u36 Z1833 36),Z3786,(R Z6592 u95 95)⟩,⟨(R u80 Z689 80),Z2194,(R (R Z4796 u12 12) u76 76),(R Z7014 u52 52)⟩,⟨Z1023,(R (R (R u51 Z2638 51) u52 52) u59 59),(R (R Z5098 u53 53) u117 117),(R (R Z7846 u52 52) u104 104)⟩,⟨(R (R Z1388 u92 92) u95 95),Z3331,Z6020,(R (R Z1388 u92 92) u95 95)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1971 u104 104),Z3861,Z6723⟩,⟨(R u96 (R u80 Z787 80) 96),(R u36 Z2250 36),(R (R Z4856 u12 12) u76 76),(R Z7261 u95 95)⟩,⟨(R u88 Z1118 88),(R (R (R Z2899 u52 52) u54 54) u64 64),Z5268,(R u88 Z1118 88)⟩,⟨(R (R Z1495 u94 94) u95 95),Z3425,Z6108,(R (R Z1495 u94 94) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1712,Z3653,(R Z6288 u52 52)⟩,⟨Z486,(R u71 Z2023 71),(R (R Z4742 u12 12) u76 76),Z6859⟩,⟨Z901,(R u126 Z2394 126),Z4922,(R Z7562 u52 52)⟩,⟨(R u57 Z1242 57),(R u121 Z2963 121),(R (R Z5427 u53 53) u117 117),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1814 u67 67) u100 100) u115 115),Z3756,(R Z6460 u95 95)⟩,⟨(R u45 Z606 45),Z2164,(R (R Z4774 u12 12) u76 76),Z6895⟩,⟨Z973,(R (R (R Z2480 u16 16) u46 46) u64 64),Z4963,Z7800⟩,⟨(R u28 Z1302 28),(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),(R (R Z5847 u53 53) u117 117),(R u28 Z1302 28)⟩⟩,⟨⟨(R Z270 u5 5),Z1871,Z3826,(R Z6636 u104 104)⟩,⟨(R u7 Z716 7),Z2219,(R (R Z4803 u12 12) u76 76),Z7091⟩,⟨(R Z1070 u69 69),(R (R (R Z2716 u100 100) u114 114) u115 115),Z5193,(R Z1070 u69 69)⟩,⟨(R (R Z1392 u92 92) u95 95),Z3352,Z6032,(R (R Z1392 u92 92) u95 95)⟩⟩,⟨⟨(R u65 Z415 65),Z1975,Z3868,(R Z6762 u52 52)⟩,⟨Z811,Z2269,(R (R (R (R Z4864 u12 12) u53 53) u76 76) u117 117),(R Z7267 u104 104)⟩,⟨(R u7 Z1146 7),(R u88 Z2917 88),Z5296,(R u7 Z1146 7)⟩,⟨(R u62 Z1509 62),Z3447,Z6184,(R u62 Z1509 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u50 Z1729 50),Z3677,Z6376⟩,⟨(R Z492 u76 76),Z2044,(R (R Z4751 u12 12) u76 76),Z6865⟩,⟨(R Z913 u114 114),(R u63 (R u45 Z2404 45) 63),Z4934,Z7605⟩,⟨(R u121 Z1268 121),(R u126 (R u121 Z2998 121) 126),Z5464,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z70 65),(R u36 Z1819 36),Z3763,(R Z6476 u104 104)⟩,⟨(R (R Z649 u69 69) u109 109),Z2177,(R (R Z4781 u12 12) u76 76),(R Z6899 u52 52)⟩,⟨(R u88 Z1002 88),(R (R (R (R u50 (R Z2581 u49 49) 50) u52 52) u54 54) u58 58),Z5058,(R (R Z7810 u52 52) u104 104)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R u126 (R Z3210 u94 94) 126) u128 128),Z5980,(R (R Z1337 u92 92) u94 94)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R Z1922 u69 69) u109 109) u117 117),Z3830,Z6664⟩,⟨(R u7 Z723 7),Z2233,(R (R Z4810 u12 12) u76 76),(R Z7158 u104 104)⟩,⟨(R (R Z1075 u69 69) u117 117),(R u126 Z2813 126),Z5201,(R (R Z1075 u69 69) u117 117)⟩,⟨(R u28 Z1403 28),Z3375,Z6052,(R u28 Z1403 28)⟩⟩,⟨⟨(R u65 Z424 65),(R u7 Z1987 7),Z3876,(R Z6801 u104 104)⟩,⟨(R u65 Z843 65),(R (R Z2290 u76 76) u100 100),(R (R (R (R Z4872 u12 12) u53 53) u76 76) u117 117),(R (R Z7285 u52 52) u104 104)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R u121 Z2949 121),Z5318,(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u62 Z1520 62),Z3505,Z6212,(R u62 Z1520 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1760 u100 100),Z3713,Z6400⟩,⟨(R (R Z518 u3 3) u12 12),(R u57 (R u45 Z2095 45) 57),(R (R Z4759 u12 12) u76 76),(R Z6874 u104 104)⟩,⟨(R Z938 u3 3),Z2434,Z4942,(R Z7628 u52 52)⟩,⟨(R u121 Z1276 121),Z3071,(R (R Z5538 u53 53) u117 117),(R u121 Z1276 121)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R u36 Z1825 36),Z3780,(R Z6576 u95 95)⟩,⟨Z657,Z2186,(R (R Z4789 u12 12) u76 76),(R Z6912 u104 104)⟩,⟨(R u88 Z1009 88),(R u51 Z2632 51),Z5074,(R Z7824 u104 104)⟩,⟨(R u28 Z1346 28),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6004,(R u28 Z1346 28)⟩⟩,⟨⟨(R u71 Z332 71),Z1928,Z3839,(R (R Z6684 u52 52) u104 104)⟩,⟨(R u80 (R u71 Z740 71) 80),Z2241,(R (R Z4849 u12 12) u76 76),(R Z7206 u95 95)⟩,⟨(R u88 Z1103 88),(R (R (R Z2873 u115 115) u117 117) u127 127),Z5225,(R u88 Z1103 88)⟩,⟨Z1461,Z3386,Z6080,Z1461⟩⟩,⟨⟨Z440,(R u7 Z1995 7),Z3881,Z6811⟩,⟨(R u65 Z851 65),(R u45 Z2310 45),(R (R Z4886 u12 12) u76 76),(R Z7393 u52 52)⟩,⟨(R u96 (R u88 Z1213 88) 96),(R u121 Z2955 121),Z5333,(R u96 (R u88 Z1213 88) 96)⟩,⟨(R u65 Z1689 65),Z3585,Z6240,(R u65 Z1689 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u65 Z1700 65),Z3610,Z6272⟩,⟨Z476,(R u71 Z2019 71),(R (R Z4735 u12 12) u76 76),Z6856⟩,⟨(R u50 Z882 50),(R u126 Z2390 126),Z4906,(R Z7547 u104 104)⟩,⟨(R u96 (R u88 Z1226 88) 96),(R u121 Z2960 121),Z5401,(R u96 (R u88 Z1226 88) 96)⟩⟩,⟨⟨(R u65 Z62 65),(R u51 (R u36 Z1773 36) 51),Z3722,Z6440⟩,⟨(R (R Z543 u67 67) u76 76),(R (R Z2157 u46 46) u58 58),(R (R Z4768 u12 12) u76 76),Z6888⟩,⟨(R (R Z969 u67 67) u115 115),(R (R Z2453 u109 109) u127 127),Z4957,(R (R Z7792 u52 52) u95 95)⟩,⟨(R u28 Z1291 28),(R Z3121 u92 92),Z5758,(R u28 Z1291 28)⟩⟩,⟨⟨Z247,(R u36 Z1836 36),Z3787,(R (R Z6596 u52 52) u95 95)⟩,⟨(R u80 Z691 80),Z2207,(R (R Z4797 u12 12) u76 76),(R Z7017 u104 104)⟩,⟨Z1025,Z2710,(R (R Z5111 u53 53) u117 117),Z1025⟩,⟨(R (R Z1389 u92 92) u95 95),Z3335,(R Z6024 u52 52),(R (R Z1389 u92 92) u95 95)⟩⟩,⟨⟨Z387,(R Z1972 u104 104),Z3862,Z6725⟩,⟨(R u96 (R u80 Z794 80) 96),(R u36 Z2253 36),(R (R Z4857 u12 12) u76 76),(R Z7262 u95 95)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R Z5273 u53 53) u117 117),(R u7 Z1141 7)⟩,⟨(R (R Z1496 u94 94) u95 95),Z3427,Z6124,(R (R Z1496 u94 94) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u36 Z1723 36),Z3654,Z6292⟩,⟨(R Z487 u76 76),(R Z2024 u104 104),(R (R Z4744 u12 12) u76 76),Z6860⟩,⟨Z904,(R Z2396 u109 109),Z4923,(R Z7601 u95 95)⟩,⟨(R u57 Z1248 57),(R u121 Z2964 121),Z5454,(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1815 u67 67) u100 100) u115 115),Z3759,Z6464⟩,⟨(R u45 Z609 45),Z2166,(R (R Z4775 u12 12) u76 76),(R Z6896 u104 104)⟩,⟨(R u28 Z978 28),(R u80 Z2487 80),(R (R Z4975 u53 53) u117 117),(R Z7801 u52 52)⟩,⟨(R Z1313 u58 58),(R u126 Z3197 126),Z5956,(R Z1313 u58 58)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R u45 Z1876 45),Z3827,Z6644⟩,⟨(R u7 Z719 7),Z2220,(R (R Z4804 u12 12) u76 76),Z7146⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z2717 u100 100) u115 115),Z5194,(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z1393 u95 95),Z3355,Z6036,(R Z1393 u95 95)⟩⟩,⟨⟨(R u65 Z418 65),(R Z1976 u104 104),Z3873,(R Z6777 u52 52)⟩,⟨(R u1 Z823 1),Z2271,(R (R Z4865 u12 12) u76 76),(R Z7270 u52 52)⟩,⟨(R u7 Z1148 7),(R (R Z2925 u104 104) u128 128),Z5310,(R u7 Z1148 7)⟩,⟨(R u62 Z1510 62),Z3498,Z6188,(R u62 Z1510 62)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1743,Z3707,Z6380⟩,⟨Z493,(R u36 Z2047 36),(R (R Z4752 u12 12) u76 76),Z6866⟩,⟨(R Z914 u114 114),(R u63 Z2407 63),Z4935,(R Z7607 u104 104)⟩,⟨(R u121 Z1270 121),(R u121 Z3047 121),(R (R Z5490 u53 53) u117 117),(R u121 Z1270 121)⟩⟩,⟨⟨(R u65 Z71 65),(R u36 Z1820 36),Z3775,Z6484⟩,⟨(R (R Z650 u69 69) u109 109),Z2180,(R (R Z4782 u12 12) u76 76),Z6900⟩,⟨(R u88 Z1003 88),(R (R (R (R u50 (R Z2582 u49 49) 50) u52 52) u54 54) u58 58),Z5059,Z7812⟩,⟨(R Z1339 u94 94),(R u63 Z3231 63),Z5984,(R Z1339 u94 94)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R (R Z1923 u69 69) u109 109) u117 117),Z3831,(R Z6668 u52 52)⟩,⟨(R u7 Z725 7),Z2236,(R (R Z4811 u12 12) u76 76),(R Z7179 u95 95)⟩,⟨Z1076,(R u126 Z2818 126),Z5205,Z1076⟩,⟨(R u28 Z1409 28),Z3382,Z6056,(R u28 Z1409 28)⟩⟩,⟨⟨(R u65 Z427 65),(R u7 Z1990 7),Z3877,Z6802⟩,⟨(R u65 Z845 65),(R (R Z2292 u76 76) u100 100),(R (R Z4873 u12 12) u76 76),(R Z7288 u52 52)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R u121 Z2950 121),(R (R Z5323 u53 53) u117 117),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u63 Z1566 63),Z3519,(R Z6216 u104 104),(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1761 u100 100) u114 114),Z3715,Z6404⟩,⟨(R Z519 u3 3),(R u121 Z2112 121),(R (R Z4761 u12 12) u76 76),(R Z6875 u104 104)⟩,⟨(R Z964 u67 67),(R (R Z2448 u109 109) u127 127),Z4949,(R Z7683 u52 52)⟩,⟨(R u121 Z1277 121),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R Z5568 u53 53) u117 117),(R u121 Z1277 121)⟩⟩,⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R u36 Z1827 36),Z3782,(R Z6580 u95 95)⟩,⟨(R u80 Z679 80),Z2187,(R (R Z4790 u12 12) u76 76),Z6974⟩,⟨Z1012,(R (R (R u51 (R Z2634 u49 49) 51) u52 52) u59 59),Z5079,(R (R Z7825 u52 52) u104 104)⟩,⟨(R u28 Z1347 28),Z3319,Z6008,(R u28 Z1347 28)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),Z1931,Z3840,(R Z6688 u104 104)⟩,⟨(R u71 Z742 71),Z2242,(R (R Z4850 u12 12) u76 76),Z7223⟩,⟨(R u88 Z1105 88),(R (R Z2875 u117 117) u127 127),Z5228,(R u88 Z1105 88)⟩,⟨(R Z1470 u61 61),Z3413,(R Z6084 u104 104),(R Z1470 u61 61)⟩⟩,⟨⟨Z459,(R u7 Z1996 7),Z3882,(R Z6813 u104 104)⟩,⟨(R u65 Z853 65),(R u45 Z2313 45),(R (R Z4887 u12 12) u76 76),(R Z7492 u95 95)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R u121 Z2956 121),(R (R Z5336 u53 53) u117 117),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u65 Z1692 65),Z3591,Z6244,(R u65 Z1692 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u65 Z1701 65),Z3611,(R Z6276 u104 104)⟩,⟨Z483,(R u71 Z2021 71),(R (R Z4736 u12 12) u76 76),Z6857⟩,⟨Z892,(R u126 Z2391 126),(R (R Z4917 u53 53) u117 117),Z7548⟩,⟨(R u88 (R Z1231 u72 72) 88),(R u121 Z2961 121),Z5415,(R u88 (R Z1231 u72 72) 88)⟩⟩,⟨⟨(R u65 Z63 65),Z1802,Z3733,(R Z6444 u52 52)⟩,⟨(R (R Z544 u67 67) u76 76),(R (R Z2159 u46 46) u58 58),(R (R Z4769 u12 12) u76 76),Z6893⟩,⟨Z970,(R (R Z2475 u46 46) u64 64),Z4959,(R Z7798 u104 104)⟩,⟨(R u28 Z1299 28),(R (R Z3123 u92 92) u128 128),(R (R Z5770 u53 53) u117 117),(R u28 Z1299 28)⟩⟩,⟨⟨Z267,(R (R u36 Z1839 36) u52 52),Z3789,(R Z6600 u95 95)⟩,⟨(R Z703 u94 94),(R Z2210 u59 59),(R (R Z4799 u12 12) u76 76),(R (R Z7029 u52 52) u104 104)⟩,⟨(R (R Z1047 u5 5) u53 53),(R (R (R Z2713 u100 100) u114 114) u115 115),Z5138,(R (R Z1047 u5 5) u53 53)⟩,⟨(R (R Z1390 u92 92) u95 95),Z3337,Z6028,(R (R Z1390 u92 92) u95 95)⟩⟩,⟨⟨(R u1 Z389 1),(R Z1973 u104 104),Z3863,(R Z6726 u104 104)⟩,⟨(R u96 (R u80 Z800 80) 96),(R u36 Z2256 36),(R (R Z4859 u12 12) u76 76),(R (R Z7263 u52 52) u95 95)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),Z5274,(R u7 Z1143 7)⟩,⟨(R (R Z1497 u94 94) u95 95),Z3428,(R Z6136 u95 95),(R (R Z1497 u94 94) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u50 (R u36 Z1724 36) 50),Z3656,Z6356⟩,⟨(R Z488 u76 76),(R u36 Z2041 36),(R (R Z4748 u12 12) u76 76),(R Z6861 u52 52)⟩,⟨Z907,Z2401,Z4927,(R Z7602 u95 95)⟩,⟨(R u57 Z1254 57),(R u126 (R u121 Z2992 121) 126),Z5455,(R u57 Z1254 57)⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1816 u67 67) u100 100) u115 115),Z3760,Z6468⟩,⟨(R Z620 u5 5),Z2173,(R (R Z4777 u12 12) u76 76),Z6897⟩,⟨(R u28 Z984 28),(R u80 Z2493 80),Z4976,(R Z7808 u104 104)⟩,⟨Z1322,(R u126 Z3198 126),Z5968,Z1322⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z1898,Z3828,Z6652⟩,⟨(R u7 Z720 7),Z2223,(R (R Z4806 u12 12) u76 76),(R Z7147 u104 104)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z2718 u100 100) u114 114),Z5198,(R (R Z1073 u69 69) u117 117)⟩,⟨(R u28 Z1396 28),Z3357,Z6040,(R u28 Z1396 28)⟩⟩,⟨⟨(R u65 Z421 65),(R u7 Z1981 7),Z3874,Z6798⟩,⟨(R u1 Z828 1),Z2274,(R (R Z4866 u12 12) u76 76),(R Z7276 u52 52)⟩,⟨(R u7 Z1149 7),(R u57 Z2947 57),Z5316,(R u7 Z1149 7)⟩,⟨(R u62 Z1518 62),Z3501,(R Z6200 u95 95),(R u62 Z1518 62)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1756,Z3708,Z6392⟩,⟨(R (R Z514 u3 3) u12 12),(R u57 Z2086 57),(R (R Z4757 u12 12) u76 76),(R Z6867 u52 52)⟩,⟨(R Z915 u114 114),(R u63 (R u45 Z2413 45) 63),Z4938,(R Z7610 u52 52)⟩,⟨(R u121 Z1271 121),(R u121 Z3048 121),(R (R Z5503 u53 53) u117 117),(R u121 Z1271 121)⟩⟩,⟨⟨(R u36 Z160 36),(R u36 Z1822 36),Z3776,Z6492⟩,⟨(R (R Z651 u69 69) u109 109),Z2183,(R (R Z4785 u12 12) u76 76),Z6909⟩,⟨Z1006,(R (R (R u50 (R Z2585 u49 49) 50) u54 54) u58 58),Z5066,(R Z7813 u52 52)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z5996 u95 95),(R (R Z1340 u92 92) u94 94)⟩⟩,⟨⟨(R u71 Z330 71),Z1924,Z3833,Z6672⟩,⟨(R u80 (R u71 Z733 71) 80),Z2238,(R (R Z4816 u12 12) u76 76),Z7185⟩,⟨Z1082,(R (R Z2821 u114 114) u117 117),Z5206,Z1082⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),Z3384,(R Z6068 u95 95),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩⟩,⟨⟨(R u65 Z428 65),(R u7 Z1992 7),Z3878,(R Z6804 u52 52)⟩,⟨(R u65 Z847 65),(R (R Z2293 u76 76) u100 100),(R (R Z4874 u12 12) u76 76),(R Z7367 u95 95)⟩,⟨(R u71 Z1167 71),(R u121 Z2951 121),Z5324,(R u71 Z1167 71)⟩,⟨(R Z1574 u32 32),Z3531,Z6224,(R Z1574 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1762 u100 100) u114 114),Z3716,(R Z6416 u95 95)⟩,⟨Z535,(R u121 Z2117 121),(R (R (R (R Z4764 u12 12) u53 53) u76 76) u117 117),(R (R Z6876 u52 52) u104 104)⟩,⟨(R (R Z966 u67 67) u115 115),(R (R Z2450 u109 109) u127 127),Z4950,(R (R Z7774 u52 52) u95 95)⟩,⟨(R u121 Z1279 121),Z3105,(R (R Z5581 u53 53) u117 117),(R u121 Z1279 121)⟩⟩,⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R u36 Z1829 36),Z3783,(R (R Z6584 u95 95) u104 104)⟩,⟨(R u80 Z680 80),Z2188,(R (R Z4792 u12 12) u76 76),(R Z6977 u104 104)⟩,⟨(R u88 Z1015 88),(R (R (R u51 (R Z2635 u49 49) 51) u52 52) u59 59),Z5081,(R Z7828 u52 52)⟩,⟨(R u28 Z1349 28),Z3321,(R Z6012 u104 104),(R u28 Z1349 28)⟩⟩,⟨⟨(R u7 Z335 7),Z1937,Z3854,Z6708⟩,⟨(R u71 Z746 71),(R u36 Z2244 36),(R (R Z4852 u12 12) u76 76),Z7224⟩,⟨(R u88 Z1114 88),(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R Z5231 u53 53) u117 117),(R u88 Z1114 88)⟩,⟨(R Z1471 u61 61),Z3422,Z6092,(R Z1471 u61 61)⟩⟩,⟨⟨(R Z461 u12 12),(R u7 Z1997 7),Z3884,(R Z6816 u52 52)⟩,⟨Z864,(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R (R (R Z4898 u12 12) u53 53) u76 76) u117 117),(R Z7499 u52 52)⟩,⟨(R u96 (R u88 Z1219 88) 96),(R u121 Z2957 121),Z5337,(R u96 (R u88 Z1219 88) 96)⟩,⟨(R u65 Z1694 65),Z3596,Z6248,(R u65 Z1694 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z1706,Z3620,Z6284⟩,⟨Z485,(R u71 Z2022 71),(R (R Z4741 u12 12) u76 76),(R Z6858 u104 104)⟩,⟨Z895,(R u126 Z2393 126),Z4921,(R Z7557 u104 104)⟩,⟨(R u57 Z1239 57),(R u121 Z2962 121),Z5422,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1813 u67 67) u100 100),Z3735,Z6448⟩,⟨Z599,(R (R Z2162 u46 46) u58 58),(R (R Z4770 u12 12) u76 76),Z6894⟩,⟨(R u28 Z972 28),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z4962 u53 53) u117 117),Z7799⟩,⟨(R u28 Z1300 28),(R u126 (R u121 Z3157 121) 126),Z5799,(R u28 Z1300 28)⟩⟩,⟨⟨(R Z268 u5 5),(R (R u36 Z1842 36) u52 52),Z3823,Z6632⟩,⟨Z705,Z2217,(R (R Z4802 u12 12) u76 76),Z7087⟩,⟨(R (R Z1049 u5 5) u53 53),(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R Z5174 u53 53) u117 117),(R (R Z1049 u5 5) u53 53)⟩,⟨(R Z1391 u92 92),Z3351,Z6030,(R Z1391 u92 92)⟩⟩,⟨⟨(R u1 Z398 1),(R Z1974 u104 104),Z3866,Z6734⟩,⟨(R u80 (R (R Z806 u72 72) u76 76) 80),(R u36 Z2259 36),(R (R Z4861 u12 12) u76 76),Z7266⟩,⟨(R u7 Z1145 7),(R u88 Z2911 88),(R (R Z5294 u53 53) u117 117),(R u7 Z1145 7)⟩,⟨(R u62 Z1507 62),Z3443,Z6172,(R u62 Z1507 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u50 (R u36 Z1726 36) 50),Z3658,(R Z6368 u95 95)⟩,⟨(R Z489 u76 76),(R u36 Z2042 36),(R (R Z4749 u12 12) u76 76),(R Z6864 u104 104)⟩,⟨(R Z912 u114 114),(R u45 Z2402 45),(R (R Z4933 u53 53) u117 117),(R (R Z7603 u52 52) u95 95)⟩,⟨(R u121 Z1265 121),(R u126 (R u121 Z2997 121) 126),(R (R Z5460 u53 53) u117 117),(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1817 u67 67) u115 115),Z3762,Z6472⟩,⟨Z626,Z2175,(R (R (R (R Z4780 u12 12) u53 53) u76 76) u117 117),Z6898⟩,⟨(R u88 Z997 88),(R (R Z2501 u104 104) u128 128),Z5057,(R Z7809 u104 104)⟩,⟨(R (R Z1336 u92 92) u94 94),(R u126 Z3207 126),Z5976,(R (R Z1336 u92 92) u94 94)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z1921 u69 69) u109 109) u117 117),Z3829,(R Z6656 u104 104)⟩,⟨(R u7 Z722 7),Z2224,(R (R (R (R Z4809 u12 12) u53 53) u76 76) u117 117),Z7148⟩,⟨(R (R Z1074 u69 69) u117 117),(R u126 Z2812 126),Z5199,(R (R Z1074 u69 69) u117 117)⟩,⟨(R u28 Z1398 28),Z3372,Z6048,(R u28 Z1398 28)⟩⟩,⟨⟨(R u65 Z422 65),(R u7 Z1984 7),Z3875,Z6799⟩,⟨(R u65 Z840 65),Z2280,(R (R Z4869 u12 12) u76 76),(R Z7278 u104 104)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R (R (R u57 (R Z2948 u49 49) 57) u58 58) u59 59) u61 61),Z5317,(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u62 Z1519 62),Z3503,Z6208,(R u62 Z1519 62)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1759 u100 100) u114 114),Z3712,(R Z6396 u52 52)⟩,⟨(R (R Z515 u3 3) u12 12),(R u57 (R u45 Z2089 45) 57),(R (R Z4758 u12 12) u76 76),(R Z6869 u104 104)⟩,⟨(R Z916 u114 114),Z2432,Z4941,(R Z7613 u104 104)⟩,⟨(R u121 Z1274 121),(R u121 Z3060 121),Z5535,(R u121 Z1274 121)⟩⟩,⟨⟨(R (R Z162 u3 3) u12 12),(R u36 Z1823 36),Z3778,(R Z6572 u95 95)⟩,⟨Z652,Z2185,(R (R Z4788 u12 12) u76 76),Z6911⟩,⟨(R u88 Z1008 88),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),Z5073,(R Z7823 u104 104)⟩,⟨Z1341,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6000,Z1341⟩⟩,⟨⟨(R u71 Z331 71),Z1925,Z3837,(R Z6680 u104 104)⟩,⟨(R u80 (R u71 Z736 71) 80),Z2239,(R (R (R (R Z4822 u12 12) u53 53) u76 76) u117 117),Z7202⟩,⟨(R (R Z1102 u24 24) u54 54),(R u63 (R u51 Z2830 51) 63),Z5213,(R (R Z1102 u24 24) u54 54)⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),Z3385,Z6076,(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩⟩,⟨⟨Z436,(R u7 Z1993 7),Z3880,Z6810⟩,⟨(R u65 Z849 65),(R (R Z2294 u76 76) u100 100),(R (R (R (R Z4885 u12 12) u53 53) u76 76) u117 117),(R Z7375 u52 52)⟩,⟨(R u88 Z1209 88),(R u121 Z2954 121),Z5330,(R u88 Z1209 88)⟩,⟨(R u1 Z1672 1),Z3570,Z6232,(R u1 Z1672 1)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1764 u100 100) u114 114),Z3718,Z6428⟩,⟨(R (R Z540 u67 67) u76 76),(R u121 Z2119 121),(R (R Z4765 u12 12) u76 76),(R Z6879 u52 52)⟩,⟨(R (R Z967 u67 67) u115 115),(R (R Z2451 u109 109) u127 127),Z4955,(R (R Z7780 u52 52) u95 95)⟩,⟨Z1288,(R (R Z3119 u92 92) u128 128),Z5710,Z1288⟩⟩,⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R u36 Z1831 36),Z3784,(R Z6588 u95 95)⟩,⟨Z683,Z2189,(R (R (R (R Z4795 u12 12) u53 53) u76 76) u117 117),(R Z7011 u104 104)⟩,⟨(R Z1020 u92 92),(R (R (R u51 (R Z2637 u49 49) 51) u52 52) u59 59),Z5091,(R (R Z7844 u52 52) u104 104)⟩,⟨Z1358,Z3326,Z6016,Z1358⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z1950 u46 46) u54 54),Z3859,Z6713⟩,⟨(R u71 Z749 71),(R u36 Z2247 36),(R (R (R (R Z4855 u12 12) u53 53) u76 76) u117 117),(R Z7225 u52 52)⟩,⟨(R u88 Z1115 88),Z2878,Z5232,(R u88 Z1115 88)⟩,⟨(R Z1472 u61 61),Z3424,Z6100,(R Z1472 u61 61)⟩⟩,⟨⟨(R Z464 u12 12),(R u71 Z2016 71),Z3886,(R Z6827 u52 52)⟩,⟨(R u50 Z877 50),(R u126 Z2386 126),(R (R (R (R Z4899 u12 12) u53 53) u76 76) u117 117),Z7539⟩,⟨(R u88 Z1221 88),(R u121 Z2958 121),Z5373,(R u88 Z1221 88)⟩,⟨(R u65 Z1695 65),Z3608,(R Z6260 u95 95),(R u65 Z1695 65)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13463 ok13463)
