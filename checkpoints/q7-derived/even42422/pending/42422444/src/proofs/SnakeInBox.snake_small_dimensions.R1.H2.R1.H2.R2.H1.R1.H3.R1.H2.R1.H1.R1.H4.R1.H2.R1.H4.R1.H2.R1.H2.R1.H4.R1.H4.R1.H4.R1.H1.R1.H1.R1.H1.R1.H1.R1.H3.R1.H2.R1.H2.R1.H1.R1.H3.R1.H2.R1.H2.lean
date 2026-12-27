import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s17864 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 101164465258508) (lf 155653) (lf 155653)) (lf 12953460881) (lf 1843297) (lf 3514795)) (node (node (lf 1543675923) (lf 101166881308704) (lf 1543675923) (lf 1543675923)) (lf 1144019320927797406) (lf 16040878251) (lf 9371900838335818137628)) (node (node (lf 121506572181645) (lf 936856486981271620) (lf 121506572181645) (lf 121506572181645)) (lf 6375989323) (lf 17114783927) (lf 9371927868729675431980)) (node (lf 10847144912193109418018) (lf 8120967257) (lf 3195163) (lf 9150593983432754987092))) (node (node (node (lf 565253) (lf 828747003763834900) (lf 565253) (lf 565253)) (lf 135802505339063) (lf 123709958095056) (lf 3252619)) (node (node (lf 5704425491) (lf 828755800930730020) (lf 5704425491) (lf 5704425491)) (lf 5033730115) (lf 2089199) (lf 123157516910646)) (node (node (lf 6375858207) (lf 7969885257028256448574) (lf 6375858207) (lf 6375858207)) (lf 6510223439) (lf 16376365244) (lf 139650191573046)) (node (lf 24741897609229) (lf 12765570287955624935450) (lf 3195179) (lf 1103490769752735756))) (node (node (node (lf 85771571798148) (lf 8191048005539336503318) (lf 85771571798148) (lf 85771571798148)) (lf 4228210715) (lf 59930162274341) (lf 3539325)) (node (node (lf 12282224791) (lf 972878685722574886) (lf 12282224791) (lf 12282224791)) (lf 6778691653) (lf 974947) (lf 2080894)) (node (node (lf 1335331) (lf 8191327255104513048646) (lf 1335331) (lf 1335331)) (lf 981901281160872082) (lf 3187075) (lf 136352327729216)) (node (lf 846773498580074636) (lf 6241869853) (lf 3408183) (lf 1103500669115629636))) (node (node (node (lf 113261375897744) (lf 855768595756744730) (lf 113261375897744) (lf 113261375897744)) (lf 69823350956063) (lf 15504007335) (lf 7084369465202851627036)) (node (node (lf 86871888846994) (lf 972878686393663536) (lf 86871888846994) (lf 86871888846994)) (lf 663621) (lf 2007253) (lf 7822239236948668891180)) (node (lf 6778298403) (lf 9003002017000365523092) (lf 3195149) (lf 139652204838996)) (node (lf 11745452199) (lf 8523604059) (lf 3162443) (lf 6272559594774731063308)))) (node (node (node (node (lf 1161964990027153412) (lf 972854491231813644) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 100067571941522) (lf 53332690018337) (lf 3457381)) (node (node (lf 10134659219) (lf 114361557975072) (lf 10134659219) (lf 10134659219)) (lf 175926223028256) (lf 15973761194) (lf 100067101294636)) (node (node (lf 990895282651873420) (lf 936857586492899398) (lf 990895282651873420) (lf 990895282651873420)) (lf 7449862223) (lf 206716307161176) (lf 7822284278442500816950)) (node (lf 126456052433063) (lf 8120901717) (lf 3178785) (lf 9372062998708729348180))) (node (node (node (lf 13221601413) (lf 7969687075554907602964) (lf 13221601413) (lf 13221601413)) (lf 105015642841239) (lf 6913040483) (lf 3449251)) (node (node (lf 10182981046450943836164) (lf 882806693040783396) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 13624713411) (lf 17114718415) (lf 1572928)) (node (node (lf 12819095703) (lf 8191327250706466537534) (lf 12819095703) (lf 12819095703)) (lf 1728595) (lf 1720444884563640382) (lf 8412724203990356328502)) (node (lf 97318390292645) (lf 121510733439179) (lf 3178801) (lf 1103503964563554326))) (node (node (node (lf 253969) (lf 7305658333195195957270) (lf 253969) (lf 253969)) (lf 21072527386) (lf 1603340847750348836) (lf 3441023)) (node (node (lf 14564139157) (lf 7969876236634862157862) (lf 14564139157) (lf 14564139157)) (lf 116561454579844) (lf 2023669) (lf 136353669906516)) (node (lf 11208532131) (lf 12544200349672429731908) (lf 3285391) (lf 9371900858127027437632)) (node (lf 4228259887) (lf 15101305051) (lf 3391803) (lf 1103500669249847366))) (node (node (node (lf 5435957261) (lf 972862187813208090) (lf 5435957261) (lf 5435957261)) (lf 106115691372719) (lf 16577781959) (lf 105563585773596)) (node (node (lf 119857371898002) (lf 7674728336952530599984) (lf 119857371898002) (lf 119857371898002)) (lf 1663051) (lf 991351) (lf 8265006130714777223212)) (node (lf 125905692565667) (lf 6376071191) (lf 3211535) (lf 125359358771296)) (node (lf 16040452263) (lf 140202833862875) (lf 3391829) (lf 7231790286609372577804)))) (node (node (node (node (lf 1335443) (lf 855785093665898508) (lf 1335443) (lf 1335443)) (lf 1499191) (lf 12986944728738600517664) (lf 3309935)) (node (node (lf 10403111059) (lf 999903577189629984) (lf 10403111059) (lf 10403111059)) (lf 106115691389105) (lf 7315693613) (lf 119858310889516)) (node (node (lf 2214846487) (lf 972891881070067792) (lf 2214846487) (lf 2214846487)) (lf 16040730831) (lf 16712130745) (lf 9150449851752004452406)) (node (lf 11745468587) (lf 16711885013) (lf 3195173) (lf 9150621008329054142554))) (node (node (node (lf 17716871172) (lf 936830091722489876) (lf 17716871172) (lf 17716871172)) (lf 9076626847213796245654) (lf 1876195) (lf 3187075)) (node (node (lf 14295474325) (lf 7305766427282834440228) (lf 14295474325) (lf 14295474325)) (lf 14161600707) (lf 17114718383) (lf 126456722931776)) (node (node (lf 53328528777233) (lf 7969903274725300846660) (lf 53328528777233) (lf 53328528777233)) (lf 680003) (lf 140204310388927) (lf 9150620988537844842550)) (node (lf 95119232770189) (lf 999920078253867210) (lf 3309873) (lf 1103496268921569316))) (node (node (node (lf 647215) (lf 8191210135125922136086) (lf 647215) (lf 647215)) (lf 105565801250972) (lf 1099004218327990436) (lf 1277980)) (node (node (lf 14497022102) (lf 999900283755282474) (lf 14497022102) (lf 14497022102)) (lf 13826056386) (lf 2023635) (lf 126459138850916)) (node (lf 11476983971) (lf 121510330785941) (lf 3514795) (lf 9371954901322555981888)) (node (lf 7449468971) (lf 15101304989) (lf 3350935) (lf 1103512764549021776))) (node (node (node (lf 3288604689) (lf 855785094605422618) (lf 3288604689) (lf 3288604689)) (lf 140200686117023) (lf 135805726941383) (lf 116558702215196)) (node (node (lf 15944730714125) (lf 882809992917844030) (lf 15944730714125) (lf 15944730714125)) (lf 14698504387) (lf 8523800631) (lf 119858310889516)) (node (lf 1026915284114751620) (lf 6375923735) (lf 3326223) (lf 136354743648356)) (node (lf 1369121227842879504) (lf 140202699612367) (lf 3359063) (lf 7969660049559096819724)))) (node (node (node (node (lf 1089541) (lf 7305793435686459179020) (lf 1089541) (lf 1089541)) (lf 105015777091763) (lf 123710025179345) (lf 3391859)) (node (node (lf 14161240211) (lf 936857579513495584) (lf 14161240211) (lf 14161240211)) (lf 106115624304816) (lf 1648378493358686254) (lf 136350985551916)) (node (node (lf 4228112411) (lf 7305793463174249873470) (lf 4228112411) (lf 4228112411)) (lf 14966972615) (lf 25502253148) (lf 123157516910646)) (node (lf 1417261) (lf 52232909905947) (lf 3227943) (lf 9372063005305799114848))) (node (node (node (lf 1206988890464952324) (lf 891813891221798932) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 136902151184567) (lf 1859779) (lf 3416479)) (node (node (lf 1237015) (lf 8191246171619522560036) (lf 1237015) (lf 1237015)) (lf 8338874188302428700867) (lf 1958065) (lf 1835104)) (node (node (lf 10625756950164884652048) (lf 7674755370644922777670) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 14295916739) (lf 140204243271870) (lf 119859653066816)) (node (lf 846773498580123812) (lf 999919527894007962) (lf 3473717) (lf 134703329247300))) (node (node (node (lf 1695889) (lf 8781532967083465801750) (lf 1695889) (lf 1695889)) (lf 4362592287) (lf 61029808136231) (lf 136349911810076)) (node (node (lf 6107160603) (lf 7969885246033140170794) (lf 6107160603) (lf 6107160603)) (lf 126457663250626) (lf 1728691) (lf 139653412798566)) (node (lf 15235113123) (lf 121510330671253) (lf 3211529) (lf 119860995244116)) (node (lf 11879702699) (lf 6510338139) (lf 3547567) (lf 5682263784414951669772))) (node (node (node (lf 14026940557) (lf 7969849208440028119066) (lf 14026940557) (lf 14026940557)) (lf 1144019871287656622) (lf 2040039) (lf 126454307012636)) (node (node (lf 103914386186389) (lf 972881985465417790) (lf 103914386186389) (lf 103914386186389)) (lf 5436465223) (lf 17114800375) (lf 139649520484396)) (node (lf 56628540137507) (lf 6510288981) (lf 3227927) (lf 139654620758136)) (node (lf 12953460911) (lf 1144037465621479582) (lf 3318163) (lf 7231817308207136849932))))) (node (node (node (node (node (lf 286725) (lf 882782497342226444) (lf 286725) (lf 286725)) (lf 864788446912544912) (lf 53332690051161) (lf 3375461)) (node (node (lf 1812111379) (lf 891809487940616224) (lf 1812111379) (lf 1812111379)) (lf 1581121) (lf 16040681643) (lf 9150566931048665137180)) (node (node (lf 846763051944411276) (lf 972885284000301124) (lf 846763051944411276) (lf 846763051944411276)) (lf 7449731147) (lf 16577781943) (lf 9150593961442522431532)) (node (lf 100067236438178) (lf 991321) (lf 3244315) (lf 9371954912317672259668))) (node (node (node (lf 2483200005) (lf 7231817312605183361044) (lf 2483200005) (lf 2483200005)) (lf 101717107859607) (lf 123709958062288) (lf 3375481)) (node (node (lf 1946329093) (lf 828759099465662500) (lf 1946329093) (lf 1946329093)) (lf 5033746499) (lf 1958095) (lf 125356540198966)) (node (node (lf 10671579287) (lf 8191246185913173721150) (lf 10671579287) (lf 10671579287)) (lf 15101206735) (lf 2089087) (lf 8412670160794827784246)) (node (lf 59926403964965) (lf 122610379350227) (lf 3244331) (lf 1103496267310956556))) (node (node (node (lf 94567664820356) (lf 855766396733489174) (lf 94567664820356) (lf 94567664820356)) (lf 21072691242) (lf 1603340847750594628) (lf 3359103)) (node (node (lf 100066162565266) (lf 7969849215037097885734) (lf 100066162565266) (lf 100066162565266)) (lf 125908377182403) (lf 974931) (lf 123159530176596)) (node (node (lf 2617548835) (lf 8191291228506517274698) (lf 2617548835) (lf 2617548835)) (lf 1744981) (lf 3219847) (lf 139650862661696)) (node (lf 1433647) (lf 6510321749) (lf 3424567) (lf 1103503967650562116))) (node (node (node (lf 1187857) (lf 882790193923620890) (lf 1187857) (lf 1187857)) (lf 8523341879) (lf 16577847527) (lf 100066027552796)) (node (node (lf 981871590655615122) (lf 999900284157935664) (lf 981871590655615122) (lf 981871590655615122)) (lf 729157) (lf 2023543) (lf 8412535047308448284716)) (node (lf 6778363941) (lf 9003002018649834291348) (lf 3244301) (lf 125358956118106)) (node (lf 12819226795) (lf 8523604047) (lf 3195211) (lf 6493920523659648335884)))) (node (node (node (node (lf 1204357) (lf 828752500785184780) (lf 1204357) (lf 1204357)) (lf 2523172) (lf 53332689952801) (lf 3457383)) (node (node (lf 10403094675) (lf 118759604551712) (lf 10403094675) (lf 10403094675)) (lf 175926222913568) (lf 15973564586) (lf 105564659515436)) (node (node (lf 990895282651824268) (lf 972886383511928902) (lf 990895282651824268) (lf 990895282651824268)) (lf 14027448523) (lf 25233924214) (lf 8265006136212335362102)) (node (lf 1035927981531652258) (lf 8120967257) (lf 3211553) (lf 8412724223781565628506))) (node (node (node (lf 11074183301) (lf 101165002129428) (lf 11074183301) (lf 11074183301)) (lf 135802505322647) (lf 6778806339) (lf 3473785)) (node (node (lf 14295408787) (lf 891813892295540772) (lf 14295408787) (lf 14295408787)) (lf 14161584323) (lf 17114718383) (lf 116561118134336)) (node (node (lf 14966579351) (lf 7674737355146901635140) (lf 14966579351) (lf 14966579351)) (lf 696403) (lf 1720444884563509310) (lf 9371954895824997842998)) (node (lf 103915728511147) (lf 122610245066955) (lf 3211569) (lf 134703328296992))) (node (node (node (lf 385041) (lf 972878684648833046) (lf 385041) (lf 385041)) (lf 12953559213) (lf 15369789637) (lf 3539327)) (node (node (lf 12349259924) (lf 7674737338654227218470) (lf 12349259924) (lf 12349259924)) (lf 125357547602052) (lf 2007267) (lf 139652204838996)) (node (lf 11476967587) (lf 12544200349672429731860) (lf 3293443) (lf 8412697187890150195264)) (node (lf 7449485359) (lf 14832853205) (lf 3440955) (lf 1103503967784779846))) (node (node (node (lf 270353) (lf 999883785980084250) (lf 270353) (lf 270353)) (lf 106115691372703) (lf 16577781927) (lf 8412580074508629049372)) (node (node (lf 1286173) (lf 7969876242132420296752) (lf 1286173) (lf 1286173)) (lf 181424653688898) (lf 8121147447) (lf 9150449846254446313516)) (node (lf 125905692565637) (lf 5973270551) (lf 3244303) (lf 126458870415456)) (node (lf 16040583343) (lf 123710025195679) (lf 3424597) (lf 7305577262904345001996)))) (node (node (node (node (lf 1597587) (lf 882806691430170636) (lf 1597587) (lf 1597587)) (lf 34638307581975) (lf 12986944727638820388896) (lf 3342703)) (node (node (lf 12013723795) (lf 891820483057057824) (lf 12013723795) (lf 12013723795)) (lf 106115557171377) (lf 1957999) (lf 123156845821996)) (node (node (lf 4228128799) (lf 1071971072872398928) (lf 4228128799) (lf 4228128799)) (lf 13893198023) (lf 16711884985) (lf 9371810780636921724982)) (node (lf 11611234467) (lf 16711950553) (lf 3227941) (lf 9372063002007264231514))) (node (node (node (lf 1155085) (lf 972858889278324756) (lf 1155085) (lf 1155085)) (lf 9076653869361651826838) (lf 15369789635) (lf 3219847)) (node (node (lf 14295408773) (lf 7305793448880598712356) (lf 14295408773) (lf 14295408773)) (lf 15235342531) (lf 140203773452495) (lf 139650862661696)) (node (node (lf 53330676293661) (lf 7969930296323065118788) (lf 53330676293661) (lf 53330676293661)) (lf 679955) (lf 140204310257855) (lf 9371981917422762115126)) (node (lf 103915460059277) (lf 999920078253867162) (lf 3375413) (lf 1103496269055787046))) (node (node (node (lf 1216014783430770704) (lf 7305793441184017317910) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1564735) (lf 1892455) (lf 123155772080156)) (node (node (lf 14497022100) (lf 7969849217236121141290) (lf 14497022100) (lf 14497022100)) (lf 126457663250626) (lf 2023603) (lf 136354743648356)) (node (lf 12013854883) (lf 117112149942421) (lf 3547567) (lf 9371972915721065496640)) (node (lf 4228243495) (lf 14832803997) (lf 3408193) (lf 1103503968992739416))) (node (node (node (lf 5436088337) (lf 882806692369694746) (lf 5436088337) (lf 5436088337)) (lf 140200551833775) (lf 131407143297191) (lf 119857237147676)) (node (node (lf 51129237069845) (lf 891817192172601406) (lf 51129237069845) (lf 51129237069845)) (lf 119860593516738) (lf 974951) (lf 123156845821996)) (node (lf 125355399856260) (lf 12618104422856315781190) (lf 3195157) (lf 139653278580836)) (node (lf 11215908654132681342992) (lf 140202699612319) (lf 3408215) (lf 8191020978444014092300)))) (node (node (node (node (lf 106501) (lf 7969876222341210996748) (lf 106501) (lf 106501)) (lf 101717107957911) (lf 123709890961617) (lf 3424627)) (node (node (lf 7748434236364146507923) (lf 1071965570347876384) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115624272048) (lf 1648386740299874350) (lf 139649520484396)) (node (node (lf 6375596059) (lf 7674728344649111994430) (lf 6375596059) (lf 6375596059)) (lf 16040714439) (lf 2007261) (lf 125356540198966)) (node (lf 26941055131685) (lf 52232909840411) (lf 3309863) (lf 9372063008604333998182))) (node (node (node (lf 1206988891270283277) (lf 7969849205141493235732) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 16711622839) (lf 1859747) (lf 3441021)) (node (node (lf 3691241495) (lf 8191327236412815376420) (lf 3691241495) (lf 3691241495)) (lf 1613893) (lf 16040730801) (lf 1867876)) (node (node (lf 10625756967207516225564) (lf 8191264204709729747014) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 14295916691) (lf 140204243140798) (lf 123158187999296)) (node (lf 792728653582860428) (lf 1810525) (lf 3506485) (lf 1103490773510832196))) (node (node (node (lf 1433759) (lf 7674737329858134196246) (lf 1433759) (lf 1433759)) (lf 8523358271) (lf 13208400238163494748198) (lf 139648446742556)) (node (node (lf 6107127827) (lf 882806693846089776) (lf 6107127827) (lf 6107127827)) (lf 581701) (lf 1108019663920054450) (lf 139654620758136)) (node (lf 8338730055520019054755) (lf 9003002018649834406084) (lf 3227913) (lf 123159530176596)) (node (lf 11879702695) (lf 69825498701915) (lf 3457347) (lf 666609712812425228))) (node (node (node (lf 14027202705) (lf 8191210137324945391642) (lf 14027202705) (lf 14027202705)) (lf 1144019871287656606) (lf 2040037) (lf 136349911810076)) (node (node (lf 103914386186381) (lf 999903583229689918) (lf 103914386186381) (lf 103914386186381)) (lf 6376005711) (lf 16712130791) (lf 8412670155297269645356)) (node (lf 1324087980348203042) (lf 729173) (lf 3277079) (lf 8265123246295321624660)) (node (lf 106114751766673) (lf 9371954918371161129118) (lf 3408225) (lf 7305604284502109274124))))) (node (node (node (node (node (lf 548869) (lf 891789696731185164) (lf 548869) (lf 548869)) (lf 12282388643) (lf 53332690051105) (lf 3391845)) (node (node (lf 1812127763) (lf 107764488110112) (lf 1812127763) (lf 1812127763)) (lf 35738356162593) (lf 15235375275) (lf 9371981903129110954012)) (node (node (lf 990878240020267148) (lf 999906881764573252) (lf 990878240020267148) (lf 990878240020267148)) (lf 6375989319) (lf 1144050661371723958) (lf 9371954890327439704108)) (node (lf 126455515504802) (lf 6510288981) (lf 3277083) (lf 9150611997831264501844))) (node (node (node (lf 10000375941) (lf 7305604288900155785236) (lf 10000375941) (lf 10000375941)) (lf 135802102669463) (lf 123709823844560) (lf 3408249)) (node (node (lf 5704491029) (lf 7231916400593078714404) (lf 5704491029) (lf 5704491029)) (lf 97322144410151951708749891) (lf 1958063) (lf 126456051843126)) (node (node (lf 12819095707) (lf 7969930293024530235454) (lf 12819095707) (lf 12819095707)) (lf 15101206673) (lf 69826438225983) (lf 9371900852629469298742)) (node (lf 26941055082509) (lf 122610379350219) (lf 3260715) (lf 1103512759985618956))) (node (node (node (lf 94568470151309) (lf 999881586956828694) (lf 94568470151309) (lf 94568470151309)) (lf 21072691226) (lf 1603340847750594596) (lf 3383707)) (node (node (lf 12416376981) (lf 7305793449980110340134) (lf 12416376981) (lf 12416376981)) (lf 125908377182341) (lf 811091) (lf 125358553464916)) (node (node (lf 2885984291) (lf 8191327260602071187536) (lf 2885984291) (lf 2885984291)) (lf 51132995624981) (lf 3227907) (lf 8043735284817523802176)) (node (lf 3288719403) (lf 6510321693) (lf 3522871) (lf 1103512763743715396))) (node (node (node (lf 139277) (lf 891797393312579610) (lf 139277) (lf 139277)) (lf 8523341855) (lf 16040911047) (lf 8412535038512355262492)) (node (node (lf 119857371906203) (lf 7969849220534656024624) (lf 119857371906203) (lf 119857371906203)) (lf 729169) (lf 8523817079) (lf 9371765739143089799212)) (node (lf 6778298373) (lf 6376071239) (lf 3260685) (lf 136354072559706)) (node (lf 16040452267) (lf 105785658228184424664121374) (lf 3342667) (lf 828743704692031500)))) (node (node (node (node (lf 1335429) (lf 828755799320117260) (lf 1335429) (lf 1335429)) (lf 2523156) (lf 53332287299617) (lf 3260783)) (node (node (lf 12013707411) (lf 936853181466918944) (lf 12013707411) (lf 12013707411)) (lf 106115691421881) (lf 15168258218) (lf 1409068)) (node (node (lf 1302559) (lf 999907981276201030) (lf 1302559) (lf 1302559)) (lf 14027448519) (lf 206716307161176) (lf 8412580088802280210486)) (node (lf 1400875) (lf 136904298930389) (lf 3244321) (lf 9150593986731289870426))) (node (node (node (lf 13221666949) (lf 882786895388737556) (lf 13221666949) (lf 13221666949)) (lf 7010591510958326464662) (lf 6913024067) (lf 3506553)) (node (node (lf 117108525670547) (lf 972878685588357156) (lf 117108525670547) (lf 117108525670547)) (lf 15235326147) (lf 17114718439) (lf 123158187999296)) (node (node (lf 14966841503) (lf 7969885260326791331908) (lf 14966841503) (lf 14966841503)) (lf 6107603027) (lf 1720444884026638398) (lf 8486529194683838267446)) (node (lf 97318390292621) (lf 122610245066907) (lf 3244337) (lf 134705073340448))) (node (node (node (lf 647185) (lf 7305766419586253045782) (lf 647185) (lf 647185)) (lf 12953559197) (lf 15369789605) (lf 94568469331996)) (node (node (lf 14496743572) (lf 8191246172719034187814) (lf 14496743572) (lf 14496743572)) (lf 125358554259588) (lf 2007251) (lf 125359358771296)) (node (lf 12013838499) (lf 119311307530437) (lf 3318163) (lf 9371927879724791709760)) (node (lf 3154468903) (lf 14832853149) (lf 3522875) (lf 1103503968053215306))) (node (node (node (lf 401425) (lf 7305658335394219212826) (lf 401425) (lf 401425)) (lf 140200686117047) (lf 15503777959) (lf 9150449837458353291292)) (node (node (lf 18143888236565) (lf 7674737344151785357360) (lf 18143888236565) (lf 18143888236565)) (lf 1486237360290619458) (lf 8523800679) (lf 9371810775139363586092)) (node (lf 94569074278532) (lf 6376022087) (lf 3260687) (lf 136354475212896)) (node (lf 1450033) (lf 140202833862863) (lf 3490133) (lf 7453151215494289850380)))) (node (node (node (node (lf 1597603) (lf 891813890684928012) (lf 1597603) (lf 1597603)) (lf 1396180759832092710) (lf 123710025212121) (lf 3482023)) (node (node (lf 14161207443) (lf 936856480001851424) (lf 14161207443) (lf 14161207443)) (lf 869299194305118384) (lf 69826438291535) (lf 125355869110316)) (node (node (lf 6375612447) (lf 999917876880851032) (lf 6375612447) (lf 6375612447)) (lf 14966972619) (lf 1121531563521802424) (lf 116560447045686)) (node (lf 11745452195) (lf 136354476007636) (lf 3162407) (lf 9371972933313251541088))) (node (node (node (lf 9887652997286160605188) (lf 855785094202769428) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 9076653868811560468630) (lf 15369789603) (lf 3375485)) (node (node (lf 117108525670533) (lf 7969876235535350530084) (lf 117108525670533) (lf 117108525670533)) (lf 14161633475) (lf 140203773452463) (lf 1736788)) (node (node (lf 53330676293649) (lf 8191291225207982391364) (lf 53330676293649) (lf 53330676293649)) (lf 6107586627) (lf 140203773386943) (lf 9372062982216054931510)) (node (lf 103915728511141) (lf 999920078253801626) (lf 3391797) (lf 1103489672657010736))) (node (node (node (lf 1302673) (lf 7674728322658879438870) (lf 1302673) (lf 1302673)) (lf 4362592311) (lf 61029808365639) (lf 125354795368476)) (node (node (lf 1269787) (lf 7305793452179133595690) (lf 1269787) (lf 1269787)) (lf 15436669122) (lf 1859795) (lf 139653278580836)) (node (lf 15235080355) (lf 121510599237829) (lf 3383707) (lf 9371981922920320254016)) (node (lf 7449468967) (lf 1008927827197329564) (lf 3440961) (lf 1103512765488545886))) (node (node (node (lf 5436219409) (lf 891813891624452122) (lf 5436219409) (lf 5436219409)) (lf 140200551833759) (lf 9076870067985174806694) (lf 123155772080156)) (node (node (lf 18143888187405) (lf 909831590682116158) (lf 18143888187405) (lf 18143888187405)) (lf 1695823) (lf 7986798647) (lf 126455380754476)) (node (lf 1026915284114751620) (lf 12618104419557378146326) (lf 3227925) (lf 136354877866086)) (node (lf 1369129474381430800) (lf 1144037465621479630) (lf 3391835) (lf 8781316788803793485836)))) (node (node (node (node (lf 172037) (lf 7969885229540465754124) (lf 172037) (lf 172037)) (lf 105015777091751) (lf 1013431976714764496) (lf 3473779)) (node (node (lf 1220629) (lf 828753601907441700) (lf 1220629) (lf 1220629)) (lf 106115490054320) (lf 13503584176538181550126) (lf 105565330604086)) (node (node (lf 4228112407) (lf 7969876249829001691198) (lf 4228112407) (lf 4228112407)) (lf 16040845519) (lf 2007229) (lf 126456051843126)) (node (lf 26941055131661) (lf 12765570287955625001034) (lf 3326247) (lf 1103463281961631756))) (node (node (node (lf 95118293082253) (lf 693636808134836246) (lf 95118293082253) (lf 95118293082253)) (lf 16711688377) (lf 1876069) (lf 3473789)) (node (node (lf 1252030385236402194) (lf 855785095410728998) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 5704818755) (lf 1712305) (lf 1884262)) (node (node (lf 10625756967207516225552) (lf 7969930297422576746566) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 14698569923) (lf 140203706269886) (lf 125357211287616)) (node (lf 846773498580123788) (lf 6510321755) (lf 3522869) (lf 1103492972534120516))) (node (node (node (lf 1695903) (lf 8781541974282720559126) (lf 1695903) (lf 1695903)) (lf 35738356211743) (lf 16040911075) (lf 94568469331996)) (node (node (lf 10404368998033204142098) (lf 891813893100847152) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 663623) (lf 2040053) (lf 7084369473998944649260)) (node (lf 1351717) (lf 9003002018649834406036) (lf 3293449) (lf 125358553464916)) (node (lf 12819243183) (lf 6510338127) (lf 3408201) (lf 6051198665889813790732))) (node (node (node (lf 114361021636748) (lf 882795691481792544) (lf 114361021636748) (lf 114361021636748)) (lf 1144019871287591070) (lf 16644882660) (lf 139648446742556)) (node (node (lf 121506572230797) (lf 1071961177267748926) (lf 121506572230797) (lf 121506572230797)) (lf 7449747535) (lf 16712130743) (lf 8486457131592242069548)) (node (lf 1324114368627269666) (lf 8120901717) (lf 3293463) (lf 9371927890719907987540)) (node (lf 12953460909) (lf 1144037465621381278) (lf 3440993) (lf 7674539165976971395084))))) (node (node (node (node (node (lf 286739) (lf 936825693675978764) (lf 286739) (lf 286739)) (lf 12282388627) (lf 53332690018385) (lf 3424613)) (node (node (lf 5570224147) (lf 108863999754272) (lf 5570224147) (lf 5570224147)) (lf 175926223028272) (lf 15973761226) (lf 9372062967922403770396)) (node (node (lf 990895282651873428) (lf 1071964475802632260) (lf 990895282651873428) (lf 990895282651873428)) (lf 7449731143) (lf 2039929) (lf 105565330604086)) (node (lf 126456052375714) (lf 66526963769429) (lf 3326235) (lf 9371972926716181774420))) (node (node (node (lf 11074117765) (lf 7674539170375017906196) (lf 11074117765) (lf 11074117765)) (lf 105015642841255) (lf 1859683) (lf 3424633)) (node (node (lf 5704425477) (lf 855785095276511268) (lf 5704425477) (lf 5704425477)) (lf 13356277955) (lf 17114718439) (lf 139650191573046)) (node (node (lf 14966579355) (lf 8191291221909447508030) (lf 14966579355) (lf 14966579355)) (lf 123159329751184) (lf 1720444884563640414) (lf 9371927874227233570870)) (node (lf 59926403915789) (lf 122610379350171) (lf 3326251) (lf 1103489670912180246))) (node (node (node (lf 94568470126724) (lf 7231862349700968775702) (lf 94568470126724) (lf 94568470126724)) (lf 172627486654490) (lf 1603336999258325028) (lf 3408255)) (node (node (lf 14564139159) (lf 7674728331454972461094) (lf 14564139159) (lf 14564139159)) (lf 125358554259650) (lf 203417570787410) (lf 126458065109076)) (node (lf 2886000675) (lf 51132995510293) (lf 3260675) (lf 8486457142587358347328)) (node (lf 3288719399) (lf 6241820701) (lf 3359035) (lf 1103496271203270726))) (node (node (node (lf 3288473613) (lf 936833390257373210) (lf 3288473613) (lf 3288473613)) (lf 96114251527134608588390430) (lf 16040911015) (lf 9371765730346996776988)) (node (node (lf 119857237680274) (lf 7305793455477668479024) (lf 119857237680274) (lf 119857237680274)) (lf 1477229061658427460) (lf 8121147495) (lf 105564659515436)) (node (lf 10773348923200854310916) (lf 7986733145) (lf 3162383) (lf 139652607492186)) (node (lf 12819226791) (lf 123710025195727) (lf 3375445) (lf 7010429357724455305228)))) (node (node (node (node (lf 1597573) (lf 828759097855049740) (lf 1597573) (lf 1597573)) (lf 20669825044) (lf 12986944728738600517712) (lf 3285391)) (node (node (lf 14161191059) (lf 972881979022753824) (lf 14161191059) (lf 14161191059)) (lf 106115691421873) (lf 130857051963562) (lf 116559775957036)) (node (node (lf 2214846491) (lf 1071965575314260038) (lf 2214846491) (lf 2214846491)) (lf 14966989007) (lf 25233924184) (lf 8486367065097252634678)) (node (lf 1342097980676988962) (lf 15101272277) (lf 3277089) (lf 9371972930014716657754))) (node (node (node (lf 13221798021) (lf 891794094777696276) (lf 13221798021) (lf 13221798021)) (lf 9076653869361651925158) (lf 15504023779) (lf 3539321)) (node (node (lf 10537312389) (lf 1071957877390688292) (lf 10537312389) (lf 10537312389)) (lf 13624729795) (lf 17114718415) (lf 125357211287616)) (node (node (lf 999903581552459926) (lf 8191246189211708604484) (lf 999903581552459926) (lf 999903581552459926)) (lf 745555) (lf 140204310388959) (lf 9371972910223507357750)) (node (lf 103915460059301) (lf 122610245001371) (lf 3260721) (lf 1103489671851704356))) (node (node (node (lf 385055) (lf 7969849206241004863510) (lf 385055) (lf 385055)) (lf 12684992669) (lf 15369543845) (lf 100066027552796)) (node (node (lf 118759605059732) (lf 828759099868315690) (lf 118759605059732) (lf 118759605059732)) (lf 843847) (lf 2023651) (lf 126458870415456)) (node (lf 15235063971) (lf 121510330785989) (lf 3449251) (lf 9150593972437638709312)) (node (lf 4228243499) (lf 15101305045) (lf 3244351) (lf 1103500669920936016))) (node (node (node (lf 663569) (lf 8781442897289941483546) (lf 663569) (lf 663569)) (lf 140200686117039) (lf 131407143526599) (lf 9371810766343270563868)) (node (node (lf 18143888236557) (lf 7969885249331675054128) (lf 18143888236557) (lf 18143888236557)) (lf 14698537163) (lf 1040503) (lf 116559775957036)) (node (lf 125355869642914) (lf 6376022039) (lf 3293455) (lf 139653010145376)) (node (lf 11215908654132681342992) (lf 140202833862815) (lf 3539285) (lf 7674512144379207122956)))) (node (node (node (node (lf 106663500726404) (lf 972878683977744396) (lf 106663500726404) (lf 106663500726404)) (lf 1396180759832092694) (lf 123710025212113) (lf 3359091)) (node (node (lf 12013756563) (lf 1071964470836232224) (lf 12013756563) (lf 12013756563)) (lf 106115624304824) (lf 69826438291503) (lf 126455380754476)) (node (node (lf 2080595991) (lf 1071975470918910040) (lf 2080595991) (lf 2080595991)) (lf 16040714443) (lf 893021) (lf 119858981978166)) (node (lf 95669055742114) (lf 1794139) (lf 3211559) (lf 9150621011627589025888))) (node (node (node (lf 1206980094371930116) (lf 882806691967041556) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 12953526455) (lf 1892579) (lf 3391869)) (node (node (lf 954848892909928580) (lf 7969885242734605287460) (lf 954848892909928580) (lf 954848892909928580)) (lf 15235375299) (lf 1958097) (lf 1785946)) (node (node (lf 10625612834976808796176) (lf 8191327254005001420868) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 14698586323) (lf 140204243271902) (lf 116561118134336)) (node (lf 103915460010125) (lf 990912328639266970) (lf 3424565) (lf 1103503966308384816))) (node (node (node (lf 1433745) (lf 7969876227838769135638) (lf 1433745) (lf 1433745)) (lf 4362592303) (lf 61029808365607) (lf 126454307012636)) (node (node (lf 6107144219) (lf 7969876238833885413418) (lf 6107144219) (lf 6107144219)) (lf 15436726471) (lf 1859763) (lf 136354877866086)) (node (lf 12013887651) (lf 119311307415701) (lf 3178761) (lf 9372062987713613070400)) (node (lf 7449600047) (lf 1826911) (lf 3522881) (lf 5534689831825006821388))) (node (node (node (lf 11879456909) (lf 999900282681540634) (lf 11879456909) (lf 11879456909)) (lf 864796144030826654) (lf 1892581) (lf 125354795368476)) (node (node (lf 51129505521685) (lf 936853188446388286) (lf 51129505521685) (lf 51129505521685)) (lf 5436465227) (lf 974903) (lf 136350985551916)) (node (lf 125355869642884) (lf 1777753) (lf 3162391) (lf 139653412798566)) (node (lf 11879702701) (lf 1008928926708908190) (lf 3277151) (lf 828747003226963980)))) (node (node (node (node (lf 303109) (lf 7969930265536739541004) (lf 303109) (lf 303109)) (lf 105015777091735) (lf 123709958095064) (lf 3506547)) (node (node (lf 1946329107) (lf 7231871364596804927524) (lf 1946329107) (lf 1946329107)) (lf 1597507) (lf 1958119) (lf 1490998)) (node (node (lf 6375596055) (lf 7674737351848366751806) (lf 6375596055) (lf 6375596055)) (lf 1712209) (lf 1810621) (lf 136351656640566)) (node (lf 59926672416811) (lf 12765570287955625000986) (lf 3162411) (lf 1103473177566429196))) (node (node (node (lf 95118293049477) (lf 7010456384819777716246) (lf 95118293049477) (lf 95118293049477)) (lf 136352328261814) (lf 59930162520101) (lf 3506557)) (node (node (lf 12282159251) (lf 936849888703545382) (lf 12282159251) (lf 12282159251)) (lf 6778560579) (lf 15973613744) (lf 2031736)) (node (node (lf 10625756967207516209168) (lf 8191291226307494019142) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 14698569875) (lf 3162371) (lf 126456722931776)) (node (lf 846771849111306380) (lf 6241869909) (lf 3359031) (lf 1103496271069052996))) (node (node (node (lf 1695919) (lf 101165404782618) (lf 1695919) (lf 1695919)) (lf 69823350956087) (lf 15504007367) (lf 9150359765465805717532)) (node (node (lf 120407194837147) (lf 936849889374634032) (lf 120407194837147) (lf 120407194837147)) (lf 729159) (lf 2007269) (lf 100067101294636)) (node (lf 3020202019) (lf 9002984002601856041108) (lf 3178765) (lf 136353669906516)) (node (lf 16040468655) (lf 8523620447) (lf 3457353) (lf 6124985642184786214924))) (node (node (node (lf 1204243) (lf 891803990382395424) (lf 1204243) (lf 1204243)) (lf 9371810785588483047582) (lf 16040878283) (lf 8412670146501176623132)) (node (node (lf 103914386137229) (lf 891820490707484740) (lf 103914386137229) (lf 103914386137229)) (lf 5302214727) (lf 17114783975) (lf 9150539918246993887276)) (node (lf 1324114369164197927) (lf 794713) (lf 3162395) (lf 8412724220483030745172)) (node (lf 11879686289) (lf 1144036915530023070) (lf 3490145) (lf 7969687071156861091852))))))
set_option maxRecDepth 524288 in
private def p17864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4b413b49c583ba04b44e7474f825a1d3a0f8c145031e07c40b349c1894601824dbc5d10b3926ce04480c2866b04a419a49ad80260b424b3c22b0452136a4b2c31905b11d3e0f589648c8b0c6416b46418862123231fc2a70c7b0c641684139881a04e231dc46505b118e618683268c6f06dc290463388f605ba318c015059518a626e85208a87159c2a1423380ea08ca310c5350501187e29a82788c3b009c020417592d205d21fcc31b07f1186e2a585b284670714119461780f2010230ac0790085164e0e285928c270ab415584da8ab700c42bb855a8c2307140cd8593828a08ce4e4818e83e3164c2d1403583e200d2116c22d09a608ca2a0c11b0a81155627585548c1f04444d6457d839215f2305c3830e9d166e088859a8c0300ac0b645e18c52186a2e1c6290b85165631c85948a8b18842a245938c42164a2bac6210ae9159e31885668bb318c42f045d78bb2175a2e6c5d90b9916f62ec85bc8bff18042ff45ed8c0217b2152c6150549182630a860a8bbf18542ef45f98c2a18222a5c6450a9517462e886128bef17e430845db8c1e17da2c7c60f0b1d164631985908a33190428c459f8c7e14622cac6370a31163631e85188aff18ec28c44c78c3e131a2b9c61d098d152e30b84c6854b176c15240098a9600222a3c547001115162a28008826f01ac09b455b810a271229fc30d13950d76270835c88a3137c228436389c20d8a1afc4e106bd0d6e270835a86c313841b0451589ba1452216c2af12cd0cd60f589c0833f01c40878147038e020c076801d136e155c2ac855b0c6218cc310853f0afe16542cf85730b1a002406e89cd1366063c0548139085a0cd427a819f078618d209bc1370061287e21c8016820b092c0dc4103820a147c0814a1d839201c414281ee9437128429e45e58ba2179250cc14902e5285e05f809a942b015402c83fe8adb0c3c25f40538ada014a509c07b14230c3403049cf80f60c3c0304039939e00e2507c467030927c64f8813c941b0a8c176417f82fe014a505c07b1411178e31985e2941307640304a0783fe0182502c02f0595280e0ed806094030c3c1ff40078426001a00dc01b007127fe03c81c0939711b416b45718ae2014a2b3c56700a505de0bb817c8c3318e430c84c6937b007c01845b183fa0a622d6c9d70b59166e03581c7000d15f614281f4800f15f42fc859b02f6001c00189bc8afb15742be89ca82ff16c40bf49fd829606f24e7c9cf00a527ee01381b113f3052c0b645698ad2014a4ecc077040504de4ec81368ac7275c2b1439f877a0cbc1ec839e93ef0f643ca49f584b60a1a4f9c6470b9318e42e449f18af216324f7c30d13db0a9c16849eb8c4e17524f4c50b13cf146431286390c6d15462a885ec93cb076c4d445fd8bfa10424f1c4e50a1517d631c85f48c4f18a4313456f8ade014a4f0c237052d17a631c85e893bf13bc1ef852a93bb049414049db84c60912321c6450c86268a4e0c31100c116860c78053138216822ccc6210b3127662c689d78c42156a2e3c6450b8d275602e828093a7082c2b0c9a10a1507c60f88560939316840f8c9c903e126de00e8030935f26bc0f84635898e146431a86168c07131c4db860293a318cc2d045b18b6216624e7c5670c62157a2b5c56b00a527360a3817c939700c400080bc939318cc2d549c7861601822a4c54900a515e631085788b6318842b545498a9215b22a6c54d0b6126b600f806b0b0b00c402989ad0aad15ee30785848a9315242bd80bc937726ec2ca49c5822e02f24e1c237053916063198580938318cc2b445438b1204e22a0c08500a6159c2b485410a8616242c089bf82720f6406e49bd817a00c42bbc577137718c42ab49b98b1618cc2b949b78c8a185a4dac54d0b3505de2cd80530a9a15ba0b7c16f001a05da4d9c14702f526c60f789af80a616a44d6c6310acd26ae02a8057050126a60a48182934f1394294895392a614224c7c2a705a92556007801502d909ee272895484f309ec02d82788b8b129c29c45538aa617122aac2450b8e1554311850a82ab263c2e3415382a6055426d49a589ba08f428a45518aa218b24d1c4e50a5526264c485c6934318942dac6390b69153e313854f0baa0a1a4cfc4f3059e0dca4cec31f097d266e27e84dd047214524ccc969002d265e0a5802702e12656278852a8b7f19142df499382660a222dbc5b70512153c2ea49918c86263e32285b2931b08344b5c51912d616da30dc61b098d17ae31485ea931713e429c49898c8a188a4c3c54f0b86085a2f8c6450be1261631485b683f308040fc806093070934290498183c6065a4bfc50912fb103c2fec6270c5217f24bdc4f104be08524bcc37b12ef0cac1a449758016004c1644973903606944754971829606bc0cb4961855e25824b7c05500b20fda4b6c24b0a4111a6307857a85a70b4c22fc45f08d2136a303c5190c0e25ae314863a92d305340a784da92cf0c4c1684965863a01824b1c4dd09f214524b0c31305e5257e154895c87f30a9c16943f587f201741fa495d86160bca4adc30d05a1256628c82870c6e18e42e946358c8a18d24abc151032d181631c860492ab142c29489538c4625463228642929f0264071450d89d614324a6c3390676005a4a5c255048525260a881e10315251e1de83d9065e0e723a7c37f0e9d) (ReplayFast.packedGroup 6 0x2e261df8762970f060c23a4b8587be149a3bfc4f50a9517be1c0877e86f317bc1bc4b83953614325c0c4f90a6d2dfe18f8493097d2df60b1820a841f083c28c42b7802a003c15b499d83da26725bdc4cd07650ade15b82a9160d2de6164845096ef0e1c5bac0a515492ad655a8671078a1d6a55ac3c3078e19d2552cab515492dce273850a969b0c2c5a64b718a0214ea303c3870ed11116303844496df06ac25f4b6d929a0d6c1ae82a9015a005a5a2c25516892dae12f8b4496d3035c1244b3989d22ce25b3c09d04192d96278825f0a512d8e275850a96c3281c25f4b5f814a26820aac15504852d7612d89e316b7262412149a1841a26844f14b5989fe11d25a0cb410c91186e30d820c96af26442944aa5954a14225aaca9b0a1d238e312850e91bf16cc105488191be220420588e296a713e451149eb8f261e6c16783d912810a2e14589eb0a1529461958a5096a3003c0b94b4f899214825a6c317097d2d2e59180d08c87190c2844b49814a0de2528c0a509d229425a3caa50a192d16520850c968705ac2284b418c4e278a59fc5950c4a278a59ec4f90a7501d603a89ae9677139451a49e793ce143a59cc38114692cde09580c287430ef41d0457d80e215f259ac2ff141905c6017817081c7049c071499584be26521bcc3c306f12a0e03c8a828037019400d4ac7824e2b1a58ac46116292cce0f18970929f049c4a7495783c2255a598c31d165f07940304b2d81620d82595c26d15912ca60ed8188964f00440058172964b0bcc3204b239366034a50ec19b14392c8618e812d0a6a0fea0c0c147030121a601580b690130efc1e386728fff1ffc4048868963f0f3c1ae4ac781322b1a0b8c1a9089e052c0b84b1d87922c6e19b83b29633049c530403980d20bf401c495389ca254a513c27d144e09da326c64d02c6195258bc3d105992c5626784cb09aa054c589c1db03092aee27384291576142a569c45915a52c462ab8030961f0efc196834892a7254c2934ad782862b5a586c54f0a1d2c2e4da817c81c70ebc0714b0988361482583c16d08a12c1627084dd07292c0e1a084da8fff03d407687fe8b07047c05e4575815215d42c14b018426166a2a8c5510a1d083e2de820e95ff13a42844afd87ae107a57ccaf905be2bee16e891095f3242c57bc2e512112bd616e82db05be24ca579c7c705c21eea578c14702ed27360e689cc912b190c4f145618ac20832444c88905ba221a449c89305ba2252577c38f0591178e284854b0c45165e2f1859695db10a42214aeb83a6001a432c5b5041d201616d89008ff71fec43280f110091fee07a80ed0ff52ba626f852095cf139429349a384b6268a572caa50a1d2b8e12581fd05392b8616e82e111fd2a86550820a95bf097c4ca8add850e2b6e2eb864a95b30f342904ad7838e05da56ac14315a707540be4ad187a60d6a567c31b05b12b362368a8495970aa41794ac98a0214e2563c3ad01d12b1608f856e830307340c04ac3812a030a2cec59d0ba2126254fca9f09312b06520850e957f03e45304abd811603a255dc6250c0a110a55cc4a709fe14da55bcaa104192ad62618a9695670f442104a5d8862190452e8486956310c40c88488955f097c1444aad871e295a487c029008d241e48382db121d2aae1c885148b8b13fc2e2480d834a2032554c3930a29131e26385ed06912a9e1fb853c9057124c29448219056208407787e4954b18942da820c95471114550c5f90b712a7e2fb856e953b098c13d496b92d6082a54dc625153316d41054a97869617be10685bd0bdd117622e84da952b16342fc8442952713ac5494a919522085a549c2170a122a462a9862e8ffb03d407687fc8b3f167c1a44a8f8a3e0a72546c4a1097d20260788808951707840a881848aef15dc05e4a8983b62a12543c15702b2136a542c14903092a0e30a824f00812a0607d81b3008d29fe09280e094fb13b42944a7b86360b5a53cc1d9035229de0a581968c87190c3114a7585e6123a539c1dd04ed29c60f1806094df00bc227817294db140c26d4145838a05140cd818e94d7048c04880c294b70c4c52d4a69824a078c13b445588aa0dca1bcc32b06f20d2a533c3d1083d29961e7852094c70f3c1ad4a618116038252fc33706b529760f2897094b70abc16c42cd849e1482163c2c7001e0b3252cc02905520b222cfc5ed0b3d295e1e5833706b9295619b836094a7097c10b49858b9626141064a5186fa29341a54a4f8862121a2fdc5e907be17ec20743a187b60e82526c5ed0c5a1422525c4e50a1129260f1827c948f0cdc1d84a0783ee281a522c4ab095201841928420948712ac0304a4193d60a2251fc0b106b928f61be8a34947703240834a3983fa12fa51bc4a10a7128d64f3850894670c3c192806093bb078c4ee4a31801605b2517c029008128b601581729083210408b8a2c9083210441f811f10f5210608e811902422102516c11b02322142515c437090d23be51588ef05c6239a515c2db05be23aa50fc123012203824a7c3ad129d250e0148042927710ec50f4939861e0ff2238c47105f60c1449c447192860be449d446f88de11c426d4a2987a61482513c5010a6d0ace15982b109b50e76196839c82f7050c4de89bb02f52896094806085270a4c2904a23895e14da510c4a10915272e02f83269393)) (q (ReplayFast.packedGroup 6 0x2644296422f87ea0ddc117887716aa149c3cc875711022222293c3e107be1e32117c22f047d067e2db820a829b037c381819f07a205341bb84250c2a103601382348683124c244414d81be053411ac43108a10536381802702da00540a6422f818e08d20a6c19f07a21c0c23b84df004e05b421a814d004e185421083d702da00444fd815d068225a424484e30926149c54d85090f261e6c3c4832d04162e7c4cf414d804e18540b6801113f605741e88bd301fe108421283d707d6103406580c3107605240a6802713e608ba206c3d7004e05b40a4814d13f6057411f80c7081a25a441dc4e30912124c2938a9b0e0b14243bc45279322149a206c4d113e608d20cfc40d0e06037c23b84df086211443c080270086015c542870500ee05741e689fb0a4203ec07f839517be067c12d8a9b14961d020cfc88f10f220ec47288d3033e230a529c4f114a51cd612a8734881b103438180df086211440138aef15212d0612d828895df010c02c82f2952310c4527848d02960baa206c70301be1032540c8c311ca223c2cd884e93d70bc452748ed84b624a2474c8e905b623b2440c881050a2eea381c4310e05250e47c89150a4a245a384c3f513d51c0e06f8451036203f2380c4590dad1ace2728a91149504be060812e81bf11dc06f460b8a06081426d444b84b61c2206fc0df03321c0430583d10896277c52c444b8896182a353c6a704aa1aca225c3d101be06643808029084a112c356801515dd182e06f819909be182c52c894300b22b2c19b81991286016402a87028d3b098c12d869c92a72cdc06546ad85d6293a305c6bf0d5a182c527849317ae1b02356c6c1149e124c13d895304b60f7c3564a7d8462025426d49f380861c1602b805504f90bae24684a5032d037e06f84df05d629644a180591596250c02a805907a61c0438289df871e1092382c3370e070f4c1fe83b301f61482102c20513bd1c0601486148dd704ac06842eb8896037c26f8a4f091a124c25b84a3094a0baa374c2431312143a175c197002a06340148943059201541e9852115020f4c1758421084a0ffc1a683b685d70ff41da86e90df20bac5a0837f0e051ba637583df0e062d7437446eb8e0a0f6438042eb8df2254c17586ea81fb03f424449df840e005a499c30f064d1c460f481848e13098c38843a187be1c22123c327097d037e0148791049e137c2188a4f09122ac45e982e914b20aa40c68a8b03260f4c06f805d05de005c5b68a49126602b41e9824f048e041c04880ca848f28ec063823f01aa025c11a84e3048e1ab41d089e30e810e8631285f507421ce2123c9df04b6091c2e585cd0c4e192c4f1852b07c21e324efc25b048e173432589de926702b41bb83d3178224cc2e582489267189c5ee40df94b200f4127802915960f4c0308b6d01be0d5c08349318206033409180bf01d11e4623d879091d70f844cf479189be093c51487908f2f0f4c4a68017015a0d723c8c4a301fa06440c6824f09be12e429083d10f221e5c0e0815d13e61e0414f81550e810a7e54d8a4a8077206c49988eb1262019c17b803b053e0a8c567892c93e72f7c3c1c9f307121e0a3cbc03d02021e5c03049eb93d61e623cbc0d3047e0304066479189be093c29083d1072914b62968a7d0f220f6c3cb4bdf96aa1de25eec50f0ef127ce3c483850f311dee12d82428e130f843bd46498412184a2afc2630e110bae12d824313e614b2047c5c30c910236046808f09b500ee175855f00752f6e074810282ab082c12d815497ab26445b240fd849e03f425c81b881fb11dc0b48bd50862123418b824f09be129423d84b90a4206f41e683d301fa040401e82f300260ad40308bdb144a2f325edc3f5025e030421884df0412234628284da8ecb0f6c3b2487791f621dc12088d097b300f40844b958a16278c5ca4bd784b609ea5eac4df162d2f4e1e8852096832d045734bd182522f325e7c25f134d2f361ca80cc90ab0f444b6485390aa0b744294bcb82c624fa5e4c505150d1c5e1df8716978f097c143497392e622d24d2c393134929161e88a450a6d2d8e2de862f16c5190e2728642976f0f7c44a45d989e217822afc5d90abd178e27585e2967b2cf45db83f6978b058c34d4bc389ee17825e0c0d5020d2efe4ca89919322082a5dec0b107220d725ddc40b11ed2ee60f2898a976f262c18e8b3c976b0c541fb4bb382c62a8e551820a97630acc16c4baf80ba0c9a553c05f03ca2a9a5d6c4ff0a7117ee1c285fb12f1102620483b6960f004400a8340949b13a45268978947b13a451e4a6d81aa040a470c00d002a0b22217c4df085e29b23c1c38b0f051e061bf837b07061e02445c84b118223844458b0111f1223627284eb09ce1cca206c015001e10cc5834409862a0ff2203c407124e103444844078812101c4464bab911e249420589289753017c1fb4ba78162042a5d2c37706c52d9e1948b6695bb2d9412f8adc97470f7c1c0895296cf2d9c1b04ba182ba274a5cfc5b50be524fe54d89e2926b24d416d893e8d27058c349469982c61a62596c3d316591a460b18690851704cc1454b9d87960cdc1ad8a5717370aa45ccc02d05952e5e2728b9589ce1dda5c9c769078a19da5c8c73b078a19a25c7c76f078a19f25c6c3cb066e00bc01583608a9f153c2854b8b83da12fa345c1630d15) (ReplayFast.packedGroup 6 0x1fda387c75504c61c3a414c30d05ad200e56d8aae8ff31fe407880ed10051fe63fc80f510c5200640087ea904b1fc441480ef1065200641780ef10491fde40080ed0fed217e078885e8b5f163c2d74be9810a03725f3c24d02112a1e543819697cb0c5456542ad855a0b2a5f1ca87130107be2d681ee97c312f414d4bdf88c2136a41fc113107d2f761e7838f01a6107c066835d046e2f6e0958ac293bf0f3c4ef4bab8016004c1654649802a004c32449f1822227c405e413980e604e2203c40717552f5e0a881e103052f46184849c977b0cc42a24bbb87920fa41d94baf83d20622551c9d309822a8a5d3c0a5078e2a925b3c3d715bd2d5e18a82f289472d342518486963b09ac14d4b1b8a3e10822d8c24b0b612bbe0178636950307840304a5f8106043c06e4159832e05642434a4380f20c2c020800f05e529062188488947f1284244495787962c6a2eec5e90bb918a61e686289287230410988f892630f4c51f48ed8b9209121cfc0d7073d234e1e68982919f0f4c4c1483b849a0382047cb65011e25ea3cbc5b50a9616541dd8b668f23095410a47838942293a06fc3d701bd1db61e98bbc8eaf13f411d8aa8896b13fc25a85388e6b0294106470983f212fa382c02d05911c0e1c78b1e8bf7290428544a98952290a294c3ed144510ce138826f00c1104609983c508210fee244895708e90d061e185fa8463088426d40bf817e08c219dc0c101a105362c0855881fb040c53580ca818b04b413e40af86160c9a021c337067603a201dc043015e093c01d83d3174d00ee23b8529008602bc12783410382053401d83cd07a210c42198791097e22041fd87790e820e543c080c501f90d061a08529815e149e1278ae886830f440a683cd0ef20d0425e83950f020fd429387028683113c057824f15d200ec1e883cd015e010c12781bf029a0d0452d82a905e6017418a8a49072a1e0438487410a4e23b2238c7350ead0536057824f029a2ba207ec43101fa1e4453c84bf128622045244435886a14a20a6c3d1029a08d40ae893f08e103161e883cd007608fc10880af008603f43c88a8b14f212fc44089311492031412d8a8088e31e0c54c8625172e14220a6c03b015e05341548340829b00ec1e680af008605321a0c791149d05361648791149e0bcc02e876c824702c41c7841f02062b1c1ae40f984b62d5c10540af8076048c1a083771076010c26f80af17a610c45778a5714be00b407c82c3163a10941f58796815f048c1a0883b00860ddc218814d084a11c45488705096e02bc4694799894a230c25f47978f2e28cc0ca852d894a1222238c52d08e21c1620f83af020505363cc814c8247048c382834106ee02c452b47058f020d02091c123086208bc228412380760d040218baf086208bc38288cf029a1ab400881230162040a091c37701f203a409180cc975f20ec57449b9871e107a054c9b901512e7e0588aac86830d043604b6d934202745564aef886208bc2288705119e10cc52784b7084210941ab83ff024e040a1a0c43100761afc52586250c5e16d42eb83410d52096c1058b5d134f066c14343418dce2d7412d818d0682269a518c49f09111b6e0cd8242845f08bc53c86da93f7293c249825b134d27ce0c68242919f1c142db48a1840612fa406c8cf101a2282296c43108e21144016852d16f1264612d824491cb00ac085420380be080a469c9f90911230e0ec81df09111e66218879908e20adc25c8b790912223e006888983b2065a41dc3d3079a00ec41d814d8db60532440c055175d0536219814d08e121de03e806090771e64382476d801602bc5ed47658972293a382c43108a212e4527848905520764179820380b2080a01dc4df049a2f4c12684df1452093426f803b0a411b6e548814d0867128c5a68a4e807710cc0218705049a07f40de829903c62b8c0cc83cd02ba03ac11b89dd0502040c02a805d025a03241938477089e28e42418781007620ec3b687790eca1b6a41dc88d0f372a6c284424780ae017c123479994f21e4e218878d897212223c4c12501d11c161e684330e0a02bc4fc822e8e0b0f34219804302061c14074812317991c160088a308e0724dc36dc2e1128910ce12684df0866148231bc2a9002d16de1548b4d05e514b6154845088e314b452744338086093408083cd086611c4296c43105d614a6006801516f111c6021824d02020f345278433856e10c41178b7905e6003402f8196845f10c4244848d0946053615b82f2820307f40e040df860211c2021c043049a137c5148043049a137c06f814d07a208d40148a59059225d400a843305561ab401e81fd03720a640c68a4f04a6124c2518a7104d61e0410484db09c608bc080852c845f14a432381018b92090a06fc043049a137c5e98043049a137c06f81010a41037e021824d029a0f3406f803d03fa0a641178ae3046e2f44140452d8c4a1c12117c05f03d60c9c51c40df804e05b421a80de829b093457440fb856a0bca06fc9fb004e05b400a8aef0919010e0a683d301be02c41b0804309aa1142021c02709be03ec0a683d301be0d8419b86370c2a108450a804281f7053407d80ff87a62ba207dc14d07a6037c23b80fb01fe093c1b0836309a2135426c833706720ddc22882d502ba009c0b689fb0292122424984b7097208bc1298b550db6))) (q (q (ReplayFast.packedGroup 6 0x12c08c81d30fbe08ac2b785f700260bf43f9853108b20b543f545318a4a012c5e842fd8026259413ec8210fd508ae18383031829014e3fa8091002608ac27f805304c30bf418387ef12b61faa029c4530fea1f6408c804b0ade014c2fb858f093a14943f98bed023201bc1fe84010fb6096c09e422b812a024c3ce843709b5074e13080110305012e02581c30022060c02581d30fea075c4b441d38096070c0088a0e80971f7c0e387e300de070c02581d30fce01840e687e103aa1fd400980110f3a26040fd82771492081c29a8531095a1fcc04a8acf0fae0dc43f5404b8fbe15e43f781cd0fc2071c3f181d30fce07543fa804b038601fc037879d063a1fcc2e7828104fa084410387db05060a44240840b14fa08ac4f887d68b9f075425787f48af307543fa806f0622282a298c5310902136a090c1210fa2087c3f34267802a0b5210ec2fd060e1fbc50987ea8393148c3ed81110422018c3f181e900de01f43f2821d0fce072414282670b9e119c4eb8a851845155e08e89d703a2301c3f085570ace074c3ef8467151511ce16e87ea817b04740e88001003e02f43ee857915120b743f584730fea27b617e81d70ad504a63f381130fb501be03787ef02521fac02e855d85c215722d3c5a70fc5074603987da825301bc60c410d84261522037c1d10fbe043403787e7025a1f6c3f9806b02521fac4f684bd13de1f8c3f481c7004216124f6c30906022ff2094c06f0fce04b43f981290b530dc43eb406f981a27b43eb87db00d604ac3f981d10fbe074c08684b70afa1fd403785a893db07443ef810d15d627460368c0c8abb27b43f444bb80e21f6a0e8cacd03a21f6c035812b0fe604a43f3810d00b600c42ae89d70a9a27440c18bd702921f843ee8a1d180e1f8c18482fb0fea12ec3f749d184c207424b4c3ad0fcd183e236818483a31f6c3eb806b03a21fd44b4814902a21f743f0801f006215742a689d10fce287460d41d18c1e0744566c01f159a1f720e8c10d00d607442ad85850fb2075c09287e692d3016c507460f860e0c0c4b441d184222f5c3f081d100b6060c0a487dd0312183c1838c12984b12f43f74acd80b6052456687eb05b629bc3f44c23937a1f72610c1771623159c0018b10982711b43f54a75875629d24e8c46702a21f840a487dd002a2b3c3f5837106d61fcc3f8874f025a304c4e8807c838b07443fa81c50fc6119c6094c1f8252030a0e4c1c903ae1f8c3fa807b0622280a60ecbd70fc1306e25c87e2982f100409e4c1380c601ec3f787db18261f7c02b8c1b0fd6305c0c24c1b80f6306616e87ee982f005402c82d8982b1fb452d87ea982704440e6817b0c1e2bac10882fb05fa1f943f387f30fea187e148861e98230dc424d4c0f822a1f6a606c4bd0fc5302e25b807c980f073c2b547cf94321f3a5fec7ed0fea29862328a5a9433031c3f24a0b838e07343f18a0b0fc12746188853508320ff24b4c9bb0fd51f3e17a879d01a6089410d87cf0fde0be417e87eb0fea11945d847cf8fe21e74069822504360b7c3f585d18566256a2d5c7e504461f5a2d3c4b90fe915a60cd87e08937030c3eb426184461f920a2c1c5028a066c2d389d10ba216ac2b4849b04c207ca1d6c21d0fc908a6017879d021a04540898111021e1fcc3f387d70fb20c3c20c809107fa0fdc5358533075a08a44b487ce8283071c0bb89af0282051c0cc89810fc126ee21687ec800f001c3eb49858fb2043c3ed48218fca031c16f87f08fa31f6c0878a6b0fb11f3e30980168f67261412247b1849e260222ec46308b91d4e127803d02151cce1ae893114c115b603084a90ada288a387c4910df103d607a88208e1b1c3c12a87328ddb1cbc12a87528dcb096c131870c8dbb096c387447188e21b7413186ec88e3096c12a86e48897112c23847a58a1a1cba385c2630e151e8e03886108c770abc31d47a189be286201cc1d5007106b65fe87ce803706b400d406f8612159a00dc7b109be137427084bd097211f4229801b0f461f4403787b308da1f1c3cfc2db180d01be03289ba8037137426f847d09721ec403782dd0f3e26f40cc801a8f3f114c3d287a108da1e7c4ddc9bd13762b523d8c7b10972137c2708c0b058e1eba605c4cb035212223c6c02d016d06b60d684cb0f191ec625e84df09ba0b8423e87b103521fda4dfc1170af6163c4df4c0988420e52603c2c70f7d301626f84e1058d126e0e8849a874f049c1d380e49807025c07047498e4a09543a4468b8d161aba600c30f11020ff22bac57501b920961d28be4900714344c4894a8fff1ffc4124801900626523fdc7fb10012dbe2508b6f147d2ffe00a801304112d0e1628b42837f06fc58ac0770081027e04f820c8ac72a2c58a84888037158c00d464f814a193a5fec2dd0f912fee27589d28d271a4c3664bf989ba13843c04bef89222fba301c603088514b6265852c8bf713ac2fd4bf7864a10925fac0a50ca52fce21b848897e300f40e04a2989c2093c5144bef82c62a8a113c4db08ea054c1134631801a18c2113c1e7044e060a5f6c31d062a28aa422c117021e046c42241ef83de26f25f5c4e107961482573c3db15cd2abe27483d912fd28c628f81bc90c700b41ad485f84c6090a3fbc437146103d607a885f0fed185601286149067127c51547558a3a146c08340f581ea) (ReplayFast.packedGroup 6 0x48404887df038e12ec09880070fce01bc17d830906021fbc3fa87ed03d6271a098c04b00de1f3c0614099809601bc09882110936025404c413181221f7c16e87ef0242071c04c84bb05b61fa416f87f102f61f7411487da813712dc3fa4099824202443ef81c7097602643fa8459060e308204cc2dd01350246090809103d22e2c04c853f0fd5026604881e10fc207a43fa8099060e079c3f38121097604c40a287dc82630524537409985b61fa2048c06f01221fbc4e387ed026202643f5413181221fbc0378a10813302443f7806f05d202643f9830f150212dc2454099809601bc1b880988123024423941218fc6050409087df03b602462368090824330343f781d10fc60504098806f0fca0604504817105ea0c6418d87dd0fe61fd40a18ad503aa26d4090817683031f9460687ef03a21f8c0a0813100de1f840e689cd0b3226d40c0806105ea0c642b787f30243048456287d6830307440ef81dd0fea1f9c09489ec82e330343f787e302e2054e17087e8828312f460c87ea8263309425c87f502621f7c22c87eb08a60b844c787e882633094229847303b60242086c153030902662d58c108123099c30740078fae0474003405383b60982026c06f009a077c4e7404d8fb61f8c02982f500de018404887df013201340e48a3305ea01bc1fe404d8fce0a14029804d00a226a43ee846703de25242b440998fb60bd403780530a6a0ff40378a328123014c0378b010fce28cc29a82f507f9014e0f481eb0fbe2c043f3404b802605043f580910fb2012c17a830505fe1fcc0e987ec809702643ef82a10fe605043f580530fae01bc1b587f10096074425d81310fde1f8c02f84190546077c0ec83f70fea1f8422c81810b2e084a025c0530fae02540c38211021a1f9c0a087eb059e02643ef80910fb2012c0088af102ee1f840a1898114d21f7453c8199050626c43f1410d80a61f5c04c87df009601fc086418780a6061c3eb409985421fcc04c804b03b61f8c25d80530fae079c3f3811d0ae2179410985670b12017c03787db050a047460b83f6842702443ec81410fd60e5c1d78b350fd9026604887d90132004c00580110f3a060c0c284610c15074e1d782f2826301bc03181d100c20c3c3f7409b896e1fba048c22b03a61fd404887df00a61f5c08b81410fd6012c03f806f03be04c404d806100f61fbc17c87e506e215243f982110426187c3f3409b83a61fd402987d702821fac18e809a8457014c3eb80910fbe090410987e7042208ac0e987f500de18843f982a182821fac02985a884831f8c04887df00a61f5c2cd87da8457074c3fa81eb03ca09020e9c0910fbe014c3eb811702821fac0258459060e074c11587e309760a8410983130fcd08ae11581d284831f8412087e683a7074c0a087eb060e02443ef80530fae045c025856f136a2c4456942a182820b4c3f541d382821fac02987d700de018c0e880610fde0c3c04dc3710fe5024600881d3012212ec58987e2812303540e9809b00220244150409b82821fac02987d7002201bc17a8307060a0be43fa87f30fde07a44e7818b00c2081c04d833f039228520e9c01103a6079c130c3ad0305074e0e987e708ce09840a087eb0fea0b4e18382a180a61f5c08b818684c308445eb83e48283014c3eb809500a61f5c13082fd0fbe1f9410987e705a60a842298211009601bc18981410fc60a4413b414189760b4c150845300a61f5c130821302821f9a189c1dd03c61f8c3f084bb15e10bf623682a085a7004c17a82d08547014c3eb806f138a01ec3f38a0304261f7a150c01305a909864d683190fe6014c3eb82f5023e0c343f781d1030f01fc0258548812b04443ed40918422061a029c01300a61fd4048882105f9024602982a10fe9014e04887d900a602543f1822b83ba1f9c0ec83e4812b08ac3ef8011012602543ce87e50446061c2358bde8457004c13084bb0546014c04a80930096004c2b7854d136a08ac3f3857d0fb508ae02f81e30fc2051c569822b0fd50a8e048898484571e741694053812a024c009879d00a6208411542a18f3a024c04a846f04f908ae16987ea80a7014c0e9c1d113a21fba029c0530fce074c3f2821f0fa1074e17a81d30fbe02443ec804b0ade15c42fb85e504561fd4150831305450a8604887d900960bd40e987df0ae2179411587ed0fea0bd402585710bca15bc2fb8a4f05420e6c3f9831905471fac22c849885430bd4009800b05da0a8416587e884570bd418d831d062e1fac3f982a30fd9014e04887d900960464029813104560bd418d831d062e15c43f587f30fda1794151c39b141908ae029809501261e7422e805301221f6411585250fd908ae00980530a622b3c3f5813101221f640258119012602540378061045615c42f282a300de1e7417683970af2136c24083e48af314bc1ff453180a604c404887d900960464009806f00c208ac2b885e50fe614c43f6839b05da0a8c17e45318fb2149624183e584821f82115c22b0fe60c1417ecacf0fd508ae0378acf0fd60be43f7832509420ff2098c06f00c6074403083110fdd014e04887d90232074c3ef804b00fe01bc3fa805300c6074403087ef061a0c3c3f587f308b21494098860d17a104c60e887ef061e1fcc18587ed073601342bd85db01ba0f9409887da80a71fd402980910fb2)) (q (ReplayFast.packedGroup 6 0xebc100875517b22f9c30a84be8bfb128450d853709a2133c28083b314d228fa2fbc4a107d2161c23f8a1b09a2140451f8a691775130e2cf84c314691796214877f11bd07ae13681ea87f710dc1fd45dd831a12222edc42d07f5173e2948a3316c116ae0f181590b2e2f8a2d4c23b12c515de5108577147d169e23e859d9572171409684a709fe10dc41987f717da25842cb82f314e22d641fd8227001e07fc3d0851d13fe12fa2ccc43710662fb44b082f3002a2e1a2cbc4d101f612cc511440d84960a72023c047121e103223fc3c907d2135426783b108fe161a2c7c9930822094c1eb8a1a8b1310c451f458787d214da2bec06f090d15de21c8b5682f70fa420f404f80ca05ec4de804f0aed15e616d88c68ae30f5c4bf428d9216230422c8916827f0f5c533413b851a1482024c13f009204ea2b7c2db113115a61e485208acf0f2c52a456584aa269c4a54107820e2a0c081455d849e06e21b5c36b10a115461c082128a930df42a883c70a91156e4a1884a8ab313ec28a45579156227422c88ae8a9b12b45ac454986fa25da29fc36b109d14c627384eb0d490796243848d03ca2a1a1b1c3d306c503c629880f101de20c2298c00101da201a292c19b101512ee26d84b387560c5407d44a58d0e0f84341407380e627b224dc94d06c10dae1b5837106d224821b5c92306d624a224cc32f0e890cf619f833d002d02e605c8111108a047c435448f8a720ffa239c6710cf6202451e446f90d21e34228446d847613f45554467864a12fa230ca270a790a9e16787fa829b051c0e6818e803b0a9c0a6801c823b10ec0c98488822f118408b8111023a2182230c461021e04644214461907e20f222ec1251805100e1f0879487cf1d7c1e3867a87cb10e4178848e876b0bbc1da4231840a08c21dac3c907ce0ed21d6c10302160f343c4401d803a01ac018436586ca0da4426439b849e19ea1a3c37b12f21774173431d8a020fa429d431b8326056a189c4a10a6d0c162568a2a85670f6c15942ff8c82290418b82f285fb147c3238afd13450bde5b1820c816f004c00780b684c70bdc131866e85f725d43c6426384c6198217cc25504890bde12d82550ccd0bd63b7867d04ce1d82176c737174e19a20f4c559006100d60778034831725240c581e914810b4e0768b408567096c32142b18dca1bb2059c141076d025e04b80e6815702ac0598016855b13bc5c2427d80b609f210ec4cb043906c60d88996820b07f408242a781da297a151c23716390a861e58a46852b01e4517412387a2048a13ec26f154d0406125810084cf0f1c5bb4261854e0ac41b04241890e123418d8b2e845705bc0b9814b146101be1d7806e845300ac4cc422380520aa41654067851e148201ac0670069072657a81c905c60b9449541c9839224b210fcae11211087626784d70135084e2fe8afe83df07f40b6810083d709344f041e7826620020f0c4ef04b627d456d852a83bf0f3c1c6875703bb2b0c4d9835c83b70e3c49841d9813a2f020ebc25316e1074e1e789b883a3138453241c985c224f20bacb8d02e9014e1258052829f053c2268a2c833b067455d41c5868e2aea0cec2bb16e618943cb8622830f0fc4511418397fe0aca0c0c4eb13d105fe44a8403080a2b020bec163153105de21384c1105612220b8c38115fd05b60b789fd02e5054e2338bae82a313fc1f684b30a6d051627389d28283038407381270761048609086ba806700cc0ce880c82630acc168412983ce2722090c2c10d69044e2508b2a81d3092c5f540bd804a185a04dc2b305a902662468095862e2b2a048c4a5138101ee127810680df049c5da40698e221222029c1fd0529014652782ad090d012e294803797ee0182003c24d0531001617d8069073603742c3857b0bca15941768005006d000e01486368003012c10880030fbe02443eb8001000e01444f287dd038a3072028c00100a2001a025c001000e012c028c7e300fa072c04d404b80061f7c00080910fae001c02887e700961f840e287dd0292014a025c0510fce000c3ef80910fae001c031804b00de054404a87d90ab6006400f87dd035205b2028c00700f61fbc00187df01221f5c000805100c6075c05e87f50aae00c204aca7f130203a41e68752809b08fc28980cc800700040e381d50b4d00060008095000e01f400187ed009a04c2001c0910fae0c0c1808002812b000402687eb000e016402b806f00f608743f782f70fea18ec3f6404d81221f5c17c8307060a1fbc001c7f5009a1fca000c0910fae025400187df01221f5c00380630b0a000400f85490fba084404c400381221f5c04a800700c601642b585850b32000c0be82cf08a60b5c3f540998292001c02b8182812309f450c804b00de030c3e78211000e018c02c879d01221fbc03d87db01a61f8c111821f044a086c3ef87e71762071c089845302fd024617287f0800f02643f58091000e0c6460787f2800f001c3f780990aba1faa048c0070fde054c04c87eb054e02643f582d508a60502003c4b701321fac0a287f501321fac186806f02e204a453887e101221f7c0038121038e16744e64171828202643f5814588a620a20a0c007024202443ef81c709763082098c42d0fd5001e04c87eb000e1fd418189ba800f05043f9812101221f7c0e384bb0262001c3a787e68283) (q (ReplayFast.packedGroup 6 0x1ad2269c4a111ca17dc258c39501a503ce2578235058610c426f80f303cb136426981e505e6017c02c805d150e21621a6c94d11a103ce28384b1111a142431285c90b6a08d411f843109be0d3407944b1846a128447284af84a22faa238c235086223844ba88cf096212bc0cb86d88543069440e42638542293a079c279046a243c456881711f211c413181a1034e279c10680f304910d361a688d08637054c18d485b8a0a216a472ca4f11be12fc1018aca91bf12dc4af8a4e91bb0e2458748db89221b7a444c4910d191e4e4448792919f2904527819700be2b2a465c41f0256033244bc431112d231e25b81c887fb09d41fe48518942214451044398872128429e8a20918b296c567848a88eb10dc23a463b894218ea25ac5330a6a173a137c26f096907de02b81f703c61f42457c4ff095a0c14428896c9157135c2698861032228fa398c4f709e61cc244ec2f3149d226e2508a21090e133c3054899894210c45208a4f11320bbc02b83270f31226653b8435032d218e2568bf315722eb40c88862897713fc21b8ab909760c12405c80b11d1225e42d84508c17182c43040e580ba0392430c4a110c228da449c2b9002d0b2e26a843905960d82443c79705521902150c52f054121ae05e842490c70fbc13b44af801e003425884af032e0bcc24645918912122c21c82f283d316440f44861939214da42ecbe5090d216e3098b0290b3024424442b9867a0ae2429c12b143e255a31dc93b0c76005a428c3a50a6d14f65ab82f30a7a01745134129895a13fc55c81290a71213e00a895c8b5712842d585368ea30954549470b8ea2096c385484d89221bca425cb9d0dd9211624886e6908724ec372456f91260b842b7454984c6157c2a4844a90571f8441587de87f3296c1fc84868e4f0954393482d90b20b6c42e42d994b60b6400a882c907f038c0a046eb8dd62d2a41ec953084120c613182a70db9208e4118884905f225c16d889a8ea31d4412a872a905b10e417547858eba1244377475f80ba2d2a15cc2f1057106fe0df81b88e931d7c41687848abf1d2412d855e905b0b043b8475f85821d7a415c25f0fb1208e16d888685b30b645678a5b00be0562175c2eb090d014631b82eb00a11e3e4fb878e8f430bc43d0440988120eca410c2c10ddd207e160875a900f113c23e480580aa0a023fcc805103d03be07782db05c2247a077c91b05ba2462000c7fb05b61fe4000880701de208a405c2e105ba239a403c82d05b620ba1d6c3ad05310fee24f83fa900b0b9416e881c8feb10b453d8a4e82a72f5c0a98a408fdb1fb442947f3879e25b236cc2350c6e19022d6c7f7148211f21a0c42d08ca293a0fac6cf0d8e0d0436c403180da07d42d680308fe3237416d88da8fdf2cec36545798af20b8416e88c48af315e446547ed85c20b6c42d421f843e2b8440245f985be2bda2cfc64514f62e022c6c05f13a9110e2c685f90582110c262859e8fd70df43ae47e98e720f0433445878a02161a169c99105a6083238bc7170e29150618485408fcf137c5e9462b940e2fc403044738a2e11ca2efc3cd15d10976197877e8177097405d82168933095417c80ed0bf5117622e84da86db0cac24c42e78c5a17fc31585df081e0db417342478016030a0c4cb2903122ebc12347e584962f6215ac315056904c61c0813088bb134c22e4125824a0392043c0871779026604c84888f9f02144df403383da00ca15ac2b514e91cce021873288bb136422e8bba8787136c30983530e0901ee05883d300f503461e186b4811303440448c1e8e5b1f3c33b4473901211cc1e087588e230f0435b408981a60224068440387be100a002c8f711ea23ec43880051021139e27584e70e591c36125871102091b7636e870c8fc70fcc15047db97121d72303c7db0eb917be30385ee8fc319f41e387608fbf1cdc1e386688fbb1ae41e286508fb70f1c33b47d98e2a0f1c33147d78d6a0f1c32847d18e2206e2376c6ed14ad11761f4845d0a751f3e1e087628f430f2405946e38db61b8a3cec05b1751012e1398501079e0d8c1c7804a8f2f290432084af05e512ae01388e484e709cc2558ac88f2b0f444c1468386fa1a0a3aac3c90ea91e2e4a680ab0e051d561f584208ea70c941918a2480d32a2c034474f818208b21d0c3a10d951c4630e81bc88230f7c20843638a0209d41b146db949618bc2eb86250b92096c14f86db13e9100e201878a82b3056424546c397ea1b0a376c3370796022e059808b076d0f0e1e186b883df092c0f746e589c20cdc26d468387021b0a1fec27300c1049e1fe8127076d19be431835c8ccf13941de83db12fd05d619b81748cc304b40304213877a084a0bdc3c902f5081e1e38a50817f081c05f417589c205d231dc2f1090d18861ed880082ef06340bb413f827e225223ac475145516ae25085ab146d187e12885208c2f13e42508a37170204b42508a370aee078c2e745db894213fc21b85db1065185627088ce84270e04109419d8852139c0ce45ab8b5615da307c2bb013a2e9207bcae501ee2b021b1c3ef0a75076e32482ca82630ef4557412397fe04c2083c3d30246076c058838f06c6109420f8029158e041a306c5c508f9011603b804484270f64109460b83c628da23ac42d08e9080612683cd0942148426484cb030e28dc29b84870866) (ReplayFast.packedGroup 6 0x4a428f88cb006e237c2124037846a25d40708093076a00a408d8191006d04a626f85690251026601c8235057610c45cb85070a1218942f480990a3e07a446f847308422f94246818d12ee04c20f4cb970a1218942f482350576020c01c80930052046c0c6813112ee1f7c5ae87e082631aac5ae86ca8237290425c81ba81332e5c28486230be218942f485c9007208d404182bb0862137c2838569013211cc0c6811b12ee04c43be8b690d0104c65cb85090c5e175c11a813114b227ea098c1c103da27d2094c4df01a6033410d8225112d046e3a1836d02361d14475874682370d2c052866881e712cc243408381e6141c3c0808281ff165c24340f3807208d447082510862137c3c982eb0ad216da04bc24d138501961ac80d2807311dc0028431026208d416182c5040a04a4032823706ee00e411b833b066e1b941e585010e661022032c47703d200142188131046a0b1409484df0a0e044c08d8b9701fe12e458a848705d2142431285f5012e0d541ab80f300c9025e0028235086207a41fc823711be025a07fc005046a044c2188b9703d216dc24680ff031a0a6c1298b5b0a1107a611a8131058600141628205066e10bc1e5843109be141c08d8ae903d20a3c14984b9090e158c177822d10a607e20f4c431046a04c41618005058a081419b86e50a02138c1e58129046e0a8c204829b01aa094c28481a791da1892098c507023608d417d812901fe141c25840838a0e04c411a82bb010504a611a8005025208dc0f44129800a04a411b81a683d30f3c218820911be07a425c885d084108261e781e9097212f421084870eaa0c5438441e989462c7414d826900c20c944ef41a789be1e540238431086a0bac3c98b4d053609a44c0826b1482302c0304129886208d426f810100522b8c2d88b7904320884309411984da0a5a07fc2370009020e3eb850f13ce18942f48816800b04a411a8431000a03ac283811b01fe00ec12784c3147e063427483830a1218942e485b5072e0d0c572820b0492090c0118083023215d2094c23503d2141c00281290862069a0f4c005079a149c09441e58e0e2d7439041a78132064411a811b02b600ea0b3c24f0bbd054e283803a825310d40028507025204c611a811b007622642614129800a141c3f3824d046a10c41758793007617dc2db411b8c2a093411a84df00762b6425088df147211c2002c0050d6a0df4002811b0fb2193c552411b871213ac28486250b6a03d639a8650808b1cd432d400588ee14c4022800501d203d435b811b14720c7c098411b8a16188c4a8849315ce128436040f581ea1ae2022c0f5008a0e2c35c40458d1a001407a812908ee14c42848625008a1f7408d40458b6a083404e820b08ee011426f81a70ca210c411a83f9097a1fe41aa80f3852603ca094c0f508ee14c435c838b0fba04a418f8571110210c411a84a311be12dc19389571482015c0708011032d04a607a86b9097e124c5468ba30d81046e4f3818107161a8207ac0f5097a277a07ac0050a0e08d416182c513be1e2c5ee835308ee137c07a84b71792290207ac43109461284546846711be10cc1f48a1a81e703d450f80ca80cb19cc4a38674800b001411a80650a0e08fc1bb82fb01a501960028377025203cc21884df0a0e08fc0328a570dda10b423b85050dca0234104811d096e17e2032c507047e001411a843108ee00e646f83f90bf10016002850701e604a411a827903320aec21e84e900720bec11f81530a1218942f4811b11f20e54049802900c9046e41589770abd019645388bd106a008c0a1881102ce01940f4409392ea2384164833d0f4100e609480050a0e03cc11a843116860b0c11f847707f21414372811b06ae00e404980ca8073005c01c84b70239046e13c88f912160b3c36e40398072025e57d890a80730d5c0658a1f166e255a002c129046a03cc283827903320aec21884df000a23844ba820901ce225c42d846b08c608fc52785490552257c5ab8a590c6e23ec40888bd11ee21c447e8019023600e2002c23505860bfc11a82c3086203cc5a18507025209e40c980050f160fd411f88f9122a1c2c1ec83df0e4e1d32002c235058610c40798b430326005c03f894d0252141c26f835706aa079423b88df047e0fe428284db012e024c57483f504f221040d981ab0b6e20c407a800483cb03cc0c98235058610c45a1878a8317147c0e0412982520794283834d04c504a6218818b068204a42a64307839a07c20c5c1e5046a23840c5843107f2098c2918507094217dc11f8395115a2304485891702860c1c56981d508b226dc24e426381e608d4443819102b712840ad82a9149d0796079823508620b0c131837703ca295c0558193147d098e079843109a6098c1e582350586137c28384e9047e22ac51f85f70a4217f418d87dd16de06cc1eb806f063e25fc05580f50ca5098e1e5833708621f8c13183b718061b92269c0f3046a079616187970322056e250853d149d03ce23b80f302b607921a6c5f70f0107961c486b482b7056c1e584df0c3d056e11a85070986223428586250b9208d426184df08620b0c16281e50d820d340a9843102b61a744f944c389422392079c507047e08d415d80f305f6134c40e87d709861fba40ec507046a08fc07982fb09a6223428486250bd20aec40bc51712ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc38e87f710c606340f24073806e05740a2404b806e141c02587f71066127c0b781b1049607f40a88a39032207bc23389c7001e25742d883c90ad20fac4ee8b7a809700dc0ae8aa3006e05745fd803702ba1c7446d8b73032618941128864806f033c00280370e7a19dc025876902662e4c124809f0ee60e042a88ac107ae075a025c037000a012c303872d00e6027c03a404b80e6001401b809f0ee619dc025875d0fd62dd2039c09f000a00dc33b871b0ee6081c3ae82f7013a1c0c55684a100e5027e0678005006e1cf414b867680eb1dcc280827080e7135407f4037819e03dc07a807300ea027c0ce87dd0442279c0bd898d05760ddc1e5809d06be00dc2cb8304813f1dbc5c78b3880eb278c59f86250c5e2e442da85c90bae096c169817f0ce901ce03980cf01ee03d4124809f014601d41e580ed0a0205c428082730b3a28dc1168253031a090c2e585c90c4e174c5b989930ed505c639c859d146e035c39f8253048a26245b940ed8e861dbc3b38133042501d607a84e10492033c03a80ed0a0209cc2508521146e08b429b8275035625bc2b640ed849203d4280800504e6128451b818704a609d45038061097e01e40dd884b031a0ddc3744075819e092428b80ed09221dbc099807504261d9a03ac0f509d204cc2858561051618b4317809d0bfe175c52b828906ee096412b855108260f7403a40ed8e761d0c28084a1146e14dc12983d709d205c42a885610c4a03b447640a3819e19a433a867d0a02128451b853704a60f5c28b84e90702153c4ce897e813f0944387850104d501ce24880f701ea033c14789e30c5e175c31285f50b9216d403982d30e760e7c39c407393c618942da809f0c5e175c31189510b92139428b82d31342082c39d809d014610fc220816114ae152c1bb8bb7055a0f7c19882e704ca15442a2807281ef03d407b83cf049219440bb850104e21c440bdc9e70442183c4c6417782ee1b0207bc4e90a16189431185b501ee08320bbc177167e03d40bd89e30c5e175c31285c90b6a033c1698b6d0fd105ee0678bef051d05de07a89e30c4a16d431184e5134203de105809d087e152c194870281eb03d455a82a301ee03d455a8249019e05dc17a8501094214dc1eb8a510e6e1d6c099855082ef124455a86690cea19f433883870a02128451b850f16aa14dc12986250c5a05841eb8b0d0b9217fc2078233048503de07a8ab5052503d612480cf01ea1f7c0bb87e1038a0f041e38759063a05ec129837701ed071628b86711012161c0bd84ad06ee19e40e28ae482ef278c31785d70c4a17242da82d313c6188c4a884e50ce226840bb83450a9503d61248005052603d4151c4e913d103d624882a3056a09b407a42b5840e1e12151c67d0cba09b6280836304d90a4e59f8491019e0a3c0678293052f278c31785d70c4a17242da82d285272d7c39b428f93c618bc2eb86250b6a19a44fa8b4116ba082c038859284e3138419b847f08b905de5ae825b02ed09b625082730b9e14da135c4e117d616aa134c8ab0976098e0a2871c84931a7c27580cf0d52142c31285c90ca212642b0422d887228fa112c663014a1c52110c9e909822a5210dc7210e8619f427582550bf6155407685608413016c0f18858802f0b0400b4205929e20fa100c4d5056907c624f859883d307f438641cf90422aea098c2db0f81033e00280cf0262141c0c0c2010b4d04c609880cf030206fe13685b08303033c09884a10a0e00140a8810517ae040451c80790c72046c21b8b5882a30544253847c82a307f451c8467064610cc3064131819e044c0988151000a02543ee8bef03021a220d3c5db08f905460678113000a04c45c9809503021a8a098c0cf026205442e284a704e210cc0fc84668263001408d40cf819e1b0207ac7e10cfa29443b040cf819e041407a813103fa025c2d8825303c60a0413d8493110212fa07ac0cf020a06344f186250b9203d4074865116d21ada07ac9e30c4a16d407a86b4832713843f9415b80ae201414c415395ce2dfc3334131820a07f41258131000e094c0f1826b112a18ac1eb8323156504fe12581fd138504c61e8824b020a16c4571825313ba28ec09f40cf819e04c45f7869a8263033c5e5868c825310b41fd411b8a0e11f2067c0050d75026640f8768812b222435d4093909a1da200bc3891499001623b80050126005c11a84310a02137c13985890942121c29b88250966149c543409382a6005a01bc3810ed5005e00280170a0200dc26f823508620b14161820509b61b944a68887032616aa01cc0ab0acd005e1c18093000a00dc11a82c3058a2e5c28486250b9216d401c8199087a082c106809d0046005c08d81bf010628bc28f833700aa102406a81a70492073c0f84017840a06340c98249129a005c06a8a16812700dc01c83cf046a0b0c162878b071e064c08d808310d62ab201cc383006e08d401c84af0106025404940838862020a049c18d0125025636086db0d51024e37c8b5d0dcd020e2468095148100de00280370072141c21882350a02137c13984a1146e056c243853705f617dc259839509b6259c10c80ce806f00dc3418b97007200dc285862d0bfe020c17687610eb610443384083972e00dc28586230c4a17a455a832b12ee0aec22884270a9500de11a808305f625d4002809906ee) (ReplayFast.packedGroup 6 0x128c26f85890942293c1798263166615a202fc47b02910146028804702d610c4228800508f60aec26f8b1716860f9c23b877500be0c7c16783470d91017e023816b000610c4228802916360702028c003008e05ac2188451005206ec0c8800508f607041cd851f001e2d0c38284df162e002c23b84a305ae081402883eb11be083a028c061146601f2023c47b0292000c02f8047083610541e484770862128c16b844f101615bc0e2806d022a014404140c18192087a041c95513f22c92028c00308ee10c425182d7089e202c0348579038e10040cc805105060302028c00308ee10c403484a305ae113c2bc880b08f6087c11f80c70422166c3f6404780be11ec00184770862128c16b84df0802148404184190f322a3401d8051089e01a440585790ade01b40e380470332092c52e80c5043e038c06380ef022e030609e85af03e5011e001847b151a00ec25f804700fa02441f5822e80a3014402f80830832277c218845108f6000c20c8a8d0076128c5bc897505f620f406082ab0f420ffa028c43108a2001423d800300be020c20c8a8d0076137c290847709460b5c4ef80c9086a25d436c805103660e6c102820e80a3017c041841913be0142041c083096e1082041c4df0a42000c21884a31482293c25f808309be148452080e5035e27e2072c05f086227ac1c78b7880bf000c02f8425096e29045278325083e10c425180e505e20fac0308ab1032a04ac0d882c8825710c44fc845081cb12dc5278a4109be1484218808391be0bcc22881af056d017e00184770862128c1e883c9079e017c5208a4f097e119c5458a4305e6105c0098083086205cc0eb80cc810716dc228847b09be2554072812f0105017e1e783c907a2000c23b843109460b5c25084b708460ffc09580cd05f602dc463889c8007000c0fe84b900be223c520405f8eca07f415b8431097a07845bc83cf0842017c18a83eb03f1000e3b28431000612f40f084510552277c16441e18972290413289f880071d94216800d0eca10c446184df03c212e43c98a41162e06ac001856904d60a9a0f0c43108a209943c9400388f6002c006876503da137c5778003005a001425e84b90f2629040d5856901ce083c25281e0854f10c41798acb056e099422842038406128a14cc68902c61a8a14bcbc50da904ce326869302661a2a149c4370bb90a3e1e88036824f049c1fa40e3875e038c0098b5685170c9c142c3cf058d09ee23d82c681c31894070800484ef29c4598848e84e314642e6896b02ba256412181ed031a1572135c05d07da1182114c2290a7d09a6187866083270e5c1fa41298d321b4a029c12900a503860ae8a98800316c422784bd096e0a6452089710296016c30080e1000104be0978521084206bc25b85ac825f2d345188191025e0182077c0ef10160a142b7405f856e0bcc02c843100ba216402f847b14ee052600286be8107020c226814912aa0bcc02f805900ba064a0a4c47b0252020c227826308ee296c02982250291099625c81a91481052647882db11e504a62d8823e8107098c23d803b08ee296c00282351596257c02c8317145e020c080823f0896099416e88f2810708d4131847b0076020c218800504d211dc26f814902ae04a428283c282532b2c02c8a2f14b604a2134c47b00760396072801301cd039607282f284cf02042c141e18d0e078433642638b12098c0a5844f146e13e450d83150a02137c53c8a8d04ce08fc13482130b6229da134c41707d225b44aa8b5684cf2a3451b84f90b12171428089490942286c13384190dd5099e44083f713d600e41ca87811646222a131c00504c5099645f89090e02244a131ca3704b313e435f41298dae0a9c32c40fd81fa28a4281812881fb02c401f843d1066127c3fb8bd704b20f4c1b082230a0e08fc07e425989a211d20a4c149119d095e24f847c8247048c168424980ae015413b423388ca29ea116c4030f1d08a61b2836a844b1a74353422191b20b6c46b421b92de24ca109c0571395083e07882dd0ff5082640a82db102507be41c82db106d07963228a7b0a6d076641482d714f62282078c0f110ce03c43fe882683af10c423741c5926a0b74170892e83630f3c1c7878b129a0b0c1ad4051886210d45bc8451002601420cec4df0a02128451b85890a6e293c13a8be3062a0eac1fb419394ee21620a4c48109061ab2034c14900d106160c28b07021903761e283bd01b905de37f80a50cbd04662488176816b092c08c40ad8ace02d4056893b112506062488163088905fe19584f3098d05ee28085aa82ef058c1074129825220ca0b9c32504121d4a060c0c1019505c613a874e8147134426a80a282a303fc114414588161a4a098c1310f9103fe00a8b5081ef08340ec8244807f012c283843d030200fa03dc1fd01d2001c3c4807a807f10f402580f503fa033c0038253007e124c13d86c0807f2c9c12681fd023a05cc01f802b075903d621e80ed82de033a051c60b147d027e214877e809710f4025407385822372025c073009600dc0ae8bfb006e05745f787190cc61c1c36f82670e2a13840a2871d0fee06341348b5d043501ce039807589d62e8401b4073809600dc38c866300e61fdc419849f02de06c451c826703de1c540078b8d12b901ce0ae82628097012c01b815d17f600dc0ae8aa311b6)) (q (ReplayFast.packedGroup 6 0x97437840e78fb60efc34840df92d62e0c38b40cf800200e2060c039000213e4364875d0a02138c1c185090c4a00e427f84c900960f44166878502fa073c37e40398072096400280c10a021cdc09b80bb0e46133c51f818d1005030619580d10072096409b80c1019e02ec28084cf147e0634401871a819f238c00284c90b6a17a41a580a501761d2c33583cd059a1a2c10540c18176138c28486250bea1da426784a1090e0ba44a340bb8026004201cc4f90f0100ce40680330a4a203a002c005007102e60848abd021502be4be850e80df2c9c067405f8d26082a01cc11b02e62ae413784ff03e200e402f806f015e03a405c852f02ea00da05cc383015e00e427480e9006202e4349879a817300e4595803f00de00c45c9805f09d2142431685ff028e0f5c207831f151902be0378039006200dc0ae80af037e00fc27485ef0f3501be1e6824d00be0fcc1f8806f169e12a42198538815f00e4076406f80be00e405780070a6a0f3401888d30996121c03787e501d902be0fd80ec80bf00e42838055957211f201cc0550021005611984be8027004c02f800d0002137c00a85890f06128413181a903222d345468881064e289c0a4896e802b11ec006805f02ba11dc00a87750e821de427680f902aa124c0c685ac802b11dc02f815d15362e52009c47700be05a423d844f089a05ac00081af0fea122425b8013002a00e41ca81c88027017c22681af091212dc23b87f5036a128c52e851f02d211ec227816b00020bcc07d8013093603041ad4013849e004c07381b702ba0e543c080b70ffe014c1cd405b87e62dc2024cac9009212fa029ca9b03f100360fe800d0496137c2908237151d00362d8800d147202ec0008a4f135602ba006c0b90176003423d805b1356014a05ccae30176040423b8483096e2a2c006800100aa29ec0fe8283033215e4463880b018e01b40e385b10fda049459080b9038a037c4d84101817607f41258105037a003430e89ab0b6101560b384df049616c40fb80bb0202041457181e902d605a42268055067a190414082f10461040608084df049614840fe8a8e820308dc2d8810102ce03a4000847b0362055c26a833f08a2307c0eb41b1820205ac0b4833d02af02ec2d889dd02ce092c0fb815709060ee20abc12d050104060008a3911022b8c51c816709be092c29085b103ee02ec21889eb149e0a0408083a902d608c2080c101052a08d205dc00508f61afa002c00508ee055c0ae85070176274a0cecb65132a0c2412f85d70b7a154c1438289041625ec038811515ad065e23680d10295055e0df8010817f08ec05f414b82c606c2008c001086216240a58197002211444fc8a77171a09f2008c1970226052c30a87830b12137c1628263130200440ab8c1f14fe06742db89570a66210a0cec29100ce0d640654197829600040cb819d098616243c1826314d2078c4e48956832f052c3c182b70b1210c4228820313f22e34179414b8f061624218819708a2052c4c08262832f000423d858908ee201c0cb8a8d086a1e4a0cbc21311c2065a0fcc3830a1d07ce0b7803683c30e1422141d78f1a2f320e6c87505b621ca0e1c24f079a2b645a784cb0afa14da0dcc3ed04ed06ce1c88088836312444b541a189222eca0cac513043d0106020888107de0652020c0410436065625b8b80808313e426e852907262aa44d28b17064a1d5c25e84b713162e045388417032a06ec4358041048e01320cacb2710d2307c0664181864e24cc5a94173819e06fc0b74033901a00cc0d088a28293293c1d28520828f0fc41f981f8827b0c2c03c8326826b13e451b410f8726022206ec4910de902160258bef007e03ac09e86df0de613ac28586250b92188c2df838b09d61b9c401879105f22d143a88147029a07340878135010a16942d0857b0f9e0c8406e897e827b012c51481378d6a034400b412f866e280208cc22b0381022611e847b0d7614542688089026e04f4097811915c61a32044c99b0ab2263c0448be115f104f61dd835b01a104de4cd86eb083e108c25e8a8e825f0274069412b800205ba08bc59f043d03be214818081cb27cc0dc40c9849e2f62062c0310c2d030e1df839c817713a4398401f803e161205ac3ef0969005600a82b8812310c41654083849e18aa03ec4f7017501ae1c987570dd6107a034c4b7043614da02dc44f145e0402028c2390169012613a8a06808f057401b4031879200c201dc649173100c61f4841f07d22ae41c98027800211f2006c47b0075000e1f782731465000621880030946011c02f8027012200043cc875510ed000626f80910ad20e5c041800308ee01f4218804700be00bc23d803b00d200ac013815d00a20064005800d09460b5c20084b714822ccc0618419018a031c1288283032e000402d81c31076045c072806b105a20bc024858b0b022fa4018886e80d7045c06482cf10da233443f884900d61502064c13708b20322072c93f0d0903260188882818b0a6c12840c38792107c06680d307d6030c11b8250812310c4023805f001e000c25182f300a22a4203ec431008e017c001802700a2003c25180c5096e01f4048875505e62a42062c04708f6000c23b843100be020c01d802700a2003c00584a305ae137c5208a4f097e0bcc2b48b330cf60004128408380be011c00784310006) (ReplayFast.packedGroup 6 0x105c29d8b8106220cd41fe804c81f30a142124015802a076a07bc015030500ee00a803a81db005416640e7802a1742072c0150245037e00a810c81bb00540bd40cf802a0612064c01502a1031e00a88d28187005445740c1802a16aa04dc015013502ee00a845e816b00542b440b1802a2b62057c0150275028e00a8b16813300544b34067802a019a046c015044d021e00a8648810b00545f1407b802a2a1a03ac015011901c600a8b0880df00544b6406d802a1482025c01509b5001603a800500de012c00bc015002d012e03680710712012c471407180061c945e586e080db01b4275850b0c5e188c4a88625000602d41608abb02fa067437c406d89d6142c31185bf12a218bc001870f0f0a0e24038404b82fa1b7a00bc07b0095001603780850096021c5cf800480132c2c004400580de001439b82c10712021404380310132142431287070e86181400b851715da01b439f409989ca13ac389408780de001435b807500061cdc1c480730bda18b4525850d0e2501ee58b808480eb01bc0428107009501be002873d0e3613ac002807500de01ec05883830a1218942e4889b01462cb4111825514da0912037c71b070613ac0378b83168e1894311862f004617242df85d7018101ee002807b00ea1994103872280f701ec39e4071968e2e0c01185d716d62f3c12f86430d6606745e3897b0612072c08a845702f201c42b580870bc501ee00a807b000602641bb83890d061c8c3c386fb07a202bc17e8520815f0f442da85c90416252c0cd8b67083d0266001806f0c4a188c31785b50b9216fc2eb820b041a008c04c86e30e5d026627580c080f7000c12782b100f601bc312862f0b6a17242eb820b050e05740f680e480f7005458b868280df292c3d2403f871e232a002c0ed007e02bc037803702ba00141c58bfb0e51001601b815d000a00fc03d8b830e5d01ee01b815d053d01be01f80bb015e01bc03d8683015e292c3118951007e02643b440af802a215405740bb800a1dca057c03f006e05745fd871a8133005412681fd02a62b6435b409384be067a036c9e30c4a172454e806d10bd020e2d9895115fa265203ec62f0bae18942e48b4113ea1e8c3bd403d83f218942da803c80bf01c44d7405780ae017a036c493052500860388a9e803f01c408a89ae802b007c00a8645085a20ca00ac01505c6008200ac01f010601b400a863f0f81005600f807d160a106400a406d810601b403e801480db138426f84dd0e92000c00f808300da0c6428d84cd085a10640934083803e0f5c26f84dd09c20b1c041802105c20b6c3a487c70832034405780988043137c27082c70106007c26e80bb08320e5200fc4df09c2007c01082c7010704c417182df0f75008600f851b083e0082036c4df09c20b1c09087c08043024c186801f0042146c26f84c909c2133403684b705a214dc15783b117f21f0411682c1074101b64f78092803f137c27082c701260324010801f09be1384090401f89ba13841ca80c3003e0c2418087c514c21ef200fc7ab01860c8c00f84b70f89007e08a807d0f6a01b426f81cb003e020c3d740c38f76031c1b887a68043032404980210f52030c06387d28187137c27082e3018500863d6811100fa1edc25b87d5039601b460287c300420b6c2c287cb060610b43e640c989be138416381210f71030e16387c28127024c03e84bf0466146c26e84e1181206b205dc7bb05ba1efa05cc46508f9024e28d8377083a2fe2041c0ff05a101f603e842d09be1374419847c80fb137c27084bd00fa0b1c579407d897a137c27082dd0f3d01de12f85c10ba6191c4bd807d050e26545b281d500e20f8c2a1405f8b2a1464323819c80af165432385c109da10a431a8a53008f0dbc4ca4039885a090421b821c8037096c07b40038a0e02ec23e847700061a0c00d80d103f2189430285e90072015c16080470691015e00181f90c5e175c31685ff0d06006c002875b0e6e163c3384047898a011c223403983f218bc2eb862d0bfe00e400280030d06006c3ad87370b1e19fa01cc0030d06034455280a5007100f6023820a807319dc00dc01b000a00e42508a370a6e21840f18577000a000c00d8137017600e42508a3710c2078c3fb84e70a1618b42ff86250b6a14dc0968a73151a0c7c29683d701a20f342f782cd081e017a00dc0390006006c01e8a3704ea128413983cd030e070c0648060807b167405d811a8037000c06882a3000602ec01c8a3704ea128429b827303f218b42ff80d10f0a12840ac8315000a02ec1eb83f7075e024c1c3840f063e2a344ec8103013a0de2001c057007201dc001827306c600e4294800107a2093c0418b1700360184255803d02d901de2948031000a128451b85370b220fbc1248276800709cc1b180390a52015c1e88031148a01840018a8d02f601dc28e80b8816b05f43774057806e04ac0188039146e14a4250853707de02d42bb805714e103063c88565060e200a01cc25901820e2412c803909c613240618b17006e05743cd40c3819e096428080c301ba2e0c38d40dd8a0200e4018825901862e0c46d80de8187133c2508487147e033c12c80c1007200c428084ff09c613240ae828f0a42039c0ae803705d200c428486250bea03743b180c307ae286c559884f0f610376284862302c628d446d843f01ba))) (q (q (ReplayFast.packedGroup 6 0x19bc007800306be009423c82d4800719bc014802f031612f400d866f00520f4c1ac802b0a2a0224236804d14d6000c328402b803614440694025805a00ac01281c9097a062a01fc47b003500f61a788810391009e2168026806f13bc29583d707c2018a01ac90305b6242a008c0190021009e00b8034803b007407640118282009a003c68b0d260a5c14c81330c41000e3ff82e501e100060088037021e000400380030162038424880731542112201bc3d101f1004604e800503a6277c3818011025d00d600c807c8067005c00c835c80630ecc35b4027876e1ada00ec3cd0d6d00661e586b6802711ec3184011879e00fa006c25f0ba601dc1444005800a0034008847b01290016008847b000a00c41278a290c520b1c020859f00a50036019801108f60014018800d049e28a431482c70476010408b400d8026004423d800d08da1d72006c01100260034236868e801b0044006819680270044006803100320014009824f0c520d0c068827309f209c411d8253019e05c459e4013801a0d0c068801108f600c402a81e1070a004c1088595131a15fc2f985eb0d2a0284053815f0da213cc19582cf133e0dd44bc8267057a11a42a34013801a0d0c068896a8023004c00881a68027001407580e50026169a00cc019007a00140f580328033006435480510065006627c847b006205bc019827302261a2c00c813504a61284189815905b2082c2d985c70486063410080df0476155a00cc0310e7d002e01e847b0e790016019800504e61404250811306260564128806d074a0302002c0310066001403680371052128402d831300161354079400b8066016c189800b16320014036801d006e003451b821b04e609a403c84bd09420474009819901162e6c2428075009618ec10c8019039a241c41182090fe2072c01a400b80b628dc01983130942002c24384b30096026410c80ca80170014036801d035e00cc01b800d00b60c4c51b821b04e609a4009803109aa121405983b70016287c04880df175601fc03c84bd0422003405f878100e60e5401388c91036013c42b401d806600140368037001a016c1898a3704360e5c139826900f212f42508013006228fc0dd8a2107ca135450280e3029e0d8400e847c806f016c18984a1151a01240d5831514410016019805b06260e9c28f84a1002600c40308397030e2fac01b80050746012403c8829038211f459380c9003b0b1c11d81cd104600740f74061802600c423e8033001a11b41ea405b8a0200ca002c501030e09cc00240558d2625aa01bc1ff0a02061c1fe805b140d00ce02a8033003613e4006803680ab006c0448391003611ec163803109f20224019800d0a2601a408b4053832a0722019c01b09f2061c2508313146e0fcc0198a3f090e03fc0f183a509660924037807a8067006c27c831307e628dc0c384d5006603fc042824903fe0224289840c8067006c27c831307e628dc006885100a62a34019818100de0922029c06714e500ce00d847b02de13e44288a21146e00345468181027a092405780330d1900de430879d062500c625384ff0b8a2ae44198437096610b40464027858e01cc42388a5113e166c43e400d818a0004001800d000e09b443180c70852028c01886b7007a00dc030832f1786035c12a85cb0489003601886b7018a000400180dd00a60cbc03081630182031427f85e5018d001e2d881fd000e12fc0068256800f001c051824b03fa0c943e881e30ea6092c00380a3016a01540388027019a20cc05b895c800f030c05c8213110207f404b8007001a03d423e859d050102e60fe800d00aa0b1c05c40c380aa00340fe82c7018602e61ca80b88187084c44080550496003403683d503fa11f40618833138e103411b815a817312fc05c81c880ab04fc12581d103fa003402a8257097d01562d880550b1a26ac193405581d2003410d80548007000c3b840f5800603ea072c00301c903860018176818f000c3ba40b1800604a2039c0030e910186001871e80a7000c37b403d80061d0201bc0030cf5006e00186be802f0cdc35b400587fa016c030400380061aec07081f8800700f40028a29000a005c001815d00a5000e06381f90c4a17a400180b10d6e01cc39b801b0d061d6c15987608037031c0fc86250bd202c435b80730e6e000c0028037049e17242da828f00361d82058c005006e093c05840c7827e0012056c0c70d6d001607a800480fb0ec435b406392ae1ada002c101000a2fbc08181f900fa0412002cbef000a07e431785d7020a172430280030942140413980dd01fa0cdc564818702b201ec12983fd14b628fc0318427087602b415d84470dce0a1c308824280fb16d4105807d0df1001621e8004820b18940fc410397de1b9a080c43d03e503ee07580e481f3093403640e5873602c2062c393018a16a407284f9010d039606280f9096e0314072827a81f311ec07c40e588f603145cc8b8107de077c06640c5818a13e423c81e4818b039425e80fb018a1a3207dc8ef0206258c04484f9020a01e407d841f0202041c084819b11660b7c45a410991aa0b7c110410785c60b6c110819b116d0416477810505c60b6c15088b6820b25cc16f88b3034a2062072c75709f2108c0e483ed01c9040e0628632820300c41f781b881ff01845388bb881f70f4427c8079017a) (ReplayFast.packedGroup 5 0x2b7c022c11100bd007e2a985c30c9617542958289003e0a1a01ec429034100e6351894b0099001e0288006806b00f4003402d80a6001a00dc0150105001e002801b002a009401f801b005e00b40038829063e04840fa82cf11fd00b6016801b043e00bc003402d85ae016402e8038804f029435a401b804e00d40168025105200fc191832500360a2c20f4035805a105c032402d804a013a00dc01b0069009e0228055007e0094016806709a2009c414801b000e22043188bab000619bc49c863700fa0b7c36083e1121901160128045096e013e0338026808b019c0138829006a00b402780550312084c0038881051a000c0ee80450ab61a92033c06705ba263c172890a80cf0b94170890280370b7c17188fe8017006c172800a8037247c16f892480170b7449040018002002a009c01300350196035801a80c30004112405b80021a7202ac9630035014e11d801a80a3144400d404f89fa006a026c0010d5d012e00087368093000413c4045800209fa020c0010d6100f6289801a805b145400d402b871a006a013c01b08f6006c01383910059009e00d84791222009c48882df1211009e171898f120100460c9801b08f6004200cc63f004d0046015802f0032005c1ad8bab002200ca017c391003500ae00d80170ed900561c9801a80232e6c0084001803608f400d8015021e03440448377005600043ad832b152d00ae00d847b003601040028015021e0344012802b01120ddc01e832b005e179c2f8804509de0f7c024837302960b3c3684049803617c44a8802501120ddc57184ef07be0ab434b84550a9500f600d8025002a043c068803c8083006c0158015021e034401285bb0bda00fc017803d8d8e1b1457180ef0d1d00be00d808906ee00ba000c00100560054361402f92ee2d241608654805b0b1c090890080572b8c00d824d053a12f4087847b002a0b1c00280ad032604840b788a9110a24040a2890480530f641f0876e802b06cc00d400f801e0b6c1718920801f247416f8918800f09ec00d40038036001c001851509a201940074003803611b423d80070a2200a40018015001d00a600d847908da0f3c26c8351013600f456180cc800f00a400d802b00320f3c002819307a60224236847908f607640b783d9000e22e416f88ba8057006c1e7847b0d9900a6002801b08da00641e983cf011200a4248884d0e1e211446d865d07b6079a014c01b087a0f4c044846d00320f3c1dd800712d5009623c801a801f0d6c1af8ad10006003c01f80bd0a3e12f408c400f8036003c27d84fd0a2207243af82d6801f072400780bb0135003e0e48233085a135c24340038036)) (q (ReplayFast.packedGroup 4 0x277c0248343002200bc00f80310072035c06c80db0ede0f8401b89291122249c32385b50416083401180a9027100e643c887b048a0f841b383690b96261c39540318006035453587b304520274130835d00860174168401f80c600cc06a809d0f65006e01280010d79005602086970922058c5be805701262efc1dd840500361b3a000c001001b00b434f4001892a125c27680010852003400f825f0029007e27680010852007c30c85c10bb2172c04f85b30ae6003410884970926016c10a821710be082c106817908b202040c6818f02ca122c2d182e90a8a0afc152401f806a003400083290656012c001835d06b60cc4199809d05762adc04e842909da111c0b28161059e08342dc85b30a8a18242e385a308b6053442f4015803e294c02680150ba60dbc30c4027858210a41bd832b02fe145c301400d807a0006000803f0422148c024825f001a0664276845302de009c4bd8a5308ae1164022803900620634458800701ee2312022c5cb0b9a178432580468063097c10889db0aca00e406a85d30336068c30c8adf12b20ca41cc83d7077600c2013c5c10b8616d42e485d50aca082a006c00d000100561448045050d003612f8495092e13b401f801f12f6294c22b804d07be0f841b786cd0c320054006861b013a00cc013404d9002) (q (ReplayFast.packedGroup 3 0x3427a80268003097c10685b30b6a25442df85d316ca265452982870512000418481cb023e0082003c1430011000e002802d005e000c00784010092001c030800b0326101c00880cd11020772008c023000d002e001800f08020124019801900163004036806311022afa003c0070006003c200835b09b2005c0c9837f07b224dc17082db128a039c4a0400f80c200440248035000e000c009835b09b2039c0074013803e27bc01a80070092021c0148033002602aa014c193005224a416f8922803f0f3c015841f003e008c58f8bdb0199008e003803f0075007e01583cf0092107c007802b13de18f419c8a628023) (ReplayFast.packedGroup 2 0xfc012800900060014004877700121b4400d800d001600b400486a5000213c456e8b6517aa023c00a80a70142071c323801d000e0cb42158618801b002c002802d004a0032001c0030d8d003600180090d6a1b0432b86a5014a0002005c009004a0102004c009007e1aea004c0030d6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17864 : (runProg 6 (evenMask 217) (s17864,get4 s17864 0) p17864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h38 h64 h68 h76 h80 h84 h90 h93 h100 h102 h107 h116 h117 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4145 u20 20) u38 38) u84 84) u102 102)
  have u67 := (R (R (R (R Z4146 u20 20) u38 38) u84 84) u102 102)
  have u5 := (R (R (R (R Z4147 u20 20) u38 38) u84 84) u102 102)
  have u69 := (R (R (R (R Z4148 u20 20) u38 38) u84 84) u102 102)
  have u29 := (R (R (R (R (R Z5104 u20 20) u38 38) u84 84) u93 93) u102 102)
  have u36 := (R (R (R (R (R Z5127 u20 20) u38 38) u84 84) u100 100) u102 102)
  have u43 := (R (R (R (R (R Z5139 u20 20) u38 38) u84 84) u102 102) u107 107)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s17864 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6936 u28 28) u80 80),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u120 Z1228 120),Z2454,Z3763⟩,⟨⟨(R u1 Z389 1),(R (R Z7434 u28 28) u80 80),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1605 u93 93),(R u117 Z2758 117),Z5020⟩,⟨⟨Z696,(R Z7743 u28 28),Z696,Z696⟩,(R u7 Z1992 7),(R u121 Z3057 121),Z5291⟩,⟨(R Z943 u3 3),(R u43 Z2248 43),Z3443,Z5772⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z7058 u28 28),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1374,(R (R Z2504 u80 80) u128 128),Z3854⟩,⟨⟨(R u26 Z450 26),(R Z7502 u28 28),(R u26 Z450 26),(R u26 Z450 26)⟩,(R u1 Z1666 1),(R u120 (R u117 Z2853 117) 120),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R u7 Z725 7),Z7778,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u36 Z2035 36),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z5463 u38 38) u102 102)⟩,⟨Z1082,(R Z2319 u61 61),Z3519,Z6074⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z7185,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u29 Z1461 29),Z2579,Z3879⟩,⟨⟨(R u76 Z525 76),(R Z7593 u28 28),(R u76 Z525 76),(R u76 Z525 76)⟩,(R u36 Z1726 36),(R u57 Z2939 57),(R (R (R (R Z5147 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z811,Z7827,Z811,Z811⟩,(R Z2131 u107 107),Z3318,(R (R Z5606 u38 38) u102 102)⟩,⟨(R Z1128 u118 118),(R u62 Z2358 62),Z3574,Z6614⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7298 u80 80),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1563,(R u116 Z2643 116),Z4953⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z7693 u28 28),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R u36 (R u4 Z1831 4) 36),(R u126 (R u121 Z2997 121) 126),Z5212⟩,⟨(R u26 Z873 26),Z2187,Z3373,(R (R Z5716 u38 38) u102 102)⟩,⟨(R u71 Z1167 71),(R u43 Z2413 43),Z3661,Z6889⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6942 u80 80),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R (R Z1282 u90 90) u93 93),Z2461,Z3780⟩,⟨⟨(R u65 Z415 65),(R (R Z7448 u28 28) u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R Z702 u80 80),(R Z7749 u28 28),(R Z702 u80 80),(R Z702 u80 80)⟩,(R u7 Z1997 7),(R (R (R Z3092 u52 52) u58 58) u64 64),Z5433⟩,⟨(R (R Z968 u67 67) u84 84),(R u36 Z2256 36),Z3469,Z5788⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7064,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1379,(R u57 Z2509 57),Z3861⟩,⟨⟨(R Z462 u12 12),(R Z7523 u28 28),(R Z462 u12 12),(R Z462 u12 12)⟩,(R u65 Z1692 65),(R u120 Z2859 120),(R (R (R (R Z5116 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R u71 Z748 71),Z7791,(R u71 Z748 71),(R u71 Z748 71)⟩,Z2083,(R (R Z3233 u61 61) u64 64),Z5488⟩,⟨Z1103,Z2326,Z3545,Z6222⟩⟩,⟨⟨⟨(R u7 Z304 7),Z7220,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R Z2586 u52 52) u58 58),Z3883⟩,⟨⟨(R u76 Z588 76),Z7608,(R u76 Z588 76),(R u76 Z588 76)⟩,(R (R Z1760 u100 100) u102 102),(R u121 Z2949 121),(R (R Z5155 u20 20) u84 84)⟩,⟨(R u65 Z840 65),(R Z2157 u58 58),Z3324,Z5616⟩,⟨(R u7 Z1137 7),(R u126 Z2377 126),Z3591,Z6638⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z7303 u80 80),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1584,(R u116 Z2647 116),(R (R Z4980 u38 38) u102 102)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z7707,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z1871,(R u57 (R u43 Z3021 43) 57),Z5240⟩,⟨Z897,(R u43 Z2196 43),Z3384,(R (R Z5732 u38 38) u102 102)⟩,⟨(R u71 Z1174 71),Z2430,Z3708,Z6893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6992 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1341,(R Z2477 u64 64),Z3824⟩,⟨⟨(R u65 Z424 65),(R Z7458 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1637,(R u62 Z2790 62),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z7759 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2013 71),(R u116 Z3106 116),Z5441⟩,⟨(R u117 Z1053 117),(R u76 Z2284 76),Z3489,Z5830⟩⟩,⟨⟨⟨(R (R (R u4 (R Z162 u3 3) 4) u12 12) u20 20),(R Z7077 u80 80),(R (R (R u4 (R Z162 u3 3) 4) u12 12) u20 20),(R (R (R u4 (R Z162 u3 3) 4) u12 12) u20 20)⟩,Z1391,(R u121 (R u117 Z2538 117) 121),Z3866⟩,⟨⟨(R u76 Z479 76),Z7532,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u65 Z1700 65),(R u117 Z2866 117),(R (R Z5122 u20 20) u84 84)⟩,⟨⟨Z773,Z7804,Z773,Z773⟩,(R u57 (R u43 Z2097 43) 57),Z3255,Z5501⟩,⟨Z1108,(R Z2342 u125 125),Z3550,Z6382⟩⟩,⟨⟨⟨(R u7 Z316 7),Z7262,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1547 u90 90) u93 93),(R Z2611 u118 118),(R (R (R (R Z4910 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R Z7649 u28 28),(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,(R (R (R Z1813 u67 67) u100 100) u107 107),(R u121 Z2956 121),(R (R Z5178 u20 20) u84 84)⟩,⟨(R u65 Z849 65),Z2169,Z3337,Z5637⟩,⟨(R u7 Z1145 7),(R u126 Z2390 126),Z3613,Z6686⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z7353 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1589,Z2656,(R (R Z5002 u38 38) u102 102)⟩,⟨⟨Z657,(R Z7733 u28 28),Z657,Z657⟩,(R u117 Z1914 117),(R u57 Z3031 57),(R (R Z5260 u38 38) u102 102)⟩,⟨(R Z913 u84 84),(R u43 Z2207 43),Z3390,(R (R Z5741 u38 38) u102 102)⟩,⟨(R (R Z1205 u20 20) u56 56),Z2441,Z3716,Z6897⟩⟩⟩,⟨⟨⟨⟨Z35,Z7009,Z35,Z35⟩,Z1368,Z2485,Z3835⟩,⟨⟨(R u65 Z431 65),(R Z7469 u80 80),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1656 u80 80) u128 128),(R (R Z2848 u53 53) u56 56),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u7 Z719 7),Z7769,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2021 71),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5457 u38 38) u102 102)⟩,⟨Z1076,Z2308,Z3501,Z5852⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R Z7130 u28 28),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,Z1427,(R u121 (R u117 Z2550 117) 121),Z3875⟩,⟨⟨Z493,Z7549,Z493,Z493⟩,Z1706,(R u120 (R u116 Z2911 116) 120),(R (R (R (R Z5141 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R Z780 u12 12),Z7818,(R Z780 u12 12),(R Z780 u12 12)⟩,(R u121 Z2117 121),(R (R Z3259 u125 125) u128 128),(R (R Z5600 u38 38) u102 102)⟩,⟨(R Z1124 u118 118),(R Z2347 u125 125),Z3568,(R Z6538 u28 28)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7271,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u29 Z1556 29),Z2632,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R u29 Z615 29),Z7669,(R u29 Z615 29),(R u29 Z615 29)⟩,(R (R Z1817 u67 67) u107 107),(R u121 Z2963 121),(R (R Z5186 u20 20) u84 84)⟩,⟨(R u65 Z856 65),Z2180,Z3352,(R (R Z5709 u38 38) u102 102)⟩,⟨(R u71 Z1158 71),(R u43 Z2402 43),Z3620,Z6885⟩⟩,⟨⟨⟨(R u71 Z364 71),Z7366,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1601 u93 93),(R u120 (R u116 Z2697 116) 120),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨Z684,(R Z7737 u28 28),Z684,Z684⟩,(R u7 Z1984 7),(R u121 Z3045 121),(R (R Z5267 u38 38) u102 102)⟩,⟨Z932,(R u43 Z2243 43),Z3425,(R (R Z5752 u38 38) u102 102)⟩,⟨(R u120 Z1217 120),(R Z2450 u107 107),Z3756,Z6924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6938 u80 80),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1229 u84 84),Z2455,Z3775⟩,⟨⟨(R u1 Z392 1),(R Z7437 u80 80),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1606,(R u117 Z2761 117),Z5034⟩,⟨⟨(R Z699 u80 80),(R Z7744 u28 28),(R Z699 u80 80),(R Z699 u80 80)⟩,(R u7 Z1993 7),(R u121 Z3059 121),Z5296⟩,⟨(R (R Z964 u67 67) u84 84),(R u43 (R u36 Z2250 36) 43),Z3445,Z5773⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7060,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1375,(R (R Z2505 u80 80) u128 128),Z3858⟩,⟨⟨(R u26 Z457 26),(R Z7512 u28 28),(R u26 Z457 26),(R u26 Z457 26)⟩,(R u1 Z1672 1),(R u120 (R u117 Z2854 117) 120),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R u71 Z742 71),Z7779,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u120 Z2064 120),Z3211,Z5467⟩,⟨Z1083,Z2322,Z3521,Z6082⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z7193 u80 80),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R Z2581 u52 52) u58 58),Z3880⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z7601,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1746,(R u57 Z2940 57),(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),Z7834,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2136,Z3320,(R (R Z5607 u38 38) u102 102)⟩,⟨Z1129,(R u62 Z2360 62),Z3575,Z6618⟩⟩,⟨⟨⟨Z334,(R Z7299 u80 80),Z334,Z334⟩,(R u29 Z1566 29),(R u116 Z2644 116),(R (R Z4955 u38 38) u102 102)⟩,⟨⟨(R Z647 u69 69),(R Z7694 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u36 (R u4 Z1833 4) 36),Z3018,Z5216⟩,⟨(R u26 Z882 26),Z2188,Z3375,(R (R Z5726 u38 38) u102 102)⟩,⟨(R u71 Z1169 71),(R u43 Z2418 43),Z3663,Z6890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6949 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2463,Z3789⟩,⟨⟨(R u65 Z418 65),(R (R Z7449 u28 28) u80 80),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R Z704 u80 80),(R Z7750 u28 28),(R Z704 u80 80),(R Z704 u80 80)⟩,(R u71 Z2007 71),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5436⟩,⟨(R Z969 u67 67),(R u36 Z2259 36),Z3470,Z5817⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7072 u28 28) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1386,(R u57 Z2515 57),Z3862⟩,⟨⟨(R u76 Z470 76),(R Z7524 u28 28),(R u76 Z470 76),(R u76 Z470 76)⟩,(R u65 Z1694 65),(R u120 Z2860 120),(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R u71 Z749 71),Z7798,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u57 (R u43 Z2086 43) 57),(R (R Z3234 u61 61) u64 64),Z5493⟩,⟨Z1104,Z2332,Z3546,(R Z6318 u80 80)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z7253 u28 28),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u126 Z1541 126),(R u116 Z2589 116),Z3886⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),Z7613,(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,(R (R Z1761 u100 100) u102 102),(R u121 Z2951 121),(R (R Z5156 u20 20) u84 84)⟩,⟨(R u65 Z843 65),(R Z2159 u58 58),Z3325,Z5626⟩,⟨(R u7 Z1139 7),(R u126 Z2380 126),Z3593,Z6642⟩⟩,⟨⟨⟨(R u7 (R u4 Z339 4) 7),(R Z7304 u80 80),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,Z1585,(R u116 Z2648 116),Z4985⟩,⟨⟨Z652,Z7708,Z652,Z652⟩,(R (R (R Z1894 u5 5) u38 38) u53 53),(R u57 Z3022 57),Z5245⟩,⟨Z909,(R u43 Z2198 43),Z3385,(R (R Z5733 u38 38) u102 102)⟩,⟨(R u71 Z1175 71),Z2431,Z3710,Z6894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6993 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1358,(R Z2480 u64 64),Z3825⟩,⟨⟨(R u65 Z427 65),(R Z7461 u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1643,Z2825,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z7762 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2016 71),(R u116 Z3117 116),Z5442⟩,⟨(R u117 Z1056 117),(R u76 Z2287 76),Z3491,Z5837⟩⟩,⟨⟨⟨Z247,(R Z7078 u80 80),Z247,Z247⟩,Z1392,(R u121 Z2541 121),Z3868⟩,⟨⟨(R u76 Z481 76),Z7539,(R u76 Z481 76),(R u76 Z481 76)⟩,(R u65 Z1701 65),Z2868,(R (R Z5126 u20 20) u84 84)⟩,⟨⟨Z774,Z7808,Z774,Z774⟩,(R u57 (R u43 Z2099 43) 57),Z3256,Z5502⟩,⟨Z1110,(R Z2344 u125 125),Z3563,Z6430⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z7265,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1553,Z2613,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),Z7656,(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,(R (R Z1814 u67 67) u100 100),(R u121 Z2957 121),(R (R Z5181 u20 20) u84 84)⟩,⟨(R u65 Z851 65),Z2171,Z3339,Z5642⟩,⟨(R u7 Z1146 7),(R u126 Z2393 126),Z3615,Z6690⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7354 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1597,Z2658,(R (R Z5004 u38 38) u102 102)⟩,⟨⟨Z659,(R Z7734 u28 28),Z659,Z659⟩,(R (R Z1919 u69 69) u102 102),(R u57 (R u43 Z3032 43) 57),(R (R Z5261 u38 38) u102 102)⟩,⟨(R (R Z914 u84 84) u90 90),(R u43 Z2210 43),Z3413,(R (R Z5742 u38 38) u102 102)⟩,⟨(R Z1206 u56 56),Z2443,Z3718,Z6898⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z7012,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1370,Z2491,Z3837⟩,⟨⟨Z436,(R Z7473 u80 80),Z436,Z436⟩,(R (R Z1657 u80 80) u128 128),(R (R Z2849 u53 53) u56 56),(R (R Z5072 u20 20) u84 84)⟩,⟨⟨(R u7 Z720 7),Z7771,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u71 Z2022 71),(R u126 Z3205 126),(R (R Z5458 u38 38) u102 102)⟩,⟨Z1077,Z2310,Z3505,Z5868⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),Z7141,(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,(R u76 Z1430 76),(R u121 (R u117 Z2551 117) 121),Z3876⟩,⟨⟨(R u43 Z512 43),Z7561,(R u43 Z512 43),(R u43 Z512 43)⟩,Z1712,(R u120 Z2914 120),(R (R (R (R Z5142 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R Z781 u12 12),Z7820,(R Z781 u12 12),(R Z781 u12 12)⟩,(R u121 Z2119 121),(R (R Z3260 u125 125) u128 128),(R (R Z5601 u38 38) u102 102)⟩,⟨(R Z1125 u118 118),Z2348,Z3569,Z6602⟩⟩,⟨⟨⟨(R u71 Z330 71),Z7273,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u29 Z1557 29),(R Z2637 u52 52),(R (R Z4920 u20 20) u84 84)⟩,⟨⟨(R u29 Z618 29),(R Z7689 u28 28),(R u29 Z618 29),(R u29 Z618 29)⟩,(R u36 (R u4 Z1822 4) 36),(R (R u121 Z2964 121) u125 125),(R (R Z5192 u20 20) u84 84)⟩,⟨Z859,Z2183,Z3353,(R (R Z5710 u38 38) u102 102)⟩,⟨(R u71 Z1161 71),Z2404,Z3627,(R Z6886 u80 80)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z7367,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1602 u93 93),(R u120 (R u116 Z2703 116) 120),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨Z686,(R Z7738 u28 28),Z686,Z686⟩,(R u7 Z1986 7),(R u121 Z3046 121),Z5271⟩,⟨(R (R Z938 u3 3) u20 20),(R u43 (R u36 Z2244 36) 43),Z3427,Z5761⟩,⟨Z1222,Z2451,Z3759,Z6925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6939 u80 80),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u121 Z1276 121),Z2458,Z3776⟩,⟨⟨(R u1 Z398 1),(R (R Z7445 u28 28) u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1614,(R u117 Z2764 117),Z5050⟩,⟨⟨(R Z700 u80 80),(R Z7745 u28 28),(R Z700 u80 80),(R Z700 u80 80)⟩,(R u7 Z1995 7),(R Z3069 u107 107),Z5297⟩,⟨(R (R Z966 u67 67) u84 84),(R u36 Z2253 36),Z3446,Z5777⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7061,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1377,(R (R Z2506 u80 80) u128 128),Z3859⟩,⟨⟨(R u26 Z459 26),Z7514,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1680,(R u120 (R u117 Z2855 117) 120),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),Z7787,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u120 Z2076 120),Z3231,Z5472⟩,⟨Z1088,Z2323,Z3522,Z6098⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z7199 u80 80),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R Z2582 u52 52) u58 58),Z3881⟩,⟨⟨(R u76 Z575 76),Z7605,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1758,(R u57 Z2945 57),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),Z7843,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2143,Z3321,Z5609⟩,⟨(R u7 Z1132 7),(R u62 Z2364 62),Z3579,Z6626⟩⟩,⟨⟨⟨(R u7 (R u4 Z335 4) 7),(R Z7300 u80 80),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,(R u29 Z1569 29),(R u116 Z2645 116),Z4960⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z7701,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R u36 (R u4 Z1836 4) 36),(R u57 Z3019 57),Z5221⟩,⟨(R u26 Z884 26),(R u43 Z2194 43),Z3376,(R (R Z5730 u38 38) u102 102)⟩,⟨(R u71 Z1171 71),Z2425,Z3670,(R Z6891 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6972 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2472,Z3822⟩,⟨⟨(R u65 Z421 65),(R Z7456 u80 80),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1633,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R (R Z5062 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z705,(R Z7751 u28 28),Z705,Z705⟩,(R u71 Z2010 71),(R (R (R Z3094 u28 28) u58 58) u64 64),Z5437⟩,⟨Z1023,Z2280,Z3471,Z5821⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7074 u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1388,(R u57 Z2521 57),Z3863⟩,⟨⟨Z473,(R Z7527 u28 28),Z473,Z473⟩,(R u65 Z1695 65),(R u117 Z2862 117),(R (R Z5120 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),Z7799,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u57 Z2089 57),(R (R Z3235 u61 61) u64 64),Z5494⟩,⟨Z1105,Z2334,Z3547,(R Z6338 u80 80)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z7258,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u126 Z1542 126),(R u116 Z2590 116),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),Z7615,(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,(R (R Z1764 u100 100) u102 102),(R u121 Z2952 121),(R (R Z5172 u20 20) u84 84)⟩,⟨(R u65 Z845 65),Z2164,Z3326,Z5631⟩,⟨(R u7 Z1141 7),(R u126 Z2384 126),Z3596,Z6662⟩⟩,⟨⟨⟨(R u7 (R u4 Z340 4) 7),Z7325,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,Z1586,(R u116 Z2649 116),Z4989⟩,⟨⟨Z653,Z7713,Z653,Z653⟩,(R (R Z1897 u5 5) u53 53),(R u57 Z3029 57),Z5246⟩,⟨(R (R Z911 u84 84) u90 90),(R u43 Z2200 43),Z3386,(R (R Z5736 u38 38) u102 102)⟩,⟨Z1182,Z2435,Z3713,Z6895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6994 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1363 u25 25) u28 28),Z2481,Z3830⟩,⟨⟨(R u65 Z428 65),(R Z7463 u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1654 u128 128),Z2842,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R u7 Z714 7),(R Z7763 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2018 71),(R Z3120 u128 128),(R (R Z5454 u38 38) u102 102)⟩,⟨(R u117 Z1062 117),(R (R Z2289 u100 100) u107 107),Z3498,Z5842⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z7128 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1393,(R u121 Z2542 121),Z3873⟩,⟨⟨Z484,Z7542,Z484,Z484⟩,(R u65 Z1703 65),Z2869,(R (R (R (R Z5138 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z778,Z7809,Z778,Z778⟩,(R u57 Z2100 57),Z3257,Z5508⟩,⟨Z1113,(R Z2345 u125 125),Z3564,Z6502⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7267,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u29 Z1554 29),Z2625,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z599,Z7660,Z599,Z599⟩,(R (R (R Z1815 u67 67) u100 100) u107 107),(R u121 Z2961 121),(R (R Z5182 u20 20) u84 84)⟩,⟨(R u65 Z853 65),Z2173,Z3341,Z5646⟩,⟨(R u7 Z1148 7),(R Z2396 u102 102),Z3616,Z6706⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7355 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1598,Z2665,(R (R Z5005 u38 38) u102 102)⟩,⟨⟨Z663,(R Z7735 u28 28),Z663,Z663⟩,Z1977,(R u57 Z3033 57),(R (R Z5263 u38 38) u102 102)⟩,⟨(R Z915 u90 90),(R u43 Z2213 43),Z3415,(R (R Z5745 u38 38) u102 102)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z2448 u107 107),Z3735,Z6900⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z7018,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1372,(R Z2501 u128 128),Z3839⟩,⟨⟨Z440,(R Z7491 u28 28),Z440,Z440⟩,(R (R Z1658 u80 80) u128 128),(R Z2851 u53 53),(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),Z7772,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u71 Z2023 71),(R u126 Z3206 126),(R (R Z5459 u38 38) u102 102)⟩,⟨Z1079,(R Z2316 u61 61),Z3506,Z6030⟩⟩,⟨⟨⟨Z287,(R Z7173 u80 80),Z287,Z287⟩,(R u76 Z1439 76),Z2560,Z3877⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z7588 u28 28),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,(R u36 Z1714 36),(R u120 (R u116 Z2923 116) 120),(R (R (R (R Z5143 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R Z783 u12 12),Z7823,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u121 Z2126 121),(R (R Z3261 u125 125) u128 128),(R (R Z5602 u38 38) u102 102)⟩,⟨(R Z1126 u118 118),(R u62 Z2351 62),Z3570,Z6606⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7277,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1559,(R u116 Z2640 116),(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R Z621 u5 5),(R Z7690 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u36 (R u4 Z1825 4) 36),(R u126 (R u121 Z2992 121) 126),Z5209⟩,⟨Z864,Z2185,Z3357,(R (R Z5711 u38 38) u102 102)⟩,⟨(R u71 Z1163 71),(R u43 Z2406 43),Z3653,Z6887⟩⟩,⟨⟨⟨(R (R Z386 u68 68) u80 80),(R Z7403 u80 80),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,(R Z1603 u93 93),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z5011 u38 38) u102 102)⟩,⟨⟨Z687,(R Z7740 u28 28),Z687,Z687⟩,(R u7 Z1987 7),(R u121 Z3048 121),Z5272⟩,⟨(R (R Z940 u3 3) u20 20),(R u43 Z2245 43),Z3428,Z5767⟩,⟨(R u120 Z1223 120),(R Z2452 u107 107),Z3760,Z6927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6941 u80 80),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u121 Z1277 121),Z2459,Z3778⟩,⟨⟨(R u1 Z402 1),(R (R Z7446 u28 28) u80 80),(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R u117 Z2766 117) u118 118) u125 125),Z5056⟩,⟨⟨(R Z701 u80 80),(R Z7747 u28 28),(R Z701 u80 80),(R Z701 u80 80)⟩,(R u7 Z1996 7),Z3071,(R (R Z5432 u38 38) u102 102)⟩,⟨(R (R Z967 u67 67) u84 84),Z2254,Z3449,Z5778⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7063,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1378,Z2507,Z3860⟩,⟨⟨(R u26 Z460 26),(R Z7522 u28 28),(R u26 Z460 26),(R u26 Z460 26)⟩,(R u65 Z1689 65),(R u120 Z2856 120),(R (R Z5101 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),Z7788,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z2078 u100 100) u102 102),(R (R Z3232 u61 61) u64 64),Z5487⟩,⟨Z1095,Z2325,Z3525,Z6202⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z7207,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R Z2584 u52 52) u58 58),Z3882⟩,⟨⟨(R u76 Z582 76),Z7607,(R u76 Z582 76),(R u76 Z582 76)⟩,(R (R Z1759 u100 100) u102 102),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R Z5152 u20 20) u84 84)⟩,⟨(R u1 Z823 1),Z2154,Z3323,Z5612⟩,⟨(R u7 Z1135 7),(R u62 Z2367 62),Z3589,Z6634⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7302 u80 80),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1578,(R u116 Z2646 116),Z4965⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z7705,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R (R u36 Z1839 36) u52 52),(R u57 Z3020 57),(R (R Z5236 u38 38) u102 102)⟩,⟨(R Z887 u20 20),(R u43 Z2195 43),Z3382,(R (R Z5731 u38 38) u102 102)⟩,⟨(R u71 Z1172 71),Z2429,Z3707,Z6892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6982 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z2475 u64 64),Z3823⟩,⟨⟨(R u65 Z422 65),(R Z7457 u80 80),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1634,(R (R u117 Z2771 117) u125 125),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z7753 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2012 71),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z5438⟩,⟨(R (R Z1046 u5 5) u53 53),(R u76 Z2281 76),Z3472,Z5827⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7075 u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1389,(R u121 Z2535 121),Z3864⟩,⟨⟨(R u76 Z477 76),(R Z7530 u28 28),(R u76 Z477 76),(R u76 Z477 76)⟩,(R u65 Z1698 65),(R u117 Z2865 117),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R Z754 u80 80),Z7800,(R Z754 u80 80),(R Z754 u80 80)⟩,(R u57 (R u43 Z2095 43) 57),Z3254,Z5498⟩,⟨Z1107,Z2336,Z3548,Z6370⟩⟩,⟨⟨⟨(R u7 Z314 7),Z7261,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u126 Z1546 126),(R u116 Z2602 116),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z7633 u28 28),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,(R u43 (R u36 Z1773 36) 43),(R u121 Z2955 121),(R (R Z5173 u20 20) u84 84)⟩,⟨(R u65 Z847 65),Z2167,Z3333,Z5636⟩,⟨(R u7 Z1143 7),(R u126 Z2386 126),Z3609,Z6674⟩⟩,⟨⟨⟨(R u7 (R u4 Z341 4) 7),Z7352,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,Z1588,Z2651,Z4990⟩,⟨⟨Z654,Z7714,Z654,Z654⟩,(R u117 Z1911 117),(R u57 (R u43 Z3030 43) 57),(R (R Z5258 u38 38) u102 102)⟩,⟨(R (R Z912 u84 84) u90 90),(R u43 Z2202 43),Z3388,(R (R Z5737 u38 38) u102 102)⟩,⟨(R Z1203 u20 20),Z2437,Z3715,Z6896⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6997 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1364 u25 25) u28 28),Z2482,Z3833⟩,⟨⟨(R u65 Z430 65),(R Z7467 u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1655 u80 80) u128 128),Z2843,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z7765 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2019 71),(R u62 Z3191 62),(R (R Z5456 u38 38) u102 102)⟩,⟨(R (R Z1070 u69 69) u93 93),Z2295,Z3500,Z5845⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R Z7129 u28 28),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,(R u76 Z1426 76),(R u121 (R u117 Z2544 117) 121),Z3874⟩,⟨⟨(R Z491 u90 90),Z7548,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u65 Z1704 65),(R u120 (R u116 Z2910 116) 120),(R (R (R (R Z5140 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R Z779 u12 12),Z7812,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u121 Z2115 121),(R (R Z3258 u125 125) u128 128),(R (R Z5598 u38 38) u102 102)⟩,⟨Z1119,(R Z2346 u125 125),Z3566,Z6522⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7268,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u29 Z1555 29),Z2626,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R u29 Z609 29),Z7663,(R u29 Z609 29),(R u29 Z609 29)⟩,(R (R (R Z1816 u67 67) u100 100) u107 107),(R u121 Z2962 121),(R (R Z5185 u20 20) u84 84)⟩,⟨(R u65 Z854 65),Z2177,Z3351,Z5652⟩,⟨(R u7 Z1149 7),Z2401,Z3619,Z6884⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z7359 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1600 u93 93),(R u120 (R u116 Z2693 116) 120),(R (R Z5006 u38 38) u102 102)⟩,⟨⟨Z665,(R Z7736 u28 28),Z665,Z665⟩,(R u7 Z1981 7),(R u57 (R u43 Z3034 43) 57),(R (R Z5266 u38 38) u102 102)⟩,⟨(R (R Z916 u84 84) u90 90),Z2242,Z3422,(R (R Z5746 u38 38) u102 102)⟩,⟨(R u120 Z1212 120),(R Z2449 u107 107),Z3754,(R Z6922 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z7027,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1373,(R (R Z2503 u80 80) u128 128),Z3840⟩,⟨⟨(R u26 Z446 26),Z7493,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1659,(R u120 (R u117 Z2852 117) 120),(R (R (R (R Z5091 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R u7 Z723 7),Z7777,(R u7 Z723 7),(R u7 Z723 7)⟩,Z2030,(R u126 Z3209 126),(R (R Z5462 u38 38) u102 102)⟩,⟨Z1080,(R Z2318 u61 61),Z3517,Z6050⟩⟩,⟨⟨⟨Z290,Z7179,Z290,Z290⟩,(R (R Z1442 u84 84) u90 90),Z2567,Z3878⟩,⟨⟨(R u76 Z522 76),(R Z7592 u28 28),(R u76 Z522 76),(R u76 Z522 76)⟩,(R u36 Z1715 36),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R (R (R Z5146 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R Z784 u12 12),Z7824,(R Z784 u12 12),(R Z784 u12 12)⟩,(R u121 Z2128 121),Z3317,(R (R Z5603 u38 38) u102 102)⟩,⟨(R Z1127 u118 118),(R u62 Z2354 62),Z3572,Z6610⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z7297 u28 28) u80 80),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1560,(R u116 Z2642 116),Z4935⟩,⟨⟨Z629,(R Z7692 u28 28),Z629,Z629⟩,(R u36 (R u4 Z1827 4) 36),(R u126 (R u121 Z2996 121) 126),(R (R Z5211 u38 38) u102 102)⟩,⟨(R u26 Z869 26),Z2186,Z3372,(R (R Z5715 u38 38) u102 102)⟩,⟨(R u71 Z1165 71),(R u43 Z2407 43),Z3656,Z6888⟩⟩,⟨⟨⟨Z387,(R Z7416 u80 80),Z387,Z387⟩,Z1604,(R u117 Z2757 117),Z5015⟩,⟨⟨Z695,(R Z7741 u28 28),Z695,Z695⟩,(R u7 Z1990 7),(R u121 Z3055 121),Z5275⟩,⟨(R (R Z942 u3 3) u20 20),(R u43 (R u36 Z2247 36) 43),Z3441,Z5768⟩,⟨(R u120 Z1224 120),(R Z2453 u107 107),Z3762,Z6928⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17864 ok17864)
