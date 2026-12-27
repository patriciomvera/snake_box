import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s27627 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035940071326973963) (lf 57349) (lf 57349)) (node (lf 123708011454609) (lf 16643981398) (lf 123708011454609) (lf 123708011454609)) (node (lf 14698504387) (lf 7305676342096147333132) (lf 14698504387) (lf 14698504387)) (lf 141304358756543)) (node (node (lf 684626317392527492) (lf 1008889885857742872) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532857727317475340) (lf 1144050653250650196) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 136354476007576) (lf 5903651740395191353366) (lf 136354476007576) (lf 136354476007576)) (lf 3211553)) (node (node (lf 1812111379) (lf 139646433132572) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184537) (lf 7010429355525432049672) (lf 136902151184537) (lf 136902151184537)) (node (lf 15637979301) (lf 6494001601647080685604) (lf 15637979301) (lf 15637979301)) (lf 3391835)) (node (node (lf 7969822186296669536392) (lf 119852807815220) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115557105825) (lf 882806691161735176) (lf 106115557105825) (lf 106115557105825)) (node (lf 892977) (lf 891817192172601406) (lf 892977) (lf 892977)) (lf 102258473926667))) (node (node (node (lf 1335429) (lf 1117012562409111563) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 102260353433658) (lf 12013887651) (lf 12013887651)) (node (lf 1695823) (lf 828744804740546580) (lf 1695823) (lf 1695823)) (lf 3195139)) (node (node (lf 81000834017446539126980612) (lf 11543085084) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 101165002874900) (lf 3288719403) (lf 3288719403)) (node (lf 999920078253867162) (lf 855785094336987158) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391797)) (node (node (lf 46731190542357) (lf 11543314476) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276715) (lf 972859992011096072) (lf 105015911276715) (lf 105015911276715)) (node (lf 131407277777095) (lf 1071975469576732708) (lf 131407277777095) (lf 131407277777095)) (lf 3457383)) (node (node (lf 981886983751221386) (lf 1008926169741606964) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624713411) (lf 8560181037701221892104) (lf 13624713411) (lf 13624713411)) (node (lf 16510501042) (lf 122060287705182) (lf 16510501042) (lf 16510501042)) (lf 94567060373548))) (node (node (node (lf 4630585349) (lf 83568655302680) (lf 4630585349) (lf 4630585349)) (node (lf 3288653861) (lf 981890277923536960) (lf 3288653861) (lf 3288653861)) (node (lf 16040845519) (lf 8560009907512451268628) (lf 16040845519) (lf 16040845519)) (lf 3244301)) (node (node (lf 1302673) (lf 139646432870428) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 1044931878828441648) (lf 16040452267) (lf 16040452267)) (node (lf 69825364451407) (lf 7010483408616565243930) (lf 69825364451407) (lf 69825364451407)) (lf 3440961)) (node (node (lf 10256777031044749778950) (lf 1116987273641525292) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 69823350956063) (lf 8560009900915381501960) (lf 69823350956063) (lf 69823350956063)) (node (lf 991337) (lf 8560145025396877279270) (lf 991337) (lf 991337)) (lf 3539321)) (node (node (lf 6375596059) (lf 12885491776) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 7010429357724455305228) (lf 56630687899719) (lf 56630687899719)) (node (lf 1693419988264583272) (lf 1044953874094161990) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 12886040640))) (node (node (node (lf 1105927) (lf 1035911484024455192) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 1144034160575987784) (lf 11745468587) (lf 11745468587)) (node (lf 14698569923) (lf 855785094202769428) (lf 14698569923) (lf 14698569923)) (lf 3408153)) (node (node (lf 139277) (lf 918839882200645660) (lf 139277) (lf 139277)) (node (lf 106114751766673) (lf 6272523563778688778248) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510338081) (lf 7305649331493499338784) (lf 6510338081) (lf 6510338081)) (lf 3244363)) (node (node (lf 119307817394327) (lf 14630469684) (lf 119307817394327) (lf 119307817394327)) (node (lf 1581121) (lf 972868788104249352) (lf 1581121) (lf 1581121)) (node (lf 7449927727) (lf 891813893100847152) (lf 7449927727) (lf 7449927727)) (lf 83571943604235)) (node (node (lf 53328528793625) (lf 17046683720) (lf 53328528793625) (lf 53328528793625)) (node (lf 57729259986953) (lf 828747003226963980) (lf 57729259986953) (lf 57729259986953)) (lf 1007707) (lf 102260219002891)))) (node (node (node (node (lf 548869) (lf 136348502523988) (lf 548869) (lf 548869)) (node (lf 1008911880453079184) (lf 136354072559706) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5167996941) (lf 8560081960708442816524) (lf 5167996941) (lf 5167996941)) (lf 1153061708850118878)) (node (node (lf 1138699) (lf 83568655761432) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 1117015860944044118) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232909840411) (lf 7010483406417541988374) (lf 52232909840411) (lf 52232909840411)) (lf 3211559)) (node (node (lf 10134659219) (lf 1117015860944044060) (lf 10134659219) (lf 10134659219)) (node (lf 16644513944) (lf 972858892499451912) (lf 16644513944) (lf 16644513944)) (node (lf 1605796) (lf 8560036937906308562980) (lf 1605796) (lf 1605796)) (lf 3539291)) (node (node (lf 50031738724379) (lf 112155823800372) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197630113) (lf 999900281473581064) (lf 141300197630113) (lf 141300197630113)) (node (lf 958515) (lf 1071961177267748926) (lf 958515) (lf 958515)) (lf 9060384796))) (node (node (node (lf 1597575) (lf 1144037459110920203) (lf 1597575) (lf 1597575)) (node (lf 3557072901) (lf 1144016568389894202) (lf 3557072901) (lf 3557072901)) (node (lf 909391) (lf 6051225691885624573972) (lf 909391) (lf 909391)) (lf 3350935)) (node (node (lf 112711552835717) (lf 981879282806915100) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154468903) (lf 101165405528090) (lf 3154468903) (lf 3154468903)) (node (lf 15101305051) (lf 1044936278686892054) (lf 15101305051) (lf 15101305051)) (lf 3522869)) (node (node (lf 83418980732527781374738436) (lf 119858310889516) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855787295844221098) (lf 828747002958528520) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 128108608413863) (lf 7305703377987562766374) (lf 128108608413863) (lf 128108608413863)) (lf 3457393)) (node (node (lf 15944730714125) (lf 1144037459110920244) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 999917873659625480) (lf 14161633475) (lf 14161633475)) (node (lf 2023543) (lf 1071984267011932264) (lf 2023543) (lf 2023543)) (lf 425995))) (node (node (node (lf 2483200005) (lf 1143997876691763224) (lf 2483200005) (lf 2483200005)) (node (lf 7046832167) (lf 1117004865827602504) (lf 7046832167) (lf 7046832167)) (node (lf 794703) (lf 7305649324896429572116) (lf 794703) (lf 794703)) (lf 3162383)) (node (node (lf 1695883) (lf 13690830876) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 127555697860712) (lf 1450033) (lf 1450033)) (node (lf 140202833862875) (lf 828753601236353050) (lf 140202833862875) (lf 140202833862875)) (lf 3547567)) (node (node (lf 83573018345606) (lf 1035922479140995116) (lf 83573018345606) (lf 83573018345606)) (node (lf 106115691405471) (lf 828752500516749320) (lf 106115691405471) (lf 106115691405471)) (node (lf 16644907238) (lf 972886382303821862) (lf 16644907238) (lf 16644907238)) (lf 3391869)) (node (node (lf 10805829787) (lf 119859653066816) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 972858892767887372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136905775456473) (lf 1138760))) (node (node (node (lf 581639) (lf 10201137176) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 1144026463994544204) (lf 12550791339) (lf 12550791339)) (node (lf 1531287650685304852) (lf 999900282278887444) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3195163)) (node (node (lf 3288604689) (lf 1144019866924613660) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 7305541231908302716936) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 141302345490649) (lf 8560036935707285307424) (lf 141302345490649) (lf 141302345490649)) (lf 3244369)) (node (node (lf 101715631349909) (lf 17046683700) (lf 101715631349909) (lf 101715631349909)) (node (lf 175926222913568) (lf 6494019600652427411464) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040911055) (lf 7305766433879904206896) (lf 16040911055) (lf 16040911055)) (lf 123154362793995)) (node (node (lf 87045020344130017658339344) (lf 126457528238156) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12101532526851584983048) (lf 6051252709085342334988) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 2105565) (lf 1144016568389681163)))) (node (node (node (node (lf 548875) (lf 123151745466379) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 139653010145376) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849541) (lf 909828289194442764) (lf 121509793849541) (lf 121509793849541)) (lf 1148553160883421374)) (node (node (lf 614411) (lf 1143997876692221976) (lf 614411) (lf 614411)) (node (lf 103915728511117) (lf 9371981940512506298464) (lf 103915728511117) (lf 103915728511117)) (node (lf 12765696388194831515674) (lf 6493992586751244533782) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3457321)) (node (node (lf 10403111059) (lf 94562832252972) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909018) (lf 5682272789415183171592) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 61029942616103) (lf 8560081973902582349860) (lf 61029942616103) (lf 61029942616103)) (lf 3318163)) (node (node (lf 85232590957989897410068490) (lf 119852807913524) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9445602264933595480224) (lf 7305793433487435923464) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1007699) (lf 1044942878038360132) (lf 1007699) (lf 1007699)) (lf 123154362794012))) (node (node (node (lf 1335443) (lf 1144050653854679160) (lf 1335443) (lf 1335443)) (node (lf 6912532515) (lf 9372062984415078187066) (lf 6912532515) (lf 6912532515)) (node (lf 6375989319) (lf 7305604288900155785236) (lf 6375989319) (lf 6375989319)) (lf 3383707)) (node (node (lf 918828891648401546) (lf 102258474123292) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449468967) (lf 101166210785318) (lf 7449468967) (lf 7449468967)) (node (lf 1826911) (lf 972885281718435862) (lf 1826911) (lf 1826911)) (lf 3506491)) (node (node (lf 83572884127876) (lf 139649520484396) (lf 83572884127876) (lf 83572884127876)) (node (lf 855786745484361882) (lf 6051252706886319079432) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1108016365787996326) (lf 882806693175001126) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3424627)) (node (node (lf 1279038238836817932) (lf 112162668904506) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11953832472922519257092) (lf 5534689831825006821388) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8523800679) (lf 8781541996272953114686) (lf 8523800679) (lf 8523800679)) (lf 9060384820))) (node (node (node (lf 11074084997) (lf 8043555118842196099096) (lf 11074084997) (lf 11074084997)) (node (lf 7046733833) (lf 136347495596104) (lf 7046733833) (lf 7046733833)) (node (lf 630801) (lf 7305658332095684329492) (lf 630801) (lf 630801)) (lf 3293455)) (node (node (lf 1433759) (lf 15033171996) (lf 1433759) (lf 1433759)) (node (lf 401455) (lf 122060287205470) (lf 401455) (lf 401455)) (node (lf 140202699612367) (lf 855785094605422618) (lf 140202699612367) (lf 140202699612367)) (lf 3162439)) (node (node (lf 18143619768341) (lf 9150593961442522431532) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200551866543) (lf 8781388844198808289288) (lf 140200551866543) (lf 140200551866543)) (node (lf 15973564586) (lf 1071975469710950438) (lf 15973564586) (lf 15973564586)) (lf 3506557)) (node (node (lf 10671579287) (lf 139650862661696) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 6051207673089068548108) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 141303956185273) (lf 15033491552))) (node (node (node (lf 1630343) (lf 119856968712216) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 9150593979034708475980) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641372183) (lf 7453367392674450538516) (lf 52232641372183) (lf 52232641372183)) (lf 3326235)) (node (node (lf 10805715085) (lf 136347495497756) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 8559919828922833928200) (lf 3959857203) (lf 3959857203)) (node (lf 141302345441441) (lf 891813892027105312) (lf 141302345441441) (lf 141302345441441)) (lf 3391829)) (node (node (lf 119309428007061) (lf 1035930175722176564) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115691389105) (lf 828759097586614280) (lf 106115691389105) (lf 106115691389105)) (node (lf 140203773452495) (lf 7453376415266868084784) (lf 140203773452495) (lf 140203773452495)) (lf 83571944095768)) (node (node (lf 87046201075363972919787536) (lf 14630469716) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12175256455500821782538) (lf 7305631306099873546252) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 2089087) (lf 105558753935371)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456470) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 8043645209526441345082) (lf 11476967587) (lf 11476967587)) (node (lf 112713499443340) (lf 972886380558991372) (lf 112713499443340) (lf 112713499443340)) (lf 17249018081)) (node (node (lf 1663115) (lf 8265123213309972791320) (lf 1663115) (lf 1663115)) (node (lf 846773498580123788) (lf 675614719150833672) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 122610245066907) (lf 972868789043773462) (lf 122610245066907) (lf 122610245066907)) (lf 3309867)) (node (node (lf 14161240211) (lf 981879282806980652) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559963) (lf 6493929528659879837704) (lf 105016045559963) (lf 105016045559963)) (node (lf 65427854647335) (lf 118759605174308) (lf 65427854647335) (lf 65427854647335)) (lf 3490145)) (node (node (lf 120409073868947) (lf 119852807929908) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 8560172030501967134728) (lf 4765294659) (lf 4765294659)) (node (lf 111830139851395718072385586) (lf 1044943977549987910) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 136347495137291))) (node (node (node (lf 1089541) (lf 864774695634042904) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 9150503900445091135552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 828750302298767380) (lf 14966972619) (lf 14966972619)) (lf 3260681)) (node (node (lf 647215) (lf 5637570588) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 101166881923120) (lf 12819243183) (lf 12819243183)) (node (lf 53332690034719) (lf 1044953870872936470) (lf 53332690034719) (lf 53332690034719)) (lf 3309887)) (node (node (lf 47830433718291) (lf 8043645201829859950636) (lf 47830433718291) (lf 47830433718291)) (node (lf 105565801365676) (lf 7231844327605877866504) (lf 105565801365676) (lf 105565801365676)) (node (lf 8121032807) (lf 999900283486847014) (lf 8121032807) (lf 8121032807)) (lf 3424633)) (node (node (lf 4228128799) (lf 123157785346106) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 6124985642184786214924) (lf 1630279) (lf 1630279)) (node (lf 16712130791) (lf 972886384317087812) (lf 16712130791) (lf 16712130791)) (lf 136347495333899))) (node (node (node (lf 13221601413) (lf 918817891967991832) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 139646433149000) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 828755799856988180) (lf 1728595) (lf 1728595)) (lf 3211543)) (node (node (lf 1187857) (lf 918836583665713180) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 5682227753418909384712) (lf 4362477613) (lf 4362477613)) (node (lf 1144037465621479582) (lf 1044936278955327514) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3342663)) (node (node (lf 1261025489527685140) (lf 589876) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1144019871287689374) (lf 7010510420318724866056) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 892973) (lf 1044936280029069354) (lf 892973) (lf 892973)) (lf 3408255)) (node (node (lf 14966579351) (lf 14630469704) (lf 14966579351) (lf 14966579351)) (node (lf 4899528773) (lf 7305586270103599759372) (lf 4899528773) (lf 4899528773)) (lf 1153058410315055288) (lf 864793387331960843))) (node (node (node (lf 4899151881) (lf 8486340027006813945880) (lf 4899151881) (lf 4899151881)) (node (lf 59926672416781) (lf 1117012562409111636) (lf 59926672416781) (lf 59926672416781)) (node (lf 12618104422856248672278) (lf 8560181044298291658772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3473693)) (node (node (lf 11879587985) (lf 5772050460) (lf 11879587985) (lf 11879587985)) (node (lf 1387172460461703204) (lf 6051198663690790535176) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1153045214564941984) (lf 7453376406470775062560) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359063)) (node (node (lf 119309428007049) (lf 981890277923356724) (lf 119309428007049) (lf 119309428007049)) (node (lf 141300197744817) (lf 972874285662470152) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449976881) (lf 1044953872617766960) (lf 7449976881) (lf 7449976881)) (lf 9060122652)) (node (node (lf 123708011454623) (lf 17046683732) (lf 123708011454623) (lf 123708011454623)) (node (lf 120410282221763) (lf 828753600296828940) (lf 120410282221763) (lf 120410282221763)) (lf 14093884496544902398014) (lf 1116998269764829248))))) (node (node (node (node (node (lf 90117) (lf 9060401236) (lf 90117) (lf 90117)) (node (lf 864779649745617040) (lf 17046683734) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8043708269824413548682) (lf 828759097855049740) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 140204310388959)) (node (node (lf 79174032212100) (lf 918817892505059352) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292645) (lf 1035947767908483158) (lf 97318390292645) (lf 97318390292645)) (node (lf 16644776088) (lf 828747003898052630) (lf 16644776088) (lf 16644776088)) (lf 3244321)) (node (node (lf 1812127763) (lf 119852807929884) (lf 1812127763) (lf 1812127763)) (node (lf 12886417560) (lf 7231790284410349322248) (lf 12886417560) (lf 12886417560)) (node (lf 1900740) (lf 828753601907441700) (lf 1900740) (lf 1900740)) (lf 3440987)) (node (node (lf 7969822190145161576584) (lf 123151745351732) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115288670369) (lf 891813890416492552) (lf 106115288670369) (lf 106115288670369)) (node (lf 860209) (lf 118760007991358) (lf 860209) (lf 860209)) (lf 105557411463179))) (node (node (node (lf 1597573) (lf 1117012563684425818) (lf 1597573) (lf 1597573)) (node (lf 801734203301724323) (lf 981886979388637242) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 647243) (lf 7305586274501646270484) (lf 647243) (lf 647243)) (lf 3227907)) (node (node (lf 81000834017453136398098442) (lf 864785690750451740) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 118757188919316) (lf 3288719399) (lf 3288719399)) (node (lf 999920078253801626) (lf 891813891356016662) (lf 999920078253801626) (lf 999920078253801626)) (lf 3424565)) (node (node (lf 46732801155093) (lf 112161729380396) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276699) (lf 8559964864919107715080) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407277777063) (lf 8781695104366632828964) (lf 131407277777063) (lf 131407277777063)) (lf 3285391)) (node (node (lf 8043618172539877081226) (lf 1035947767908483124) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161584323) (lf 972888579313844232) (lf 14161584323) (lf 14161584323)) (node (lf 991349) (lf 127557845844072) (lf 991349) (lf 991349)) (lf 94563637493771))) (node (node (node (lf 1409392645) (lf 981868287690506264) (lf 1409392645) (lf 1409392645)) (node (lf 2617548809) (lf 9150566950839874437184) (lf 2617548809) (lf 2617548809)) (node (lf 647245) (lf 6125057704176870785044) (lf 647245) (lf 647245)) (lf 3260685)) (node (node (lf 1433745) (lf 12482723868) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 108864000188486) (lf 12819226791) (lf 12819226791)) (node (lf 105784551419033653416149022) (lf 7231844337501482516506) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473729)) (node (node (lf 10256777031044682629126) (lf 918828887621337132) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732417495893935505438) (lf 6125057697579801018376) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 860233) (lf 8781505954281794551846) (lf 860233) (lf 860233)) (lf 3187075)) (node (node (lf 4228112407) (lf 112163071557696) (lf 4228112407) (lf 4228112407)) (node (lf 56630687883331) (lf 7231790286609372577804) (lf 56630687883331) (lf 56630687883331)) (node (lf 1693419988264583272) (lf 1044953874362597450) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 589831))) (node (node (node (lf 73735) (lf 1116976278525083672) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 1117015860944044104) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569875) (lf 882806691967041556) (lf 14698569875) (lf 14698569875)) (lf 3490073)) (node (node (lf 2214731785) (lf 105558753935388) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 6493884492663606050824) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 193520556818464) (lf 6494001599448057430048) (lf 193520556818464) (lf 193520556818464)) (lf 3342667)) (node (node (lf 101715094462601) (lf 15033172020) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356162593) (lf 8191102041038283653128) (lf 35738356162593) (lf 35738356162593)) (node (lf 8523735087) (lf 118759605272624) (lf 8523735087) (lf 8523735087)) (lf 1105931)) (node (node (lf 35736342732825) (lf 13690896460) (lf 35736342732825) (lf 35736342732825)) (node (lf 7047028805) (lf 7231817308207136849932) (lf 7047028805) (lf 7047028805)) (lf 1007675) (lf 102260353220619)))) (node (node (node (node (lf 548871) (lf 136347495596043) (lf 548871) (lf 548871)) (node (lf 8265006124671624741008) (lf 139652607492186) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 42336231399437) (lf 855785093665898508) (lf 42336231399437) (lf 42336231399437)) (lf 1153061708850118846)) (node (node (lf 106507) (lf 981868287690965016) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 1144040757645852758) (lf 95119232770189) (lf 95119232770189)) (node (lf 12765696389844703002698) (lf 972865490508840982) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227943)) (node (node (lf 10403094675) (lf 1144037459110920220) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 8191020976244990836744) (lf 1531963) (lf 1531963)) (node (lf 15570862244) (lf 828759099465662500) (lf 15570862244) (lf 15570862244)) (lf 3162463)) (node (node (lf 85231410240267290920763402) (lf 981896874993221684) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7121298999747529801888) (lf 1044936277747367944) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1007735) (lf 891820490707484740) (lf 1007735) (lf 1007735)) (lf 5637373963))) (node (node (node (lf 1204363) (lf 1144037459983581280) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 1116994970223034426) (lf 11611185315) (lf 11611185315)) (node (lf 5302214727) (lf 6125012668180596998164) (lf 5302214727) (lf 5302214727)) (lf 3449251)) (node (node (lf 774698310208405636) (lf 1116987273641295900) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243499) (lf 118757591572506) (lf 4228243499) (lf 4228243499)) (node (lf 14832853197) (lf 972881983183503382) (lf 14832853197) (lf 14832853197)) (lf 3359035)) (node (node (lf 83572884127876) (lf 123156845821996) (lf 83572884127876) (lf 83572884127876)) (node (lf 855787295844221082) (lf 7305604282303086018568) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135805726941383) (lf 972874287675736102) (lf 135805726941383) (lf 135805726941383)) (lf 3482023)) (node (node (lf 18143888187405) (lf 1144040757645852724) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1044953869933412360) (lf 1613893) (lf 1613893)) (node (lf 8523817079) (lf 972885284402790462) (lf 8523817079) (lf 8523817079)) (lf 102258474123275))) (node (node (node (lf 4630683653) (lf 774702702281457688) (lf 4630683653) (lf 4630683653)) (node (lf 7046750217) (lf 119852807913544) (lf 7046750217) (lf 7046750217)) (node (lf 6510190665) (lf 972867689397911572) (lf 6510190665) (lf 6510190665)) (lf 3211535)) (node (node (lf 1302663) (lf 688156) (lf 1302663) (lf 1302663)) (node (lf 3288719405) (lf 118760007491646) (lf 3288719405) (lf 3288719405)) (node (lf 123710025195679) (lf 7305658335394219212826) (lf 123710025195679) (lf 123710025195679)) (lf 3178821)) (node (node (lf 86871620378758) (lf 1116987273641623596) (lf 86871620378758) (lf 86871620378758)) (node (lf 140200686117051) (lf 7305649318299359805448) (lf 140200686117051) (lf 140200686117051)) (node (lf 16040681643) (lf 8560181054193896308774) (lf 16040681643) (lf 16040681643)) (lf 3416479)) (node (node (lf 10805829783) (lf 123158187999296) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768226848774) (lf 8191020978444014092300) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 136905775456441) (lf 688139))) (node (node (node (lf 1122439) (lf 112160387203096) (lf 1122439) (lf 1122439)) (node (lf 12550758563) (lf 1008918473160179788) (lf 12550758563) (lf 12550758563)) (node (lf 12544308434414017740820) (lf 1044936278552674324) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3244315)) (node (node (lf 270353) (lf 112155286896668) (lf 270353) (lf 270353)) (node (lf 105564995960976) (lf 7453115184498247565320) (lf 105564995960976) (lf 105564995960976)) (node (lf 123710025179297) (lf 972874287273082912) (lf 123710025179297) (lf 123710025179297)) (lf 3260753)) (node (node (lf 119307817394325) (lf 102259413696564) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115691421881) (lf 828755799051681800) (lf 106115691421881) (lf 106115691421881)) (node (lf 16040911023) (lf 972881984928333872) (lf 16040911023) (lf 16040911023)) (lf 83571943637016)) (node (node (lf 87046200935750735069642768) (lf 136353133035596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663051) (lf 6125039685380314759180) (lf 1663051) (lf 1663051)) (lf 2105533) (lf 105557948629003)))) (node (node (node (node (lf 286739) (lf 126450683002891) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 136354877866086) (lf 2885984291) (lf 2885984291)) (node (lf 112713566560397) (lf 118759604977676) (lf 112713566560397) (lf 112713566560397)) (lf 17249067257)) (node (node (lf 1155211) (lf 981868287690981400) (lf 1155211) (lf 1155211)) (node (lf 103915460010125) (lf 666607519493423112) (lf 103915460010125) (lf 103915460010125)) (node (lf 122610379350219) (lf 972867689532129302) (lf 122610379350219) (lf 122610379350219)) (lf 3162411)) (node (node (lf 12013723795) (lf 918828887084269612) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957843482) (lf 5903633718300100444168) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 57731273252903) (lf 8781442902787499622436) (lf 57731273252903) (lf 57731273252903)) (lf 3342687)) (node (node (lf 102815008776339) (lf 126450682986548) (lf 102815008776339) (lf 102815008776339)) (node (lf 9445602264933327044768) (lf 7453367386077380771848) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1007667) (lf 909835988728627270) (lf 1007667) (lf 1007667)) (lf 123151744991243))) (node (node (node (lf 1597587) (lf 774702701744455704) (lf 1597587) (lf 1597587)) (node (lf 6912598055) (lf 918839882200711232) (lf 6912598055) (lf 6912598055)) (node (lf 7449731143) (lf 972862191839690772) (lf 7449731143) (lf 7449731143)) (lf 3178761)) (node (node (lf 918828891447050372) (lf 105557411659804) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449600047) (lf 101166210834470) (lf 7449600047) (lf 7449600047)) (node (lf 53332690034775) (lf 972886381230080022) (lf 53332690034775) (lf 53332690034775)) (lf 3522875)) (node (node (lf 10000416900) (lf 837764094328520748) (lf 10000416900) (lf 10000416900)) (node (lf 12953559227) (lf 6125039683181291503624) (lf 12953559227) (lf 12953559227)) (node (lf 1108013067185733798) (lf 891813892429758502) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3252619)) (node (node (lf 1302559) (lf 12482936890) (lf 1302559) (lf 1302559)) (node (lf 13758931139) (lf 5682263784414951669772) (lf 13758931139) (lf 13758931139)) (node (lf 8523800663) (lf 999917877283504190) (lf 8523800663) (lf 8523800663)) (lf 9060401204))) (node (node (node (lf 13221568645) (lf 10200973336) (lf 13221568645) (lf 13221568645)) (node (lf 7046832137) (lf 119852807929928) (lf 7046832137) (lf 7046832137)) (node (lf 794697) (lf 972868788909555732) (lf 794697) (lf 794697)) (lf 3326223)) (node (node (lf 1695903) (lf 15435874332) (lf 1695903) (lf 1695903)) (node (lf 4362477615) (lf 127557845344360) (lf 4362477615) (lf 4362477615)) (node (lf 140202699612319) (lf 891813891624452122) (lf 140202699612319) (lf 140202699612319)) (lf 3211591)) (node (node (lf 13745439023113) (lf 9371954890327439704108) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551866527) (lf 6272640657369000624136) (lf 140200551866527) (lf 140200551866527)) (node (lf 1654954) (lf 828759099868315690) (lf 1654954) (lf 1654954)) (lf 3539325)) (node (node (lf 12819095707) (lf 13690830920) (lf 12819095707) (lf 12819095707)) (node (lf 126457193447558) (lf 6272568601973985820684) (lf 126457193447558) (lf 126457193447558)) (lf 136904835801273) (lf 15033171979))) (node (node (node (lf 1122313) (lf 126454038577176) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 9371954907919625748556) (lf 26941055131661) (lf 26941055131661)) (node (lf 65427317907479) (lf 972885281584218132) (lf 65427317907479) (lf 65427317907479)) (lf 3375389)) (node (node (lf 11879456909) (lf 981896874993221660) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 5534689829625983565832) (lf 12550824099) (lf 12550824099)) (node (lf 1153045214564942040) (lf 118759605141536) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3424597)) (node (node (lf 101715631349897) (lf 1144016568389681204) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691389089) (lf 7231916385199915925512) (lf 106115691389089) (lf 106115691389089)) (node (lf 140203773452463) (lf 972886382974910512) (lf 140203773452463) (lf 140203773452463)) (lf 83571944112152)) (node (node (lf 87046201075363972785569808) (lf 15033172052) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12175256455500754599946) (lf 972865489837752332) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 69826438225983) (lf 105558888153099)))) (node (node (node (node (lf 1106053) (lf 139646433148939) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 9150449853951027707962) (lf 12013838499) (lf 12013838499)) (node (lf 120960038027404) (lf 8560181039900245147660) (lf 120960038027404) (lf 120960038027404)) (lf 17249018049)) (node (node (lf 1155085) (lf 9371927857734559154200) (lf 1155085) (lf 1155085)) (node (lf 846771849111306380) (lf 891787500862357512) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122610245001371) (lf 6494019608349008805910) (lf 122610245001371) (lf 122610245001371)) (lf 3391789)) (node (node (lf 7748434236364146507923) (lf 1144008871808237612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 828744803935240200) (lf 103916399648939) (lf 103916399648939)) (node (lf 108203214782563847118798918) (lf 1044936279626416164) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3514795)) (node (node (lf 837756402512576650) (lf 123151745466420) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033730115) (lf 7453376393276635529224) (lf 5033730115) (lf 5033730115)) (node (lf 2023635) (lf 1071965575314260038) (lf 2023635) (lf 2023635)) (lf 139646432673803))) (node (node (node (lf 872488965) (lf 83567715778584) (lf 872488965) (lf 872488965)) (node (lf 126455045701766) (lf 105558888316992) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040714443) (lf 7231844334202947633172) (lf 16040714443) (lf 16040714443)) (lf 3326217)) (node (node (lf 81605370723245044590002182) (lf 119852807651356) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 118759067918384) (lf 16040468655) (lf 16040468655)) (node (lf 69825498701911) (lf 6051252716781923729434) (lf 69825498701911) (lf 69825498701911)) (lf 3350935)) (node (node (lf 47830836387863) (lf 9150449846254446313516) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 7305631303900850290696) (lf 1564735) (lf 1564735)) (node (lf 7047274569) (lf 1044936279760633894) (lf 7047274569) (lf 7047274569)) (lf 3449251)) (node (node (lf 6375612447) (lf 126456320278586) (lf 6375612447) (lf 6375612447)) (node (lf 47833655337027) (lf 6272559594774731063308) (lf 47833655337027) (lf 47833655337027)) (node (lf 17114783975) (lf 8191246189211708604484) (lf 17114783975) (lf 17114783975)) (lf 139646432870411))) (node (node (node (lf 11074183301) (lf 83568521281560) (lf 11074183301) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 1008926169741606984) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5839167571) (lf 828759098391920660) (lf 5839167571) (lf 5839167571)) (lf 3227927)) (node (node (lf 1140957193) (lf 102260219002908) (lf 1140957193) (lf 1140957193)) (node (lf 532529) (lf 5903588682303826657288) (lf 532529) (lf 532529)) (node (lf 1144037465621381278) (lf 7305793443383040573466) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3490121)) (node (node (lf 1261025489527668744) (lf 13690830900) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9371810785588751483038) (lf 7231871349203642138632) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7315497005) (lf 1044953872215113770) (lf 7315497005) (lf 7315497005)) (lf 3441023)) (node (node (lf 14966841503) (lf 15033172040) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 7453160222693544607756) (lf 40136939708425) (lf 40136939708425)) (lf 1121531562716496056) (lf 864793392365174842))) (node (node (node (lf 79791760533807327459983364) (lf 864774696976515096) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11068262641749675245580) (lf 1144034160575987796) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 136904298930329) (lf 972888580119150612) (lf 136904298930329) (lf 136904298930329)) (lf 3490077)) (node (node (lf 792721505079361672) (lf 119852807913500) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1387172460461703188) (lf 6124985639985762959368) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1153045214564909216) (lf 8560181050895361425440) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3424599)) (node (node (lf 6789122479188201341064) (lf 1035933474257109044) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 141300197744801) (lf 8560081958509419560968) (lf 141300197744801) (lf 141300197744801)) (node (lf 909417) (lf 1071975470382039088) (lf 909417) (lf 909417)) (lf 3489890315)) (node (node (lf 106113677861009) (lf 14630469718) (lf 106113677861009) (lf 106113677861009)) (node (lf 13758980291) (lf 7305658327697637818380) (lf 13758980291) (lf 13758980291)) (lf 141304358953199) (lf 1144019866924613643))))) (node (node (node (node (node (lf 155653) (lf 5772050443) (lf 155653) (lf 155653)) (node (lf 1008894837821472912) (lf 123159932829786) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1679437) (lf 7305703363693911605260) (lf 1679437) (lf 1679437)) (lf 140204310388927)) (node (node (lf 83572078723204) (lf 918817892639277080) (lf 83572078723204) (lf 83572078723204)) (node (lf 103915728511147) (lf 1117012562409111638) (lf 103915728511147) (lf 103915728511147)) (node (lf 136354476007576) (lf 7010456384819777716246) (lf 136354476007576) (lf 136354476007576)) (lf 3277089)) (node (node (lf 3422740499) (lf 1035947767908483100) (lf 3422740499) (lf 3422740499)) (node (lf 16644571321) (lf 7305577260705321746440) (lf 16644571321) (lf 16644571321)) (node (lf 1900708) (lf 7305658340891777351716) (lf 1900708) (lf 1900708)) (lf 3473755)) (node (node (lf 7969822190145161560200) (lf 126450682888244) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 141300197695665) (lf 909828288926007304) (lf 141300197695665) (lf 141300197695665)) (node (lf 1657385143260479536) (lf 999903583229689918) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 4832067595))) (node (node (node (lf 1204359) (lf 1035951066443415563) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1035930175722389562) (lf 1351717) (lf 1351717)) (node (lf 647239) (lf 972859992816402452) (lf 647239) (lf 647239)) (lf 3318163)) (node (node (lf 95117487743109) (lf 918828887084204060) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228259887) (lf 101165137092630) (lf 4228259887) (lf 4228259887)) (node (lf 990912328639266970) (lf 118759605059606) (lf 990912328639266970) (lf 990912328639266970)) (lf 3473717)) (node (node (lf 46732801187861) (lf 11543412780) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 5903651732698609958920) (lf 105015911211163) (lf 105015911211163)) (node (lf 135805324288199) (lf 828755801064947750) (lf 135805324288199) (lf 135805324288199)) (lf 3309935)) (node (node (lf 18143888236565) (lf 1117012562409111604) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 8191264170624869285896) (lf 13624729795) (lf 13624729795)) (node (lf 958549) (lf 130856380727406) (lf 958549) (lf 958549)) (lf 1035922479140667403))) (node (node (node (lf 2483134469) (lf 1035911484024258584) (lf 2483134469) (lf 2483134469)) (node (lf 7046750245) (lf 112155823800392) (lf 7046750245) (lf 7046750245)) (node (lf 6510207049) (lf 6272631656766815633428) (lf 6510207049) (lf 6510207049)) (lf 3293453)) (node (node (lf 1695889) (lf 12885426204) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 14497022075) (lf 16040452263) (lf 16040452263)) (node (lf 105785658228184424664121374) (lf 7305631313796454940698) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3506497)) (node (node (lf 711652314142883974) (lf 9150503889449974857772) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11732696719620923834398) (lf 6272631650169745866760) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 8121032777) (lf 7305793449980110340134) (lf 8121032777) (lf 8121032777)) (lf 3219847)) (node (node (lf 6375596055) (lf 12885590080) (lf 6375596055) (lf 6375596055)) (node (lf 56630687948871) (lf 7305577262904345001996) (lf 56630687948871) (lf 56630687948871)) (node (lf 206716307161204) (lf 1044957173837004894) (lf 206716307161204) (lf 206716307161204)) (lf 1105992))) (node (node (node (lf 188423) (lf 1143997876691959832) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 1144037459110920264) (lf 11611234467) (lf 11611234467)) (node (lf 119860928987282) (lf 891813891221798932) (lf 119860928987282) (lf 119860928987282)) (lf 3522841)) (node (node (lf 3288473609) (lf 981890277923356700) (lf 3288473609) (lf 3288473609)) (node (lf 105564995961004) (lf 828739306377019400) (lf 105564995961004) (lf 105564995961004)) (node (lf 123710025212121) (lf 828753601639006240) (lf 123710025212121) (lf 123710025212121)) (lf 3178833)) (node (node (lf 119307280507017) (lf 15435874356) (lf 119307280507017) (lf 119307280507017)) (node (lf 175926223028272) (lf 8560036922513145774088) (lf 175926223028272) (lf 175926223028272)) (node (lf 13503584176538181550126) (lf 1044936280431722544) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 112159246352395)) (node (node (lf 53328528777241) (lf 13690912844) (lf 53328528777241) (lf 53328528777241)) (node (lf 4899512329) (lf 7305604284502109274124) (lf 4899512329) (lf 4899512329)) (lf 1007725) (lf 1035930175722176523)))) (node (node (node (node (lf 155659) (lf 139646433132555) (lf 155659) (lf 155659)) (node (lf 1008911880453030032) (lf 126458870415456) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5167947789) (lf 882806691430170636) (lf 5167947789) (lf 5167947789)) (lf 1153061708849987774)) (node (node (lf 221195) (lf 1035911484024717336) (lf 221195) (lf 221195)) (node (lf 103915728511141) (lf 8486511200076538052698) (lf 103915728511141) (lf 103915728511141)) (node (lf 12765696389844703002650) (lf 8560009908611962896406) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260711)) (node (node (lf 12013707411) (lf 11543150636) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 8559955857719852957704) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 7305703376888051138596) (lf 1892455) (lf 1892455)) (lf 3244383)) (node (node (lf 85232590831888008332066826) (lf 1117004865827602484) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602264933595545776) (lf 7305766411889671651336) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 974931) (lf 909834889216999492) (lf 974931) (lf 974931)) (lf 9060401180))) (node (node (node (lf 1335435) (lf 1117019159478976523) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 9150566947541339553850) (lf 11611185285) (lf 11611185285)) (node (lf 6375989323) (lf 828747003763834900) (lf 6375989323) (lf 6375989323)) (lf 3482023)) (node (node (lf 918813498284261508) (lf 1144008871808172060) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449468971) (lf 101165808181280) (lf 7449468971) (lf 7449468971)) (node (lf 15101305037) (lf 7305793441184017317910) (lf 15101305037) (lf 15101305037)) (lf 3391803)) (node (node (lf 83572884127876) (lf 126455380754476) (lf 83572884127876) (lf 83572884127876)) (node (lf 855787295844155546) (lf 7453178234893030866952) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 131407143297191) (lf 8560081975002093977638) (lf 131407143297191) (lf 131407143297191)) (lf 3506545)) (node (node (lf 1279039888305635348) (lf 105565599039546) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 46734412161093) (lf 1071975467697684488) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121147495) (lf 972886383914434622) (lf 8121147495) (lf 8121147495)) (lf 105557411659787))) (node (node (node (lf 9463472261) (lf 774702704428941336) (lf 9463472261) (lf 9463472261)) (node (lf 3288637449) (lf 123151745450056) (lf 3288637449) (lf 3288637449)) (node (lf 630857) (lf 6494001592850987663380) (lf 630857) (lf 630857)) (lf 3244303)) (node (node (lf 1433735) (lf 704540) (lf 1433735) (lf 1433735)) (node (lf 35737416622125) (lf 118760544362566) (lf 35737416622125) (lf 35737416622125)) (node (lf 140202833862863) (lf 828759098794573850) (lf 140202833862863) (lf 140202833862863)) (lf 3195205)) (node (node (lf 86871553228934) (lf 1144008871808499756) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200686117039) (lf 972867688592605192) (lf 140200686117039) (lf 140200686117039)) (node (lf 1949898) (lf 999917875672891430) (lf 1949898) (lf 1949898)) (lf 3441021)) (node (node (lf 12819112095) (lf 126456722931776) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768159698950) (lf 8559955859918876213260) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 136905775325369) (lf 704523))) (node (node (node (lf 1237127) (lf 10201235480) (lf 1237127) (lf 1237127)) (node (lf 6862972516324592599178) (lf 1117004865827684428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1531287650685190164) (lf 1071957876316946452) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3277083)) (node (node (lf 401425) (lf 119852807815196) (lf 401425) (lf 401425)) (node (lf 105564995944592) (lf 972854494452875272) (lf 105564995944592) (lf 105564995944592)) (node (lf 141302345490593) (lf 8560081971703559094304) (lf 141302345490593) (lf 141302345490593)) (lf 3342673)) (node (node (lf 101715094446217) (lf 102260219002932) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691421873) (lf 7231889363602151653384) (lf 106115691421873) (lf 106115691421873)) (node (lf 17114718415) (lf 7305793455477668479024) (lf 17114718415) (lf 17114718415)) (lf 83571943833624)) (node (node (lf 87046201075363972919820312) (lf 139651667968076) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 99739700883462732043010058) (lf 828750301761896460) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1810621) (lf 918839882200645643)))) (node (node (node (node (lf 548883) (lf 136348502523990) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 139653412798566) (lf 2886000675) (lf 2886000675)) (node (lf 121509793800333) (lf 1044936278015803404) (lf 121509793800333) (lf 121509793800333)) (lf 17249067233)) (node (node (lf 1269899) (lf 1008889885857857560) (lf 1269899) (lf 1269899)) (node (lf 846773498580123812) (lf 666607519896076296) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 122610379350171) (lf 828753600967917590) (lf 122610379350171) (lf 122610379350171)) (lf 3195179)) (node (node (lf 14161207443) (lf 94563637559340) (lf 14161207443) (lf 14161207443)) (node (lf 11585104749883086422042) (lf 6051207670890045292552) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 56631493189671) (lf 855785095276511268) (lf 56631493189671) (lf 56631493189671)) (lf 3408225)) (node (node (lf 120407194820755) (lf 136347495596084) (lf 120407194820755) (lf 120407194820755)) (node (lf 9445602263833815416992) (lf 972885280778911752) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 811059) (lf 118760544862278) (lf 811059) (lf 811059)) (lf 126450682527755))) (node (node (node (lf 1597603) (lf 10200776728) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 105558754000960) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449862223) (lf 6051252713483388846100) (lf 7449862223) (lf 7449862223)) (lf 3211529)) (node (node (lf 253969) (lf 4832264220) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 118758396878886) (lf 11879702699) (lf 11879702699)) (node (lf 53332690034767) (lf 8560181045397803286550) (lf 53332690034767) (lf 53332690034767)) (lf 3244351)) (node (node (lf 10201768068) (lf 9150422824656682041388) (lf 10201768068) (lf 10201768068)) (node (lf 12685107373) (lf 6493974564656153624584) (lf 12685107373) (lf 12685107373)) (node (lf 1108016365720617126) (lf 909828290939273254) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375481)) (node (node (lf 2214846491) (lf 12482953274) (lf 2214846491) (lf 2214846491)) (node (lf 13758931077) (lf 5903624713299868942348) (lf 13758931077) (lf 13758931077)) (node (lf 7986798679) (lf 1044953873557291070) (lf 7986798679) (lf 7986798679)) (lf 5771788299))) (node (node (node (lf 10000375941) (lf 837753097467363352) (lf 10000375941) (lf 10000375941)) (node (lf 1333122667527831560) (lf 123151745466440) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 598033) (lf 8560036929110215540756) (lf 598033) (lf 598033)) (lf 3195157)) (node (node (lf 1695919) (lf 16643981340) (lf 1695919) (lf 1695919)) (node (lf 4362477613) (lf 5460866824533992112136) (lf 4362477613) (lf 4362477613)) (node (lf 1144037465621479630) (lf 118759605092378) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3227975)) (node (node (lf 18143619768329) (lf 12482723892) (lf 18143619768329) (lf 18143619768329)) (node (lf 864796144299262110) (lf 6494001586253917896712) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15973564586) (lf 7305703380186586021930) (lf 15973564586) (lf 15973564586)) (lf 3359103)) (node (node (lf 14966579355) (lf 688200) (lf 14966579355) (lf 14966579355)) (node (lf 126457663250566) (lf 6493929530858903093260) (lf 126457663250566) (lf 126457663250566)) (lf 1153058410315186392) (lf 16644137080))) (node (node (node (lf 1677795333) (lf 136349643374616) (lf 1677795333) (lf 1677795333)) (node (lf 24741897609229) (lf 9372062994310682837068) (lf 24741897609229) (lf 24741897609229)) (node (lf 65426780905495) (lf 8560172037099036901396) (lf 65426780905495) (lf 65426780905495)) (lf 3391773)) (node (node (lf 10805715081) (lf 1117004865827602460) (lf 10805715081) (lf 10805715081)) (node (lf 12550824083) (lf 5682263782215928414216) (lf 12550824083) (lf 12550824083)) (node (lf 1013431976714764448) (lf 1044936279357980704) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490133)) (node (node (lf 119307817394313) (lf 105557948629044) (lf 119307817394313) (lf 119307817394313)) (node (lf 141300197744825) (lf 7305703361494888349704) (lf 141300197744825) (lf 141300197744825)) (node (lf 1144045712428351662) (lf 8560181059691454447664) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1008889888475185176)) (node (node (lf 106113677910169) (lf 15435874388) (lf 106113677910169) (lf 106113677910169)) (node (lf 120410416455883) (lf 7305649320498383061004) (lf 120410416455883) (lf 120410416455883)) (lf 14093884496544902529118) (lf 1008911876090232843)))) (node (node (node (node (lf 1138821) (lf 1008926172358901850) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 918836584202731578) (lf 11476983971) (lf 11476983971)) (node (lf 990904631520952460) (lf 972888579582279692) (lf 990904631520952460) (lf 990904631520952460)) (lf 17248821441)) (node (node (lf 80999653353768227677749252) (lf 9371954879332323426328) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846773498580074636) (lf 891787501265010696) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410684874907) (lf 7305703369191469744150) (lf 120410684874907) (lf 120410684874907)) (lf 3457325)) (node (node (lf 1220629) (lf 102266124582956) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 7231799291609604079624) (lf 103916399648923) (lf 103916399648923)) (node (lf 108203214782563847118798886) (lf 972886382169604132) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539297)) (node (node (lf 981871590588432522) (lf 126450683002932) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033746499) (lf 972886380290555912) (lf 5033746499) (lf 5033746499)) (node (lf 2023603) (lf 118760813297738) (lf 2023603) (lf 2023603)) (lf 94561490010123))) (node (node (node (lf 1409359877) (lf 918817891967795224) (lf 1409359877) (lf 1409359877)) (node (lf 126455515504774) (lf 981890277923520576) (lf 126455515504774) (lf 126455515504774)) (node (lf 14966972615) (lf 7305631310497920057364) (lf 14966972615) (lf 14966972615)) (lf 3178765)) (node (node (lf 1187979) (lf 126450682724380) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 118759067967536) (lf 11745452199) (lf 11745452199)) (node (lf 53332690001951) (lf 6125039693076896153626) (lf 53332690001951) (lf 53332690001951)) (lf 3375425)) (node (node (lf 10256524826167014998022) (lf 918828887084433452) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356244527) (lf 972865489569316872) (lf 35738356244527) (lf 35738356244527)) (node (lf 860263) (lf 1071957877524906022) (lf 860263) (lf 860263)) (lf 3473785)) (node (node (lf 2080595991) (lf 136351925076026) (lf 2080595991) (lf 2080595991)) (node (lf 47834058006599) (lf 6493920523659648335884) (lf 47834058006599) (lf 47834058006599)) (node (lf 139654621749478) (lf 8560181070686570725444) (lf 139654621749478) (lf 139654621749478)) (lf 12482723851))) (node (node (node (lf 13221666949) (lf 83568655499288) (lf 13221666949) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 1035947767908483144) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107603027) (lf 972874286467776532) (lf 6107603027) (lf 6107603027)) (lf 3277079)) (node (node (lf 2214731789) (lf 1144016568389681180) (lf 2214731789) (lf 2214731789)) (node (lf 401425) (lf 6051162634893771505672) (lf 401425) (lf 401425)) (node (lf 1144036915530023070) (lf 999917874867585050) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3162443)) (node (node (lf 88520954929289) (lf 688180) (lf 88520954929289) (lf 88520954929289)) (node (lf 1144019871287591070) (lf 7305658325498614562824) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1957999) (lf 855785096081817648) (lf 1957999) (lf 1957999)) (lf 3506559)) (node (node (lf 8191210140627843104918) (lf 15435874376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7047028807) (lf 6051225687487578062860) (lf 7047028807) (lf 7047028807)) (lf 1153058409375531192) (lf 918836583665713163))) (node (node (node (lf 84122371432581) (lf 918817891968155672) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068532859376786292772) (lf 1117015860944044116) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16644833497) (lf 999917874464931860) (lf 16644833497) (lf 16644833497)) (lf 3522845)) (node (node (lf 1204243) (lf 126450682986524) (lf 1204243) (lf 1204243)) (node (lf 11363716796102272647188) (lf 6493920521460625080328) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1153045214430691488) (lf 999917875270238240) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3490135)) (node (node (lf 7969714099905612644488) (lf 112155286896692) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115557171377) (lf 8781442887394336833544) (lf 106115557171377) (lf 106115557171377)) (node (lf 909361) (lf 8781695110963702595632) (lf 909361) (lf 909361)) (lf 229383)) (node (node (lf 123705863905425) (lf 15033172054) (lf 123705863905425) (lf 123705863905425)) (node (lf 14698520779) (lf 8560036924712169029644) (lf 14698520779) (lf 14698520779)) (lf 141304358953183) (lf 5637734411))))) (node (node (node (node (node (lf 286725) (lf 126450682986507) (lf 286725) (lf 286725)) (node (lf 1008911880453079192) (lf 126458467762266) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5167996997) (lf 972874285930905612) (lf 5167996997) (lf 5167996997)) (lf 140203773386943)) (node (node (lf 83572548509830) (lf 8265060162915189489688) (lf 83572548509830) (lf 83572548509830)) (node (lf 97318390292621) (lf 1035951066443415638) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794139) (lf 828750302432985110) (lf 1794139) (lf 1794139)) (lf 3326241)) (node (node (lf 5570224147) (lf 1117012562409111580) (lf 5570224147) (lf 5570224147)) (node (lf 136352328261784) (lf 7453151213295266594824) (lf 136352328261784) (lf 136352328261784)) (node (lf 15570862244) (lf 972868789983297572) (lf 15570862244) (lf 15570862244)) (lf 3490139)) (node (node (lf 1269787) (lf 136347495497780) (lf 1269787) (lf 1269787)) (node (lf 141300197695649) (lf 118759604944904) (lf 141300197695649) (lf 141300197695649)) (node (lf 958547) (lf 1044939579503476798) (lf 958547) (lf 958547)) (lf 112155286536203))) (node (node (node (lf 1335431) (lf 1117015861950873696) (lf 1335431) (lf 1335431)) (node (lf 3557138469) (lf 1116994970223018042) (lf 3557138469) (lf 3557138469)) (node (lf 778319) (lf 8559964871516177481748) (lf 778319) (lf 778319)) (lf 3326211)) (node (node (lf 112711552868493) (lf 94563637493788) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 118757323137046) (lf 7449485359) (lf 7449485359)) (node (lf 999919527894007962) (lf 999900282413105174) (lf 999919527894007962) (lf 999919527894007962)) (lf 3506485)) (node (node (lf 83417800140907063963435012) (lf 11543429164) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816351084699) (lf 6125012661583527231496) (lf 102816351084699) (lf 102816351084699)) (node (lf 135805324288167) (lf 828759099599880230) (lf 135805324288167) (lf 135805324288167)) (lf 3408241)) (node (node (lf 18143888236557) (lf 1144034160575987764) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 8560199052099731406856) (lf 14161600707) (lf 14161600707)) (node (lf 958517) (lf 1044957171689521246) (lf 958517) (lf 958517)) (lf 1116987274648551468))) (node (node (node (lf 4630618117) (lf 1116976278524887064) (lf 4630618117) (lf 4630618117)) (node (lf 3288653833) (lf 1035940071326974024) (lf 3288653833) (lf 3288653833)) (node (lf 647241) (lf 6493992585651732906004) (lf 647241) (lf 647241)) (lf 3326221)) (node (node (lf 1433739) (lf 589852) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 122058139721822) (lf 16040583343) (lf 16040583343)) (node (lf 105785658228184424395685918) (lf 972865490777276442) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3522881)) (node (node (lf 711652314142883974) (lf 981879282807242796) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115691405487) (lf 6493992579054663139336) (lf 106115691405487) (lf 106115691405487)) (node (lf 16712016103) (lf 972885282792177702) (lf 16712016103) (lf 16712016103)) (lf 3375485)) (node (node (lf 6375858207) (lf 12885606464) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 7453151215494289850380) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 206716307144808) (lf 1071984269159415912) (lf 206716307144808) (lf 206716307144808)) (lf 589835))) (node (node (node (lf 319495) (lf 102264782405656) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 1117004865827668044) (lf 12550774955) (lf 12550774955)) (node (lf 1531287650685304900) (lf 118759605043220) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3162395)) (node (node (lf 139273) (lf 1008911876090232860) (lf 139273) (lf 139273)) (node (lf 97318457409680) (lf 7231754255613330292744) (lf 97318457409680) (lf 97318457409680)) (node (lf 123710025212065) (lf 7305658338692754096160) (lf 123710025212065) (lf 123710025212065)) (lf 3211601)) (node (node (lf 119309428007063) (lf 16643981364) (lf 119309428007063) (lf 119309428007063)) (node (lf 175926223028256) (lf 8781397851398063046664) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114718439) (lf 1071957878195994672) (lf 17114718439) (lf 17114718439)) (lf 9060401163)) (node (node (lf 53330676293661) (lf 119860458373196) (lf 53330676293661) (lf 53330676293661)) (node (lf 7047028745) (lf 972862191302819852) (lf 7047028745) (lf 7047028745)) (lf 208915397509228) (lf 1116994970222805003)))) (node (node (node (node (lf 286731) (lf 123154362794070) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 136354475212896) (lf 1335331) (lf 1335331)) (node (lf 7315496973) (lf 891813890684928012) (lf 7315496973) (lf 7315496973)) (lf 1153061708313116862)) (node (node (lf 352267) (lf 1116976278525345816) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 9371981937213971415130) (lf 97318390243469) (lf 97318390243469)) (node (lf 12765696389844702937114) (lf 6272631657866327261206) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3309863)) (node (node (lf 14161191059) (lf 864785690750517292) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909034) (lf 8781316786604770230280) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 61029942616135) (lf 972874287541518372) (lf 61029942616135) (lf 61029942616135)) (lf 3277151)) (node (node (lf 85232590957989897477251082) (lf 1144026463994478644) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9445602264933595545760) (lf 972881982243979272) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 974899) (lf 118760410644548) (lf 974899) (lf 974899)) (lf 5771591691))) (node (node (node (lf 1597579) (lf 1144040757645852683) (lf 1597579) (lf 1597579)) (node (lf 94569074278532) (lf 9371927876426256826426) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731147) (lf 7231817312605183361044) (lf 7449731147) (lf 7449731147)) (lf 3514795)) (node (node (lf 7527046280383705464964) (lf 426012) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 118758262661156) (lf 4228243495) (lf 4228243495)) (node (lf 123160135155916) (lf 7453367393773962166294) (lf 123160135155916) (lf 123160135155916)) (lf 3440955)) (node (node (lf 10201768082) (lf 136350985551916) (lf 10201768082) (lf 10201768082)) (node (lf 846779546229620890) (lf 972862191034384392) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1108016365787996358) (lf 855785095410728998) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3359091)) (node (node (lf 1279039888305635340) (lf 12482838586) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 97926090784102505085681668) (lf 8781695088973470040072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121147479) (lf 8560181067388035842110) (lf 8121147479) (lf 8121147479)) (lf 4832264203))) (node (node (node (lf 10000343173) (lf 774702704563159064) (lf 10000343173) (lf 10000343173)) (node (lf 7046832165) (lf 126450682986568) (lf 7046832165) (lf 7046832165)) (node (lf 794701) (lf 828753600833699860) (lf 794701) (lf 794701)) (lf 3260687)) (node (node (lf 1695879) (lf 14630469660) (lf 1695879) (lf 1695879)) (node (lf 4362477615) (lf 118760812798026) (lf 4362477615) (lf 4362477615)) (node (lf 140202833862815) (lf 7305703371390492999706) (lf 140202833862815) (lf 140202833862815)) (lf 3227973)) (node (node (lf 1253401) (lf 1116987273641639980) (lf 1253401) (lf 1253401)) (node (lf 140200686117023) (lf 8560027915313891016712) (lf 140200686117023) (lf 140200686117023)) (node (lf 1949866) (lf 1044953871946678310) (lf 1949866) (lf 1949866)) (lf 3473789)) (node (node (lf 14966595743) (lf 136352327729216) (lf 14966595743) (lf 14966595743)) (node (lf 113263053914246) (lf 8781316788803793485836) (lf 113263053914246) (lf 113263053914246)) (lf 141303956185305) (lf 14630469643))) (node (node (node (lf 1368199) (lf 10201251864) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 9150566957436944203852) (lf 1417261) (lf 1417261)) (node (lf 47834326425623) (lf 7305793440084505690132) (lf 47834326425623) (lf 47834326425623)) (lf 3293467)) (node (node (lf 9731940489) (lf 123151745351708) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 8190984947447971807240) (lf 1466419) (lf 1466419)) (node (lf 123709890961569) (lf 882806692772347936) (lf 123709890961569) (lf 123709890961569)) (lf 3375445)) (node (node (lf 119307280490633) (lf 981886979388424244) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115691421857) (lf 7305676339897124077576) (lf 106115691421857) (lf 106115691421857)) (node (lf 17114718383) (lf 972885283463266352) (lf 17114718383) (lf 17114718383)) (lf 918817895927611416)) (node (node (lf 87046201075363972919820304) (lf 704596) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12175202411205714526218) (lf 7231844329804901122060) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 17181671612) (lf 105562176651328)))) (node (node (node (node (lf 548899) (lf 136347495612427) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 139654620758136) (lf 11208532131) (lf 11208532131)) (node (lf 120960038027460) (lf 7305793435686459179020) (lf 120960038027460) (lf 120960038027460)) (lf 17249067201)) (node (node (lf 1400971) (lf 1143997876692238360) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 675614718748180488) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610245066955) (lf 7305658333195195957270) (lf 122610245066955) (lf 122610245066955)) (lf 3244331)) (node (node (lf 12013756563) (lf 94563771777068) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559979) (lf 6124994647185017716744) (lf 105016045559979) (lf 105016045559979)) (node (lf 61029808136231) (lf 891813892295540772) (lf 61029808136231) (lf 61029808136231)) (lf 3440993)) (node (node (lf 120409073901723) (lf 139646433132596) (lf 120409073901723) (lf 120409073901723)) (node (lf 1597507) (lf 8191237149027105013768) (lf 1597507) (lf 1597507)) (node (lf 679987) (lf 999907981276201030) (lf 679987) (lf 679987)) (lf 136348502523932))) (node (node (node (lf 7158066364012550996100) (lf 837753097467166744) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95668720124038) (lf 8043699256020504772672) (lf 95668720124038) (lf 95668720124038)) (node (lf 13893198023) (lf 6125039689778361270292) (lf 13893198023) (lf 13893198023)) (lf 3227913)) (node (node (lf 385055) (lf 112155286732828) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 118758665314346) (lf 11879702695) (lf 11879702695)) (node (lf 69825498701915) (lf 999917874599149590) (lf 69825498701915) (lf 69825498701915)) (lf 3277119)) (node (node (lf 1237015) (lf 864785692092792876) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 828750301493461000) (lf 12953559213) (lf 12953559213)) (node (lf 1908841) (lf 118759605190694) (lf 1908841) (lf 1908841)) (lf 3408249)) (node (node (lf 2214846487) (lf 119859250413626) (lf 2214846487) (lf 2214846487)) (node (lf 112163408068740) (lf 6051198665889813790732) (lf 112163408068740) (lf 112163408068740)) (node (lf 17114800375) (lf 8781695118660283990078) (lf 17114800375) (lf 17114800375)) (lf 126450682724363))) (node (node (node (lf 11074117765) (lf 83567715975192) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 136347495612488) (lf 1400875) (lf 1400875)) (node (lf 12396644405983100600336) (lf 6494019607249497178132) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3162391)) (node (node (lf 7600842271574581133446) (lf 17046683676) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 401453) (lf 5534653800828964536328) (lf 401453) (lf 401453)) (node (lf 1008928926708908190) (lf 999900282681540634) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260743)) (node (node (lf 18143619751945) (lf 12885426228) (lf 18143619751945) (lf 18143619751945)) (node (lf 1144019871287689390) (lf 828753600028393480) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 893005) (lf 972874287944171562) (lf 893005) (lf 893005)) (lf 3383707)) (node (node (lf 12819095703) (lf 704584) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 7231799293808627335180) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1153058410315186360) (lf 17046790270))) (node (node (node (lf 1677860873) (lf 837753099212242968) (lf 1677860873) (lf 1677860873)) (node (lf 26941055082509) (lf 136347495612500) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856248672326) (lf 972886381095862292) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3440925)) (node (node (lf 11879456905) (lf 1144026463994478620) (lf 11879456905) (lf 11879456905)) (node (lf 102266595197074) (lf 5903624711100845686792) (lf 102266595197074) (lf 102266595197074)) (node (lf 9445746397716005191840) (lf 7305793446681575456800) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3539285)) (node (node (lf 119309428072601) (lf 918839882200645684) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115691323553) (lf 7453277314084833198088) (lf 106115691323553) (lf 106115691323553)) (node (lf 909421) (lf 999917876343980080) (lf 909421) (lf 909421)) (lf 94560953008139)) (node (node (lf 123705863954585) (lf 16643981396) (lf 123705863954585) (lf 123705863954585)) (node (lf 13893214411) (lf 6494001588452941152268) (lf 13893214411) (lf 13893214411)) (lf 14093884496544902529086) (lf 1035933474257109003)))) (node (node (node (node (lf 1204357) (lf 1035947767908483083) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 9150503897146556252218) (lf 12013854883) (lf 12013854883)) (node (lf 120960037978252) (lf 1044953870201847820) (lf 120960037978252) (lf 120960037978252)) (lf 3162371)) (node (node (lf 81000833945388945089052676) (lf 94561490010140) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 118756652048396) (lf 1433647) (lf 1433647)) (node (lf 999920078253867210) (lf 972874286601994262) (lf 999920078253867210) (lf 999920078253867210)) (lf 3375413)) (node (node (lf 29139004497941) (lf 105564659515436) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399583387) (lf 7305586267904576503816) (lf 103916399583387) (lf 103916399583387)) (node (lf 135805726957799) (lf 999917875538673700) (lf 135805726957799) (lf 135805726957799)) (lf 3359079)) (node (node (lf 981886983952621706) (lf 139646433148980) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 13356277955) (lf 8191246156226359771144) (lf 13356277955) (lf 13356277955)) (node (lf 1728691) (lf 1044946176573243466) (lf 1728691) (lf 1728691)) (lf 11543085067))) (node (node (node (lf 2483101701) (lf 83568521084952) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 1116998268757901376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714439) (lf 972865490374623252) (lf 16040714439) (lf 16040714439)) (lf 3195149)) (node (node (lf 1187975) (lf 136347495333916) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 1044931878425788464) (lf 12819226795) (lf 12819226795)) (node (lf 69825364451415) (lf 828750302701420570) (lf 69825364451415) (lf 69825364451415)) (lf 3408193)) (node (node (lf 84023517438318590189256710) (lf 94563637723180) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823350956091) (lf 8191075019440519381000) (lf 69823350956091) (lf 69823350956091)) (node (lf 8121032777) (lf 7305766428382346068006) (lf 8121032777) (lf 8121032777)) (lf 3506553)) (node (node (lf 4228112411) (lf 139650460008506) (lf 4228112411) (lf 4228112411)) (node (lf 56630151028807) (lf 828743704692031500) (lf 56630151028807) (lf 56630151028807)) (node (lf 2039929) (lf 1044953873959944260) (lf 2039929) (lf 2039929)) (lf 12885426187))) (node (node (node (lf 13221798021) (lf 981868287690702872) (lf 13221798021) (lf 13221798021)) (node (lf 102816082665643) (lf 1117012562409111624) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107619411) (lf 8560081965106489327636) (lf 6107619411) (lf 6107619411)) (lf 3326231)) (node (node (lf 3288473613) (lf 105557948629020) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 6124949611188743929864) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843297) (lf 1044953871141371930) (lf 1843297) (lf 1843297)) (lf 3195211)) (node (node (lf 101715631349911) (lf 704564) (lf 101715631349911) (lf 101715631349911)) (node (lf 1144019321196232862) (lf 7453232278088559411208) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 8523735143) (lf 882806693846089776) (lf 8523735143) (lf 8523735143)) (lf 3539327)) (node (node (lf 1318945) (lf 16643981384) (lf 1318945) (lf 1318945)) (node (lf 4899528713) (lf 6125012663782550487052) (lf 4899528713) (lf 4899528713)) (lf 1040507) (lf 918836587893719098))) (node (node (node (lf 684626317392527492) (lf 83568521445400) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532859376786292748) (lf 1144040757645852756) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15034163352) (lf 1044953870738718740) (lf 15034163352) (lf 15034163352)) (lf 3178785)) (node (node (lf 1543675923) (lf 136347495596060) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461588500) (lf 828743704423596040) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6913024035) (lf 1044953871544025120) (lf 6913024035) (lf 6913024035)) (lf 3359067)) (node (node (lf 7969822190145161576596) (lf 5637734452) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115557171361) (lf 855785093397463048) (lf 106115557171361) (lf 106115557171361)) (node (lf 893033) (lf 882809992917844030) (lf 893033) (lf 893033)) (lf 229387)) (node (node (lf 123708011454617) (lf 15435874390) (lf 123708011454617) (lf 123708011454617)) (node (lf 14698537163) (lf 828755799320117260) (lf 14698537163) (lf 14698537163)) (lf 141304358887647) (lf 126450682888203))))))
set_option maxRecDepth 524288 in
private def p27627 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9b26f0c0971bc10536036814c810f01ac04340ad812602b2055c093015502c604980b0828f01b40a34dcf812a373a0cec0950339066e04a819a834302540d043d380e20f4a1eac07107a938161d28e04810701440414f2380a6020211fc06f047d3c8630a85ee828b01b40e5815f02893a660a78e989e3f023408081a503153c76352869d8e561a7278dc1cb029701b40a54f198c3a376a78bc61d066e376a78ac05502693c4e0e784eb04093c46275820687af01c41eb4f0f89d6073c26d4f0d866a0cb235cc7110d710e4e2f485ed07190e2e1c985eb07151b8e35d86e29e1701447104f098c7a199e3a186669e0f397411a423780de00c411b4f0581fe054409e4f0381e60baa72ac06f1ca93c0610b82c51cc93bfe0e580d68d2b030406284dc8c9f1a5412e40bb8c9e02ea77ec0511be939d673a80a09df70aec1754ef986c607a277bc08f1cf93bd636886328c53018c04886291db53abe75781f09de70e741f946df8e8a1b7a778c097056a035a777c0f9040939ae05d8e6b027d3bb603782b701ad3bae1f284569dc706fc0468ee29dd30314773c0d505cd3b961b188de9dc7040c73e423d80de08f2770c03b01413b7e06282ea9db7108c031839d1db53b760318edb87be0f22329c65301753b660b5847e9daf018c0aa813e9dab0304769c0d105cd3b4631b86e89d9f034406582368c93192405d4ecd873e0eda765c17102553b261b082ea8d6f1c8c35b468d81761a340f84ec784de0b8a762c65b0cd5398600c80bb1cc2188234cc7110d313b0e0848ec180da07640a3496d8242047c4b646cf8e661b3a0a4c06d02911b6635d86d89d7f0dc41754e759cea02ea75ec0570516195610c822e8c97192c05d4127807a018c07181a500f619540934ebb80c6036c04e807b1d7318dc3204259861a096275bc45f0966123274bc06f1d2d3ab60688eac9d6b023c12c4e938b463a4a759c2d506d13ac619f83648d5b1d2c3564eaf8cb61a0a756c0c105d53a7e0798e9e9d5703e41754ea98dda1aec3234ea780b604c2322c6990e221912752c0f3051e0b8a751c2b705d539e604980f3051e39e2750c7390d813a7e14782e69d3b0adc11b45c38b863a6e2f387370e961d22348c72b0d213a660368109029118be31786f49d2f0adc72a4e958e2e138a749c5ab0b851c063a587009d230b6c1b247398e761ce2328c65101753a3e37e871b0eb91bc63a586f09c87169c17882fa8d57390c35545f98b6612ec2fc4e8d85e20be232ac6550e8a18d2745c1d306bd39ce0778e729d13096c34ac0bb1cc21a52349c7430d253a1e02880849d0b034c741c0d506bd3a0610a851704691a2e399868a9cff1a0c31bc7330c6d39f603280bb1cd6050a73dc7570d55392e2d382f91c96170a31fc7450c7d39e602b80aa8d131a2473bc7450d2939d632487430c7939ce049804d015518a636c80bb0c52194a326c64d01751b5639986d49ce307341af4e6f80a237ba736ce6b017539a673480ba8cb71ccc32d4e6b8cb61ccc3264e698c9e383c09e46578e86195a733c2c31ccb01bc11b466d8e4619b2731c1bd027901fe035807e8cd31d1433446d18e861b42730c7450c95396e33f81ea8d1b396c33f419f812a067a32ec65d0e461a3272fc6570e8618ca347c7450ca91896312868e9cbb1a3c05d86250ca1068e04a81110345396e3a186489cb30304061835e9caf01bc1618e55842e08da394c5850c5b18b43944e538b5617dc728cdd50b81393e038839f07a51d560118035045d18c62fb87550c621d1e3a385e69baf02540d143598b56375a1abc35901a20d5a704ce090d55393610f85a08c5f18bc39f4e4b8e6e1a863a586a08c571ce431586c106c939262d2845b08d1391e2da83c108ed391670380369c8718c435e4e4185b6378a38ac6f10e961c5271fc5df0bf138263ab869e8d470bec2f38e090d4517162d185c49c7b12ac2f74e3b8cee1bce39d86f28dff1bfc3ab86729c7316dc30546638c5e198a71bc7070e361ac271ac7570dfd1cc62cc87030e761cc237cc7570df138ce39d86a29c630afc1364e2f89560ff420b47178e721cec38b4e2d8c26175a715c5a508b6119a714c01f00660eda713c21b04320cba712c219051209b2711c34b0655388603580f700fd021603580849c3f04340954de7874a379a70ec3dd1739386e30c85dc9c330cd41974e178182031426b4e158c2e384e19b85ee9c2303140698204879f01c41e74e0f8e4619721e8c3d11c1b14942d04e0b83b20532704c73b0e99381e10d85a09c0b01c421b83ce9c0716dc26a4e0182d204aa6ffc5d302ee12126fec44101ad37ee256841a9bf3073c26b4df7806604ca6fac0f500d605cc03f408181ea01ac0ba80808e171d0c3854df3895a107a106c0bf01960822103c20d0182081a6f8c5b70bb1020e03580f7010537be03580829bdb03e41c182ea9bd7115c36887430dc937a615d85749bcf026421b84029bcb073c10182050c3a139c2f744d980e20e7c1e844d589b2034c26a4de38bce0d943a4874b0d7d378610e826c9bbf09f46eec5e70d3a1cac3a74ddb895a17ba6ecc5a30b56177c29985350a6e15746ebc5c30bee375639a8dd38eae1d526e8c5a30b5e17126e7c119033937362d185c50b1e0be211fc21d057a08fa6e5c2d90ab209f22e0c5a30b813726226845314e1) (q (ReplayFast.packedGroup 6 0x3f46045808f05ae09fa7e7c3350bdd3f3616c827e9f870a044128315091e207c7d8cfb11f8620023dbc6b10f6e1e5433d8fc9824a06c27e2c5410b8216bc4094fc3889a1ffa7d8c281104a13247d88fc187fa127a7d8c3fd0502209426484a30b3618340e985ef06320462247c08d01223f0a18ac08d012212a47d84281811a02441408315091e1ac43838fc0891f1e5418a8281011a024424787f71f6e19cc71a8fc18aae20042558fb19f86207a3f2c33b06cd123e18a82811f6202340488fc50c1a12c47e086731c6a123c40f84ab0fc93f06046808b03621edc09288068fcb155c40043159f821f943ca808d011e3f243d28e150f6e1fdc1788fb7062a3f2e73d86729f9315641404fc1850217bc19a85868e8f099c2a745878ab21e92140c5870e8e1fdc7e087e5050217ba33cc5e70b161712140c08b011e3ed419a86790f4a1edc34e822705013f067e085e3011a023c7e54747811a023c7e487e50bc61edc2d387469f971edc3a3c74705e239ec18a4fc98b0e3f1e19985ee9f8b0234047833b06260d2c3f24fc39f4e201a2c4c2670651161e3ca85890fee02340488fb70ce619f471a8fc5103e178424885870bcd16267d885890fca0d2c30684b11f8e023404885e1091e1c1c7e0874c8b13178c7d8808d0122023c7e18313062a0cec2c4860d0e8e12c471a848f1f8f207c7e2c44f095620027e1c6b30bce3f062d288069f7f0ccc7dec7e50f6e3eee17883149f733a6c2e24fb7811a022c0d74fb5811a022c3ca81af83ce06ba7d8c5b7105a16a47d84fb39d6e3ea43814fb190261e54403845b0b8a1cdc37884691f5f04943db4fad8a6e3eae1d585029f531ce42e24fa788ba1242745c2bf064a3a2a7d2c09301e2035a7d1c01f045d3e8625584a49e9307a47a4809c9f3f01640564f9d8c7e1b4a7cdc04300ca03747cb873b1f33195c31e4f97835602727cac2a506c6194435c83428817037c20580470ea13e4e02083db07923bd677a807a9f2312a4256819d003e02b27c7c04d01593e36012819c9f170744088819a89f712646e744f589f617a427a4f89813a3d240f54f8781ee3e160298dee9f07070c09e4f8181c2011c20680a08233066c0cf8119093d3dfe24384d68a5714ac2d04f7d85720ba27bdc6190bdd3de61d385a08c9f023c155830d0c9d3dde74083b687130e241c085ee9ebb03e47ae4f75884e19227b9c06d03ae035a76ec05b1dba1c8a7b8c37d0bdd3dbe01d83e5081a01ec7b6ceb9013d3dae2b686089ed3007c03f4e5b8cae396a7b3c2bb05c53d9615d82e69dff01b477f4f6386ee3d8615c8eaa9ebf0ab43264f5d86ee0baa7adc1db06a93d661b882b905d53d5e1a480d69bfb076c6fe4f5587320f1a7a9c10902993d4602f83b69e9f051c7a6c033079d3d2e0f5809f1e9318fc3404f4188823d026fec2c71bf93d1e21e83d49e8b39fc0f54f43887a0f3a7a0c6071e613aee01d80db1d753cfe206809e9e7b030c06083549e7714841eb4f39852617ba1bac3750bdd3cde1cf83ce9e6b174c2414f338c92396a798c2c70ae93cbe30085ee9e5b04fc762818c9e0b3c141aa4f2b8616062a794c05100fd33e62128cf89e0b0b1c3044ef387320f22775c6e508ad3b8e30382c706b93b860eb814a9dbb00c40994ed7820606d431e86430cce1a140c581e906160d841aa4ebb813a191412d4e818746168273ac1c10c9137c63098df09ca7013c03f4e0b8212051a6fbc5d30a911d5e2ac82808ea7008c6fb4751811639d21e8c07107a118a6215862884b3023c12c474f81ce3baa3a5c0911de51d261578ee28e8b01a474041278202049a3a1c08b1d750d662ef83588e7706dc7824733836e3b5a395c4251db91c960458ee08e47016c11747218bbe394a38dc06d1c1501ee031807a891f1784247448b8bc2122a0c5c08d0315028604580a084b7023c12d418d811a06320c8c08d03210f2603483c8813b022c04e43ef81220fba1e3c069078d0f3603483cc879701a41e5418f811a063a11ac0670469050e0328142827f019409f414180ca050209ec06502790fb604883ec87e302441f8409f8116027a051c08b01450bf62d382fc85f7169c17d42ff8b4e0bfa236c5a508d911ae2d2846a88d3169423442f98b4e0be212ec08f04b90fce04883f28beb177c2fa430f8bc60c3a248c5e1092112362f0848c862b178c18a43138bc60c4a188c5e30621171e2d185c688cf169423345f78bbe17da37dc73b0df51b763a587488d371d2c34d46758e9619d2311c7330c4519263a186488c3f1d0c30f46c98e861b72363c6c90d8d1ace36486b28d531b24354467d8d9219f2332c6c90cc91c6638d87188e0f1c6c38346fd8e361bf237ac71b0de91b6e38d86da8cf71c6c33d471f8e561c822ccc7570b311c4e3ab871e8d771aec38946ed8d761bb2388c7110e491c3e391870e8d0b1c8c34246218e8a1882366c7450d99179e3a985e68e9b1d442f347498e92179a397c74f0bcd189e3a685e68b331cbc2cc40198c4e0062311c6230031188631080188c3f187c00c4f27861a06fc15583429cc7040c0328e629e3f06d478f4f2581de013403f4e9d80de3a72746c5a71d193ade2f08eb68bf3177c2fc4e31812e38c270fc05b1c3d389604b8e248807026420140b3812602ca057c093015d08ee037823a847301bc11c426d812e) (ReplayFast.packedGroup 6 0x1cd2872c4eb16110d6658083590c0e2062871c6d70daa383c326800d027d427e84f8b648db71b6c39f4cc58d420bfa5f8c025003604ca5f2cbe5198a06a45f84be5835606945f250e18b2e163c23b50df8b5617d286ec3fd0a99436e14882e282830abc0a050d9873a0fb280dc1bd20353e360658f8ca1af1cdc35082f8a1ab2b6457b8ad5034e2bd256ccad915b606a45924ad98356069456c476580d6022c048876515ca104c5c250d38ece39aa868d0bb1705433e038806b17060f745c550cd80e201ac58683dd1609432e038806d00d62c8c1ee8b1ea19301c40358b4107ba2cea716c5b71c59431e020807b218b0ec436686349c8f116c72350c38782319285fc071217e43061ef83e518dd42fe038806b217b2c141ec8b02990f01b40358c86a1770f7c1f28d8aa1730f7c6cb50b788a61dd285ac2eb16e942ce16d8368a1631f143e8c4530fa13e4e1cc8f92a15f01c4037806b16ba3416682824d1a5142b6120824316f1341e5b08d07049a34aa855c06b170d321e32e8c8715fe01b403590a982a22c6a643c06d0cba01ac59b465d8cba05540ab8c208cbb30e40a98c86828708d432e8142a14f009400d8130a14b032c05f820490072e24653815318d11ece40181230f65428e2af85f4a1430d94363875ea13f09045bd509d81fe39aa84dcb3304922cd284cc0cd017e0baa671c24b04a6338a3bcc33307211db63bc876c98bf317c57e824b1899425e8198e429a17091c1218d0aa12b0894285509380e201ac5c182431a2d42460918e48a11f0084732508d8c721b5c1ef83c7001201ea845c59f04453f9e0e88165028d3c2607081c10352122479f8f091fcd42260298084a10f1b3c3704ced887e0f5a674cced048e33a2842c5690a5d420e20990818742100a7f3c101035206320c5ce4d1cc9001e1868273000e062c00280131fcd001e337866d0d32190c12c8007013941fe24481909fcf0a847f3507d837a040c0a1507b80ca07143285079855208d283bc11502993cb60de8103034a054479647b181de37ba3b6c76b0ee204943b647798f621de409187888f63048408f87b0a0eb16ec30450738b5a1702838c61d1c2541be0278084a0db16342c79036a0d707347f047ff8aa61ffc2a6506987fa1072833c5050a06017c18a506584c2153a831c4b70915418602c80b2a0bf16e430d85d6a0bb356460a82731ac9416e37c8478a09f02640498dfa819303240638099012e16e42db904ea0b3048472450578676182a5ebc409080e2f5a82ac02d1cc9414e17b85a0a0a307fc0bf504f8aea1552826c4d70c1d30b661c8c2d034e2efa822c4a92089412e04980970531412661a81a7176d161e2c385e6a08f1cdc3508e8ca08b026404a84c90945410e2d18fb8a08314dc282503f88ba11a20f2c1e5187d40f635386f508d140ee09282fb20731a9c37a8e48a06f11a481ac2fb20671aa437b472f8126025c14d47298e521cba818c7d7067e1f02817c5e30db940b604c80970aa540ae25b848c9d7300ec03d8eb90e4940a63178468a04f18b439747078e0e189a812c74d08cd408e2f68394a04306a45f9501f8442168280ec2170471406e0818e6aa03302442168648a02f094c69d5015855e071c326501381be03a456d501181e60a1c057500f83a60c940cd500d8b6217da805c0f92013073406b500781f240160e780d6a0070f946315001887e0f527ffc2b505cd3ff615a82831ff708641364ff9839a0ae41bb83549fef03d47944ff5982a010c6354dcd8e7237327f9c409080e2f0a7f8c2d91bc53fbe2c2862d0e793bd677a83c69fdb0c0c2ec4feb8076102404f4fe989120fb27f3c2731fcd32c61f28cb09d8b054c7624fe7813a191475a4fe58cda190c04f4fe381ce108c7354fe1812e0afc06b4fdf81fe040c5d94fdd822e375a735c0651cd53b1607f81a9037a062c762813e9fb7017c01b4fbd8c2a18227d7c2e1066e029c14c4e6d8542084c138825a9c4b0744088814c8f2b10dc3ca4141836e39b40a042ed83a60c9415f835485cb0bb406182e48d8338cc360482f8abe14f42c2482d8bf22096271881f8e321d72409c61b0bdd201e085819a825f04d400f812e90030afc1ae47ff858238923dbc3010bb11e561d283d68b0f19f40d8427f8ffe09fc2298824891f0164209831587420eda13fc7ff100e0c54247882d0c3217bc13f8587011a022c3db8fbc84ff201c2d2881308b609fc2348faf0f2909fe13f882f0bbe1d3637a874c862b114c4128315095a12a43818801103e1e5437983ad08ba3ebc2354fd9896e138a7eac45b1f8b1bc4233448f84fe20bc7e287370e6a1bc43808dd31faa2004247881f100e3f0c22c8467075638ba7ebc33f06253f567e2873904fe20bc2d185df1fa7155c3134fc3895616ac1fe849f0a9a157425885f487471414281805f07460eda7e0c6af1c66390a7dfc2671c313ed63fb84689f6312ac7e04fa98af617d23fbc6f50f4b1cfc2e247078de611a2382c5ab0b890a0639b85c484ff09fc309882d0c2a209430b87f7102616bc14086771f690a0613f86131f5220b213fc281104a09fc40f84a91f6109fe13f85e11f861c1c1408825095a200440385570b4a1d3213fcfc30e0a1c24359869d04fe15643d28fbd0bdd09fe046808b011e17bc7de87a504fe0b647df87f69f7b023404783351f79))) (q (q (ReplayFast.packedGroup 6 0x2f94055829319a60e1423946fd888a04140ab86810bda17ac27e84f909621bf23d2c0710052006c7c6876909362a6c60b47718bda17ac34084f9096213f4222810502ae06ac37ec76b08f61e243c6879708b616bc23b86fd0f491a065b78b2b020a01c43408be50f211a062f685eb088a1dc423983590d012cae222807100de1da45958bfb171a30161238c0497eb0334065831906a92e36037807117f617b406680bf06b20b8c121828d17e92dbe222810502ae0474036806b02f642da595c10503561e4622987908ed3032c05f80250036424c0554681819a02fc86d4473a1d201c468690ae888b01c40358105170611cc5ce8b8d1676111426f806b00e201b458f81b701fe054409f865b0d06197c35d80cb017e009407581eb0d0206ac0d28ae9165606747c884870bde13a45cf842709851116035807100da2c7c0828b8308e62e3459d81b701fe054409f865b0d0603ac22981eb03562ba4075806b00e201b458f81b701fe054409f8e0f00de2d7405f8061003602ac137844516de0a1c229844716ea1da415180ba888b03ac035807100da2c7c0db80ff02a204fc32d86830cb239dc0378b5d0196009404782a9042a39ac75a8445061607ac0cd81a516552e6e0d58b9a9e1302fc00d828b01552e6e06e809e971b01c40358b9d00da2c7c07f817700de01c40358b5d00da2c7c06580bf1e26080c5cf8383038a2dd415180ed084e2a763b38e7c88e701ac038847317392a6e6fd83b69063032c0128319033511ce0358071216204140368b1f170611cc0a78151167613c427780cb017e17bc36dc37f040511ce0358071216201b458f84730db613ac5cf81c5084e1d840358071020a01b458f80ff00de2d745c180cd00c237b45ba82a301da39a236dc47300d601c485884df1706041459d80eb0d021b6a3b7c44d0edd1b6e24186db0ff318646ed447380d601c48588b83020a033c06580bf0052009400d817708e62e3427284a9095a2e7c0ce83b7080602b45958b9117362ba40258f0888e701ac0388b83216205dc59d806d163e11ec2748b9f08e642c430a861d00d601c454e8a9b019a02fc85a85810afa3ee436e87f910621d641b185f6971b04140358071170642c426f8b3b01d617bc340c06b00e201b458f81b701fe033406590cd03d61a0c340865b0cd23e0c5c6836b06aa0c2c18c8f1f16554336038806b03562ba406580bf00e201ac012801b034a43340554f4b83563d2a3b8c01b004e3ce411746db8ee201c4035802900361dbc1db83ad17210fa62e086db07d1439e038806b16732ce41ec8b3aa17f0f74853c3d917313dc61ec8ae69d970f645b9481981160a8c06f86528b9f0f645c041058b9e01ac08288188b33403c59441058b320414012801b1d9642fa700c06d00d60f6458e45cf87ca173a621c2770141173e1ef81050b320f9c0388d8b1b7a174c637817109050416014801b076e173c2cc802500363b2c0824b0f80de01ac0758b32960f1b7c1f74af59772091c5de4515848e093462144c78486311a1c2d09906b30e147b84105820a0d6421885cf0b3201b403583df07ba2bcc5868471098e137c2708dff15ed131e03585150a022be422a84c68a2b022c0488ad508262c1a263c06b00de2bec108851500da2bcc0e280610c9a194c34586bb098e08d42f880cf019a01ac286855f0aea2c3a1accaf500e201ac58283e718f201c4035835916092fc62e9817709052c061b8909895eb173c58085988a37157c28d4a938c5e171a40ec6a905fd20665f88afe901f2bfc1ef8c648b9f041454984310052006c1db8405103a01ac2cc84b100de01b401283df07ba433c57f8b5716361d9457a81c508e22cdc07584e1101e13e42e78615026201840a78141102a439c40c480f80d601b44078b1a95eb05ac8534a9380d601c457a8b82903b166408280710052006c1db84ad095610447c68a9307be31946c98cd3214e12240b5881d09c233c2549c06b0052006c1db84ab1f1a10442568aff170a2ca4853848902d620742708b368b33041403890ab21e2380487685990a320f945498db89c0312c470090f507be43ba87ac0cb017e05a41024e01804a006c70084f4993b091c64e50f3848e358a873d0e70e4143c603890f107be31da878c06b161142ae03890ab07be3652877c06d00d62cf459084e1101f11c440750ed80e201ac5ce50eb9a9e091c6bc50e98592091c8574d0d84863432872c029003612b41db50cd9656424e19a819a9e0f09045ba4ebf8b6e17525a9c06f00d60a8c1508b5298a3033405f82e6820b2fc40824af580e201bc1ef8af498930f7c67b4b0182e2429a57acd3307ce36642809092952b163c17d4a938a02090c68e459980e201bc6a4451987ce3702082c10500e201ac58283e718f242fc1acc06f18a214041218c48820f00a400d83b6820b0f7c0358b0b216201ac0378afb00da2bcc57f80cf00c2439457b81b7161242fc866842507ba03ac2e981050782041c28a8359011602440468ad5160e2bd424d90828a2b01ac0378afb019a02fc15782a316023afc57e4359836e3c1a083c06b00de2bec108850115f104160358a9500de2bec0368af3152601843b3881521ce0d64157864d1cfa1b5400a8105020e0f3428c85150b310d660358b0f15260d62873c5170562193436a83cd002a39f22ccc5c10b32) (ReplayFast.packedGroup 6 0x32c2388b6307760a941538b5916ce181c26d84e90bde1dcc1b5835a877706dc07f80cd019601bc0358061077a07c40f5836106c606945ac8b2706ba2fd479741418712041c3b1859902ee01ac85890e50282432428083851662090459a41418b3200a400d810721620edc08284450ec61d94872841b08f6137c1ee8425029e03fc035814108e20eec2378767012202345d28b2d09d21da42f7476781d606dc07f8061077a11d616d81f088df041422283890ec61d9407581b7084a053c07f806108de0244734446f80d60e145bb43bb888a041407f8107029e1d8c2cc8765084a0f74858847b0052006c1db814108de11d487283ab00c20abc15182b10776197c39d43bb888a0eec202841b07ba1094371876710121e8403585590f4e0fbc2a9828716ed1e862c28fd50e4d1d9e2e087370e7a1d04378862d0d8e16142ac836508ce1e8483887ee828303ac0db84df00c21d9c40a813f0cb605047358683054607c4315c62b0b8d1e2620283b68ecb1664014801b076e16641c48411070a16642098763088a01bc035876501162b7c57183dd15e214041208adc8ecb16642098405020e1d8c1c48177088a0414065806b004a1d9459a8adb084a43240768789038a06f459f87b316491e26021806b00de2ccc15180610ea209dc2808b308ecb16642098405020e1d8c1c48177029e041407f8445019601bc0358061004a06dc3c48adf15c61094075845305461d941de847103d62bbc56c87b3893606723c4c1b7029e041402180dd08a63d2a3b9c0bf00360cd40554765836e03a47354599888a1d8c2cc806b0eca3b2c1518107071205dc87380e9036e053c08280ff00c21dcc7b8878907b2114c0f883bd011e2db475e85088f1301ac3b18765088a0b6c7654773888a1d8c2cc806b0eca3b2c1518107071205dc87380e9036e053c08280ff00c2022c0d583bd08a607aa1dec6830cfe196c32483bd027d1d963b18107071205dc0a78445020a01ac87381b718a24264284826f06c20a3c7b880430dfb06ac06e8f488b3301bc03583d916b50e1e23285a0820f11141ef8106841b06ac0d28be6820f0414222811d00da01ac1c3810702fa08341de8772841b0e1c0358105023a01b4083817d167a0e243b081b701fe018410680eb1cd10836037806b16c20a8c1578b7916022e3a083c38707121114082806b07b210945ca87890b32041c0e1820d171d041e07f806b00c239a4045809115da2e8c20981068b3301ac06680ed0ec90836035844507b22e5410690e5037a2cbc4188598841b0e24222810501fe0e1c21286fd04191e26037806b16c2033415187659bda2de237ec06f00d62d84030838306e62de45c782a301da070c37e438780d611141c383d917290e1e035810502a22cf40a780cb017e0814082838900d6054459e90e50eca0e1c1bf85ee8ecb01ac082814f02a22cf406580bf04051666222806b084a01bc5b0810501fe0e242f7838509da2de45d482a301da07142388a9c8713041403583890b321d940a98b868ecb16640368ca48b3301ac222806d0b320f7c58d4599820a04741c48c87088a01ac0a9859908e21e222ccc3890f6604121c4c445020a01ac3b183d9219e2e041c480490a022d221c4cb6b080a1d940358763020a01b458d80ff088a10941ec8b810fa207142388b2b16e22a6c32c863f0b32433c0378b57019a02fc030850116920844310839d170a1044209838915ca038476380a096d701ac3b1844507b2041c5c047658ec601ac22283d917021d942028106965701ac0368b1b00de2d5c15180ed21a51f462cc876300d642ac5c484eb0fa12a6e2cc876300d61114855810500da2c6c07f84730f132e2427590b08b331d8c0358445084a04140368b1b023a01840bd8b370ec203ac22985990cb61cea2ccc06b00da2c6c0db806f16ae018401286830c9a07ac15782a9034a2dfc2cc8b6a8ed700a400d8415076d1d8e1ef844488e70714238813e888b01c422284732176111403884730ec60f9c6cc476380e211cc222806f1a66090c2808d168dfb1d8c7344681848e352a239c76b088a1a0437e87890a0211ca3cbc27701391e360e2813c8f131bf4038806f07ce352c1238d748ed71114038876d088a01c43408bf10ed51db61f283e71b791dae1f28db88dfb0e0c84c4681888a1a04038806f19ce090c1258ce119f614041f28cf68d031a04222810502ae0474036806b0ed605f4222810502ae1dac1f283e70f2211ec3c4878d0f2e116c2d785c11f8a1cda340c1050356111403880bf00de01b400d83e50d02328c64b8bd9195a02b420a838519391a0601280cb020a11141f283e70dfa06740d5868100e202fc037801b0eda34cc5fd8d451a961e94055838515363c242394a9b8f4a0e1428082948edb04140658025088a0f9437e819d035601c43b68c0f182e1e941c28c048f4b00a400d84ab076d1dc6255841a8edb032c012819d088a01ac082811d017e01b400d80ad0ee21e940bd876c8f4b12ac1c247718ee202fc00d80ad07ca01c420982471ad91dc63d280711536111c3b84a9b8122091c6b847a580e2009415182af055235a48078d548ee306dc07f815701c6018473446fd834a01c405f806f00362f946658cd319b602b420a8385048e333a340c445020a01c405f801b0bd617b434084f90ee21bf40d283e50f4a)) (q (ReplayFast.packedGroup 6 0xda7f1c0911fc51a8e2d386a29e133c2486650d386960e3a33cc7410cf13fb63098feca19f0b0430550cd8c2e0d2c30650cb85e616822edc5470bb5432617782f8a17f12fc86f50b79fde3a4a85ac22705f142c62998531215f10fc1e750ab897e17d2852ce07045d3a9622f8ea4a02b178480a50a38dba1afc1b44fc58aba16127c4c6131f112dbe1998b6f0c2e3f12849c05501551d9e3b385c6a11b117c245507f80f2056a83cc5ad0b5e2a2a2e1c5a30b8531460f38c50a0e73a542e2506988be29da812c45b150940860918468a0271aa4809501588ba3e32809c58f05f140360918d04a01703c40554865824221927f3c47117953f161a588149f6b09045dc4f97897617d20cbc19706a612842cd860c8e271c4c39a4f91844a0eac5bb4f8f844a141224ec49d0b413e362d290249077048c41d4f898b6e1822059c05701653dc61d485a0903b20742f348138666204a7b7c45908d51f160928d04803300643e24f4b80ae02b2682d06d1a093d2623e8d369e7f089417c4f2f88c606642504f098b3a2b5a771c6a70d521bd42f3859108d52d8e0928b6308d536ae6d683d91b55205640a860c9d97386419481d3033902a605482989c7738ec7244ec58b7214d275fc7670b8933861778ce09d4b12fc2454e9b81a60d7238bc4e30e2e170272fc337102539463098b6c9c73074c1ad4e238066008c0984e1da066119a704c6a10b2e0be2700c61520e937fe30b86089bc316ec29a4dd58742140a6b8c2190a092f6629c8ccb17b21d6a6b4c53920e535562af85390e41352e0e881110339343611285089a0b171467bc73719d31a843788b6499cf0894671c3ab0a11338686b85c696df0d2c5b74a958dba189c39b8e33152a1702663c547198d336e2a38502999f1d342354ccb8b62428a663c5b90a5d327671982fe909304940918848992f11c47624767998a1cda28cc5190ecd321e25f8a8690730494091883898db1b041b44c5186d23a842e04c4383920e425fac45b17e91e863d0818296df185c5b74c178e2e171a602cfbb1c123a32416c4bb067e079c4164bfb824a0f0463b4bf58b5e3ed25f8c3b5045a14225f3cc6118da17cc6344bd98e723a4a5d3c5a30b4a26525d2c55f20192e6e0e480d6971b177c36e87371d252e062ef85ab20852dee0928b7788da40cc17f4b6f8a96183a5b6c5b70c192dae0858132841307241044b67987e138463e4b6588d22d8e2cb82fa8b0f1694092858696bf3a6c2e34b5989761d82003c2a5000d2d4e06e8f888c9f06fc32740cd81d2033205fc0dd017d146e2d8851a967f039c8464b3599c633a2599c067202918a6073862896630114621481980ce2062597c1c120fd2cb625590689657038479f4b278572402a58dc0431f2d2c660708f6e84b30aac12c4745855a1d12093c157024d1d0e01d87428db7108c36d4b1782ea104a58ac1d50f650eee07983ba961f010c5cd4b01857637b2577c1111fcd2b6e072901295b3076c771473b80ca1cea392c0db0e492b5e1998e228f63184c75f404d809a1ec227dc1d509f52a763098e3895370af46f04a99811a023c7dd4a97888220c616080d6904f10f479b48158b3a0ca2317c62f1ba11fde2d787f7212120262a385310a5e0b0c21e8f371caa141a3f7c34b0c151f4615b823c8f4f085c11d47a59cbe01ea3d0c14b1ea606123cbc21520f11e4630a860c8eeb016c09947738de211a2106c20d2042331a3b7c0f909e91dae1ef876c8a33146470e476981ee0baa3b3cbab0a330f7c28c476581de3e3a3b1c0e108521d423b0c5ab1ca217d236dc39b080e0fb22ccc35f06ba0ccc197446f8a4233b2222cd05048e3432209c0f5010d0ef6133829487770a1c1c4c05901550e161cc8425081a011c7c087510c8204ec36a83c68283014c03f410581ee021a065c087010a0314030c023079d00660308019088a0f7c036806b16410186036806b00320e2422280cb00c20f7c5898dff2195018622283df020a0064036806b00c22b5c0d580cb0f210186035801900da2a5c54c80cb07121114030876b07ba432c22985d3070a209c58c85c70e6e160436e41078c7a033e36483ee819b06ac3cb40cb80321d8c1c4844500c2432c872806d00d6140458a80cb070a2c62065c06b00da01bc1208b1680c30f7c7004019888a0f7c00c80cf020e0e24222848300d6174c85f402988ba119a00dc5f51baa171200cc0cf020a006c0a8876f020a006c0a880cf08a61dd4872876101d606dc22283dd07be0e24066806f00d6101405f802915e22d942098ba700c22dec00c835900923a945a7406182a20a8c3b34019888a0e7403583df07ba01bc5b2810502a206dc0758453017e2bc40678761084a03fc1c480cd00c22dec1ac8ea5169e084400c86e307dd02fe0218f4a8053041c1c485d3019e120a00dc445019e041c1c48f3507be00a400d83b70282032c05f90c909e21b6c6ed4141890a174c85290c8819f041c082838900d605dc3b18599019e026c0a090e50f4a3e3456c879082831d942cc80cf013600a400d841b076d033e22281050712041c3b185990eca10940bb806f00d605045878b5f15be114c048876b019e0e145aa40cf80d601bc0bb8b33036e053c07f8025019e04fc735865b054a2d4c3418b5903d606948078b26819f1dac035806f02ee2ccc0a780cf019a) (ReplayFast.packedGroup 6 0x34b28efc06300ca01a458f4b13837a06d458941ef89c207ba8eec06301ca0a8405d50df896e437a8edc4a9033945ee2f68298a10f0e6c1f78cc3a10e0ec224ec49d065d32fe133832d0652045c58a855290b716942d3885a97c3330c65f8be0998706ac5f04bdf835606945ef4bef8c2e45ec3064be397c606a40d28bee97c72f8c0d58cc2985730ac5e24bed97da2ee261bc5330ae930ce5e48c33034e30fa618cc2f034e30ea615cc3d034e30c25f6cc2b034e30da5f0cbed034a2f828ecc033029932fe0d48cbea3af01448525055a0aa035a5fec24717f9475601f807aa3a700ec04e413f820604fa8e8d14d0255473e081818ca03f407c13651cd8872126c84051cb83a60c9408c51c987be31e28e3c4392101471610e85230471470e152868c990b06e464251c1807601ea49ec557127946fe0ea819aa37b07640a55151806a00cc8a84eaf836e3abc09e51bb82a22efa8dcc61909f946de2a38504857b087415e8e648263013c0984f69829605240608f68a36b2e94850c2db214146ce15d8edf1bd110d621a8564a36312a426484a0a35f0b1411e46658cca1bda8d6c439080546ae200849ea353017c8b34fa98eb23ea28d3c5170a2236628d2ce4d0475468e07a84fca34310ac1ce83c6a33f04040da818ca33b044458a437b86f60dbc2f74f99961e3e6439d519ba072390a882c33b220946662408b3c865716742cd84a10bda0caa8cbc3fd1f413ade0c48eb699c70894671519596de127a8c9c2f10621338e6718e2a9cff038c0f48e7f00f546460a98151168140a681485c0a31f11c43994589866a162285bc54105ae156485b40cd8086033259fc425167d36860a8918e9663185c6d043bd866a0ef206fc0df16612c6e06e8b1a96db184c5b64a2f8bbe28ba1c2c065070939a60328e689f2b06e47ca50e380ca438a404c5b91011463e0db8c8a9deb0f94020807a8e67055459f83df1c1e1ccc00a80051de931b66368e42a1a70b8416f80d6a123185425490d2a06b42441789034a31b1afc7484b6d8b6e18241638b6ca31738a48a745738b7615cc3054e418b4a39028c4c1251c85461e23d85d8a30b01741db5183899e13e2747c60b05823a3c196811703394606100917aa28714e48a1517f871a45f615d9006a2f70d3c1a680d6a1a7132427c4da18666434a66ac1e709c532966338b8702a6329264bcd95194a304c5c38cd518ce325c6d05179a2e20b9a08dc59b0b3a046a83ec66b0cb641f2003c0df000d25ae19f896aa2ef1174235435b83b60d6a854c22b0a092cde697824316fd197632e8b3721522bfa8b9c2f122e528be2f085e3145d459e04c9166a2eb076c195491d867e24728b9c33f06211d9e08e8766a2e30ad415d854ea2b714148ad916f80be140a595c0471655448610d9120a2db07448b5c111028d45a60e98dd69f4700c47d15167874200da5c6c5a317192cf659e8c3f161205546124c8b81fe04fa59ecb3d1642055c6454b3d82a2054c59e43a98752100a5d3c5a7174d45961618238a1d743ac5d5501b88e2406a8b1c33f06cd4096834902514f1288e51189cea2c30cfc4d74d0b807a01ea5b8cb711692342c6814a3f947e0cfc513515f822a16828aec3dd07ce2e0a8adc55322b31954282515583b2060a5b8d15516e1455e1628238803716ac00d5155849a09045ab5153971635941238d3a99e728a4746899691330cfc4da48959b06358c1b18cf2861f0cfc18748939126226425f88949137226c259889696e3349c6858b70a2a30bdc740514f80ba04c2511c33f1379288651084bf14454536086810f0b4144e62d5913884170314069820aa2834504693824b16e1452e17889b8a293411c7495147842a193a8a2c33f174933166628726a287155c2e150798b823a4c83c51418492094c5ab513f8aae410a7abc6050b4132b62df8548868f0d1c7ab4b1d963a0f7c6564da59ac615f46d2513d818603041ae513b88ba116c52044798b6611e42fa51398b6628023dbc61908f61eda318c5b30c6144de3d88e2d219f11ec181506988ba41a2747c351219e0ca223cce8f08f112362cb848ca0b7416c39a51358b5e27ea899c2d704a944c67548456a22f445c34f512f8c262db489384d6904b209471f512d82a6327a895c5b312bd224e25b84bb11253f1616c8ff10dba0cec3938fc5153944a61608a9ca24f184c54e844116d9449621c84d69fdb16dc7f651239ef20f5a81ac12320694486281805f045d1b0e31686c29f6716bc7d9504d81aa0b04826511f8882135a826c6172099447608a8148a23716ec305511985ae1612394c2d90e51445e71a848ca22b1754889c30108fd444625d8cca8e5b1c64396510f875a3e3279fc2ef1e7d443686b8801865e2004195510b806200d423250cb806a432a884c2d50b09441e06284da8d971b2c1d8510589621832881c021006a0eda7dcc6790d520be42c9858f1f7140ae22e902aa203152428150ff8766142287ec5590b8543ee2d689f484fb0b5c13e50f985aa0d926bbcd770482353287bc2d7129943d667f84e11b89432e0188465219543ce86b8328a1e334dc8798b86a1df16ac83c50ed889e114c4be50e9887210ec7c449a78b5e257a4cfd0e9134e12cc4cf50e9897612dc4cc4b5f8b462d7a873c32b065a025c86b50e5812a025c19650db888237e286bc2f305ea)))) (q (q (q (ReplayFast.packedGroup 6 0x34c068850d0a2615d45e68e510a912f869178be1176148c61ec8f54a45f10940168bb9036648bc5da80eb246211c45e581db03aa2f045d98fdf055e0234734814f02aa2b54919c0c1010d48c69178bb5084a03ac3998ff195aa2f240608ff1177d48be212802d17722c5c0e481cf039a2b545d98bcb1782039c238874897c303045f052279e6e2f0a072c0e901ca486e5da8b1715a93b3e5ea807e805b03040688e650042085c016814f00fe2b546f68ecf179d00b60688e6500420304016914100fd00b656a80c101a2399410b8bb7049a2ef41758ad5177e09345de838306e200b45da4ecf976e09441268bcd1d9e2ef290cce65177137b65e4814f1bda2f3479a8bbe9bdb053c068824b177237b49138bb09bdb05545da8ded177d0f2e23883ca9bdb03446f68fe78afa2ef2016c02d179a2b540718bc1036603440318e55057a08f45db8bbb0a52148c5e28bcf0866482431b83df23a93b3e06080d10a463d94175823f066e0a6a016c02d15a9087614182e6805b3b3c1288217176d009e5d88073004e08742a74027842e2edc0168027243214b490d8fe71789486610e8bbb042e2edc01a802d004e33b45e2847117962f242208dfd0c0e486478780faa45b075c0a6522b829e04f45e481b702ee2ed2914c4391795489e73280310291489674b8bb69dff03e477f522388460e6c1f75221801a04f290fc2b7177a487616291fe8287070c032800f0c9a39f434580130469003e006800f0285486e2918bcd018a030406180bd24362b5490991c6a437148c1288bcca2bf044c8af5219a43203dc56a82431772030c90e8bc5243608e290ec0f9176a03dc56a8155036e023c03180d907be1ccc23891d5179618cc31b864924120ab45e08f41179d486e01a80c507ad48662118425242f2f1c3ca8bc4a42b053c0aa8147176147f60ed86070a9647f426e521380d603dc06b521185060b92907c1b9054a1922904c08f055619327edce811fb541262c18bcc9eff4834075839d00d2108c0488fb5177a47147bf86e10c9a06dc0da8bb11766108c1f984871a953ed65e49049177d3b2676481f09eff108c1ce86d5079214348d080eb00d202448e28f7f179606ec27084710c9202ec5d88bc90dca1c3c0b2920922da15f406180c517662f3c2ba84890be213127bfcf7f036e06d45d88bb317aa45b27bfd1c500d2024421180eb0c961b7c3248bc9219e3a1c5db8fb5178a483c26f9089010e2f0c06080c51efe1b6a7dacf470a523ed2907c4230dca42245e18ff307b2115a8e2c29f05420a8c1538bbb177247145e7520d87b22f0c029920b9792433c0425209884a115c8d08ff308e205045ea8bb0a40f0dc45df5205976e093c5de4fe79bfa3f9a901c241176d2c5e58b8bc8a4030e0c5df51ff8afa2f3a8e3c58317790056329864b0dc619a41f980150321454e5dd82ed176545065e490cf82f22efa84dcc91177d3f061268bb69d73059c5e44c919922057c5da81b51c4a2eca648c1b3029530b607b8be1810e2f560b18bbe97a33f048c94ae38a3e1682511c3d907be2e5248ecbe11859229e4e6833f1375227e48f891d126122465118a16909b0cd45714271909a09d41388bd4909b2f441398c909097212444848339066212c4538123113d212e08f8121122920ce4268833024a212a70cc40d080e2f1a680c0ff1cd1317e06d8eb898ab01540994c2b960e1b9a604c05d02652ff673590e317ef00541e34245848a346c69d8243171509165fb824b048a2d225fbcd0304a22d5a578c5d5219e175a571ce1903a60ca247ec1f709e9211642288fd024622f256fcaf117ee2b8c1248ade97ef092c1298bf695e330245fe8af0966b45048a9449583aa12540cf4865966a426c5a04849909221944604b55867e26e25a3cc5f168e2c341238c54969f045c0cd4b479a02092457d4b43969e2d546158b43169e2d546158b4696ab2d3c1278251048a2d525a1c2491685398e320865b1cc5429e1ef90a6a09303dc7f8c179010d38de2088493238d30ce09286a2841b08346194d018496094c626474d9c9216943a64c4784ea09cc6234cbb9c6e12422aac099012e1552630c5591fe130d60a98c608edb14dc1f0876c985341246144be997d232ec0d48c349857092c12982511a012fae0d48bea968b2f946154add968a47fc56e827115c547fe1398275168d47f626d91fb89521292096c16f025947e633886e307e547de0d381ea96d3025c04a8b689e1b025c04a8f0c96d30ccc1964b4595c22d1413b8b68a3eb00d401982f684c700cc2308fa1237e127a0ccc3350332098c8794199806e066487351f38066099c17a87470aa6386421d819908050ef61338335077a0a6c07980ac9f3310347cc51f188763cc28f7c85323db21b4092883487ef0fdc2a651eb893637e28bfca4d024a23ba45fc1c3191522760738ef4913724240928a7c911323fc09188be90bb217442081251111224e449889b1139449e1a591271ca22a74199861722fd47a619384fb0b4145fe8bf8b30a3cf159c2a751e58bc6378a8f1c2bd0a6947861a5838ca0af0d942ae90569013159c404517d8bc2189a8bac0f50409202654e88091f1135be1f28d6ea13f11048be4d2d8ace3e22688c44108721532684c1d522e914c62dd85670a612d3e684909f169d3426684824704863442684cd09049a) (ReplayFast.packedGroup 6 0x3942198bcf02362ee403b8bb1037a023412e8bc500ca19c4012802b005a2bd432586510e9214bc36f86b908e22eec5e58bc90e96035c2a58bc7073a0fcc243869509ae17c4275834506c62ed257ac25d084a2f1208ac0e508662f3c08d8bb900ee2ec40de825d178a03f401680d5058e0b045e08bbb061a045429781910862121c5e5856f09b910ce90d84328c4b3b6c5e3443384ba2f142198077176206f4338808d00ca194c36c86510c4a046c5dc851701fa39a443cc2350afa005c1088bbd07922edc03c808315a9046e08d803104751b8e30386948237046c5e68523046d14be12e8bc500ee2ec404681bd01fa19c473e8bc908e22f2c734814f00ca194435c830d1e4e3e541b08f11176908de15e854e823701dc12e81870a6e046c16282368237046c297466f818a0f3a1e8d21f1cc90b560a7808484bb3d3421e8bcb00ee2ec421081c5243603f43388437178e02445e48e69029e10fc5e78bbf0af63cd45e641158cde1ae434c821504b20b547934077803e0f440618077179e0aec5de82c51772091c7678ad480ef1b8c1e881111766023408a81130ce215f45de82b71772097403b8c2d15aa092c5e688791c1a2f1243ccbb900ce10cc90d864a80ef09741e8857d177a0adc5dc806702222ecc15c8bc1056a2eec186811306621b8c0468671242e192c57a8bc50a2e30b45df8ad501c601dc5da815f10f12bd61e880d500660f5a12ec11117660f442be8bbd05722f0415a8bbb061a0adc5dc82150ce239dc12e46e387a203540888bb3004a00ac0da81bf176a2f0458b8b2705862bd456a456586162cba1e8c02b0dc608dc5dc8115022600cc9108bcd0aca0f445e245658056009401686e301ae036475c8bc1046e2ee4033811117660234338909b179e145c2be8433177a2c9c5da81b5177e19441b88711227a17c42b2509b805608dc5dc86e324422f3475c8bc1022a044c5718575022604547ab46e3a436426c21080c51d722f0411b8bb900ce04445d9808d0ce2194c371874b179e15f45de920705d51d2e210843f088210ec5e28bcb0e962f1a75cc2371772019c0888bb3011a19c40df8eb92436451c210843f088210ec3298bc517962f1c371874b89121d2a8a3ceb9046e2ee408a81130056451c5718bcd244300b4124824b177a484c56a51479d72486c0888bb3046e2ee408a81130066488491b9147178d48de0198eb9246e33b45e2921b02222ecc0468671037e08dc5dc80670226045491086530dc60e7401683f3090e168430184dca46f3ae490d81111766023433881bf046e2ee403380330226045491086530dc62f2c91c8bc709120fcc1ce9236a4732ecc8a3c0670a96451c5dd5221a4422f2c218923799da2f1291acbbd245f091c56a52218aea483630185a09d73486c5e7920d02222ecc0468671037e08dc5dc8067242e194438880331d722f2c910851707a62f12910c5f30ce210d275ccbbf1d7246f290bc433085e485a906cbcf046e2ee40338111005a457c2dd814b085214345e78bb3037e0234338865101761c4433686850aca17cc5e58d11029e06fc07e8025005600b406b84dd09b6121c26f81fd03222ed419f81f08ce30a7c0188e650ce147e61ef920d15a919c65dc82a917760abc5e09221064a47e41588bcf005a19c45e5860723fa118c26e467197720aa45dd82b1179e152c5e382af178248841928bb3061647e405c80fd09122cbc33886e307e60fc41ce8ff3244f3cdc5e2522197720a8c5de802d00560a7c8fc82af1782009406b82a9177600c471882e106a947e65dc82af17820a7c016922106be0ac45e7843b178e10fc5e2839d08822f2c1548bbb055e2f0405c80fd06160c945d9848923f22cba910c2b10ada2f3a871d21b1dea2f0c740807b07be0f9c5e28bcd0a520f4a7f8c429056619327c1c0671776023c3198649177e3d865e081c3176206fc5d9811103722ed4016815f028d37de29087949bdb10fc01682bb205a484a5f0c50d0a2637dc5e646b58d6a071c0dd8bc1176a481c7b046b588660ab40478ded17c2145c35a4be1811e0ab421980692436194c36c86490c660f7c0168be09bdb01a490d86530db2192431983df005a14345f0c72b079600245d8807b029e052a3d2c2ad04b5193e286864f0d6b1f445dc464f8f4a2b542868425243601a40168517179e110415d8de91e8217c45e086b51de2035c5dd8095042a193c5d946b5855e01b45d881c3177e2c0484c8bb506c205541a286b50d6e196c91080ba8f4b00b458b8bb5205a3dfc5e384391dda484c5dc82bb0a2e2f3a0ebd0e3078d00b67f8802d03ae2f1406983e5244d00b60168423178e075c7028bc4805b00b47f841c9804601fa016c1c9176a486c016808d000600345d981d103a62ec45e081550f4a3e0a016c02d177237b45f04fdf8dda115a6f6c1d7178a37b45e78521177e37dc5e44deda436075c5e2802d1772019c0d980d31bda0ac432686371dea489a0e4d21b005a2ee40d98b17039607240e68ad517622ecc7ef8bc1011a0abc7348247177e37b45de8b01179d486e07380eb243530ae615845697c3092c5e641d7805a2ee49178bb103ae2f0415781b303a22ecc04681cb176a03ac0338be115aa0f7c212864d0daa48dc28b9235179d48de1e4824304960e645db8bcd0a022f0a91ad22f176200b45dc81d703b2)) (q (ReplayFast.packedGroup 6 0x486c08d8063005a02647768bb904fe0d145dd82eb1df62efc15c8bcf17823d84904868b0e890d1601690991de109fe08d802d01323bb45dc8bc5042209fc5e782b50a962eea15ac42500d62b5490d8063177e0dc45e08f6124121a2c3cb427f884a01ac56a83df24360844031800f005a0ac41218bb7177e0e0c1b88bb5178206e410e8bbb1f06482436a83c90012485403d411b978a035413f82eb1dce1084108806b15aa0ad45dc9201176a038c08d8bcf088210ec1a28bcb178e1b540488b3306b3481c5e0411b80d62b541588243176e2efc141837117763d8435a862902350d160358ad50876189215acee70bda0af474b829a84ff03541758359177d03960728bc0842309fc77d8bcf04222ee428b8bc50a1a1e545e3806b15aa0ad47278bc2856b10bc02083e51c32421a13fc2111772143413f8f6505ce2f3c15a8517178a1e542a9427f841208445dc82df0a1a2f340358ad50a9209fc5e285170c9e2f3c1218bb70506481c7288de905ab10ec2a9427f8a1a08445dc802d0f2a09fc21e82d5087e2f3a16acbcb178e108c048921b06c201ac56a80630562481c5e085f3038e194435c834484ff01c406b802f07ad084628687d0841301ac56a824b04a248945dc41439c9a08e2072c377176901ae0a1850d079a03940358bbc81cb0394824414381ca2f3416a827f178a03945e682111772144c0358249177901ae13f8bc504122f3c0728bcd205a2c5c5da806b005a0aec0a182eb01ae2f1c1b0921b084a0f74220839d17960f240dd84e10dae1b5434286e903e2115c0a781411fe50f360728bcd05ab03dc8e3427f81ca2f341048bcf1bda471a12ecbbd176e087615a821c842303945e687d10f4e4812105c2a70c99075e173826f0f49046e9148bc681cb08245e780e5178a11bc011920a81cb08245e78fb5177a471490d8b17176a046c5d881b700ca10945e481d7029e46ec8448e8717862edc105864d0daa039408a8be11771082e0478bbb04822ee4291823e83af2c5c5da8f7f178e046c5d8800f03ae11c45e5820b011a2c545d9420b962e2ed408d8bb124363ed45de91c5084a06dc032864d0daa45040728e8724062ee20ebcb17176a046c5d8921b1f6a2ef48e28bc9084a06dc0eb820b17f9075e7da8bbd238a046c5d88425162e2ed40db921b179200440eb820b87b22f0c867908884133ed47f3414388760aec909411b801e00b45ea8146822b10941ec8ef281cb10940439089010a030c5e1802107b20e6411c850d079101de3e8843d177a0f5c01a915723fd01d61cf846e804b06ec80c40179caa3f02007c25d178a109403a8bcf02362ee40078bcb004a00ac00b8bb5162e427c91a401780ea2f3c08a921b002e09745e28077176219c407e801f036e1ccc73582d515a901d60078bcb00ea486c00b825d178a01dc5d8867101fa007c015802d0afa2ef40728bb5036e1ccc56a921301ee10e403f8bc7029e024473540e580ea15f45de801700ee2ec408d8bb9243619c412e8bc50a2e0f3203ac01702362ee412e8bc500ee2ec4338921b00ea2f3c28b814317820ae47f34075802e01dc5d8867101fa0b1c1608bc11776070c77b4017a43609745e2807717622f2408d8bb9001e2f2c0728bb301fa00940158017036e070c5da8bc1162e13ac2198ad507e62f3c5e38517073a01d4123872b177a1b5c80383771c1e082c9158bbe80eb13ac06180d51e1e0d34104401784ba2f1403b8bb100ca19c407e827f179e04543258e69002e0f0c0a7811b177201dc5d8806501fa007c118862100ea021456a401780ee2ec433880fd1cd2053c032864d0d161b5408d8bb904ba2f1411a801704220f245db80791d0e2b5213fc59902362ee412e8bc500ee2ec4032867101fa145c13f864d1cd21b54345887884ff09745e2811b1772145c2ae800f179603945d98025005600b4048827f178e10e424d80d71bc21a522ccc11b1772003c5e580e5176609745e2802d01aa1664047809117762f1c160849b179e137428b8de104fd16662cc8bbd0186046c5dc8077176219c407e801f1cd2053c123807f15a9166608d8bb904ba2f1403b8bb100ca19c415d82b5179e2eec28b852f811e39743cb44338882181c78743f3887247aa1e8c2ed1d16185c83a400f801e2ee408dc03107a1003e12e8bc502362f3c28b807717620714238867101fa486c0078e7c879b050c5e08bbf06e23aaa08dc0771762071412e8bc508e219c407e921b1cfa045604780910e922eea072c25d178a01dc5d880650ce202340de811b17722bd45de852f01ca143408a8bcb08e210c480d8653029e1b641e683991786091c8448ad4822b0fcc5e0802b15ea2ef408a8025005a10cc5e7818704ba2f14019801f0c0e19a42158599178d19a62198bcf07e62f04303802b15ea2ef408a8025005a03943a580d700ee2ec40de808d00ca19c407e864b0cd20d7c1858191090e1a521f9caf507e62ef257ac433179e01dc5d881bd011a09745e2867101fa0094015802d0576486c3a580d7242603e456a8bb502aa1094734474b88662f3c03b8bb1037a023412e8bc500ca19c4210843b0882194c5e38bcb0db20e7423891f9078d1d262a58bc68b33152c1af90d70b3114be12e8bc5084a2ef41f98bc101ca10cc5e78077176206f4046825d178a19c407e8e7d08e23d045e543f3822a) (ReplayFast.packedGroup 6 0x36a48d38d3a988f311c0024e0fa21a0d5a6f6c60b213e183220dc08f054219321c4c41b0712105a6e8c6b50a69358e2a4850492df17842f1896e9a3307540cf4a958b462a5265fc0f51cdd2a0e68c8d63048234da444c0e1111128a621d84029097024c14b42b7847208fc15b8296909321244258901023e265a4c9d1b51325237646e82fe932b15ac2a649738312445c721496d92aa230c09289b291bb25cc46e81251451223e46b812513f1222e44588c2800f06a4003488b9506231242fce29181121560df81bd19550d661ac888b024a217a41bc96d106e2152444c40908461d42431d097207d211e42388890242047c4ca4847911e211c0928862995f0cfc4aa4a83867e235a46dcc412322323243bca830e0920de43b88db024620da43bc125023e21da155c2af0556349264dc1a522c50bf681982fc9923044c9164c8f8e661292616c45f097e11da611c5ab14052ee60da8bb897fb156488443cb88620f2a5fac5b31f2d0fe61ee90a684c70fe41314be1866a32fa5eac08f23b9296e0688a5a800f06fc0034bd3848e405a5e7c42b21b12f362039222979710949184bc982de394a037c1cb00dd2f1e06d91c08ae306948cf41d18c2a15c20d1c1d103452f161a88e8e870b0f641c24bc38b4e3ee233cc5a30cf12f062d28ee294c303a47ca4a5b869a41320cbc4d3032d294e5298a610976296a5dfce05083520c62a68553087e20c25dec0f11f3d09ee24d827a9777016c7224bb981ba47da09fc1bd027d288e13991d286f30db41bc85ee84bb288c12e8db885870b0c11e4bb78b5a450a5dac2d30ac216125d9c2db214512662cf859b219a126456b4bb187220b242bc40a9864e02a486b4b939d2a3742599c5b9198e14cc597cf010a0907860f08750962f416c2e04af5895a3c822bccfef0b810e962d283a486cb15e41b24ad58ab2189a546c12117e92a0e750916284fb156413e446d824a11b24e3c173010d238e2b3854c9133154c2a682c10ae91ae60478e8884e31ae41388bd2911b0b6c35f8eb0844709ac11148798696159c54e486199ca32540aa8b56908b0b6c6b247078b4a1c1a3d2ce4d22ad12361a5848d21991d2e30b833323c11d260db81ea8e8b047c09188e28a47148c8d745718b7613342b88608891b185c1c7838d213e182a188c6ad0e0212341884733833606840ea849e8daf10245c946d397ae32ba35cc09b04e2323c13b8c9a8d6b3de41e7468b85863d6a338c8450ce2048409288608ce3223408f8992816303c405846698c3a3f1a329c5bb0c191946782860c8c9f10b47f44629866a099c8f98eca8c4b042c0ce405580aa02b2310cf7907a5166644c89c68a5f154c14d843b210514b602380dd034e3f940c6452984ce0cd414d446f8aae2e32217c1e3023e31b21f9c297053a17b42a5841a879b155c88743a582421c1a1acc35911f6047c4c843598242048c45d4345813210e480242d580ca01a461142b5950612ec546427f8bda0e3a13dc1d52249097651183e5173908d6199819a843f049484b846c842309ec78e82f8841715742a7420987d6075e2ae854c8237076c26d40e584ce154a05cc3fd0aa501de21381c70c9101c6163900880db053c097865c80d703a4105403f81d63dd2016c05922cd009e16a8574802f038c8c7400f81e60a1c7ff400d86060c142e9817c800b00140358ad5001a2ee415182af0552090c5de8bc117762edc5df83712421003600280b9001a2f04152803f1779003600280b9001d00160028425178a005c06280c3017a10a45e78423001a2f1c5dc83a524423cec5e6400d884a2f14213842917962f3c2968076800b00340028bb9001f003c5d8801701b2030c0358ad51cca08f472b8bb7049a09445de8bcd01f214a45da8bc5004e1cca002c00d001e2ec400b80d900d62b540318247177a2efc07c8371176a05540db806d0c9218cc01680051cd101b6047808d22a500b600b80d9018a01ac56a8ef500f62f0c1ef9226801b003c5d8801701b203140358ad500c62f040e1802d177a03e45da815500da2ee41258243179a00345db406d805a2ef45e0803f80d62b5474b8bb7007e005c3e8800f176203e45da81550386036403182511d3a0af45e6821f1776149c904863721c500b60358ad5049a091c0168bb7042e2ee2016c017018601ac56a82472431004e27583f2801b0034324864d1cd218cc345800500263bd403d823517860f7c28684d91789003600b800f176203640358ad5001a04f42808e0f178618e477a400f801e00b40a6401780da005c5dc806b245d005e036921d00da01ac00b8ad480df05840a3406d977a08245e6806d00de2ee429487d080df2ef40368071005a0394037842908462f3c5e382bb0132035a037cbbd042201bc5dd82a9243601ac56a80630a5e2efc5de8f591ec103960378bbb042a0aa40358ad5177e486c5de806d00c60354210843d087e2f2c5e780e5192207145d840e5811e194434c81d680df01ac56a824304b901b608d8bc5042200b413f8bc700de2eec04b8ef11dda2ee41a2806d176201ac56a80e50c520abc1ac40e5836e070c072406f978a08441e6806f056a2ee2037c11b005a01bc15b9054879b09fc5e38bc5079a3a8c5dc43cd842201ac56a8edb0da639dc10a82a90c523bec5df8bcf1ec21e9415c8ec684ff2f14212806b15aa))) (q (q (ReplayFast.packedGroup 6 0x645f74aab803243ca554c01921a52a9e00c9180954b006484f4aa38032459a1a3c019068d2a7e00c90d694c700648734a5f803241aa52ec0191de1295e00c9006949b00647f0498380322c9a488c0191f49035e00c80d6806f006401b48ef83ce42ca476c1250242215a43cc4b317251cb62648fb08e2b04948cd45359c0a14d2322c1190945181e00a8b5e8b1b3e342c690428c03166c1d48ea91ed5154619b839486a715b47c4432b824a333a134cad90a9d00562ef801513c1065e2548f7a802b065c2db861304d200543228353096213241958a9d0aba159c5f086070636005438a8551089e28ca2a8c8ed0aa2180218dc019205a38f418d8e2e8e2b164c2c88a4d22fe40da303c9850a7a25d44c188b5122233543968bfc8aa31644092871486a709a40cb8e510d86164c2c883530c0e21e42a888ef11db113c4754879a1da260a361c4ab07fa02e48e584a286a7065c7c48d2d2002394443c864506a6157413486130bc212a433c8f7b1e5e3f3c18c8317029a1dd449084a30172419c29b85d315862a945638aa1155211c479686528c0f2934300c44f148915460929036832f065c12cc5bb0ace15342a78e0523c5065e52b82690c8a065c19585510bfe09642f6854911d91546134854d21ba292212cc01904d2065c52e902d0c8a17fc3018fcf0bde440412c831b81720ed4135831b17b5096600c826909a2134c816856f01ae0364322832b159638a4604910320c22a8c54f85510936152c8d48aab156e2abc0d482588aa319142a98acf063e102455581a911d50cae30086070a9a153c24986c2832f295c13486450aa2065c2f4860d0c1e0cac8008ad0832f09a40cb90dd14bd065e00c82690c8a440452b902d032e17ec52f8fb101720ed42cf826b17b5297e13486451e5e4404816910311e2017c6b14197a00219141348f2f032e05345534a5d88fa295e13484c90c2a12a474485510f22166c7d8849f1493152483348f180322f5c8d580368cf312a433c412b85ea04aa33cc4c91909154600a830510f20cec13485e5158a154433c86c706ce077c848847c8aa32b142a88ac714ae19141a988f114922a942388ac31c0a15342b3900094933d4c712814b02c22a8455481a51559154613486450c02181c26485511283298c2278a4890f300544e048558ace1d1a38bc4c91f791c56234871519a9154625583fd0aa21b0e18b85ee8d3b0d442b7860a8ca73acc3618bfc893313ac7c440158ca600542648268802b0054134c5e113b1005600c86530c8a0d2c5b483330932134426982690d3a21e42db8a9d060246942b7814b01ae036400a832d0936154a00acf470bc617842a591e908fe2ad45668acf15562b2c03382af084a024442a801484d300641a58b69091a1d2c598859d200e09a472b469d86120064322833306962da432984d109a6297430b8a5f07220b24869869d0e2e276a34ec5930bca261c4a090b5044e1a9434e862d04fa161457ec2570415297e00c861703f605dc06b8ad30ae6152238bc653096219141a583330c2e162c2e087170e7a077c3168391059217942c2844f0aba43744e94a5d8c8a297400c85370f620d2c5b49113224d2976329864506960ccc30b853711db191428285030bde017c255849308fa2f8483083b7159e2a7c3a98409154625f4522812511d5194e322834b0c2e194c4768a5d1dd63bb252ece510bc2297c29c8a5c91db19141a58e510bc23bb47758a4b14be23b457e812513013bb6322834b0c2e3944307865320023c24568ce25154f11f45688acd154e11c44eb4eeba19a166c25491949d13159c83a46458bc626ba13ac325033d096602282750426027432282589a9b11c47444c4da2be051a36bc6d715cd0ebe1cc83ae95fb162c2c89028898f347c5d482431a9907ce184838a83db31342638afc816b07cc05a81ec95bf44b462e486590ca06ac56f4db7820636da773c425078d36de243818c9b6311c464c4d439b6e350c2898db09dc7185488d462f8c5e38aa76dc1bb03d537862dc85d89b67159c6f04cab9b6632aa6fec5a1064e407a246c33306964394246476b8a9a154c160901e87f31dac1fc8ba0985346f47708e5097832f0417d85930b2e333a10bc2170a092fa66fe83450a992f762048724802f369c6cc84311b3233d465480171715267e4cf8c2897371d942568416934302545cd499f97d206ac0d28bdc9337267c4cd89a09d9f12a42324ecb982a06ac67a466f873e19ba763cdbf07b2370275cc46d024a0bf2754c49708720ea2012c4e1004921162a088449d47196436683b0984716bc6114ea18846102422b8ea9014136ce6d984711b5928f622f8a3c9d2f3a5c26b4bdb8b422f5e2318461006d1b4e5eb86d3081a2f6a74bc4dd0c2a182a660cf01046d32264ca8898990b185427947758eea30242844c81882a3e7a592c0e508761d1a589c1fd01f5096e10a82a904b517f627480c5018217f426d4b1196262c940db8b10986b30d40de81b70386330261acc35036a06fc6444c35990a32025bfcc3516fd3a5619a826705313a3e2d3812510390cc60ce83309d132f2c7ce8f80952f025c54b4e75811a39d2012c42301d600947754e7d83a60c8c5a749a993b628341e089fc933726a425f899a94b312dc2598a589cbb411c2e04e578696394e1998328991b06ec0e28c8c9c8b) (ReplayFast.packedGroup 6 0x17fc5aa49438ab2155c4a145738c2e0d342b9493b85ae24ea70cc2571c030fac2a94ab98b76159c55c88e29adf185c2dd856711c63a243058439069e135a55ccd6f1c2923e655c88f908be23ea6ebc55713c52ae622e845b1205085e11d8f7f042d239e16d8ab891c3238422788e682ef05dc0bc88648fff0ff43ff457985ae15e26b7c4931bfd25162ac85571289296e52d8ffa98e3159c5aa42618c2a159c2a78e891dc609846b747298ab21ca25b9cc7116e529f61c3850894ef29dc53c8eb714f937261da850886b73df430742bf8b360afc1ad4db98aa615342b78ffa98633c241d0855297c72f8c61880049b5b08e48b28e009adb13ac6b64d6f899e0d526b6c651039a183269fc149233118461368e3101a203542b78e970c2133ee8b48dd703aa183a624cee1237a1832443c19f03a607543064881910e2202622cc4718890e1e74083869833180c8d6854c981b12046d1435b9c720d6c2504b558a9e025c6068036857f0b1c15f854e8e5b110444c46c389921cb436188b4835b078c0d64b3994222d544e54b23a3922c3253dc6270b1a29ea56ecb3907ca312236bc55d21b90cbe194832f06b91b4e61d86d702a61b4a197c32903a60cba317ccd70b3218bc448427184e2054c56e415582aa2c8c5864aed98322bb23d0d1550f4126564ca8ffb0aa52a464d8833f1385144606a8e9a8a1f14442878d3e8aeb030c06285748b33166450142b5856a2a4253dc5df0bc229ea66fcec707c60f746dc4cd793f232864e2833f136531fe2a98dbf0a9925066e48940971f2e3c1ef8dac985f14fc5af4c2787ba3602547c4011e4d2a2e0e28cd6856b0ad454784b315152a4615a8a9096ff2dfc65043fb87f6154a57dcd6f16f128f663f8a3d1755267e4cf90d491b70f7c67d415591b6055c0aa8c26800f35e466f8d5b1b6a31fc0038c1e90cb21945a343db968a43541ed8be3000a2bec0d38c2e9963420444c4c7187ca0f7c6b64c3b9c323fcc6384afb98760f6c61e4af995f2090457d4b2199622c825efccb702a631f25cacb9507c60f945d54b23a3222c8a440c87d089e22024cfc99f04862f7a60cc3df1831221e229844d110d3e3670290010a993dfe15e85230a9d3dae7b58b56963b2c741f28f7e9f070b1c1c64f7f87b22c7a6f0c61b1bc1366e7bf85110a26366a7bfcd330a1e34f27bdcd91081a30527bcc5091546154a6a3cd4907b2351a7bacd9507be2e1a7b5c3df1a652e7e70285210a992e5e5cb83d9173d399e07c91789b7f0b041364d0f804e153a5cacdbf07ce2e52683ce9d1cce0e425a6cd07215a2d341238d0e9ec318142de4c99969a0f7c68e4adf9932091c56f4c9998a6054c64c4ed38a0209726a2cd4516c1345e1ef8d169a8b0f946a3468d81ba1a325adcb6107be3522532cd4516b5060e1bb818294b3149435a4205818603441024a559da60812529ca5514a629645324b5b96b60f645ae4d4587ca0f7c6a24f59807a00ec0024ae995ce0f645744b7396e60f645ba476d81c607c21fcc76d07f13d4e8ae8f528b9f173c8684f5397160f7c6cc4f4d9e8e40047c44e838a8e417a2e7d0bb0b9d046e0ed8e8302351c4e38985c09e1b16bc2e14c9ba2e6326c7214e01858a182a65ec1b91e6532e60268b56985b01347c3829c84bf44ec12f487b8992380241cc2db1d611d1641c874510f523b611d8021010922d62cd8790832723b441d88b4805700ac0c94a238b6630b2297c0db144507be07581ee84eb074c13a42638956098a0b5c16b025d0c76297854e81530c740544af18c322bc25f6c44123f92f160688bc4870b03841c24b338a8e2cca5f5c0e9241d00fe0dd803e83df06ec0f741999e1a0662555d0e515552c9e6c883d91b31298e2cd8b26947b054c65c4a3b8e821b1c39e862d05b2415c5fe425f947a28ea0c1c18304be48b20c2c1ff0309097e0c281090305064e19a8033003e2aac531825f0326035a453c8a714292f7e5f68bdf17d632f2643c5ad1e990ad615a84b7190d3d362d789fe9df73bec14a4f3b81e20a6227dc1d509f51db63b683dd07c62e4279ac5ab0bed16362c68f2d8b22119a793c4a9191d3c7610184f4933b16bc2d6899c9e230ecc2814f098a9e154c2b684028a6714cc1cf90b09e0b2b2c24f437586d60dd2780c2830aa53ae6233845d08b626642cb845d08b63ae44814efb9e960a6277bd1210a093bd60c08cbf02fd3bce09287069de312a42f74eed8182441a775cfd50eb1383e1cf90ae9bdb136c0ea84a49ba3042c0d046c19d1a1b047584d8d8aae45f22bfc4bb0b4615fa696c2a500ed15fe7d4857f0db90bf622d812505fa11a2667c3091b45304625684fc981b10042a64a5594a612dc25f8a5497df15a42b580d697b72f6c4e04be98ad2421421b854c97b745844f045358a6a1532101c0c501a6080a575caeb0812101c6064aeb9b1a103460846d78dae101c2068aea97af183486d860a97770ff44714b31a3ea1ad2593c59f1ba120ee476883a95a30d2c30b90cd223e182a1d2c45b074913ee27d819d05ea1682567c4c91dd5006600c8be8952f006454b49a180322682566c01917b52b2e00c8bd6891b00642464ac780322eea561c0191bd92ade00c8e0e9063006441840a9803202a21a2c019068900b600c802c956b00647ed4aaf803246a2038c01900e1066600c8198955b)) (q (ReplayFast.packedGroup 6 0x259c182842f042a08941168e8d1ab21a8414682930d7e300c74890b3034e06e40f380bf199a316c6e88807032a04ca10ac9cf05b608542844d5985b63a3436086a1142e1afc57a8f2721652dee25891390be908564ef854313ee0eac18282150a0236bc46a821f1379085613790a90a0a359474e8225051e020c1418d3b182a2e2c6ac821505522dec75d4b3196620f3a6f5c12513ed20762d3881c822b10346f58114985b1cdc39a87011ba630b27d0c52120013a9e8a68ea69eff108c203874e86470c8c7ee4bf78cae1b44238843117ee11ca7bcd10b1c0d35de0e681cf1ca1347e6bb8d1e9e3b394454e84cf1d01228e16d88a28d172a743458f889dbf035476f4b799e8e3c741ea4b61810e03d48dc4a3d947a2b7c5b0824916f13dc615e87d1052d3cee7b8840291cf3c9447380869e5b468c0434ef18c32376c778906719621cb478e4621972a09742e5862085730ae454e4cd3858646bc54e46d38da6274a5a2d0d507be2d120e4c3d507a603140e44b2996520f7c6694ae5981e0f7c5724f0d9e8e40043044b89a1722e22783c5e920453c1663183d918c93bae03386b88baf151c2eb4ee38ad2153a35cc21505521ae20c0c85f03013a8626b860897c72f8c1ec8b449bcf45948ab8a9c9b7742a401b822d0a092e5e5cb83df07ca36ea6eccf3b1df52d662ef8f0d0aee2d626d9c4ab1cbd36be605831c903f207c8884d8987fa456a1d3cf470f2a0f4c1d3849e991f12ac1fe8c8e9acf156429e855f1acd36162ac8d67a04e44626aec5a50b4e25fa6a0c5591065050e11c910b02853456145841c98af029c07d4c47800a311c13b8c56931b113c4c64d09a18242f2653ceeb17e91dae1fe876a84ff17a413f41819e5a0602425c09710951cb6396854c990740fc4cc443f887a10fc3074a8b994e2a2c6414ca7837a07046534cf79d020fda668cdaf0a2e3502197c267065d322630e83331bb530b686f820920c5302e1fe80e4868f099c2c48b251f5e0d1a5c6d03f205606947ec4b5584ce1d1c2b5832e84c32154130487b8ace21ea53ec615230520c681688308aff16cc2bf4269864209a2478ca7d11e12d2e06a8c8881530254054452d836a14b240ac26717c2205259bc5671dc5136e68484da952b164c35090b4951f47d47b8417987f205e45934a7d812a02642514a7b95463c12534c0e11d4123de3788de6888b11147838b4a91d345343ba462f8bc2178c4db458d8ec236ca29ac5bf0ab5129e092906d19ee1702237c5590aae248a0ebc1d70a82171c23687370de214241d585350446129c2ab8b5f0b1a178c4d9446d92c6114c4ac41d788de14242df85050a9223a41d581d70a8211b419b82231f4a28bc3178557094f278c464821f136111b62e387370de211b4253446f8a1216fc282854911d215044ad846f12d123a60e885670b76238c38b90808a6b14147bf850907561bc42df85490a8211b429a84a691cf03dc14e48e18aae1564489462f971a223c54a4607824a235a253c6f10b461b745c68591002a119c2268a6888db250c2ab8559114a11b448942b183ea07ec34441d78a0a16fc28482b10766075c5f8902d0ab6129c1fe90dd0172099401b8acb1f42045c5668ae30b79129e2df85090a0a075c2ad8f7f060a0eac18e83570c5e129c6168b36894f1424253828511d1156e7bf85350a9114a61fe90dd0956039444c844101a6191218ec33504ce0c72293c3fd21ba02e4132803715963e847d881172419129e2538b3685630ac42df81d711ee1424111835707561414816854118460c147bf85c10e6e1bc42948d8308fa149c0298b368a53335c71585988a4f38a488183b715962a3a253c04d1f0e0a5a158c8f70a12075c1118a2f0b7e0d5c13783ab0a0a150461191031c520bdc0d08a7d1f52149c28f83050a9a18bc1d091ad091e2a8c6c28c0b1a5e33446c485c300720704033840f05621d8a1dec5ed0539088e1de80590a51075e28483ab0a0a16fc65683051efe0b94303853503ae0ecc1da90dd0a3e088c1ab862f11d1088e8168a9f04462b320ebc5090a0a32b4714885f220641847bf86070a6a0b942df8305205a15045b88a831f0a014c04080c315962a8c7bc8b550a3e37f425391fb094a24740eb88e10ab6239c5af48e99a2a34bc1208d5c8c0f14146568f7f0b7e0c1417285410a120eac30388f716e23e1407a90891ce60ed41d98a8302de11f42e387410d8e44f406084ad1bf6381434a84f90bd623a42e387370de21ce42d18a7b0aee16046b348e98b7e147c2a58aab033e18bc48e8dd911d123de65685051efe14d2303c50505ca3dfc2df83050c0e11f454146078b7e32b42828f7f0ec236cc284906105ca0c142a08b7121123e1406080c503fa420442f8e290a9a06742ae891d0c0e23dc85b88a484470bcc1114f2d9f0a03d40bf438987fa43742ba8388995b32b42824de79e5a1b72303c557089a181a3b0c5211bce15320ebc4b10926075c3b042238a0a3dfc1114fa98b7a0e1a2adc8f70ab622b27d2c61d1de123a645690f911d12cde59b8d14962f16bc58b4e4da21639327cecf2508311a268168e8084b71a2412d4f9780a637d427e4f9584f62dba7bece810c1d3c1e2228f0716b9015e02b8b2c92770b6c49d45358b76159c29a4f2783ce283a763c5590af13a6e272817c9d0315bc2b680d69c73) (ReplayFast.packedGroup 6 0x29a422b826f04e61b945b88d251cea01dc7fd8cc9064a34ba005c08b1a72109c6ac86c9007e002c7028d3508120fba6acc3e301b20314694c6e5196b115c2068d2887c70f8c69b4aef989e1ecc69a43e3818a2bbc65a8d3b07c634a265acaef1f422bbc0628d3d196a34a679b8d30999b06ac72d8da0996b0f945ab80f7196315f46934aef81b23dac69980f701de03d4034842507b20f746938bf919ca34c469d808b062a18fc6558d3d054e192c0da81b719922bbc64a4cab81ee349c034842501ea33940778bf9062a18f436486930c7e32ac6588d35073a0fba658c0f71a4e03d467280ef17f2022c06c854b1a4a0a84658864b1a0606dc7438cb382ca3252658c6931cd932ae2048d35194f152c69285011cda340a18ac05301be101420483151a69037e06f8b0f1a06313c0b78e86988f140468147b3834e332408587b2988b09cc5f0c54b1a492f6e0a7886102ae3b0c6274bc196ae339446fcbc7029e237a5d9d19d1a692dbe0508273201e349243ec14f10fa2182580c50117a52ade66489c79c4a325249ecb0f189d23f66728b5711bf218443fc15710fb382c627483b8c2616dc7c48f5b0c1520063aa8fa308c916c628283fd0b611b5e2e98d728bf73cbc71780b904d60ed447845d99c5e02e41328fc3076a2b2a2c8c5b9090512de2dc85d487f7293454b8e96872717ec2a7435da3121a7c71a8e7b1f4e38647dd432fa2e23bea196c5910b2640da188c33b15550b1e36b85f6839b12dc0c48310830316945e040a9866e1624133874701ca2f841fd859d065a3ebc21d8aad1bd202a20b4c33704ce1d1c0728be116de10ec2ba8de91df5057e1338d0e82bb095c7008490828b038c79940c989ea03240a2815d1ed1051665381450c3203242798e1b0c32176428f85751cde12b40af81810a11057e2ba8086819305146598f75028a386c30c85d90a3e329c27985ed095a12a4659859d019205a40e6815f1bd215d427a89d7058e07fc0978ca510d10b1e15d8f670a220cbc62341cd858a08fc687416989ea072c6a5814b029a07fc00f80331c52200455b825d17b6360a0afc14516e2051470d8cb30a0209744eb8ca7028a386c30c85d90a3e167429b8cb309e612b42f684f503be15740b483931956057c5ed86530652099c4904169899607348f882c706ba07fc0978501194a2bac43e415f872627020a2ccb3194e186427984a9095a17b427a89c71666051458091af11be343c2a5815f025e3c6c0b48b4d09961404369885710fe21f441d8c3a82bf13d430c84f30bda12b42548ca7138e32cc59981451602237c8d7816902bd237e06a8b4b058232c42018dd904731d542844169988a09720afcca70c3213cc65984f5138e2ccc687854b11fa07fc1ae815f02d205148d78b010a6e12b40ef855d1aba275c6558bdb04ce02c45a6850111be2ecc329893c828b18642798b33095212b42f684f50a321754281906713ae167442f8e29220632c45a581450472034c8ed8cb503fe14444008c46996b140c7788383168e064e0c989d4996718647d085d50b7240024e3c0f5138d2ece00a81df1765329e27a8e511be20dcc7f68d7703fa1a22622c5011699237e5198975146a311446f4c9b9bd62352623cbdb195531160928c3a9643126c8d641c98392393c1e9803302922c82621ccb50ba632ca138c2711867311c6224b3b811e3d7a125c24b07ba0f9c59d401d803a00bc1db4c038c3a17b41b784f89803069c60a4bfb8e5a127a5faced518852dee7e58fc896eb15647794b5d83b629325aac619230d176e2dc85da969f156488c45d78bce404c2e1434797e20cd4133874701ca0fec5558a9f23e20d1c5aa431d8b72175a111c2670a120c7405c82229683151c2dc90b11caa035416283cf198d2b86309881586960ccc40a4ab5866a2052550c6a10de20bec2cb9020942f14f46c249cf8b4e40ba4b5c5411d8d236e1ef868090f703d47c247d595c20f7c600478d8d8e1aa43598c9a8eeb25ac4ba4757845a08ac01b473b81fe1e32345c5df10922a82340cf5900f5092e46d8b408493092c3408ba104922d72340c2530d01092e6ba8b75049634a22b6c5a11c0e045c55744cb81e23d2a18dc39907610856291868a80af38bc4fb83ab042a285c86e855d11aa015c5078ca71401085646a8a0107fa238c509896721ba15b402b82151c5e118c26c89f70eea277c23e8bfa842b3ec486e85ff0c06465c7d881d506362d3c2d0405787fa12ac3ea873b0172085410c84cb093e166c2cf846315962ad402b44cb8e760ff410a82250d86285c05c82570a9a15743ea84cb16f62fbc6fd87590136029c34d8757125d1cee3618389895614a41c44215842a24bc16b887b12ce169c11390410ab20cae6c28afd1bbd08563ea832b13d612b4838829304290cae43d873b139e0cdc7d289f7141211742d2855713be0eb419589668e770d84130887b0aae1cec19a8b5505de259c61989f690f7177c2f08a1710f62822426c2570aa51b0616d86c08e77155c4de8a17067e177c72089f68b63154c5a58ffa88ef116c1e643c388b616c425d8bf5194e11e43ac875b0eba1bc437d87191c9211dc271804b0e760f0c7514807848609045c18f871ac110be7028e4f082d0a4e19a8c0b0e8e099c5f883fb15562a7c1638fbf109a0cbc6e78f56842b273c16d89bd080a))))) (q (q (q (ReplayFast.packedGroup 6 0x53c844814f00222d5c0a98c4f021a453a08acbcd1a69037e62f82771a0614040d140658f66313a008c0111a6d009e3128cc8802300440328d33078e2fe401381151a6203dc693870f00d2109420680df1a5e04b437140df81ea339407b8d2701162fac31e80de825b011c206839907c6121c0968cc9093634d466186da825b103407a8ce50a5a03f40808c4f009e04b208ac02701ee349c0328d330afa34f42c18cab1a75009e1e38bf900ca34cc00880c5018602f45ab818f19ca295c693802703462dc408a8ce500760f8c1cc82a1178e053c10383b18c821b3c1d84207817a03140618a571a4e13ac392826f04e634941038ffb0e963c3a150c03b2189009e00883c7017a031406180651a66063c6728a571a4e10141e38bf90022102469a8ea90186160c2be8d3b1a7a152c57185a10c06009a0c7cbf916ae00ec21283e301b22acc0ef83cb01f60a84320866b0d061b8437482c9178e18cc1d78d31031e115c5dc8405081212f666491cd1a69063e045842500d2036455884df1c2e121c25e8409081e34d424d8cc9034e06d40f4818f0c920cf48f244bd81b20304587809f179e2bba1d7cbc70c6a1b3431986d1007610347c08bcb161e0ebc2ac874c878f019400880ef01e603c45ab8d2705420f1c6988b7104a6140469d43ed86760d8c5f5838b0fd50f1e0788ce501e6349c0778b571a66109403483e301b201047c9807b0a1a18cc31b86c90afa34f47a08d2f037248245e686311a490a866728bdb16ad019600880c500ca34ec1508bf901e6160c69342a1818a00440328d3b104e34c420682a11a4e03e407b8b5707da15ec69e83c72246180c6f443c79a62103404d8d3b00220f8c06c852b078e34d420c842308ae137c7768e2d0a8227aa1f6cce50dd21b9c31b863f10fa24f21e3c4971d5237cc70b42a1802203140d1806594b23d1a008c0c51a7200442708ce501f2349c0328d3303463e841ea8a631c19068e2c18d3a80cb34e422780651a6a030406180c509c233944888bf901f2349c0d18273078d068e06080c3018a1384672891117f203d45ab803b00c603e4693842701b21c9432086d517a62dc41688751097a2f2c08ac5011a6101962708ce501f2349c06080c3018a24445fc80f516ae109c1f1839d08120b5c5ee86410c7a1b5436491a109660fb2008cd3907c60194699801117f2068c67280f501f22d5c693803b022a34d46ac82cb14d1045607a8b5701f2349c08a842707c6036415084570dce18fc6228724854303e469380f516ae022c034842707c60364060840d0a9634c469282a10ac61a5c73b86990c6e192c83d8bc7038232540a7916b1991158e7368b011a05068e08a808b00d2109c1f180d90376068c01f864d0c961b941e58e7708ae2d5c204840d01ee34d46988d270b06329c69d41a3822a109c1f1856316ae03dc69382a5054234bc692866f0dd21b9c36a86df0a9634d41ce84092342193c1f684711992121c64a8325034519be1f180d908ae1024318c54b1a69158e0dd81150aba109c1f180d9018a2ac455983cb0dd21c3422b84050812103c2068d351a6242042a584870556131431884c2879701cc0ef83e301820f2a08ac42707c6036408a8d35073a102461541159a7a15f469380f701f201a408a866e879718dc46f41158afa349c07c8ce5037603dc5ab842707c6036406285610ac6045469883cb0dd21c3422b84c5080a121c84043cb87c6030436a863707962f1c64a814f10fd19be672808b07c6030401f8633178100460328d331a720044337470f8afa34f2337cd3501de2d5c387866f1a611c3e7bf86e70dbe2f32337c55301e603bc5b8828b0a02456a1e3c57d17c102de2a58d3c802303c467281bb01e6349c034842701b202dc2c1857d1a7634f42a58d250542106c00886d5078d00460798d2700d2036400883990c9634c473b8ca6878f0f8c0798d270afa34f421380d908ae10140788ce5037603bc5ab80c501820f1c39584710a1a32542a585751a4a17c45ea870f098a121c8ec8402816f03c467280ef16ae01a421383e301b21b945b780f31969019669c8d290cde34d405b8bf901e6019469340b79a7234a43378d35016e2d5c07b8cb59a4e0a9c1508be197c234f205bc66f1a6a02dc1f180d900ca349c07c8ce5196a313c0ab81ab1e8a2f1a65ac42707c60364062887d0c761bb465a487d80e60f8c0608d85178d19be21383e30182360c37486e70c6e1b7c31f866f1a4e03cc07c80f717f233945ab8409161e21f45e34d85829e382c430466f854a0a846978d251b0a19bc6984d858db6121c24482751991360e1f180d908ae10242038bf91a6203cc69382a71b0534a669c800b17f203bc07980f116ae349c694857d0b06019469e8d3b1a6a01d47bf8d309a532d5c0318ce5084e0f8c06c86e516df000c73a814f10c245b4664400380c61ba43728637007e000c03d40658afa160c69e8df71a75002e69c842707c60364062808b0016325403281c50c9234a2005c08b1a72109c06c80c5018602f40058ce501ea3bfc5ab8d2700c6361473a807719922dbc6974d838b0634f403a8d3a96df04445ab803b1a4e0f8c06c8bd31b5e2f1c31a863f16de15f46c14daf829e45b26c2c3e301b21b9422b857d17a6360e2068d3d00ea34c26accb570076018c693808b084e0f8c06c80c30812) (q (ReplayFast.packedGroup 6 0x2d5c016c14f004f0004043400b80e6077c0ab8c4f1d322182000c0c100b600045fc80ef00d600045fc80ef16ae03cc693802d1a72016c67280d900223494005828b16e100460dd84e1084e2f543428474801700045fc80ef16ae018c0798d27005a34e402d8ce50376138421380110b3a167c06c80c3044209b46fe8321199234bc0468363238500060168d3900b633940dd84e1084e0f8c06c808b00ca115c37386e50dd618fc342800b03de07ac04f814f0002011401d803f1a062d5c7858d27059a028a005c0a1189e016c672800b0182069c0134065881a019469840a1805a34e402d8ce509c2109c1f180d9008606ac06f8d3100ca44c404f4065801603142028409210234d202dc02d1a72004406280c10186244407c8bf91a4e016c62780650cd602841378273040e349466481c1044209b40d481011e55028603286410182030c062891117f203d45ab803b001603647c08bdd014234c469a84052101019602d8c4f0182030c062891117f203d45ab801107c618dc5e38153192a051c69b405b8182030c062891117f203d45ab803b01f200442ce859f07c602f4086805b00ca086c5638397166a08bc280826f1a6210341d88f8080cb03d407c8b7080b703e407a805a8017121c032800b199204ac5fc81a70352339462780f501f204b402dc05b16e104b6008848700ca002c664812b17f206a4627810d026504ae00884870016332403280f119ca06941e38c4e801700b469c84270022030408b8e7d033634bc19381c71a4a002c5fc80ef01e603c45ab8d2719ca2f5427083630d0a1db4035c14f11f9002e0088e7d1a5e045c060819b064e34940168d39038e109c06c800b1a4e03e407b8ce516ae018c1e592088017004403281170182066c1938d251cfa34bc155802d1a72071c06c82c904e601ac5ab80f519ca13840058363035607c4627814f009e04aa035c02d1a72109c008859d0b3e03640398063007622243a88b711a6a10342b68d3080cb00b469c8427002203640328bf9011601ac67280f501f22d5c6938063007634dc0968147192a068c8e78cc9040e063c04e8d2f1a5a18f20d1c03b00c6022c336864301760b2c04e418f9cfa00420a3c11300dd04b60168d390382071455b406b80ca2fe40168d39084e00441f180d903be13840dd806b1a5e324464a80df1a62051c261870d0d76196c3438da103d6313c430812d1a6d051e0168d39018a11c479b8d3281bf10348988b2a80d700b469c81bb09c2077c0328bf900220364060800b03d607bc0a783631a4e03dc4308113028d002e0168d3903761384045842707c6036433f86870e161bb426284570be6102469e8d350a960aac005864900d234ca032c02d1a72109c00883e301de03cc0788b571a4e33940318065192234bc1b181ef07da19fa032c02d1a7203c467284e101e6349c0778b5707c603640628c9510c21d24341867f0c6e2fdc44e81a31a6615f469884d90a4234f2016c01107c6036406f8ce5031e00b4698831516ae0e1444e80410c6618d431c86670c7e1a141508cc900ca2cac73f81eb17f2137c0798e171a4e121c1b1818d1a5e040c035406580ca2fe406f8ce5054233240d28c4f00220f1e0868c54854300b46988315070a2d5c44e86330d9200440608117033a2c541504065805a34c406f8315070a2d5c44e86330d92339400880c1034e01946648d35022e067424386da862b037c672801101de2fe418a81a7035633246278117009e04ca18ac02d1a6203bc5fc80f71a4e004406f8ce5031e2cac31e86670afa34f418a8c911cfa1b8c64a8db719910c5607b80df07c6106a096c16f20dd00b606f8ce5005a2d5c02980ef17f234dc1e380f71a4e00441f180d90182030c20d8c911cfa3254664812d1dae0c5220dcd2719ca34bc1c58ee4878f069c0d58cc916d6313a0c7c1b9036e34bc035cc91192901960d58064805b037c67283c7192a06dc039838500c6004406c88271a6610940c780f31a4e10cc31b841b1a4a08840358091011a34d46648117005901ae008807301be33944138d33031e03cc6938063078e32540db842501b20e142198637083634942cf852b1a5e01ac69e8bed022e403a219c073086514ae03980df19ca209c699818f01e6349c212838500c62fac319843396e214040d143c780220304089814c870b037c008859d0182053c626886081bf037c0a78d3709d611fa06fc3851a6202f406280c314ae349c060891117f203d45ab80110b3a167c1f18bc70c661a4c06f8405081234d41d08b2119920f1c3a181a9189e043402e8037158e08846818e6d1a490f1e00880c3017a09bc13b82731a06349410d805f153e09b206fc3e301bd0e1605e80c50186295c69380c112222fe407a8b57002216742cf83e301b210341e38cc9070a2c6462f81a904ee313c681810d158e0e5c8634385878e332406080c3018a24445fc80f516ae02f452b8d27002216740a78c4d192a34dc0a981bd189e15f469e84331a5e0a941c282771c3e340a1c2c0630afa34f4008859d0182053c6268c9500760e144448d331a6a1e542908bd2878f030406180c512222fe420680bd14ae349c07a8b57040e1c9431e8d370d9213ac70b827b0543121c1504207802216742cf80c304de09cc10342a18db634d2103cdfd1a49068e5ab83e3178e2fe40798b34825b) (ReplayFast.packedGroup 6 0x34c40048c4f00160004075809501a6108421b8439087634cc69c80a31a7a06ec27081eb034a1d940568cc916ae007c44e8f93033a18cc243870b0abe131204ac09f012a1d945ab4095884a01bc698839900d2026c04a84b1002633940758009189e012c1f5800b15622acc44e8f930c661b443338bcb0b6a02bc26f827b1992023408081b5034a049c0c68f1f0c3e423422f82f109fe1cc2057c00b00de34c444e86390d0a10940348095002633940758d3701320024627800101b6035c14f80b7199209ec24d8b2109d2137401980231d0233ec3a380ae816f02340da81a5028902560098ce501d601bc6988009189e002c69c81bb09c2028c0f581a50eca33245ab83e5113a18cc04a810b1a65025603780951a61028e04f800b00de34c43418637113a2d5c36a8d391796009e0768026813701bc69883d9013d017615980b70555004e04f8d37017e109469b805b001601bc698801316ae227431986570c6e039c031800108e634e4275827b068a332414f808d037a193202dc009189e03f407f805a8027004c5fc8d3702ea3c92009c009189e004c66481a90021004e69b805d192a004c69c8009189e03fc0378d310016026c04fce051a65026e1ec842508e611c432f86d91ea901be69b8009189e002c2478bf91c0a34cc00880e1035606a46728cc91e462d5c7b586810c66017464a8bf7002634e202ec11100dd00460048c4f002203fc64a81010081004669b80a30012313c021800b00ba2d5c0088d35081202f47b583e7073e34ec03b83d30a8e11f2008c05d16ae028c0708009189e010c04d800b1c0a34cc7b588db017a18cc31a86570cce1a3c094809f19ca113c0088d3908e602fe64a80a182c23c6a008c0090016038404d8e051a66236c31d86ed084a0e8404c84eb002209ec063409f801600246278043017a103c05183ab021e028469c84df04f640542b88cc880bb028c0048c4f0016014c791908919ca059464a81151a66017469a83a1013e06dc3c480be813f038426f84e11a7209ec664844f0012313c021800b1cc6027a02ec42501c2010c204805c822b028c7918ce52112059464a81b70012313c00588271a7238142708d35081202fa051cd31165618f4364811507b2028a08acd31081a00246278043013604546998e05083223aa08acb2b0c821b3c206831a818f121c0638cc8821f002462781ab09c20282063c009189e06a408086330c6a199c31f818d0012313c0d48001038206fc69c8d2f0872297c4c180c682172fdc4e3410981d23be2022c47101da0112077c0ff08e503b62388cb31a6d01de03b839f1c0a0f3c06980011061036e0048c4f001607640e781d5192a339466481a50e9101de69b8d3109be000403b809516ae025e0ba8086812b002c04a40779a6e34c426f800b19ca01dc5ab809580aa025203bce0500ee32540b2802680ef34c469a840709be0024627800b036e02fc5cd8bf880ab22747688f7e808338946644011887246b4841840517f2038422b40099a6e0104004801100aa34c41cf9185095a2efa02ac00900022f245ab807708460252008c0410002015425680090022381420b40118022002404b8c08802301040008055095a424c5e48b57001639e414580ef1e72349c6928d3909e203b40088ce4801300040208bc916ae137c0058d331ed6109407380771a62036c20284570dd218dc00491d5188d03be27284e91e71036e03b8d3101ce010426f800b00023e7c8c28bf907422f1c69a863b08123f7a03bc04109be002c03b889d1da21d3a050c0db00162f1c05086391a721a1476d40c79a4a14bc69340bd978e036c7b640a181d6002c01d8bc70c6a18e431f8685013e3fac5dc84050979000e0dd80eb00161ba437580030c6e1a145e391d50eda2fe41678d031cf2349a004cd3b07722d5c00586d50c6e2f1c03d8bf900122cd4122872b1b360aec74f407780021014206805517f1010669b80411db23392020cd3700022f245ab80a11a6201040058077113a18cc31a86cd017a015420280c71a6a381418d8d32818f1b245e640bd801634c444e86350c7e18cc3648ab317f20ebc051cd331c0a0452050cc091c52042464a810b021e02846998d3708fe11f40b78b57229a17242db8d3b07c2275c2388d39232e1352050cc091c9e45342dc8f48812f0e7c8a685050a4a0f4a04ace051a6901de00083e517922d5a02ec09f073a041a016c5611a79002e016814f1e4a00b4005805d189d002e0a7800b19ca2d5c0a9807680bb053c78a402d829e00b46988095192a42245ab8153189e017409a4095801633940a78f1a80ef3c6c64a406b9a4e01d438740658a022dc2022d16d192900b60a78001005a0f940438b56805b2fe420683ab001633940168065008a031c7b1806b1d5501160058ce5008a2d5c206814f00ee09bc7c086470dda1d3c26f8eef0396325469b815302d6313a03bc14f001633947b18d2f008a2d5c031840d01c2022c00080950dce1b9436f82e7053e192403b81c3037e34e45e68c951766332204ac74f09be2952035cd2f012a025c04c8b691992349420c830d0fbd01960168b5717f2349c03586cf005a01945fc406b881a190437087250afa09cc69e8d250a96488c69a40659a4e2d5c206804717a60c6c699857d1f4234f202dc06f1929011621484271a7a2a9469c400b8016))) (q (q (ReplayFast.packedGroup 6 0x34c82285f109be121c183812b190e075c112901d000204d4099826f00de3cf43388d690e6e1a8408c880316fe109c0e384c50d721aec5ff88191aa504d66108c69038a04b2099cd410ce220cc29c8578825b001462c8c5b18d2109c13986b88257034c183812b108e24ec62d412b852e1e9c000884718b6091c57f4071a08a13244d08071116a46c2094c1fd03ee1a22069d04509921854069909103f22a9c10080d70ade183a069c0d309922b3c25483ff0c8904664298e8d10cd04566f883731ca104461818cd30001043e42c844d10ad042e2a384b681fb12b47e740eda2e23c0a073cf1b1dc20e42071c5b70905036e4b682fe819f04940c040c7832619c41e0885c817f054458f40bd88e2333205bd16f0a0902be66c8c0119e902ae0418ed28147326c4b340a195ca2ca40d4880e813f0a2432a409b83120d7204cc3490ef1025e6cd8e44812b08040fc857303a2035a02bc0571411024e11282fc80f7048408f895c80ef257c4b484bf12c101d60c48cd503ce06bc7d384b509720d9c1b4833d04f2102a02ec6170ace15cc74485bb00b901be072822b045a47cc200803680d711746164063897e117c85f8209091501768f38d111536298c80f405b863e128a02cc2f90d521d042a085c680ab16b4389851c8093157c46940459d0e239a020d089007f3a1c284402d99b646dc599805f1d9900ae2ac85a7044e0caa013d16d237a44742504011895a075a007c23d0b76062a005cced23ea448a004c6170fdd000e5a187a5000600245d7824d1a450026129824f16a1000e6be8b7d04a2344a000c0031a6a0024698839b00022d5c00580e707ca101c86340099a6e009c1cf802b079e42bc727801119ca016c0508027087a34e469e84210a1a3254004800f196100260e2800116ae039c69e8063000634d40488009189e002c6928b3b055a18dc83d864b1a161c4436f8435097e11341f8400f804e10f469c8c95038a00045ab80e71a7a034c06a8063002233940018d350122003c31986370cce3fc4697837707a20d542b28cc8801f009c21e8d39192a07140008b5701ce0024627803d00c60044672800b1a1600b469782b3089a3ba4007826f0ec62fe2016c0d51eb900ae0168027005601d469e839f00022d5c0088ce5000634d400583cf087a34e469b805b08fe058464a81c51fc601ac1598edf06ee34ba016c077004d00ae69d800116ae0f9c4eb40019a6e00446728001012d009e0088ce5004a072c69b816102950096699801119ca000464a8027004a11c469c8d3702ea3c4a012c025000634d4699839d085600ac0018d351a663254012839d0856009c0048c4f01fe01a40088ce50122002c0008c8b08e604fc45f81b31a7233246978e6f1a0601241f786e10c46084c6928a5f1d160c94268819e80572c1c32c402796ae00947b58009189e00f40018d351a660e74215800b01ce011403d4025880a000c69a801119ca10242038bf9177a34c2008c00100222fe40208d31004a10147cf402580222fe401280631971009601584e101d6000c69a842d037602440048c4f00160154012803f0c9a192c799867f0cb639dc0d281f119920164699802d1ed63254013909c80b300445fc80411a62000464080590156000c01584b115622acc1cf806f192a017469e8f370afa15dc0698d271bc604641dd8291062101be000801117f201046988059015609bc04981111a963e2c01b819906160c941078eb51a4901560208d3100aa325404a802d1c1e34f4153806f1a4d00b60088bf91a6602647b5802d1e4902660018d35073a18dc36a80eb0012313c0058ee7004e342c5ab409580222fe40208d3100b2024c01584e101d606ec25880030012313c00580010d0607ac0f881a505a602ac6408cc91a4e0a1c14781111a9629ec845849e80ab0a7c01584e101d606ec005800100aa349c0378d3d00ba196c3418ec880bb002462780ff008234c4015800b00b901be14f801117f20104698805900020acc1568d2f1a4a4044143841506f20ba202ac57d00aa34f202ec4731c1e34ca02ac009189e03fc0208d310056138407581bb0016160c1698d3b03e201d43418d330cb611ca020c01117f200ac27080031a6a002c02a8cb8804f009c015402d82ca34da015cd371a7200ac01680111ed601345fc402d801600246278d3900ba2d5c01e80e300f618cc32b802d192a03fc0db813c805b34e40088bf9005634cc0058009189e01745ab803d01c601ec31981d9005a06d4020402d8126000c69a842b073a1b441e4806901220004324829f01ae1104016405d80ba00047c2405d800634d40158d33085634c42038009189e012c00190871a6901160678632805701dc7a3882719b611f2009cded09a9000e0018bf900263394008c009189e06ac0084003813e0024627801319ca00ac66481b5011a000c04d8095080a01bc69880990002011414f80d703b60174697404587b210941cc806901d6012c32486ca8057026c00080990006075406b849b162a346400f80ab00560d4426e4003812a01bc69883d9084a004c67280eb080a0024627800b1a72028c0dd84e103d6115c0d286e90006332436a8b57008a2f2a04dc09500de34c41ec84250026339407584050012313c005843907ea34e405181bb09c207ac22b81a50dca33245fb8d4b192902560098ce500de) (ReplayFast.packedGroup 6 0xf0403c813703922e7215cc0491ca20dc46698b4c85670124180812e847b08f430d810a855b2cf41c18b4c83db07b411f8294855720dc458407ba3de01ec4658123115d0a8661d841910d508f6024830110de08f44af811f119908f64eb8049060208f4097828f80f22c2211ec105010e41bc7438f69018603d411e822118a6090462542879daa026213dc5191c9e2e520d1c22705fe1a943489132830b177c6b3415f9e4a3ca414e40779a42090c5d6404980920a1c6f8895f12d2256403b8ccb0eb61bec723895c80ef01244af8df112d20a1c4ac845312c60f046f0807702be12a41d3885316c201e45ce415f809212c425d827b12c5012630d8049050e057c0c28de11c9e068c6f8816b0556177429b90890abe177c09782a11e2e430c4938227051d0a867148149194a21bc435847710d9068e6f0815f1c9e0a1c1508df1034605aa150cde11c9e0a1c15089d6830b057c1438de11be206140b58e4f05430a840d1c3c11b29061630d827b03fe068c3d085ed03090aae1438df10556280a0afcdf102be280c14382ab9bc205ac1e08f8d1b29057e14380491bc237c40b582ab02be0f042848edd0eaa0f4c63242ab8c361774143855f009214dc6f8816b055611344f242ab8a12089414789271e2e0a8622989fc851f33145a7415f8c3637846f883370a12057c83291711f05057e19b815f1a1e3ff41ca8e7107190a2619b838d0506394a143cde1051228341438df108a605aa144cde10512155c2ac89e91bc23c5c4964289850e37846f889f5142a27fc2ef845b1de6234a143cde112c909ee0ff84f4830b3e1c43d8394823b0b0c3e8838c80930a2414782a1030a04944668049050e2342024c289051e061409288cd08b6048c41a8de1009204740ff9051026e068c2548479097e233a0c2c2a1051e04746f08df11196047c13d886d1c4a09e40c2811f10da07fc4f7816b009a0f047c68be485430a3c6f089f505230494469428f823a2574457812104f6214c712895908a6258c0ff8185009a0832144cdf1111e25a2143c55f08a6113c1e1427b823a37846f8807b04f6214c4af896912ca05fc82881df12c612ec40f84e284f7047403d812510da414413cc9f308a62752139c9831585094e2d186dd0e6e17040c089a684a3390c4dc41ed83da145457c424f85760ae2110cceb193e054462e4213884633e20e6ce8d1371069622784530442093c25d85b3034a1d6488885f50aba43742a7854d04ae38144ec81891d6e1c243598fbb130e331c4c241a58442069419f824f0d421c0475b81cd139e46242ac8a35149629446d9893e839b1c0475b8221034a093c18585f104261dd20d2c24f097616cc2f885f90eb21d7435086ad039a1c6466a882508a606944ba82138616261c4c08db3042506968c981a51c85088641682510442114c5194221844216e42a384df0c36445482f4251849e137c4a0424f8bbe15fc5ac42218442114c52391110eb21a844be91891489088622988ea8437153c6878575065d084e2d885470711083e1a38207052508267198dcc805b00b48db42078c2e2052096d02d025904260dc810883ef148c59741ef8f4e3dc2025d0891f3900f601e804a8227044c0a441d383a60c8a0f5c56907ed073e0a78d3e839713ec68c417782e205da0e2c08b0d1905e60bc8cde8387169447b41c189e235b20dfc58d0a6106be2ac8fcc834f049422e818912e644145e841a388f646e20ccc5470a0d063e2ac8c2e8303168c2eb402d8a8e2d04788802c82d727840c0816b13a6231c2ab85370f8e1f0c2d3801517021b7431389df0e4e1d64719854713ba157c5d28ccb0b0a114422182a5038e0b6c05d86b713aa46241a1416b8f92063c2a389dd0abe0664490816b138246d414991608333231c00a8559044e3a3c4ea416b880a0cdc3fc89db02d627520c7c8c70a6e277c74987370d421bc40c782250a120eac5b189d4831f231c0cc82fe83170b5c00a802a8303063c4ea818113c21f2400a88c7024a06344908505068e08944d782ff01361a7c4ec8dd31b6617644ef4181831e275400a89c10316231c0928e8f030208941d5850a833f169c31381811c660eac84a82fe831f063c463419b8f6e2bc20c7c18f033304944ea418f93a6155c00a85a70c4e38cc7c782fe831b169c56a82271939062e4f087c90ab224842828347044a1b044d7416b8786275a0b4d02d01ca2abc14991f282c3129c4f940a9815205a20abc18919763f5a0a9cd171691051e76a814a828b178456a413f8a7204f62e087370e7a1a6c316805d9b962bf45fe40098ace16ec004805c826b098c2934133868a238a096c06f044504ae6c485011c5d04a61238baa82333c446dd41119e4a422420f40df87ba30f2038c4c90c2a3a24848807102d619e2069c0e101bd02867ac804b000a2c0c5858af31a9a2c12025c04300962b9a038c0d30992185425480a101f204442f783351ff2183c15d8129040601c2088cf6706b5028606984c90c2a12a405084a3093e166c30682ed0aa5028606984c90c2a028438b860f0b3646c4176854e8143077c06984c90c2a12a42ae843b0a9615bc361840107ae17bc094802700e2030406c84f301ea03c408c85b71ca2194483383191f9e14dc2e991df15160444096819310660284329874511650466254802723be132406c86c30aba)) (q (ReplayFast.packedGroup 6 0x1e4c0708613024e1e040898fce824f049c3bd878b15321abc379808d011e3014671878e824f04dc046808b024e01c44b1813b13e5049e098808d0116203409386b10cf63f243dd41278262049a09bc131026e0384046808f1f6e19cc73d8a9906260cec3dd81399f6e19f438e8e510962335209bc0ad011a022c09b8782826302b409c81310f06051c60587d9034a1fca0a3c131015a04e422787ec82772dec54c413981c202b4046808b02621e0c3fa861909523f3c3ec81378f5a2a64358867b1f921fc2098c0b1015a04dc3c087e30f5616cc09885df011a022c09c87dd0aae161c3f04139811a022c3f08fc90ce6374c1634137811a023c7eb86ad111904c63df833f0f79049e54c87ba8223022c04781af0ab23772056c0ad02221f2c002847b0efe049c33b8e330de604c40928b648263214c82c87b4824f02340458fc90362048442941118f721e64046808b024e0ccc3f38a990d6219ec08841278f3202b4046809101163e94410880b1f4e1bfc7e4411588fe0012089c4ab0f0e112c3c240b1981604b2056c0b1015904467e4880a81c3205c3cc87b9011a022c40581251c763f22058c0b108a61eba058c77f011a022c07081b1016219da070c12508a61ff2058c6f31c660bec2cb84690f9502b6046808b12c61e4c4f981251f9238ec408404b89563852024c25112c5011e7ba8868804f370c2048c1e8043153c5148552800b186c0858049060202c401085b7000a4534098400580920c0411e80b10042032c8448cd302223da4792802700f600146128c5318e631dc16a808b027604e4070840d008e10941cc89e9046208cc7304021809208f40258111060202c47b4808520de021c74381050826032c0108eed0442049c11d80ad048236c46a4411180920c040258027110102c6025802700920c0430d80e7022227cc440812313b60a3c7119185016104460138453089e274a073d0ed12c502c608583d304b902b668f8c9308e23472025c0490602012c78d91bd09e9012e30d810b00920c0409780270096032c70283d51c9e0f4c0628023015a02c442991ed054102c609786d300f60a3a025c049060204bc30d804b0ce221cc4ee828f1e4a3cb474381050bda312c4b2829d026d012e0248301025e009c0258f2501ce09744348193167a0e0c1bf84cb03da02c2073cf25025e440c7cf823b01e62d34280824880970124180812f004e08f430d80e71c524224881823b022221a413d83c10a02111441a838309fa267c02584f4822301241809089167a0ab41c185011479039e0248301025e186c073811302223cb427e825d055a0e0c15e81ef04e22482089c049060204bc74387a704ba2cf41c182b482230124180812f01ce044412e82ad03260af43e881ef18662482088c4a90bda0124180812f004e186c2098087010a041402284f50042008c1c88695235a0d2c718807b186630ec49140e7804e0124180861b10d209747968413010e021408285ed095213d40118391235a1b8c2a6404b83aa476a013c0490602186c01384ad1e5a012a055c4ad0221012e159861b00920c0401384ad01ce02ac4298b3d06fe376a013c0490602044c91980490602009c0898f252112012c21c8b2d09ad044e0248301004e46f405588530c360acc59e837f0bde12ac70b8de4804f012418081130956009c05589630c3604bc2f7823d00920c04429836b06fe394409384bb10920794460411380920c04097823d00920c04055885312c6186c0898f251ed20454093899b096616dc86688bb110e0832093cc7d196e054467e411580920c041c18205022a3bf46fa899b211e347a089c049060202ac08981c91dc205240a58e5100623e8c068899b1cca131a089c049060202ac6d9811312c604bc0a3815f03923b847128f1b1ca22d9c4cd8cfd17523374229812683930124180812f10a62cf408a899b17be0ae20afc04906020cdc022414780920c0409781131b660cdc0558853237a385c26a8de5167a3c94794815f05360dc40e44113866e1fe2073cf1b237a13da055c0ab009212b430d8f1906fe13f2055c0e705660124180861b0156044c085813700f6312a09bc227106631741268241161223b462941138566039c08985470566039c0248301015604143e88137055a21a477483d519322d6c113824310662c2209bc0490602051a089c049060204141c1861b0baa16e408981471679044e082827b10d102ae02483010c361d547d18e87021605241e9811307062cf443480ab04f5044e02487550c36042c1e987a706023a1c7d181490492140415d40e785660124180861b066e04dc11481130baa3c442dc83d30f4e0b24073824984922d1c51e80c68593186c2ea85b90f620b7c1418d0e82270acc09b8229066e0124180861b0b96042c28087a705920e0c7c680ab10d22cf488e81130b410b2602483010c36039c15a82b91a8a091c57d42bb84ba0ad215cc07b16110ad6434819315be2c22114c04906023a1a09bc33700920c04022813683932a742a5804a826f0cdc72f8db304de0acc02483010c3604dc8de84d51c06385c3d88de5167a07245a68371225e2a744348fa103662e3c8ef8c9904ba2d6c11484150822090c1578aed11122e8a0e4ce4d1a0d04de19b861b02160ae409b82bd0fa20a5209bc23d00920c045a68383098e224c15a8a53167a) (ReplayFast.packedGroup 6 0x16fc0f942878b76152213dc1d70956185c7e38e150ed509de74689b0848309046a14271960a0f9c63c425b8eaa141203ac62f0d42052438086f10cea168c36e8075118626cc253895480eb3a344ae88af12c201d401442519d1a23720b5c16b12b109364af84b312c1092613390670aa5090e12d87968483143c668423d8a8e16e457842398d46165c383410983720a9408482358d0a02ea05fc15504960f9c1ee80bf160908c605b8654845337240eb4221866a099c59280e5041e127479d421b943a129c46c4211a1121422102c22d17e2075a0c0c1810b16164c72541f58b420e1c11c846482f746dc28485ed0b76185c7c3820503ea075c2b3860b1bfe0dc44748e290e3605ea102c61706ee03e4561860b0e5e3d920fac5090822238a0f7ce2922060bda037c06f1a0107b60378f3283d301bc73441e580de298205dc06f01750786037864882f719740bd887483bb13341fd415d9cf638d40c4815d1f7507362ef84768363174c2e7417f8b6e35dc26784f50606174c0cd416d9416184c0bf847b02163d344fd8a0b0b6e066c29b8b5508f6282c66989d9140e0f046a489d9078225844f888cf024a392463b86f702da1aa40d8824305fd05fe0d2817e820b073408281b0839b1b5c6ba41c983c6240a0d8cb9d0ba62e820bfca0b0b6e3fb4578854710e2282c4ec8f4d02fe25820d2c961141616dc3db8871141616dc3db8a0b000a27640168f4d02ff27c450389fb0246150c03c83c102fe174c632906f170505fe5d0906f18f105d60028fec820f2f5c14340f5a06a26da077c7370d420522054c34b10aa02a206ece8d136d034e29e8b4e819b186408540bd951e100a03ec06f0ab20b642298eb3176a18ac07584471979013e0918aa0807300e4027816f1b45013e027803900fa053c07a8cf501ee359406c804d182a31ac0668ecb1636190c34281091b0e02f4654817f036e1d240d284df06c244f4716847c817b05946d140398196013c07a8cf501ee359406c804d182a36640348425017a0214743906f211200e468d8c6b1b223dec59382771d9621a406982d103c102f66d1806f009e01f40a7842500d203d467a80f71aca03640268c1502ca05bc6548c6b036e02f46d380cd034a2c6c1b083630c7a361c3248ad9054e36a2066cd65182a09bc13b905d0caa346a05ec1b709c202f2027c06f009a30540438def1cde053c0278d1b18d606c46d381071b3210c407786410d06368c0b281751952323467a8ecb01fe11c406e80cd163607a47358d6504de0d8414f82e2820f368c6f7804f18d63e140118087009a05d47658107079d06c6043804d1bde013c0d88c6b03923b2a0d8cdef004607340d883cf1b31073621e81b11b3107260ba8da281df053c32d8da302ca03bc65441b19f0a36441cc8def0072013460a840d16560f641d841078842364460a84371b3e3dec1cd8107165506be2408c66834b053c026816f182a3fd437e8c6a82bf0d3c170902d1d02153a0a8c5bb05860542098c19d046a04c20a8c5b7012e0c2409886170b76166c3e8800f235e0e4406a860f03fe37e2056c5b711aa16dc26f8151144e29dc38180ad1c660894093415182a204945158863150904c62dd902d00e204c4025811d015216dc0af898d12c5057e2db8147034a057c2278908834b113c4f9415f8b6e04942278a89207201220a8c125233626f20a3c8f514da299c38a8a1e823b01c4098804b03ae08942d485c50e6e1a840a3811c829307344b141478b3a1622098c1310b6e025c18485410c2e04e471e85a908de185c2ae82b1176104ee2378b5e8263185c098855d0273183c09bc54d092617ba098c5bb0b6e284c4b3892f0a7a2d3c0988a950e4d04c62d38a16824f028c17f4097812e185c1c7838d0bde01c430b85b70b5216742558e671282075c11282890b8a1cdc350811d8de204744b68e8d01cd0476024844f13ca39244f140978c2e025c1c6902d071e07e407c8e6720e2139c7be4113844a32b204bc617012e12c4307838f071a03e4816811303ea3a02089c5b7022615042db85bb0a923032089ca09141e12cc50040978c2e0e3c2dd811d024e025c0ef85bb0b52044c8398a868227185c2db85bb0225025e09381df012e2e4c502409783be049c43c86170b6e16ec2a480971419049e30b85b70b76284c089c549012f00042dd8503024e10fc04b86030225049e6fc84d90227369c2898d96815b16dc2dd8d6281230eac8bb408f85ae0caa046c3bf078a275a045c5bd1d023d840ee4089825a18a2037c08f00de171404785af0f9901be3d480ad0e6e022c3508089041e088c0378225219218a2045c6ad153219d4046808b01210386133820f043502b604687370cea022c056879d0f463f243bb40ad8ab21cdc34d8fd081231e047e487e0811f023c05687be811f023c048879e811f023c11387a8811f1ea42d382d90116023c07041118d563ac2070c2110b260442048c08d0122044c3398e35024e03843e7411382261dfa093cfa70922117c40241138f9602340458fc90f51038609881130f76044c07080ad00e21dec3d689631f6e079c33d86c50fca04e2089c131026e02b43fd8113024e20a47db8677101a1bcc0928e491035049e09381310fd20cd40cb80e0826f01c43e98113015a1efc3e58fb7024a19dc3798e490f99044e098879b00e2)))) (q (q (q (ReplayFast.packedGroup 6 0x14fc52740bd8b8a1ce422989d922fa160462888ca815b02544f9845312fd025604a80e7012a015c2d485c50e6e1bc405e80ad08cd02f60eb82251c121cda04ac5a900ae171439b86f1012e02541d580291c5626643e28902815b0eac04a40978b3643743018fb080af16dc02b8966812b16dc2dd9100811f16742c486050e8d01fe107808880af16dc50780470b6e015c03f808f1402251422d8ef311a9023e02b85b70b3a0224227814680ff011c2c985b7140240ec46a40578b6e01fc2f0805680ff16dc2dd8a13174e40b46b1822500fe2fc41078135015901fe497853d0ab2023a023c5b713ed005e7268dac802306c41fc400f8c2e00442dd85731d12159c305834b008e031400b800f16623b12007c8e31d52003a023c6171d1215cc09940178022159c2aa8095002d004630b80470b6e00442a68a9d1f1243a41a5836f026e02f2008c011008e0ac408a40478022005e0038940802307e410086890a9a40b40388617002238541bd860b0c1e3c7460c855b04b5004627390671f121522003c6170b7e001c70a800b1e2e004427381f904021a247448a490a9900460038e15001600441158f170c2e0cdc02380171a0e06fa01dc23503e1005e003800b0b7e152478b801700760e8c090403b8c2e001c00585bf0a9238540088f17066e011c1c882e1043a30c4281400b8016089401d400b807601fc2a0800b00e6005c02385c70e6e1cf435086f10d223a344dc89b5136626dc2d787f710f23ecc22f84b3162e07bc12a81b501d2040422482d103d101fe2a085bf008e001c005822d12c601fc2808def08fa32fc70b90f480ff16fc131403b808e35bc6564027809a020c8bd400b800e00ec00582e1004e08740af40278016001c70a817b1959002e0038e15066e002c0eb829d082a1422005c007066e412c01d834f004e3854023800b095e315c0e740199cba25b2005c541004e005c01d837303be001c1168225066e412c1a7834d003238448e8807f1222009c30b8047002e221c01d834f0b7e35bc6438c490b82135c39b8dff0d42002c0a4824d1d1a120464b4019869a185c0fd82b10032182203fc1af01de171a01dc5bf08fa001c01386170c1a04b470a80470b7e2f5c26b827f03b20c24474817c804f16fc2dd9101000e16ec656850100fe0b7c74f82e1043a0cdc0a88e1504de16fc2a080831c9e11f46ad8c1f1b82353c0878bab01c60aa403480970076180c71b81391b6a371c0138cff03721d8a071c0070b7632b403f80830a820b7c74f82e1043a0cdc0a883611ab6307c6e08d4f021e37141548069029e10c404b81391b6a43d467f81b90389025e1b8818280ff16fc2ad80070b7632b419b80970a9a140c70a8411045638a45574017840e001a004c7c51365001e004801719120d2c00380470c2e041c568400980fe0024656408b8b5a43ec4ce84a711a5005e00380470c2e075c00b8db90c022a3c70386111e1101fe003804700973e8c7bc880120a5005e0eb80170c2e011c2578fc6802f001c30b834b025a43342468b690666011c2df84cf178a072c06b8ad71c4e08042cf82f50e46475c0a686691d360c22003c6170b3a001c0eb804b06660d2c56b801717ea007c098404b800e011c03f802300963c2203fc00703ae011c3aa86550041012e00381d7008e185c7fd82191b7e0d3409440178caa395a003c0070b7616fc30b8ddb002e07e410081ff06fe052c02583b5025e01fc0718ca510d214fc2a4810e809716fc88040178b7616fc88080070c2e005c1da84ad0caa153c30184f8802f16ec656400783e616ec02385bf0c2e32b43aa8db914b63c2400385ef0822098a003c5bb195a3e8c045814d008e07cc52d854f0d121d5478485410c0a180c6dc8795034216fc2f6821b00963b74003817d0612005a003ce7301ee107c280800684c7156c2814017871603cc20f8501002d086e2dd8cad0116011c0f98a5b0a9e1e9c2df82b11dde45d41bf821a811716ec0238cad03e6296c2a787a70b7e3b5404b808b05620dfc7fb821b890243c2045c04703e616ec6568a5b0a9e3b5406085410c0618147d181a1205a16fc1c5808b0612059c0b185bb195a1e9c2df8ed50ab643aa04bc6050b7e185c04b839105620c220f9c59d0b7e2b5c7ca855b22b507be7248ebf1905073e30b8e8119ee3a820d7cc1709c504e61c18096825b1834220860a82533064307411d80723d4a025c5bf08f9011e03885bf08fa14d42a08ad3008e012c05c813a809702dc8ac40478a0a011c30b8337009642a4096811d050604a409c82b1072104a605b902d1596048628181ef1eae419c2a6411d957214143d38d4f009604740af83371af20a643b28128823b0cdc30b811d0c1a40b426884d3155237641c8410f8b7e333a023c0710b7e120409785bf008e0c246334047808e08940d781cf03e62ae409686710b5a14e45db810f1cba086a087c10f116e04844c441f38bca178c5e1812d0555073e00486711a8216b429c85c30b7e0c2456241af808e185c2558e3d1f8e1ffa023c50503ae14241da86171c7a12ac70a827b0b36011c805836f0c1a125c3b8404783ae12ac30b8e3d0b7e04bc7e382630a120ed4038827b0b36118c02381f306ea01ec0d7404780e216fc242861706fa0e041b68e210c1a073c7a1804684f716fc143827a84db09b40188c8e83e7) (ReplayFast.packedGroup 6 0x2cc5f784db0bfa3e9427685190106367444a8c130812270a056c1f7046d02a62f581970bd238b405480ad20ce16e471680ad07462fa4009849e815b16e45f485030a0a40b41fe812b21ba2d2c08c81f7186e118c4138fb0815338b41c483a320ce2fea04ac5cf002901862268014803f0374504809502da007c04a847b0c3225842d380610bbe02a436e8727021620bc50340a985b602a44e4406180c21564494406181ba025405480610c2a1864505890714862694411855714de083c0718a2d1c860cfc03ac6a12319018604a806101fa034a030c0a9139203740308a2d01ba269448380e31c861a9c54286f51c9229e2030c8cf12c2025400f847b021605b45038075136d007e00f8870809f177c2d187370e6a1d0436e8dd30d8e0d9479a401f802a018400f814f01520d640278979134a26440f1913500122a342e28a0b0e6e1cfc43b86750cc606b40ac81bd020641f40c8404f829e01841ac801f015202b45218a7903c6013a030c01f1176241c0748d0511f5007e00f80df120a02a44728061029e02544818b790782365429d807905b6041206fc061019a025200fc14f025e03d408f8061012a186403c8b091e4a021404384131e5a083400f80c123b5018607a80950c3202a4074806101be04040f189c504be408481a86f714321aa417f8227089a24e407e8a368203025447c88fb020205b447985df0799040603c80f5012a03a40a7812f01562bfc2a185d31619037e05481c91481013e027866120fd018603c80a9029e04bc07a80e900c217342e9815b0cc21a8417d82ef01be2bdc10186b50031037e20980cb01be3102030cc390406040457f8f2301020184782410180e6400c79b880e81eb266405489791176078c03c899101ea199482c40f5829e0d640ad40ef88a60052074c11f024623ea073c00b091902a605480dd1411038e0928a7881bb02b44b040d38aae279a056c8cf0f8a27c2054c9fb13e202540d28015039a116c002847b0152177c30d89e71e2e12b47e380f510862dd442840a98bbe22ec429899113320e940e6855913163c5c48c4095802a114c502407f8bbe44fa02ccd81002a14041ec8d7e802b05ac02c8809002a277203ed02d066a038200ac16b00fa016400a8d5d00fe2704490855918c21b7419d8727153a1574069408b8ab23f1203fc07d1aba016430985b7002a25644e089d5118e0b6c03f89db00e227640d389af1f9e12b44e985571bc60cec55a407f93aa2564463812513820b6c3e4844f03ce274c6368293135d01f602c8015000a01f423d89d710d2064c4ac89d50f9240d40c689af0152248203ec95900b201f4570827913ae231c38a89ae80fb2564490853d031501d68a2878d0ebd01765a78afd04f901664ef800902d5006659183dd04e10026003825900ba32b41128009008e006402c854100f9011e02389568013255400488c28033096465682250032016617880588033178c10280070032096402e82170b7e0c140008067195a0894816899d0a82171c89f87370e7e1d0438c86c712b604d403a405d80ba09ac003902d00160bcc11085bf219602e40eb830501161504564813a80bb001c005902d04b202542a985350a0a02dc2818dd5044a0eac0b48a9f190e168456684590b8a1cdc378807f08ce038c02e409584b2099c02b408b844a001c12c800b0a6e14047d185c70e6e01f4350809505f238bc17781f480fb26744ab813d1219015e2df8cad0a9208c200cc0ad0c2a376c00380190672022c02b807c8117479c18b8b3680fb006430a8071000e002c89a89d90a7e170403e89c91476246425388a880fb01c44ec853f00321854003800b138a28ec4a340578032015c2f085410116170c2ac892080af32b429f808b000e0064112805700ba271202bc53f0116001c00c807100fa015a056c1d7044a001c00c8071015a23842a082530bc2162c4bc813d123102b600c80ac817b2474575806d107901fe4e2825f08cd00660038261001623a42a0807f133a22bc2e08737000e098430a85bf060a32b48168071017a0064256820f1e7215244438c1518d606a466c40bd8b7e168c36e8549159101fe0038261195a089403f86a90e82150404585c480ff40b474682ff05f225b4177807e808f271446289cd024a16b475f40198aae256a005c019001616dc4b3400b8b520a0437885b70b76002c0238071012f358c11285491f563ae202bc05712f625e448785390bc243f202bc22500ae178482185591219015e4d1813f123100660238057000e00642dd85a900fb40342e28d050e7a1d04092862d0d8e228446288d30efa14e403e88c68033025c8168057008e16ec2d4820f195a150411280191a0902b60eb82250129025e02b85a90b3a075c11280950112150400c8ebe812b11bc5e140578b6e002c03890250b76011c2a485030a0a0eac1128e1d024d011e2db89f7008e001c4e285bb0b52038c2e087370e7a1a6c316811300ad023e4f88145124901762e087370e7a1a6c316805780ae017448a4057830215644924047801601c42dd85b70b52011c00389c5011e32b418282250a82015c57a828d0a92211202bc5c10e6e1a8402b85e101ba25ba02bc5c10b861cdc350855704ee2622005c057012a02b400581d7044a375c5e1400b80ae002c2db80950b5227144f98ba70b76025c05e80e38a72)) (q (ReplayFast.packedGroup 6 0x3430c817f00b630441db906100a6033202dc05b001a00140ba8df10f62148c17280c102e62d3202dc00500b5037e2918b4c818f1424060c7b11be200342db8fa30eaa140402180bd1dfa475c76791b8814b2004852400d801a0294021c61902163d32006c0a5008602f400680a50a021ec205ec25d0029010e00680a51be21ec413785b70c32137c6608efd182246e427a87650216140478680151d0e020c737802711d2053c0b18e9501b2030c002849510763cf42a58be31b5630d4021409d889a2322021cd4700ce0abc05e8043187e317404e8c7a817b301c5f98c1d013b108c0844043808602745a9863d04260782052c00d08f63a1c0528f4d03a23cdc66d40a58b6e02942758791017a300c19a81c0817b029430c84ef0bdd02960068619014a3ce414584ad002a01c46188010814b00b423d812f001a005413780110a0238b412580190ce214ec0408155018e310c7cd8c1a810311ec614400d80e216dc006824f014a030407b80f901e6037c23d80bd095a2efc040812f23ce050c2828c4d004902f606f847b001a029407980f901ee0b8406280c101c63cdc70283cf1e9e00cc711847b00e2067489b85d30179038e06f8015001a029423d80f301f203dc0608011220638a48a791b7056e0534036c505004b005400885d3101e054c012806d018e201a06fc00d014a03cc07c80f7018a030430c8c11019a3d3479b80e2819b00548dc8619182201c400f85e104ba38a442f91db029a2d140be8b3d107a20fc23b8840814b003412780a5000a0baa052c00d014a13941a985ed0e5e093c2db8aad1d5a035a052c24f1c2a0baa040c2851e4100362db800d052e02040528353109600341de85b7052e0204052879101d2297c53e40a580e2133c0ee4081801a0ef430c8081234602040068b1302e9020600680a50102029400a847b001a0a5c038801f0b6e033400784eb0f223e2413a854b060638b47d08b89165212245c283df1b250336052800d01f5029623d82108103315c1f98498801b037c6f88005010217b414a884b02fe003407484cd00dd003606f80051be205fc2db800d22be0532006c081095a1d9406f80cd000a37c43d880f1014a00346f887650b6e315408680151eee1882074c0d7149a44a2071c0150f6201c43b0825c81bf020425684e516da46dc3b280710b6e050c06f85048103020423d8f250b6e18647e78e1515e2174c10a8b7081bf174c5b8408180e216dc64284cf099a037c30c8081066a2f1206fc911237102063d88005042a01345a6406f81923e2202dcf89099a2a740ed80710b6e15342a78a4d1e7a0c5c13487f91e750166038801e800f140c7c885048003016c02780010a0200e2000c05b009e037411285bf002a00040b28da31b1e39bc1ec854901823654292907719c21682000c04f01ba089400087671de9000602d85bf08fa013c66080010106014403980dd029e0024112801501be02040b2816f1846397400383ab0a020fa46548cf51aca31ac21281b701d60a8c037400781ba037c0b78165009e01440408cc10106002400a80e31e0a05e4737804d000e44f402c80e91abe0f646b040e98002019c07483d9084a079467740e99b1633c46518f99181d038e0698038800f3c1c00340df809e020c2df80151b4614046c7854907b236542908da480b7013c00a805b011f173c2808f5280b7013c112805b0772002404787370d423a3439a86f90e72168c4fc89b313de0be42ef8a2321c23f4c00f84b113c612ac2fd405b8026034c02780130a020252009c04f002a140c05b83ab0052007c0098f531d9a209c2558e3d07fa02e402d87fe81bb16fc02780150a8a0c2406f80dd01c6129c41a40e39d0e005403c812317162e1c57f85490b223a9a06ec04f0b7e0c2400a80dd10a5037e2df8015009e0c2443680dd80f23a1c2418b86800f001c30e838b1f8e3962069cb9f1f19023e0048e9313f100a65498028809f075c2a0902d0a12141411483ab0766002402785df0bc217942c5801f0b82437406987370e7a15740e1862d21ee1612027c015009e075c81685050452002428483b3153e023c00f83470a820eac2e387370de2063c0148924811f0e2405c90dd04d62b2c571404f8a8214241d585a3009e171c39b87390de2037400f8029011d03762a085c70e6e1bc400485090756075c05c90dd058209b422c8c2321fa119c492404f802a00240eb902d0a0a08a428483b301a60eac2a085c70e6e1bc400f80290012075c22989f31e2e271466b804f13f1034e1c480b921ba099428f803715962b3408b9196816712ac00f40b192c6058446840978712025a054c1bb03d9004e00f801301a635c42a7850501520e8c05880b30a06393c00a85751cde3d4a069c0a9074602c405985e9016e140c5518bfa816717a405b80b31c7223c2059c5051ae20e4c70340b1815238a428140a9816e141481683fd21ba02e410c8acb1f6211042ff8898802717a405b8505205a007c05990a9159602a40f583fd01722eec7d88ebd1bf6004a054c0b3205a02dc8548503015202c47148acb0bd231c401b8aa311e234441cf80150bd617a48a880d300263e9408e8c270a8a2242059cd890165034e2f482bf0c3a046a059c0150bd617a405b85030a0a40b41d190671d9a238c5a5854d0aa6127c25289950ad207546fe8e8b064e) (ReplayFast.packedGroup 6 0x9c000800900fa004c0eb8225004a43bc00c854120f21cdc3508e8d04a201fc46c401980120004877802700fa004c012800903ae08942d185c504121cdc3508e8d04a20bfc2ef81251fa62872009c0010b7e152400a8545004a009c00085030a0a0eac112800900263c5c03e838920f2007c39b874100521a8436389c51d1a33cc00c8a2117b1004e0048505044a00542a28027000241e439b86a100fa004a012c033000200944ce803512aa178c004913f131d00d60138001001201f2019c025000226742ef913f12b500960128009004e000429440258012009c000902d004a3c5c2a08cad041e41e41128741008e25543638e91067e25a2012c01f001200044b18025117a230445c806b1ad100964b18001001216fc01289ab132e35a439b86f1012d009600f802512b900be74680da804f00240138033005e150400090790e6a374c39e862d0e6e1c0434d8cad0712089400f805d00c6245a013c033005e009c1b08541000241e439e862d0e3e1a4439b86a10d3632b41c48225003e452402e82f905fe1654419814f125a15046aa8bd90abe146c0e384c1097e0154034823306861adc05d82dd167e0952019c02f0b56177c2a0800120f21cf431687370d36075c112805d227e248a017c541000241e439e862d0e6e1a8434d8cad044a017401740278a82000483c873d0c5a1cdc350869b195a089402e8027005f22b448d82ff024a2532013c541000241e439b869b0e7a18b4656822500ba1a845c08557004e238445282ff024a250a013c541000241e439b869b0e7a18b4656822500ba0e242df8001003e32b47d1854120f21cd46e9854900ae140c77b915b0a9e343c1d591f101a200a41988949126e4514499402185b6247a00dc5a1164a03941d4833501ca099c24e401388a60522000c0150002151422980b0800303740a78015009e02b426f802f06c207fc0008501003645c40418e7900423e8c76e8ed500263fec6f986690952476c3b083db0b9e02f46848add016a059c2728683163a2e5c32d873a804339e4041850103fe18741b0814f002a02b4816850d04de3c5c70982e1050612a42a780210ec22fbc3a98d0915ba29940d9803d0dfa090c3ea401b809e02b400a802f0002140406e81ff0c3a0d8426f814f001240b400d8f170aa2384c19b84a907221d8401a85690ad6147c47480330aa63bec0138f3b01b2074c05e8add14ca2dcc0b384e500ce0a8c1238b971622109c01d403384de005475e82671cb20d7c7378b5d1ee606cc019403584de0054816854d0a9e1d1c8328ebd1d0a39641af84031cde2d747b981b30ea600ce6848add14ca2dcc05086fd048e2ba200dc04f015a00542a2802f0002140406e81ff001208947d187551dba004c75e865500a2006c256812b0cd206845cf8669145e0f6c12985591141006e02782190a0203740ff861d06c2005426f814f205a006c2a680330cd23fec06884f91e86342456e8b73029a2b6c58e80ff1d5d00ce30e84df0bda12a41c88761080646b413a842115ba29945b98b45172e019c56d82a30151006e0ff861d1b7e02645898bee8027013c3aa80ad002a15140178001001208942a785531dc6157428f8013080612a43348c230b821cdc350844d12d609dc4894013895a04ac334804a800303740ff861d001200542a28503016e0eac00080130066195412d915b0a9e0edc05c848f0aba12b400f8c1109f200a40bb84b100362402019c0dd03fe02dc00080130a060eac30e8009002a151478b8e13066e0924833885f09520e442a68553003e0cec72c855d1d7a00a47c2872110ca2402009c37d1e32419c780915a800300542a2803919ea2cd473c8013182a000445c80af03562dac635402f809e02b400a85450b7e0c1401785010b8e1cf43488001044a034c2e78073009a09546f9844d05b625da017c0150a0600e459a8edf1e6e023a016cb9500290096382873f0e321cdc38086f11719007614a80ed05350066512883914fd005e24f801e8023150c00a400f875a0052006c11122e5000e0018017001e00bc00a800d00223d1c7a18035004608bc0cc4017805e11ec01f800f805e11ec001800f1c523b048c5882709d60034038801701860074844875500310076061918b076e3d4402980198b6e00b40a1806c802f003c00e8003099a133c06b802f000613ac007847b001a38a403888270c3213940a085b71d82440c12780170ae60d34409838b1bce174c8a88f511685005e8c580150b6e2ccc00b80190a020092007c00f0186413c00685b70c32376c34e8f1d069a0ce200cc12f003e178400c80bf0ce220cc429885b0a76022c3a2400f801e00cc1da800d00e216dc0528504806700bc001882708f604bc27580710b6e151c28080810082050c012400f805e000c00a800d1be6336c7398f470021000e017847b006642246148f890aba16dc3c880710c3200b47278017008643346019151025e3c640078f511c5213e40128ecf1c5a0dc4001404380e2186401785b7005a005c019847b21120034578830305ca0192019c02f08f600542db8619007e00440168f0c805f031c0ba8043005e37c401981fd02e600140bf85b722a203043d8861900de133413980d706a2037c54e4033808600cc6f88005018e05fc038819d001a18646088c0920c20054106809c8087010c0638df1000a))) (q (q (ReplayFast.packedGroup 6 0x27b2001c0050011000600180008043001401040bf800a228a05dc10b000102e60cd8000816b001476f40b3800a3ab2058c5db000102be18e8000815b001428840ab800a2ce2054c0050b31029e0028a90813b3d340004097800a222a049c005114d023e002889e811700143b44089800a40c2043c005236502168db8000810737c40004081800a328203cccc7000101ce66d800080df0014755406d8f620002035c005067101a623d800080cf174400040658c320002031c5cb000101762dc800080b700144624059800a270a02bc0050fb5015600287c080a700144e2404f800a0d5a026c00505d5012e002897a8093151c0004047800a2732022c005123d010e002895680830014172403f8ba6000201ec005139500de00289ac806b00141814033800a264c4e24029800a4842012c005195e255a00dc0010b924532009c0010c32042c2a6872d0191003e4b1890b000e0494009882b0ab2155c4a98a7300e200f2003c279000e000400189f8800f257400080050b4e2714001823d13ea46d466b8007030a2492003c001000601f2002c025000200cc0078007060200140308882800b00040378005001e174c1808029066e0114097801a805301bc0038029002201e40d18924806700040378005001e174c18080ab025e006c0008007001e0c044364025804a003a003c0070002003c180807a800f000400780050ba6001c014400f806e01ec01a8037025e00cc0078037025e00d40118aff0076319404c88728077393c0508c62801f003c4f74033804600ca007c001006e003c039812f006a00a42d3800508fe27fc037802315fe01e444b81850472213c2ab8f171109008e8448087010a318c0628023002a0f5c6324037800202bc01b80ef13f900de0008037015e00d4007802901de27cc508845b0bbe11a40c686f712561aa403e8048806f000401b80af007303bc4684037800202bc014812504f100d67418000801f03bc000800311a2000400189f30052049407389b923121a9c37a846908b6116410f83ab0c3616dc0d3800f011e29aa014c00100520004002885308fe01bc09780350ba600dc844801b80f2006a01bc001000a00d42e9812f08fe01bc4298079006e31d458180cb015231ba01bc00110a601e400280350ba604bc23f806f006e3eb458640378002174c06580151f5a31e201ac001025e001423f806f10a600d4631807915fe032c00a8c64806b0004097800508fe01bc4299089006701e457f4029815e11b2013caff01463192012c0010602045200dc0111619006600c809d1f5a02a45c8401980322e6400a8ba0803302840518dbc802f00042dc85470a66336a000c019008e010c00081250027033c1d580131a1a2072009c1250659003609280b880172fc40598097002615342a98039006e020408b808b002e168454b800b1dd90006077902d0002003419b80470036011c00680010aae0174029804f00ae02c404d80350112088c1778092803701c478c804d13e50036000855900da00fc256806f0cd2156401980470082012c012845b207a4622000c559004e011c8168001003600ec0068029009b013401ec9b9003f007c04d80b28077006c2ab803d00ba0304027805523121a8435f80bb1d6100a6816801b005200342568019003640b400f803b00b6154c10583eb024a0194673805880b740b400f812508ba016c1f58065044a14241d5846b00c61bba032c2ff0d3e018e71a8ea500cd016e816801f0a9a157402c83ab1a2a142202cc12508ba11ac37786f71ba61aa417d80670b1e42aa01cc3b31a2a43fa014c4ad17e2025c2a6855304ca004c0148733010600da014c4ad0102022c00b8dfb014e2a5a00fcbf12312026c34f80971cf6154c12b82651f76061c009c0bf003e020401b400d803600e44e28013005201ac17882db1d22003435f81890d5a025c426830e8003016c005807100020164034801900c62714014815d0d3e1af474680651d21018e02c8615034e0494031903f0dee1b1c3548e9105fe019619d8225166e358a000c05b00e240b44f980650002013405689b908b61a9c04d86f5012e11ac47183ab011e020404180b4815b0004024408f8166025c28480ad083a0a2c2a9405b80c2016a029c55700a5007600a80a11705006e81680470b4e0cd4133855300e203842a791f3003a092428f87570036023c7198d8d00b5006e00d8f3f044503062ab8034817f020c047801e81770b6c02a40b988b611aa05ac7571ac501be03d80af00dd02c630e807f1c2502be23d8004815b025c0598c7f003e005c01891be802b0f6400a40a987ba0052052c4550029028e1ef801481430f9400a409d87ce005203cc079002902661e08014803f129400f409787fa007a047c401003d022e0ca801e8107118400f408188c6007a03fc4a9003d01ce097868a80e340b410740018002226a037c001014501b6000894480d7000451f4069800241a2033c001145501960008a8880c7000450d405d8002299a02dc00113d5015e0008a6c80ab000451c4053800229c2027c00111e9013600089088097000445540478002259a021c00113ed0106000894a807f00044a8403d800229d201dc001146100e60008a80806b000450f4033800224d2014c001144d009e000892e804b00044a7401980022352009c00111fd002616d89d08003) (ReplayFast.packedGroup 5 0x3e00185df0012169c2828225005e1aa42f385590d4e1bd4007805d002e2284003912100e604942d083ab1edd005e2828225001200bc00185df0b4e1aa42f385570d421afc0038e9100b600dc02c8055003d003e34f8dd300062e940048505044a26ec3608046801b00240018505044a006c00880b900ba16a400b807f001e0034017869f1ba638fc5d28062801f003c00d80b900ba0076008807c802f003c00d80650012000c282822500223f3c05c85a900d20034032802f0d3e374c71f84b109e5003604080a9005e025c35386f51f560032007c505044a003c004802f0d5201940358ddb0b4e000c2ef846f0bcd003e0078505003602e402e801d0caa00440568f310a9d003e282801b0eaa007432a806900ca2aac2f68503001e001c00d85051dba010405c805d0f4e00240018b47002e00cc450803b004d00ce16b80be80131414001801b002203bc4b18069001200ca00ec05100be0072019c01b000603bc4b180b900ba00cc01a804a8067006c0778963000602e402e803322560044282804f0aba42842fb404f8a06017c3d380650a9e153412b809f0caa099c1f587950bde013c120807f009622f44b8845d02ad0026004895d0b4a019c00a807c80cf0cec0338965030a2432033c0bb0bd6448405b8655065100d68da80428007000c00889688007000c00885e513f2140c1d580cf11ad000e001801113f21f5c01a85590aae24c44f690a900e2002c4df809b11ad00d600880668007004400d8069017201740018a150a7a280c01a89ed0aae019a001c01b002202e402e8a150a7a019400185e10bc62b0403f89bf1f9e0102033c9f90c0e067a01ac4ad085e00d201dc53d157e0612012c32d04710046008800700da006c012801501de00044b1803b000202744d48c7880af022402b4063897e27fa01fc06501f900d604c8dc0801f3e5c007403180ce003a016c063001d00960b8800e804700fc007401d80d200b200dc035001d006600780bd007e006200bc125000d005600a80170a0603541628f3700f100560428e55002d003e00a80250046004403d8083001e05bc3a983d30022020c00a80ef003a02544b189f316ee30241128031003608ec122400f8046004403d808301de003c4d48c64801f02747a383d52002003c0568be68107017402488e918d501ee01180ef12c627cc01dc12511a100960118024804f0a444b2402588fe0052011c065015e0054034812f00f6008c57f803b002a01a403d812f0046009a00ac0b1010602d41ea8d95002a00947c38d8e8107369404180870aea46bc8788e6f150500965c380a10146363c26c8d94801300944b44005814e)) (q (ReplayFast.packedGroup 4 0x235c0008038801717c428691b500fa025a002c009001a003c00386bf1d2242cc47780610016077c00680030046143403e80ab18220012003c007024a33a2007c007024a003c19d801100ea0bea008c0070b2e3a443b986be801f002c0008007024a003c17d8ab501de452a007c001000e049435086bf207a116c47789fc801b00344508021000e00240928003005a008c02088e918b90036004800300820b5c0118537157a00aa005c03100050026004800300922592004c50d00860b6c00180230012002c3e891af1af5002e001802300860b6c07789630002002c69589690006008c02182db001235ec28680ef12c600048008d73011a004c8f88d6b0a96355c55d818506820294775400b8012000c01180ef12c6000428680871aa2153c05980b50006008c52e802901ee01da004c0030046010c16d80ef12c60004032850d0aba004c2a78795047e00248b8808b009a01bc00c876f1c6e13f2004cd2b0a2e35ca001c0150012169c00180170016003c0c280448017005c005801100fa000c2af800d0a7a177c00485a70e5203bc49540178012000c2ef89f5001e24b4013818c801f0074005c00d0012169c0018505044a177c008802f0d4e1aa435086f50bce1afc2ab8559001e02ac040808f012e029c47781252152015c00580910a05) (ReplayFast.packedGroup 2 0x6012400280470002000c024800500c227a2000c00d0016002400080030092001401f80931d221afc00388d28017000c024800501de2832002c00500160004077803c801700240058005001a143402a8053024a00942ab805900fa007c01b400b80b6001600680050016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27627 : (runProg 6 (evenMask 217) (s27627,get4 s27627 0) p27627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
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
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h40 h44 h46 h56 h64 h78 h84 h90 h91 h100 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u104 := (R u40 Z2030 40)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27627 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4535,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z804,(R (R (R Z5479 u27 27) u91 91) u107 107),Z804,Z804⟩,⟨(R u117 Z1914 117),Z6975,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3247⟩,⟨⟨(R Z189 u100 100),(R Z4842 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1101 u30 30),(R Z5788 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2291 u106 106) u107 107),Z7173,(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,Z3470⟩,⟨⟨(R u1 Z392 1),(R (R Z5020 u78 78) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1439,Z6739,Z1439,Z1439⟩,⟨(R u114 Z2602 114),Z7490,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3735⟩,⟨⟨Z596,(R (R Z5355 u90 90) u100 100),Z596,Z596⟩,⟨Z1646,(R Z6840 u28 28),Z1646,Z1646⟩,⟨(R u56 (R u40 Z2894 40) 56),(R Z7734 u28 28),(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩,(R Z4067 u78 78)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4643,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R Z5542 u106 106) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1977,(R Z7043 u28 28),Z1977,Z1977⟩,Z3319⟩,⟨⟨Z270,(R (R (R Z4922 u27 27) u78 78) u91 91),Z270,Z270⟩,⟨(R u7 Z1132 7),(R Z6131 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2344 u125 125),(R Z7248 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3564⟩,⟨⟨Z453,(R (R (R Z5210 u27 27) u91 91) u100 100),Z453,Z453⟩,⟨Z1484,(R Z6760 u44 44),Z1484,Z1484⟩,⟨Z2645,(R Z7563 u44 44),Z2645,Z2645⟩,Z3789⟩,⟨⟨(R Z650 u78 78),(R Z5390 u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1692 65),Z6867,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R Z7763 u28 28) u44 44),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4742 u78 78) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z971 20),(R Z5617 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2023 71),Z7080,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3375⟩,⟨⟨(R u71 Z320 71),(R (R Z4951 u78 78) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z6527,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2415,Z7298,Z2415,Z2415⟩,Z3616⟩,⟨⟨(R Z518 u27 27),(R Z5256 u100 100),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1563,Z6791,Z1563,Z1563⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7603,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3864⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5431 u27 27) u91 91) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,Z6892,Z1773,Z1773⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7828 u44 44),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R (R Z4320 u27 27) u91 91)⟩⟩,⟨⟨⟨Z88,(R Z4794 u90 90),Z88,Z88⟩,⟨(R u117 Z1053 117),(R Z5686 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2126 121),(R Z7128 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3433⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4980 u78 78),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1222,Z6719,Z1222,Z1222⟩,⟨(R u40 Z2463 40),Z7404,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3665⟩,⟨⟨Z579,(R (R (R Z5319 u27 27) u90 90) u91 91),Z579,Z579⟩,⟨Z1606,(R Z6814 u44 44),Z1606,Z1606⟩,⟨(R u56 Z2832 56),(R Z7690 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3895⟩,⟨⟨Z765,(R (R (R Z5453 u27 27) u91 91) u100 100),Z765,Z765⟩,⟨Z1828,(R Z6922 u28 28),Z1828,Z1828⟩,(R u62 (R u57 Z3130 57) 62),(R Z4383 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4582 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z808 u78 78),(R (R Z5486 u27 27) u91 91),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u40 Z1928 40),Z6990,(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R Z3258 u125 125)⟩,⟨⟨Z194,(R (R Z4859 u106 106) u107 107),Z194,Z194⟩,⟨Z1107,(R Z5800 u107 107),Z1107,Z1107⟩,⟨Z2310,Z7193,Z2310,Z2310⟩,Z3500⟩,⟨⟨(R u65 Z415 65),(R Z5040 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z6744 u44 44),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z7499,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3741⟩,⟨⟨Z609,(R (R Z5363 u90 90) u106 106),Z609,Z609⟩,⟨Z1652,(R Z6845 u28 28),Z1652,Z1652⟩,⟨(R u57 Z2937 57),(R Z7740 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z4082 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4671,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z878 20),(R Z5550 u106 106),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z7054,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,Z3328⟩,⟨⟨Z292,(R Z4929 u78 78),Z292,Z292⟩,⟨(R u7 Z1141 7),(R Z6255 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2377 126),(R Z7255 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3570⟩,⟨⟨Z462,(R (R Z5214 u27 27) u91 91),Z462,Z462⟩,⟨(R Z1495 u125 125),(R Z6769 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2649,Z7581,Z2649,Z2649⟩,Z3829⟩,⟨⟨Z657,(R Z5402 u90 90),Z657,Z657⟩,⟨(R u65 Z1703 65),(R Z6878 u44 44),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z3018,(R Z7768 u28 28),Z3018,Z3018⟩,(R (R (R Z4255 u27 27) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4750 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z977 20),(R Z5661 u100 100),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u56 (R u40 Z2038 40) 56),Z7088,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,Z3382⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4955 u27 27) u78 78) u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R Z6563 u28 28),Z1182,Z1182⟩,⟨Z2430,(R Z7322 u28 28),Z2430,Z2430⟩,Z3620⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z5272 u106 106),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1582,(R Z6796 u28 28),Z1582,Z1582⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z7614 u44 44),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3874⟩,⟨⟨(R u71 Z733 71),(R (R Z5435 u27 27) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,(R Z6897 u44 44),Z1788,Z1788⟩,Z3105,(R (R (R Z4324 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4801 u27 27) u91 91) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1064 117),(R Z5716 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7134 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3443⟩,⟨⟨(R u7 Z342 7),(R Z4990 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1232 u120 120),Z6724,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2486,Z7421,Z2486,Z2486⟩,Z3691⟩,⟨⟨Z584,(R (R (R Z5326 u27 27) u90 90) u91 91),Z584,Z584⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6818,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2863 117),Z7698,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3947⟩,⟨⟨Z779,(R (R Z5459 u27 27) u91 91),Z779,Z779⟩,⟨(R Z1842 u44 44),Z6932,(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R u126 Z3202 126),Z4419⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4595 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R (R Z5493 u27 27) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1955,(R Z6995 u28 28),Z1955,Z1955⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4867 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1116,Z5846,Z1116,Z1116⟩,⟨(R Z2320 u46 46),Z7204,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3512⟩,⟨⟨(R u65 Z424 65),(R (R Z5196 u90 90) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1470 u30 30),Z6748,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2620,Z7520,Z2620,Z2620⟩,Z3756⟩,⟨⟨Z625,(R (R Z5374 u90 90) u106 106),Z625,Z625⟩,⟨Z1656,Z6856,Z1656,Z1656⟩,⟨(R u57 Z2943 57),(R Z7746 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4094 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4730,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z921 20),Z5586,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u7 Z1995 7),Z7061,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3341⟩,⟨⟨(R Z297 u78 78),(R (R Z4938 u78 78) u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1148 7),(R Z6409 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2401,(R Z7268 u44 44),Z2401,Z2401⟩,Z3595⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z5221 u27 27) u91 91),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1499 u125 125),Z6779,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2661 u113 113),(R Z7589 u28 28),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3837⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5420 u27 27) u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1735 u50 50),Z6884,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u57 Z3029 57),Z7781,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4776,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z986 20),(R (R Z5670 u100 100) u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u56 (R u40 Z2046 40) 56),Z7100,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,Z3388⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4959 u27 27) u78 78) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z6691 u44 44),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2441,(R Z7353 u28 28),Z2441,Z2441⟩,Z3642⟩,⟨⟨Z547,Z5296,Z547,Z547⟩,⟨Z1594,Z6805,Z1594,Z1594⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7629 u44 44),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3878⟩,⟨⟨(R u71 Z742 71),(R (R Z5442 u27 27) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1814 u100 100),Z6903,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3115,(R (R Z4342 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4805 u27 27) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z5736,Z1077,Z1077⟩,⟨Z2207,Z7146,Z2207,Z2207⟩,Z3449⟩,⟨⟨(R u71 Z362 71),(R (R Z5000 u78 78) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),Z6729,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2499,(R Z7446 u28 28),Z2499,Z2499⟩,Z3708⟩,⟨⟨Z588,(R Z5335 u90 90),Z588,Z588⟩,⟨Z1637,(R Z6829 u28 28),Z1637,Z1637⟩,⟨Z2868,Z7712,Z2868,Z2868⟩,(R Z4010 u106 106)⟩,⟨⟨Z783,(R (R (R Z5465 u27 27) u91 91) u106 106),Z783,Z783⟩,⟨(R Z1895 u53 53),Z6939,(R Z1895 u53 53),(R Z1895 u53 53)⟩,Z3211,(R Z4431 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4618 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z5513,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7018 u44 44),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4876,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u118 118),Z5963,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2334,(R Z7223 u44 44),Z2334,Z2334⟩,Z3524⟩,⟨⟨(R u65 Z431 65),(R Z5200 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1476,Z6753,Z1476,Z1476⟩,⟨Z2633,(R (R Z7527 u28 28) u44 44),Z2633,Z2633⟩,Z3762⟩,⟨⟨Z644,(R (R Z5382 u90 90) u107 107),Z644,Z644⟩,⟨(R u1 Z1663 1),Z6861,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2948 57),(R Z7752 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4115 u78 78)⟩⟩,⟨⟨⟨Z35,(R Z4738 u78 78),Z35,Z35⟩,⟨(R Z966 u84 84),Z5606,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2018 71),(R Z7072 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3355⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4942 u78 78) u90 90) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R Z6495 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2405,(R Z7288 u44 44),Z2405,Z2405⟩,Z3611⟩,⟨⟨Z497,Z5239,Z497,Z497⟩,⟨(R (R Z1547 u78 78) u90 90),Z6785,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u56 Z2671 56),(R Z7594 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3860⟩,⟨⟨(R u7 Z713 7),(R (R Z5424 u27 27) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,Z6888,Z1765,Z1765⟩,⟨(R u121 Z3046 121),(R Z7799 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4788 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,(R (R Z5679 u100 100) u107 107),Z1044,Z1044⟩,⟨Z2083,(R Z7108 u28 28),Z2083,Z2083⟩,Z3424⟩,⟨⟨Z334,(R Z4968 u78 78),Z334,Z334⟩,⟨(R u56 Z1197 56),Z6715,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2450 u107 107),(R Z7360 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3651⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R (R Z5315 u27 27) u90 90) u91 91) u100 100),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1602 u91 91),Z6809,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7650 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3882⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5446 u27 27) u91 91) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u40 Z1819 40),Z6910,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R Z3120 u122 122),Z4371⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4821,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1092,(R Z5766 u106 106),Z1092,Z1092⟩,⟨(R Z2212 u44 44),Z7156,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3455⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5012 u78 78) u106 106) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6734,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2504 u104 104),Z7468,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3716⟩,⟨⟨Z592,(R Z5344 u90 90),Z592,Z592⟩,⟨Z1641,(R Z6835 u44 44),Z1641,Z1641⟩,⟨(R u56 Z2882 56),(R Z7728 u44 44),(R u56 Z2882 56),(R u56 Z2882 56)⟩,(R (R Z4058 u78 78) u90 90)⟩,⟨⟨Z794,(R (R (R Z5472 u27 27) u91 91) u106 106),Z794,Z794⟩,⟨Z1902,(R Z6961 u28 28),Z1902,Z1902⟩,(R Z3234 u64 64),Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4554 u106 106) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z805 u78 78),(R (R (R Z5480 u27 27) u91 91) u107 107),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1919,(R Z6982 u28 28),Z1919,Z1919⟩,Z3254⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4849 u106 106),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1103,(R Z5791 u107 107),Z1103,Z1103⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),(R Z7178 u28 28),(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,Z3471⟩,⟨⟨(R u1 Z398 1),(R (R Z5021 u78 78) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z6740,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z7491 u28 28),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3737⟩,⟨⟨Z597,(R (R Z5356 u90 90) u100 100),Z597,Z597⟩,⟨Z1649,(R Z6841 u28 28),Z1649,Z1649⟩,⟨(R u56 (R u40 Z2897 40) 56),(R (R Z7737 u28 28) u44 44),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,(R Z4071 u78 78)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z859 u113 113),(R Z5543 u106 106),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z7046,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,Z3321⟩,⟨⟨Z271,(R Z4924 u78 78),Z271,Z271⟩,⟨(R u7 Z1135 7),(R Z6155 u44 44),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2345 u125 125),(R Z7250 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3566⟩,⟨⟨Z456,(R (R Z5211 u27 27) u91 91),Z456,Z456⟩,⟨Z1485,Z6762,Z1485,Z1485⟩,⟨Z2646,Z7566,Z2646,Z2646⟩,Z3823⟩,⟨⟨Z651,(R Z5392 u90 90),Z651,Z651⟩,⟨(R u65 Z1694 65),(R Z6870 u44 44),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7764 u28 28) u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4743 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z973 20),Z5630,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u56 (R u40 Z2033 40) 56),Z7082,(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,Z3376⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4952 u27 27) u78 78) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z6543 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2423,Z7299,Z2423,Z2423⟩,Z3617⟩,⟨⟨(R Z519 u27 27),(R Z5258 u106 106),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1574 u27 27),Z6793,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7604,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3866⟩,⟨⟨(R u7 Z722 7),(R (R Z5432 u27 27) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1779,Z6893,Z1779,Z1779⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7838 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R (R Z4321 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4797 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R Z5691 u100 100),Z1054,Z1054⟩,⟨(R u121 Z2128 121),(R Z7129 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3437⟩,⟨⟨(R u7 Z339 7),(R (R Z4981 u78 78) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),Z6720,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7412,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3670⟩,⟨⟨Z580,(R (R (R Z5320 u27 27) u90 90) u91 91),Z580,Z580⟩,⟨Z1614,Z6815,Z1614,Z1614⟩,⟨(R u56 Z2834 56),(R (R Z7693 u28 28) u44 44),(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R (R Z3915 u27 27) u91 91)⟩,⟨⟨Z770,(R (R (R Z5454 u27 27) u91 91) u106 106),Z770,Z770⟩,⟨(R u40 Z1830 40),Z6924,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4387 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4583 u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z809,(R (R Z5487 u27 27) u91 91),Z809,Z809⟩,⟨Z1931,(R Z6992 u28 28),Z1931,Z1931⟩,(R Z3259 u125 125)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4860 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z5810 u107 107),Z1108,Z1108⟩,⟨(R Z2316 u46 46),(R Z7198 u44 44),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3501⟩,⟨⟨(R u65 Z418 65),(R Z5041 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,Z6745,Z1447,Z1447⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z7512 u28 28),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3750⟩,⟨⟨Z620,(R Z5365 u90 90),Z620,Z620⟩,⟨Z1653,(R Z6846 u28 28),Z1653,Z1653⟩,⟨(R u57 Z2938 57),(R Z7741 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4083 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u114 Z897 114),(R Z5557 u107 107),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u7 Z1990 7),Z7055,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3333⟩,⟨⟨(R Z294 u78 78),(R Z4935 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1143 7),(R Z6279 u44 44),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2382 126),(R Z7261 u44 44),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3589⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5215 u27 27) u91 91),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1496 u125 125),Z6772,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2656,(R Z7584 u44 44),Z2656,Z2656⟩,Z3830⟩,⟨⟨Z663,(R Z5411 u90 90),Z663,Z663⟩,⟨Z1712,(R Z6879 u44 44),Z1712,Z1712⟩,⟨(R u57 Z3019 57),(R Z7772 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4768 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z980 20),(R (R Z5664 u100 100) u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u40 Z2041 40),(R Z7091 u44 44),(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3384⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z4956 u27 27) u78 78) u91 91) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u20 Z1183 20),(R Z6587 u44 44),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2431,Z7325,Z2431,Z2431⟩,Z3632⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z5275 u106 106),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1583,Z6799,Z1583,Z1583⟩,⟨(R u117 Z2761 117),Z7616,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3875⟩,⟨⟨(R u71 Z736 71),(R (R Z5436 u27 27) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1790,Z6898,Z1790,Z1790⟩,Z3106,(R (R (R Z4331 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4802 u27 27) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1067 117),(R Z5718 u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2161 u46 46),(R Z7135 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3445⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4991 u78 78) u100 100),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6725,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2487,(R Z7440 u44 44),Z2487,Z2487⟩,Z3692⟩,⟨⟨Z585,(R (R Z5328 u90 90) u100 100),Z585,Z585⟩,⟨Z1633,(R Z6819 u28 28),Z1633,Z1633⟩,⟨(R u117 Z2864 117),(R Z7701 u44 44),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z3974 u78 78)⟩,⟨⟨Z780,(R (R Z5462 u27 27) u91 91),Z780,Z780⟩,⟨Z1871,Z6933,Z1871,Z1871⟩,(R u126 Z3203 126),(R Z4423 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4603 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R (R Z5501 u27 27) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1957,(R (R Z6997 u28 28) u44 44),Z1957,Z1957⟩,(R u126 Z3291 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4868 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,Z5957,Z1119,Z1119⟩,⟨Z2323,(R Z7211 u44 44),Z2323,Z2323⟩,Z3517⟩,⟨⟨(R u65 Z427 65),(R Z5197 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1471 u30 30),Z6749,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2623,Z7521,Z2623,Z2623⟩,Z3757⟩,⟨⟨Z637,(R (R Z5377 u90 90) u106 106),Z637,Z637⟩,⟨Z1657,Z6857,Z1657,Z1657⟩,⟨(R u57 Z2944 57),(R Z7748 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4095 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4734 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z924 20),(R Z5587 u100 100),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u7 Z1996 7),(R Z7064 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3351⟩,⟨⟨(R Z298 u78 78),(R (R Z4939 u78 78) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1149 7),(R Z6411 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2402,(R Z7274 u44 44),Z2402,Z2402⟩,Z3596⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z5225 u106 106),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u126 Z1530 126),Z6780,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2663 u113 113),(R Z7590 u28 28),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3854⟩,⟨⟨Z705,(R (R (R Z5421 u27 27) u91 91) u106 106),Z705,Z705⟩,⟨(R u114 Z1744 114),Z6885,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u57 Z3030 57),(R Z7791 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4784 u27 27) u90 90) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z989 20),(R (R Z5672 u100 100) u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z7103 u44 44),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,Z3390⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4961 u27 27) u78 78) u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1191 56),(R Z6695 u44 44),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2443,(R Z7355 u28 28),Z2443,Z2443⟩,Z3644⟩,⟨⟨Z548,Z5297,Z548,Z548⟩,⟨Z1595,Z6806,Z1595,Z1595⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7633 u28 28),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,Z3879⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5443 u27 27) u91 91) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6905,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z3117,(R (R Z4343 u27 27) u91 91)⟩⟩,⟨⟨⟨Z141,(R (R Z4808 u27 27) u91 91),Z141,Z141⟩,⟨Z1079,Z5737,Z1079,Z1079⟩,⟨Z2208,(R Z7148 u44 44),Z2208,Z2208⟩,Z3451⟩,⟨⟨(R u71 Z363 71),(R Z5004 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),Z6731,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2501 u104 104),(R (R Z7449 u28 28) u44 44),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3710⟩,⟨⟨Z589,(R Z5339 u90 90),Z589,Z589⟩,⟨Z1638,Z6831,Z1638,Z1638⟩,⟨Z2869,(R Z7714 u44 44),Z2869,Z2869⟩,(R Z4014 u107 107)⟩,⟨⟨Z784,(R (R (R Z5466 u27 27) u91 91) u106 106),Z784,Z784⟩,⟨(R Z1897 u53 53),(R Z6942 u44 44),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3231,(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4619 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z5519,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1974 u104 104) u118 118),Z7020,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u126 Z3303 126)⟩,⟨⟨Z247,Z4882,Z247,Z247⟩,⟨(R Z1127 u118 118),Z6001,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2336,Z7227,Z2336,Z2336⟩,Z3528⟩,⟨⟨Z436,(R Z5207 u90 90),Z436,Z436⟩,⟨Z1478,(R Z6754 u28 28),Z1478,Z1478⟩,⟨Z2634,(R Z7529 u28 28),Z2634,Z2634⟩,Z3763⟩,⟨⟨(R Z646 u78 78),(R (R Z5383 u90 90) u107 107),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1666 1),Z6863,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2956 121),(R Z7753 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4119 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4739 u78 78) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5608 u106 106) u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2019 71),Z7074,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3359⟩,⟨⟨(R u7 Z317 7),(R (R Z4944 u78 78) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R Z6517 u44 44),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2407,Z7293,Z2407,Z2407⟩,Z3613⟩,⟨⟨Z500,Z5245,Z500,Z500⟩,⟨Z1553,Z6786,Z1553,Z1553⟩,⟨(R u56 Z2672 56),(R Z7595 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3861⟩,⟨⟨(R u7 Z714 7),(R (R Z5426 u27 27) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1767,Z6889,Z1767,Z1767⟩,⟨(R u121 Z3055 121),Z7800,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4789 u90 90) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1046 u53 53),(R Z5680 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 Z2086 57),(R Z7118 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3425⟩,⟨⟨(R u7 Z335 7),(R (R Z4969 u78 78) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6716,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2452 u107 107),Z7370,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3658⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z5316 u27 27) u90 90) u91 91),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1603,Z6810,Z1603,Z1603⟩,⟨(R u62 Z2792 62),(R Z7683 u44 44),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3883⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5447 u27 27) u91 91) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,Z6911,Z1822,Z1822⟩,(R Z3121 u122 122),Z4372⟩⟩,⟨⟨⟨Z163,(R Z4828 u106 106),Z163,Z163⟩,⟨(R Z1097 u30 30),(R Z5767 u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2287,(R Z7159 u44 44),Z2287,Z2287⟩,Z3456⟩,⟨⟨(R Z386 u104 104),(R (R Z5013 u78 78) u106 106),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6735,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2505 u104 104),Z7472,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3719⟩,⟨⟨Z593,(R Z5347 u90 90),Z593,Z593⟩,⟨Z1642,Z6837,Z1642,Z1642⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z7729 u44 44),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,(R (R Z4059 u78 78) u90 90)⟩,⟨⟨Z801,(R (R (R Z5473 u27 27) u91 91) u107 107),Z801,Z801⟩,⟨(R u117 Z1903 117),Z6964,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3242,Z4467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4555 u106 106) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z806 u78 78),(R (R Z5481 u27 27) u91 91),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1924,Z6985,Z1924,Z1924⟩,Z3255⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4850 u107 107),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1104,(R Z5794 u107 107),Z1104,Z1104⟩,⟨(R (R Z2294 u100 100) u106 106),Z7179,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,Z3472⟩,⟨⟨(R u1 Z401 1),(R Z5031 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6741,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7494,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3738⟩,⟨⟨Z598,(R (R Z5358 u90 90) u100 100),Z598,Z598⟩,⟨Z1650,(R Z6842 u28 28),Z1650,Z1650⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7738 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R (R Z4075 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4655,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z5546 u106 106),Z864,Z864⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z7049 u44 44),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,Z3326⟩,⟨⟨Z285,(R Z4926 u78 78),Z285,Z285⟩,⟨(R u7 Z1137 7),(R Z6195 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2346 u125 125),(R (R Z7253 u28 28) u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3568⟩,⟨⟨Z459,(R (R (R Z5212 u27 27) u91 91) u106 106),Z459,Z459⟩,⟨Z1487,Z6764,Z1487,Z1487⟩,⟨Z2647,(R Z7568 u28 28),Z2647,Z2647⟩,Z3824⟩,⟨⟨Z653,(R Z5395 u90 90),Z653,Z653⟩,⟨(R u65 Z1698 65),Z6871,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7765 u28 28) u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4235⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4746 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z974 20),(R (R Z5653 u100 100) u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u40 Z2035 40),Z7083,(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z3378⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4953 u27 27) u78 78) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R (R Z6555 u28 28) u44 44),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2425,Z7300,Z2425,Z2425⟩,Z3618⟩,⟨⟨(R Z540 u91 91),Z5266,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1578 u27 27),Z6794,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u20 Z2686 20),Z7605,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3868⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5433 u27 27) u91 91) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1782,Z6894,Z1782,Z1782⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7849 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R (R Z4322 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4798 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1056 117),(R Z5692 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7130 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3439⟩,⟨⟨(R u7 Z340 7),(R Z4983 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6721 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2481,(R Z7413 u28 28),Z2481,Z2481⟩,Z3689⟩,⟨⟨Z581,(R (R (R Z5322 u27 27) u90 90) u91 91),Z581,Z581⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6816,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2851 u53 53),(R Z7695 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3931⟩,⟨⟨Z771,(R (R (R Z5455 u27 27) u91 91) u107 107),Z771,Z771⟩,⟨(R u40 Z1831 40),Z6925,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u62 Z3181 62),Z4403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4587 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z810 u78 78),(R (R Z5489 u27 27) u91 91),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u40 Z1937 40),(R Z6993 u28 28),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4863 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1113,Z5818,Z1113,Z1113⟩,⟨(R Z2318 u46 46),Z7200,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3503⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5193 u27 27) u90 90) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,Z6746,Z1461,Z1461⟩,⟨Z2613,Z7515,Z2613,Z2613⟩,Z3753⟩,⟨⟨Z621,(R Z5371 u90 90),Z621,Z621⟩,⟨Z1654,Z6849,Z1654,Z1654⟩,⟨(R u57 Z2940 57),(R Z7742 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4086 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4703,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u114 Z909 114),Z5564,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u7 Z1992 7),(R Z7058 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3335⟩,⟨⟨(R Z295 u78 78),(R Z4936 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1145 7),(R Z6311 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2388 126),Z7265,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3591⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5217 u27 27) u91 91),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1497 u125 125),Z6773,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2658,Z7586,Z2658,Z2658⟩,Z3831⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5418 u27 27) u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1723,(R Z6880 u44 44),Z1723,Z1723⟩,⟨(R u57 Z3020 57),(R Z7778 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4774 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z982 20),(R (R Z5665 u100 100) u106 106),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z7096,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,Z3385⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z4957 u27 27) u78 78) u91 91) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1184,(R Z6639 u44 44),Z1184,Z1184⟩,⟨Z2435,(R Z7343 u28 28),Z2435,Z2435⟩,Z3633⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5276 u106 106),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1588,(R Z6802 u44 44),Z1588,Z1588⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z7627 u44 44),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,Z3876⟩,⟨⟨(R u71 Z739 71),(R (R Z5438 u27 27) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1791,Z6899,Z1791,Z1791⟩,Z3107,(R (R (R Z4335 u27 27) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4803 u27 27) u91 91) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R Z5723 u107 107),Z1070,Z1070⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7136 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3446⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4994 u78 78) u100 100),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6727 u44 44),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2490,Z7442,Z2490,Z2490⟩,Z3696⟩,⟨⟨Z586,(R (R Z5330 u90 90) u106 106),Z586,Z586⟩,⟨Z1634,Z6821,Z1634,Z1634⟩,⟨(R u117 Z2865 117),Z7705,(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R Z3986 u90 90)⟩,⟨⟨Z781,(R (R Z5463 u27 27) u91 91),Z781,Z781⟩,⟨Z1893,(R Z6936 u28 28),Z1893,Z1893⟩,(R u126 Z3209 126),Z4427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4614 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R (R Z5502 u27 27) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1968,(R Z6999 u28 28),Z1968,Z1968⟩,(R u126 Z3293 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4869 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u118 118),Z5959,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2325,(R Z7217 u28 28),Z2325,Z2325⟩,Z3519⟩,⟨⟨(R u65 Z428 65),(R (R Z5198 u90 90) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1472 u30 30),Z6750,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2629,(R Z7522 u28 28),Z2629,Z2629⟩,Z3759⟩,⟨⟨Z638,(R (R Z5380 u90 90) u106 106),Z638,Z638⟩,⟨Z1658,(R Z6859 u44 44),Z1658,Z1658⟩,⟨(R u57 Z2946 57),(R (R Z7750 u28 28) u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4103 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4736 u27 27) u78 78) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z943 u27 27),(R (R Z5588 u100 100) u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1997 7),Z7068,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3352⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4940 u78 78) u90 90) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R Z6435 u44 44),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2403,Z7276,Z2403,Z2403⟩,Z3609⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z5233,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u126 Z1535 126),Z6782,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2665 u113 113),(R Z7591 u28 28),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3858⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5422 u27 27) u91 91) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u114 Z1757 114),Z6886,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u57 Z3032 57),(R Z7792 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4785 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5673 u100 100) u107 107),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u56 (R u40 Z2049 40) 56),Z7105,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,Z3413⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4964 u27 27) u78 78) u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1193 20),Z6713,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2448 u107 107),(R (R Z7358 u28 28) u44 44),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3645⟩,⟨⟨Z551,(R (R (R Z5313 u27 27) u90 90) u91 91),Z551,Z551⟩,⟨(R Z1600 u91 91),Z6807,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z7636,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,Z3880⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5444 u27 27) u91 91) u100 100) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6906,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R Z3118 u122 122),(R (R Z4364 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4811 u27 27) u91 91),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1082,Z5752,Z1082,Z1082⟩,⟨Z2209,Z7150,Z2209,Z2209⟩,Z3452⟩,⟨⟨(R u71 Z365 71),(R Z5010 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),Z6732,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2502 u104 104),(R Z7451 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3713⟩,⟨⟨Z590,(R (R Z5340 u90 90) u100 100),Z590,Z590⟩,⟨Z1639,Z6832,Z1639,Z1639⟩,⟨(R Z2876 u120 120),Z7716,(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z4022⟩,⟨⟨Z790,(R (R (R Z5468 u27 27) u91 91) u106 106),Z790,Z790⟩,⟨Z1899,Z6952,Z1899,Z1899⟩,(R Z3232 u64 64),Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4622,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z5532 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1975 u118 118),(R Z7023 u44 44),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3306 126)⟩,⟨⟨Z268,Z4888,Z268,Z268⟩,⟨(R Z1128 u118 118),Z6003,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2339,Z7241,Z2339,Z2339⟩,Z3531⟩,⟨⟨Z440,(R (R Z5208 u27 27) u91 91),Z440,Z440⟩,⟨Z1479,Z6756,Z1479,Z1479⟩,⟨Z2635,(R Z7548 u44 44),Z2635,Z2635⟩,Z3764⟩,⟨⟨(R Z647 u78 78),(R (R Z5385 u90 90) u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1672 1),(R Z6865 u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2957 121),(R (R Z7755 u28 28) u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4740 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5609 u106 106),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2021 71),Z7075,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3372⟩,⟨⟨(R u71 Z318 71),(R (R Z4947 u78 78) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z6519 u44 44),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2408,Z7294,Z2408,Z2408⟩,Z3614⟩,⟨⟨(R Z514 u27 27),(R Z5247 u100 100),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1555,(R Z6789 u44 44),Z1555,Z1555⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7596 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3862⟩,⟨⟨(R u7 Z716 7),(R (R Z5429 u27 27) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1770,Z6890,Z1770,Z1770⟩,⟨(R (R Z3069 u91 91) u107 107),Z7801,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,(R (R Z4315 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4790 u90 90) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1049 u53 53),(R Z5682 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2089 57),(R Z7124 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3427⟩,⟨⟨(R u7 Z336 7),(R Z4978 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z6717,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R Z2453 u107 107),(R Z7392 u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3661⟩,⟨⟨Z577,(R (R (R (R Z5317 u27 27) u90 90) u91 91) u106 106),Z577,Z577⟩,⟨(R Z1604 u91 91),Z6811,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2825,(R Z7688 u28 28),Z2825,Z2825⟩,Z3885⟩,⟨⟨Z754,(R (R (R Z5449 u27 27) u91 91) u100 100),Z754,Z754⟩,⟨(R u40 Z1824 40),Z6918,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R Z3123 u122 122),Z4379⟩⟩,⟨⟨⟨Z178,(R Z4838 u100 100),Z178,Z178⟩,⟨(R Z1098 u30 30),(R Z5772 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R Z7167 u44 44),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,Z3458⟩,⟨⟨Z387,(R (R Z5016 u78 78) u106 106),Z387,Z387⟩,⟨(R Z1312 u28 28),Z6737,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2506 u104 104),(R Z7483 u44 44),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3722⟩,⟨⟨Z594,(R (R Z5352 u90 90) u100 100),Z594,Z594⟩,⟨Z1643,Z6838,Z1643,Z1643⟩,⟨(R u56 (R u40 Z2888 40) 56),Z7732,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,(R (R (R Z4061 u27 27) u78 78) u91 91)⟩,⟨⟨Z802,(R (R (R Z5474 u27 27) u91 91) u107 107),Z802,Z802⟩,⟨(R u117 Z1905 117),Z6969,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3243,(R (R Z4475 u100 100) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4571 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z807 u78 78),(R (R Z5483 u27 27) u91 91),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u40 Z1925 40),(R Z6988 u44 44),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z3257⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4852,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1105,(R Z5797 u107 107),Z1105,Z1105⟩,⟨Z2295,(R Z7192 u28 28),Z2295,Z2295⟩,Z3475⟩,⟨⟨(R u1 Z402 1),(R Z5034 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1443 u90 90) u91 91),Z6742,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z7497 u44 44),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3739⟩,⟨⟨Z599,(R (R Z5361 u90 90) u100 100),Z599,Z599⟩,⟨Z1651,(R (R Z6844 u28 28) u44 44),Z1651,Z1651⟩,⟨(R u57 Z2936 57),(R Z7739 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4079 u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4666,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z875 20),(R Z5549 u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z7051,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,Z3327⟩,⟨⟨Z289,(R (R Z4927 u78 78) u106 106),Z289,Z289⟩,⟨(R u7 Z1139 7),(R Z6219 u44 44),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2347 u125 125),(R Z7254 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3569⟩,⟨⟨Z461,(R (R (R Z5213 u27 27) u91 91) u107 107),Z461,Z461⟩,⟨Z1490,Z6766,Z1490,Z1490⟩,⟨Z2648,(R Z7578 u28 28),Z2648,Z2648⟩,Z3827⟩,⟨⟨Z654,(R Z5396 u90 90),Z654,Z654⟩,⟨(R u65 Z1700 65),Z6872,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7766 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4246⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4749 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z976 20),(R Z5658 u100 100),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u56 (R u40 Z2036 40) 56),Z7084,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,Z3380⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z4954 u27 27) u78 78) u91 91) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R Z6559 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2426,(R Z7303 u44 44),Z2426,Z2426⟩,Z3619⟩,⟨⟨(R Z541 u107 107),(R Z5269 u106 106),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1581,Z6795,Z1581,Z1581⟩,⟨(R u114 Z2694 114),(R Z7608 u44 44),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3873⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5434 u27 27) u91 91) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1787,Z6895,Z1787,Z1787⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7851 u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,(R (R (R Z4323 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4799 u27 27) u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1058 117),(R Z5715 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z7133 u28 28) u44 44),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3441⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4984 u78 78),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6723,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2484,Z7416,Z2484,Z2484⟩,Z3690⟩,⟨⟨Z582,(R (R (R Z5325 u27 27) u90 90) u91 91),Z582,Z582⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6817,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2862 117),(R Z7696 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R Z3939 u107 107)⟩,⟨⟨Z774,(R (R Z5456 u27 27) u91 91),Z774,Z774⟩,⟨(R u40 Z1837 40),(R Z6928 u44 44),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z4415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4594 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,(R (R Z5492 u27 27) u91 91),Z811,Z811⟩,⟨(R u40 Z1940 40),(R Z6994 u28 28),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4866 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,Z5831,Z1114,Z1114⟩,⟨(R Z2319 u46 46),Z7203,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3505⟩,⟨⟨(R u65 Z422 65),(R Z5195 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1469 u30 30),Z6747,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2619,(R Z7518 u44 44),Z2619,Z2619⟩,Z3754⟩,⟨⟨Z623,(R Z5372 u90 90),Z623,Z623⟩,⟨Z1655,(R Z6852 u44 44),Z1655,Z1655⟩,⟨(R u57 Z2941 57),(R (R Z7744 u28 28) u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4087 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4707,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5565,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z7060,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3337⟩,⟨⟨Z296,(R (R (R (R Z4937 u27 27) u78 78) u90 90) u91 91),Z296,Z296⟩,⟨(R u7 Z1146 7),(R Z6387 u44 44),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2396 u78 78) u106 106),Z7266,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3593⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R (R Z5220 u27 27) u91 91),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R Z1498 u125 125),(R Z6775 u44 44),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2660 u113 113),(R Z7588 u28 28),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3833⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5419 u27 27) u91 91) u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1734,Z6883,Z1734,Z1734⟩,⟨(R u57 Z3021 57),Z7780,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4267 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4775 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z983 20),(R (R Z5667 u100 100) u106 106),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z7097 u28 28),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,Z3386⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4958 u27 27) u78 78) u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z1187 20),(R Z6659 u44 44),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2437,Z7346,Z2437,Z2437⟩,Z3635⟩,⟨⟨Z546,(R Z5283 u107 107),Z546,Z546⟩,⟨Z1589,Z6804,Z1589,Z1589⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z7628 u44 44),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,Z3877⟩,⟨⟨(R u71 Z740 71),(R (R Z5441 u27 27) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6900,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z3114,(R (R Z4339 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4804 u27 27) u91 91) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z5730,Z1076,Z1076⟩,⟨Z2204,Z7145,Z2204,Z2204⟩,Z3447⟩,⟨⟨(R u71 Z361 71),(R (R Z4995 u78 78) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,Z6728,Z1235,Z1235⟩,⟨Z2493,(R Z7445 u28 28),Z2493,Z2493⟩,Z3707⟩,⟨⟨Z587,(R Z5332 u90 90),Z587,Z587⟩,⟨Z1635,Z6822,Z1635,Z1635⟩,⟨(R u117 Z2866 117),(R Z7708 u44 44),(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z4006⟩,⟨⟨Z782,(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),Z782,Z782⟩,⟨(R Z1894 u53 53),Z6938,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z4430 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4615 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R Z5508 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1971 u104 104) u118 118),Z7009,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4875 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1125 u118 118),Z5961,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2332,Z7220,Z2332,Z2332⟩,Z3521⟩,⟨⟨(R u65 Z430 65),(R (R Z5199 u90 90) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1475,Z6751,Z1475,Z1475⟩,⟨Z2632,(R Z7524 u28 28),Z2632,Z2632⟩,Z3760⟩,⟨⟨Z641,(R (R Z5381 u90 90) u106 106),Z641,Z641⟩,⟨Z1659,Z6860,Z1659,Z1659⟩,⟨(R u57 Z2947 57),(R Z7751 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4737 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z5600,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2016 71),Z7069,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3353⟩,⟨⟨(R u7 Z314 7),(R (R Z4941 u78 78) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R Z6479 u44 44),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2404,(R Z7287 u44 44),Z2404,Z2404⟩,Z3610⟩,⟨⟨Z493,(R Z5237 u106 106),Z493,Z493⟩,⟨(R u126 Z1541 126),(R Z6783 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2666,(R (R Z7593 u28 28) u44 44),Z2666,Z2666⟩,Z3859⟩,⟨⟨(R u7 Z710 7),(R (R Z5423 u27 27) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6887,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u121 Z3045 121),Z7796,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4787 u90 90) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5678 u100 100) u107 107),Z1023,Z1023⟩,⟨(R u40 Z2052 40),Z7107,(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3422⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4965 u27 27) u78 78) u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z6714,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2449 u107 107),(R Z7359 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3647⟩,⟨⟨Z557,(R (R (R Z5314 u27 27) u90 90) u91 91),Z557,Z557⟩,⟨(R Z1601 u91 91),(R Z6808 u28 28),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7639 u44 44),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3881⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5445 u27 27) u91 91) u100 100) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1817 u107 107),Z6909,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z3119 u122 122),(R (R Z4368 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4816 u106 106),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1088,(R (R Z5759 u106 106) u107 107),Z1088,Z1088⟩,⟨(R Z2210 u44 44),(R Z7154 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3454⟩,⟨⟨(R u71 Z366 71),(R Z5011 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6733,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2503,Z7461,Z2503,Z2503⟩,Z3715⟩,⟨⟨Z591,(R Z5341 u90 90),Z591,Z591⟩,⟨Z1640,Z6833,Z1640,Z1640⟩,⟨(R u56 (R u40 Z2881 40) 56),(R Z7727 u44 44),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩,(R Z4055 u78 78)⟩,⟨⟨Z791,(R (R (R Z5471 u27 27) u91 91) u106 106),Z791,Z791⟩,⟨(R u117 Z1900 117),Z6960,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z3233 u64 64),Z4451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4631,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z5540,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z7032 u44 44),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3317⟩,⟨⟨Z269,(R (R Z4921 u78 78) u90 90),Z269,Z269⟩,⟨Z1129,(R Z6087 u44 44),Z1129,Z1129⟩,⟨(R Z2342 u125 125),(R Z7244 u44 44),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3563⟩,⟨⟨Z452,(R (R Z5209 u27 27) u91 91),Z452,Z452⟩,⟨Z1481,Z6757,Z1481,Z1481⟩,⟨Z2644,(R Z7561 u44 44),Z2644,Z2644⟩,Z3784⟩,⟨⟨(R Z649 u78 78),(R (R Z5389 u90 90) u107 107),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1689 65),Z6866,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2963 121),(R Z7757 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4195 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4741 u78 78) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z969 u91 91),(R Z5615 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2022 71),(R Z7078 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3373⟩,⟨⟨(R u71 Z319 71),(R (R Z4950 u78 78) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z6525,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2413,(R Z7297 u28 28),Z2413,Z2413⟩,Z3615⟩,⟨⟨Z515,(R (R Z5248 u100 100) u106 106),Z515,Z515⟩,⟨Z1557,Z6790,Z1557,Z1557⟩,⟨(R u56 Z2683 56),Z7598,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3863⟩,⟨⟨(R u7 Z719 7),(R (R Z5430 u27 27) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1771,(R Z6891 u28 28),Z1771,Z1771⟩,⟨Z3071,(R Z7813 u44 44),Z3071,Z3071⟩,(R (R Z4319 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4791 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1051,(R Z5685 u100 100),Z1051,Z1051⟩,⟨(R u57 Z2095 57),Z7126,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3430⟩,⟨⟨(R u7 Z337 7),(R (R Z4979 u78 78) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,Z6718,Z1210,Z1210⟩,⟨Z2454,(R Z7393 u44 44),Z2454,Z2454⟩,Z3663⟩,⟨⟨Z578,(R (R (R (R Z5318 u27 27) u90 90) u91 91) u107 107),Z578,Z578⟩,⟨(R Z1605 u91 91),Z6812,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u56 Z2830 56),(R Z7689 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3886⟩,⟨⟨Z758,(R (R (R Z5452 u27 27) u91 91) u100 100),Z758,Z758⟩,⟨(R u40 Z1825 40),Z6919,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u62 (R u57 Z3125 57) 62),Z4380⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4839 u100 100) u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1100 u30 30),(R Z5782 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R Z7168 u44 44),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,Z3469⟩,⟨⟨(R u1 Z389 1),(R (R Z5019 u78 78) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6738 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2522 57),(R Z7484 u44 44),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3733⟩,⟨⟨Z595,(R (R (R Z5353 u90 90) u100 100) u106 106),Z595,Z595⟩,⟨Z1644,(R Z6839 u28 28),Z1644,Z1644⟩,⟨(R u56 (R u40 Z2890 40) 56),(R Z7733 u28 28),(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩,(R (R (R Z4063 u27 27) u78 78) u91 91)⟩,⟨⟨Z803,(R (R (R Z5476 u27 27) u91 91) u107 107),Z803,Z803⟩,⟨(R u117 Z1911 117),(R Z6972 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3245,(R Z4495 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27627 ok27627)
