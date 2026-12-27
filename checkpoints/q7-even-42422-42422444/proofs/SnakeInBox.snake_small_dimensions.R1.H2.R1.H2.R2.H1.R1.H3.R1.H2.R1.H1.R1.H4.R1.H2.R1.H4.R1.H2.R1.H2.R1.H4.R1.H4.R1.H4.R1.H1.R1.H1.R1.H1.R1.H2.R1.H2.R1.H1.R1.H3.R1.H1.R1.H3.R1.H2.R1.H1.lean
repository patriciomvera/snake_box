import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s38642 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 7674593222366639472676) (lf 90117)) (node (lf 15100813457) (lf 9150449837458353291292) (lf 15100813457) (lf 15100813457)) (node (lf 97926681115941660810297348) (lf 1103478674856214536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304034852) (lf 693631314334793740) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1155211) (lf 3539313) (lf 891803991590617126) (lf 1155211)) (node (lf 10994466657705893576714) (lf 116559775957036) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8043708269824413548682) (lf 134701315194918) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693613) (lf 7010483405318030360596) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027202705) (lf 119855827861556) (lf 909835988728627270) (lf 14027202705)) (node (lf 105564995944592) (lf 16643981364) (lf 105564995944592) (lf 105564995944592)) (node (lf 8265082710607389065360) (lf 7305577260705321746440) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1693419988130267224) (lf 765702099425329174) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 18143888236557) (lf 14228185172) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 954868680830386240) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 891813890416492552) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211543) (lf 101165405241370) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1138823) (lf 3342667) (lf 792723700276658212) (lf 1138823)) (node (lf 12013887651) (lf 119857237147676) (lf 12013887651) (lf 12013887651)) (node (lf 13893165251) (lf 738667312957390860) (lf 13893165251) (lf 13893165251)) (node (lf 127008828350631) (lf 7453232280287582666764) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293049477) (lf 3441021) (lf 101166478983210) (lf 95118293049477)) (node (lf 59926672416805) (lf 1008906378532012084) (lf 59926672416805) (lf 59926672416805)) (node (lf 121509793849485) (lf 936845487771353136) (lf 121509793849485) (lf 121509793849485)) (node (lf 7047094321) (lf 765693305077186580) (lf 7047094321) (lf 7047094321))) (node (node (lf 46731190509573) (lf 918834388870463542) (lf 1044957171689521246) (lf 46731190509573)) (node (lf 837769598262853778) (lf 981884781036519478) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728659) (lf 7674539163777948139528) (lf 1728659) (lf 1728659)) (node (lf 2105533) (lf 891809487940616214) (lf 2105533) (lf 2105533))) (node (node (lf 103914386137229) (lf 136347495727111) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015844192414) (lf 116561655005256) (lf 105015844192414) (lf 105015844192414)) (node (lf 1576312652513787934) (lf 7453376393276635529224) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3178785) (lf 6125057710773940551712) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 999889283538681892) (lf 2483134469)) (node (lf 94569074278532) (lf 954857684640104492) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874309) (lf 1103509461987557396) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032807) (lf 1044936278015803404) (lf 8121032807) (lf 8121032807))) (node (node (lf 647215) (lf 1008892087766876188) (lf 999900284157935664) (lf 647215)) (node (lf 130304007577765) (lf 918839882200645684) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 134704133701700) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 8560145015501272629268) (lf 2023669) (lf 2023669))) (node (node (lf 10256632915856606773254) (lf 981886982677020730) (lf 108857557303364) (lf 10256632915856606773254)) (node (lf 855785096552530086) (lf 9150449853951027707962) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16577716423) (lf 7305649318299359805448) (lf 16577716423) (lf 16577716423)) (node (lf 3252619) (lf 936859778536783894) (lf 3252619) (lf 3252619))) (node (node (lf 4228112407) (lf 774704904525938716) (lf 4228112407) (lf 4228112407)) (node (lf 106115557105825) (lf 13691027532) (lf 106115557105825) (lf 106115557105825)) (node (lf 1585320401457315872) (lf 5903624713299868942348) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309867) (lf 8560081971703559094304) (lf 3309867) (lf 3309867)))) (node (node (node (lf 581639) (lf 3490145) (lf 891813892429758502) (lf 581639)) (node (lf 2617548809) (lf 864785693166534700) (lf 2617548809) (lf 2617548809)) (node (lf 127556839325832) (lf 134700912541728) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040960227) (lf 720657306387398676) (lf 16040960227) (lf 16040960227))) (node (node (lf 5435957261) (lf 954857688331354156) (lf 8560199074089963962416) (lf 5435957261)) (node (lf 4228243499) (lf 981901273039798324) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412365) (lf 134706147213400) (lf 53331750412365) (lf 53331750412365)) (node (lf 2040053) (lf 999880487445659668) (lf 2040053) (lf 2040053))) (node (node (lf 87421711769747) (lf 981896878281670732) (lf 8781587038866296668234) (lf 87421711769747)) (node (lf 103916399583387) (lf 9150566947541339553850) (lf 103916399583387) (lf 103916399583387)) (node (lf 50033349713947) (lf 7010528434717234380808) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 738675007189975066) (lf 3244301) (lf 3244301))) (node (node (lf 10625612834976808796176) (lf 819740900799725596) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624729795) (lf 8486511200076538052698) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 720652908340887564) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 7453376406470775062560) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286727) (lf 3227973) (lf 7010528450110397169700) (lf 286727)) (node (lf 1335331) (lf 9150485866255372320796) (lf 1335331) (lf 1335331)) (node (lf 56630151012419) (lf 1103492968507588616) (lf 56630151012419) (lf 56630151012419)) (node (lf 57731273252903) (lf 720652910756888588) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155085) (lf 3375481) (lf 8191264187117543702566) (lf 1155085)) (node (lf 102815948431523) (lf 123156845821996) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928551710789) (lf 909820591472197674) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906480301) (lf 8560009907512451268628) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 6711312395) (lf 1071965575314260038) (lf 1812111379)) (node (lf 12886352016) (lf 837769592960401462) (lf 12886352016) (lf 12886352016)) (node (lf 1008921229187940496) (lf 8191020976244990836744) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956185273) (lf 90165859352598) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1279039888305635340) (lf 1008926172627337306) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356211759) (lf 9150566950839874437184) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853197) (lf 1044936277747367944) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 8191210137324945391642) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3539277) (lf 936849888569327652) (lf 1335435)) (node (lf 3557072931) (lf 123155772080156) (lf 3557072931) (lf 3557072931)) (node (lf 1646665) (lf 909804098797781004) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 7453250294686092181516) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 7674755355251759988778) (lf 6346382602072256233604)) (node (lf 11068532859376786292772) (lf 12214255668) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 990906280989769868) (lf 1044931878828441648) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1657384043480219696) (lf 828759098391920660) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10182981046450943836164) (lf 1008906381418037302) (lf 104459510775870) (lf 10182981046450943836164)) (node (lf 11363716796102272647188) (lf 123157516910646) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 46734814781461) (lf 6272613635771236352008) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941725) (lf 1044931877552914454) (lf 1941725) (lf 1941725))) (node (node (lf 8117414157133615939732) (lf 1106020) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 175926223028256) (lf 9150593976835685220424) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025195679) (lf 7674755336560062316552) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326241) (lf 7674584212968361459744) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 7453250308979743342630) (lf 4630814725)) (node (lf 1368103) (lf 7084369473998944649260) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 12349038614) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738633) (lf 999876089398984716) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302673) (lf 1116978477548142603) (lf 8560145030894435418160) (lf 1302673)) (node (lf 130303739076749) (lf 105559827677236) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 134706147213380) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 81369766592532) (lf 2023651) (lf 2023651))) (node (node (lf 12416458889) (lf 102263910334522) (lf 114355115524164) (lf 12416458889)) (node (lf 1107989974220161190) (lf 109963645616186) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16510501062) (lf 8560027915313891016712) (lf 16510501062) (lf 16510501062)) (node (lf 3449251) (lf 1044957166320730134) (lf 3449251) (lf 3449251))) (node (node (lf 12819112095) (lf 837755296490618908) (lf 12819112095) (lf 12819112095)) (node (lf 141300197630113) (lf 981901273710936148) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025212065) (lf 6493920523659648335884) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506477) (lf 936849888300892192) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1122313) (lf 3424613) (lf 999900283486847014) (lf 1122313)) (node (lf 7046750217) (lf 900814490185564204) (lf 7046750217) (lf 7046750217)) (node (lf 50032947060803) (lf 1103496268921569316) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040681643) (lf 1044916484389912596) (lf 16040681643) (lf 16040681643))) (node (node (lf 3288604689) (lf 1008900883859898412) (lf 999895880608448560) (lf 3288604689)) (node (lf 7449600047) (lf 14227767348) (lf 7449600047) (lf 7449600047)) (node (lf 5436448841) (lf 5903588682303826657288) (lf 5436448841) (lf 5436448841)) (node (lf 8121147447) (lf 720660604922314774) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407060603027) (lf 1117004867103031372) (lf 999913472794493008) (lf 120407060603027)) (node (lf 102816351084699) (lf 123157785346106) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696388194831515674) (lf 765686709349597192) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162383) (lf 7674593216869081333786) (lf 3162383) (lf 3162383))) (node (node (lf 10805829789) (lf 7822257242551085383708) (lf 10805829789) (lf 10805829789)) (node (lf 15235375299) (lf 1035951066443448416) (lf 15235375299) (lf 15235375299)) (node (lf 6913024035) (lf 792710503452557324) (lf 6913024035) (lf 6913024035)) (node (lf 3522875) (lf 8560199065293870940192) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 765702102512386084) (lf 286739)) (node (lf 2886000675) (lf 8265096193911231774748) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106405347334) (lf 134699301928968) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108608643271) (lf 6493992581253686394892) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81000833945388945089052676) (lf 3473785) (lf 8191291208715307974694) (lf 81000833945388945089052676)) (node (lf 837764100167843978) (lf 126455380754476) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388872717) (lf 134701986119728) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493358686254) (lf 7674584206371291693076) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 12013707411) (lf 136347495333899) (lf 1044946176573243466) (lf 12013707411)) (node (lf 3959857203) (lf 109963377180726) (lf 3959857203) (lf 3959857203)) (node (lf 5704933395) (lf 792708304429301768) (lf 5704933395) (lf 5704933395)) (node (lf 1153058410180968632) (lf 909818389160312854) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 88521223397517) (lf 14630871130) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732412989545260630046) (lf 123158187999296) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101304989) (lf 7674701293364533772296) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 7674755346455666966554) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3260753) (lf 936838887815807012) (lf 1597603)) (node (lf 6778363941) (lf 9150620974244193681436) (lf 6778363941) (lf 6778363941)) (node (lf 40136939708425) (lf 1103472078591655956) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 7010555458514021908492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980775231620) (lf 819740903416971292) (lf 999892582073565226) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 954865381221548084) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472298815628) (lf 134703731900490) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 974899) (lf 7674638249566820237332) (lf 974899) (lf 974899))) (node (node (lf 10537312389) (lf 12214919222) (lf 936853182003937342) (lf 10537312389)) (node (lf 11437512784544503578662) (lf 126456051843126) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544308434414017740820) (lf 7453205256490795139080) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249018081) (lf 12348751894) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302559) (lf 15435874315) (lf 1302559) (lf 1302559)) (node (lf 106115691421857) (lf 126457259802696) (lf 106115691421857) (lf 106115691421857)) (node (lf 14967070879) (lf 936823495189987336) (lf 14967070879) (lf 14967070879)) (node (lf 3309863) (lf 828753601639006240) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3162463) (lf 7305703377987562766374) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 100067101294636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745161) (lf 738675009538785306) (lf 57730333745161) (lf 57730333745161)) (node (lf 860233) (lf 8191264172823892541452) (lf 860233) (lf 860233))) (node (node (lf 1302663) (lf 10470121500) (lf 96762929381424) (lf 1302663)) (node (lf 8707709976289488486540) (lf 954873077803057204) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198023) (lf 1103512763877933126) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 7674755343157132083220) (lf 1859763) (lf 1859763))) (node (node (lf 12349341832) (lf 12482723851) (lf 127550328864836) (lf 12349341832)) (node (lf 16711688377) (lf 112162668904506) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769429) (lf 7010510420318724866056) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 720660607338283034) (lf 3383707) (lf 3383707))) (node (node (lf 14966841503) (lf 1008892084880834588) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933327044768) (lf 8486511196778003169364) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123709890896033) (lf 7305577262904345001996) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424565) (lf 7674701306558673305632) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13490004101) (lf 3457383) (lf 7674701309857208188966) (lf 13490004101)) (node (lf 7046832137) (lf 918828888695078956) (lf 7046832137) (lf 7046832137)) (node (lf 120410416455883) (lf 1103512761596231716) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857723052202) (lf 6493947549655459119124) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10805715085) (lf 1116987274916986924) (lf 936853188446388286) (lf 10805715085)) (node (lf 4362477615) (lf 123152013983796) (lf 4362477615) (lf 4362477615)) (node (lf 114912858317001) (lf 7305541231908302716936) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712130743) (lf 84668301131798) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073868947) (lf 981901276328181844) (lf 1071984262045827160) (lf 120409073868947)) (node (lf 846779546229620890) (lf 136351925076026) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 121510733373595) (lf 7305703361494888349704) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293455) (lf 7453250302382673575962) (lf 3293455) (lf 3293455))) (node (node (lf 15100813471) (lf 9150422815860589019164) (lf 15100813471) (lf 15100813471)) (node (lf 55531042021443) (lf 126458870415456) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859779) (lf 6125012663782550487052) (lf 1859779) (lf 1859779)) (node (lf 3309887) (lf 999887084515426336) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 792723698934480932) (lf 1138821)) (node (lf 15235063971) (lf 8265123215508996046876) (lf 15235063971) (lf 15235063971)) (node (lf 127007083520195) (lf 666609718919331852) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777063) (lf 738667310608580620) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95117487743109) (lf 3219847) (lf 792726998811541546) (lf 95117487743109)) (node (lf 24741897609229) (lf 900819985864507444) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124497688531337228) (lf 909823889604427824) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449944145) (lf 828753600833699860) (lf 7449944145) (lf 7449944145))) (node (node (lf 945853788618653843) (lf 425995) (lf 1071971072872398928) (lf 945853788618653843)) (node (lf 12282388643) (lf 8265096208204882935862) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 936823494652641288) (lf 14698586323) (lf 14698586323)) (node (lf 208915397509228) (lf 909820588183601174) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 121506572230797) (lf 1117015860944044043) (lf 121506572230797) (lf 121506572230797)) (node (lf 864796144299327646) (lf 136352327729216) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1826911) (lf 936823494653018120) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 8781587012478017601562) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 8560199067492894195748) (lf 1409359877)) (node (lf 55528894341157) (lf 837764092583641132) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745223) (lf 134700107071508) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755045) (lf 101164465553420) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385041) (lf 954848892238331932) (lf 891813893100847152) (lf 385041)) (node (lf 103915460059277) (lf 1035930175722176564) (lf 103915460059277) (lf 103915460059277)) (node (lf 6376005711) (lf 134705745166440) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 936849887495585812) (lf 811091) (lf 811091))) (node (node (lf 10256632915856606773254) (lf 864793392365174842) (lf 1044939574134636606) (lf 10256632915856606773254)) (node (lf 105015777091751) (lf 8043645209526441345082) (lf 105015777091751) (lf 105015777091751)) (node (lf 134154714497172) (lf 6272631650169745866760) (lf 134154714497172) (lf 134154714497172)) (node (lf 3162371) (lf 999903577189629974) (lf 3162371) (lf 3162371))) (node (node (lf 6375612447) (lf 16644137080) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 1008918473428697164) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018337) (lf 999873890375893000) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 7453250305681208459296) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3318163) (lf 8560081975002093977638) (lf 1105927)) (node (lf 1035927981061849222) (lf 9150422824656682041388) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035209) (lf 909811795379175450) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638249672) (lf 1044912086343942156) (lf 15638249672) (lf 15638249672))) (node (node (lf 1187857) (lf 837764098019508268) (lf 8191246178216592326704) (lf 1187857)) (node (lf 3288719399) (lf 954875276826345524) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 1103512764549021776) (lf 16040714439) (lf 16040714439)) (node (lf 991349) (lf 936830092259754004) (lf 991349) (lf 991349))) (node (node (lf 85231410240267290920763402) (lf 918844280247222279) (lf 8560226107782356140102) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 9150539925943575281722) (lf 32439015923739) (lf 32439015923739)) (node (lf 1549304248486494280) (lf 7674593206973476683784) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3260681) (lf 6272631660065350516762) (lf 3260681) (lf 3260681))) (node (node (lf 53330676293663) (lf 10469408796) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033730115) (lf 14227898452) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564941984) (lf 8191020978444014092300) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359031) (lf 936836688792551456) (lf 3359031) (lf 3359031)))) (node (node (node (lf 106507) (lf 3408241) (lf 936839987327434790) (lf 106507)) (node (lf 1400875) (lf 8265096202707324796972) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 101166210834470) (lf 14698520779) (lf 14698520779)) (node (lf 893029) (lf 693635712381304852) (lf 893029) (lf 893029))) (node (node (lf 11879456905) (lf 102263909990452) (lf 111063023042628) (lf 11879456905)) (node (lf 4362477613) (lf 126450683117620) (lf 4362477613) (lf 4362477613)) (node (lf 114912724066449) (lf 666607513118081032) (lf 114912724066449) (lf 114912724066449)) (node (lf 2039929) (lf 936836688792256534) (lf 2039929) (lf 2039929))) (node (node (lf 8043618171440365453450) (lf 1035944471588290644) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559213) (lf 8486421113790339317824) (lf 12953559213) (lf 12953559213)) (node (lf 120410684874907) (lf 8560081958509419560968) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227925) (lf 7674638252865355120666) (lf 3227925) (lf 3227925))) (node (node (lf 106113677893777) (lf 8043645193033766928412) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042086981) (lf 16643981412) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280644) (lf 7010456379322219577356) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440961) (lf 6494001601647080685604) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3457347) (lf 747687704002871332) (lf 155653)) (node (lf 15101075617) (lf 105563585773596) (lf 15101075617) (lf 15101075617)) (node (lf 97926681115943859833552900) (lf 134699301765128) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 6125039685380314759180) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 3359091) (lf 8191246172719034187814) (lf 1269899)) (node (lf 10994520702001000833034) (lf 8265123224305089069100) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1679437) (lf 1103509463195516966) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 7453205263087864905748) (lf 7315497005) (lf 7315497005))) (node (node (lf 7674638256168252833928) (lf 119856096297012) (lf 936857586492899398) (lf 7674638256168252833928)) (node (lf 12886352044) (lf 7084387493895012302902) (lf 12886352044) (lf 12886352044)) (node (lf 941365585509941392) (lf 7453151213295266594824) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956300009) (lf 792723697592205334) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 15944730714125) (lf 14227767307) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 9150539929242110165056) (lf 35738356244535) (lf 35738356244535)) (node (lf 999919527894007962) (lf 909828288926007304) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 1044936278955327514) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204359) (lf 3391821) (lf 8560081973902582349860) (lf 1204359)) (node (lf 15235113123) (lf 1008892085149630492) (lf 15235113123) (lf 15235113123)) (node (lf 15503777987) (lf 1103478675124649996) (lf 15503777987) (lf 15503777987)) (node (lf 135805726941351) (lf 7674593209172499939340) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479093893) (lf 3473789) (lf 1044936280029069354) (lf 112710479093893)) (node (lf 59926672416781) (lf 100062269456436) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301325) (lf 134701986283568) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657385143260479568) (lf 7453250299084138692628) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 46732801187861) (lf 954863185621057590) (lf 1071984267011932264) (lf 46732801187861)) (node (lf 29140480991253) (lf 119858981978166) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 693629115311538184) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 909823886718533654) (lf 2007277) (lf 2007277))) (node (node (lf 121506572181645) (lf 136347495727115) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 981894676641169480) (lf 1581121) (lf 1581121)) (node (lf 1576312102422429726) (lf 7674737322161552801800) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3211553) (lf 6272631663363885400096) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3342681) (lf 1044925280483475492) (lf 4630618117)) (node (lf 11074289796) (lf 94564711301164) (lf 11074289796) (lf 11074289796)) (node (lf 44535120437257) (lf 134701180551190) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032805) (lf 7453340366678639755276) (lf 8121032805) (lf 8121032805))) (node (node (lf 81605370723245044590002182) (lf 85771235917852) (lf 1044936280431722544) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 954868679756480564) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 114357464334404) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 891794094777991188) (lf 2007267) (lf 2007267))) (node (node (lf 10805747849) (lf 1008908580441292858) (lf 999907975236206660) (lf 10805747849)) (node (lf 1107989974287311026) (lf 105565599039546) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 135254830104774) (lf 7453223270889304653832) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260675) (lf 111056580591638) (lf 3260675) (lf 3260675))) (node (node (lf 6375596055) (lf 9150359765465805717532) (lf 6375596055) (lf 6375596055)) (node (lf 106115288670369) (lf 126457528238156) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457250336) (lf 6051198665889813790732) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375405) (lf 855785095008075808) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122439) (lf 3514795) (lf 909828290939273254) (lf 1122439)) (node (lf 7046750245) (lf 8486367059599694495788) (lf 7046750245) (lf 7046750245)) (node (lf 1044949476249747592) (lf 1103509462792863776) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960203) (lf 792714901499068436) (lf 16040960203) (lf 16040960203))) (node (node (lf 2214731785) (lf 981879282806915083) (lf 8781560002974881234992) (lf 2214731785)) (node (lf 7449468971) (lf 1008922871206674484) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 1103509466953613406) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007253) (lf 1044916484390453268) (lf 2007253) (lf 2007253))) (node (node (lf 102815008792731) (lf 1008918476045942860) (lf 999910174259609674) (lf 102815008792731)) (node (lf 105015911276715) (lf 119859250413626) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696389844703002698) (lf 7305676339897124077576) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260685) (lf 6272640667264605274138) (lf 3260685) (lf 3260685))) (node (node (lf 10625756950164884652048) (lf 9150404801462079504412) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161600707) (lf 9150593986731289870426) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 738667307118805004) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 891800693055733792) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 765702101170208804) (lf 155659)) (node (lf 2617548835) (lf 109961632350236) (lf 2617548835) (lf 2617548835)) (node (lf 12027628456416746422278) (lf 909801899774525448) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61029808136231) (lf 7453205258689818394636) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 24740957888517) (lf 3408249) (lf 8560199068592405823526) (lf 24740957888517)) (node (lf 11611234467) (lf 1035922479141126188) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 134702523875376) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 6493992585651732906004) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 126452897726516) (lf 936859785516154954) (lf 1812127763)) (node (lf 105564995944592) (lf 102266795671606) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728595) (lf 8559955857719852957704) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284712) (lf 1044925280483049494) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1279038238836817932) (lf 119853479051275) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 96111964126363120197550110) (lf 119859653066816) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853149) (lf 1071957875511640072) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 909811792090791962) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3178833) (lf 101166076330020) (lf 1597579)) (node (lf 55528894275619) (lf 1035913683048103964) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453701) (lf 134699570364428) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394278) (lf 765688908372852748) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7526974222789667537028) (lf 100064886702087) (lf 909820589123387434) (lf 7526974222789667537028)) (node (lf 11068532859376786292748) (lf 864793387331960884) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1062963875027697804) (lf 1103512762401538096) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1007735) (lf 792714902841458708) (lf 1007735) (lf 1007735))) (node (node (lf 10182981059645083369476) (lf 100064618643510) (lf 7453376422963449479230) (lf 10182981059645083369476)) (node (lf 1387172460461588500) (lf 1035927976699265078) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 48933972254741) (lf 6493974564656153624584) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941693) (lf 1071953475719790614) (lf 1941693) (lf 1941693))) (node (node (lf 8117414157133615939724) (lf 819211) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 175926222913568) (lf 123158724870216) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321423) (lf 909801897425715208) (lf 15101321423) (lf 15101321423)) (node (lf 3211559) (lf 738678305724858400) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 7674611237864660615206) (lf 9463472261)) (node (lf 6912532515) (lf 7527091331768779194412) (lf 6912532515) (lf 6912532515)) (node (lf 57730333810761) (lf 16442392598) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032805) (lf 1044912086343778316) (lf 8121032805) (lf 8121032805))) (node (node (lf 1695889) (lf 1116978478823964700) (lf 891809487940780080) (lf 1695889)) (node (lf 6936768500368374268044) (lf 1035933474257109044) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448519) (lf 1103496271203270726) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 999880487445495828) (lf 2023635) (lf 2023635))) (node (node (lf 10738630792) (lf 1035930178205564986) (lf 999913472794427460) (lf 10738630792)) (node (lf 12953526455) (lf 7822338323837052616762) (lf 12953526455) (lf 12953526455)) (node (lf 16510599366) (lf 6272640657369000624136) (lf 16510599366) (lf 16510599366)) (node (lf 3482023) (lf 6125039693076896153626) (lf 3482023) (lf 3482023))) (node (node (lf 14966595743) (lf 864776894657495068) (lf 14966595743) (lf 14966595743)) (node (lf 7121298999747529801888) (lf 8486484175180238897236) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345490641) (lf 828743704692031500) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522861) (lf 101165807894560) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4899086345) (lf 3457381) (lf 1044936279760633894) (lf 4899086345)) (node (lf 3288637449) (lf 9150485875051465343020) (lf 3288637449) (lf 3288637449)) (node (lf 99739700883462732043010058) (lf 134701180977188) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15235375275) (lf 6051225691885624573972) (lf 15235375275) (lf 15235375275))) (node (node (lf 5436088337) (lf 94564711235591) (lf 1044931877553242160) (lf 5436088337)) (node (lf 1450033) (lf 1008926169741606964) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 6272523563778688778248) (lf 6510223437) (lf 6510223437)) (node (lf 7986798647) (lf 101165404733462) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073885339) (lf 13690830859) (lf 1044949469739286608) (lf 120409073885339)) (node (lf 855787295844221098) (lf 1116994970223149114) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610379350227) (lf 828759097586614280) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211535) (lf 747682206444732442) (lf 3211535) (lf 3211535))) (node (node (lf 106113677910173) (lf 8043618171436002656284) (lf 106113677910173) (lf 106113677910173)) (node (lf 1017928978064261315) (lf 1117015860944076896) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1892579) (lf 909804095509020684) (lf 1892579) (lf 1892579)) (node (lf 3162431) (lf 8781559994178788212768) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 8560054952304818077732) (lf 548883)) (node (lf 11208532131) (lf 954848889621086236) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 1103509461182251016) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608643239) (lf 828752500785184780) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81000834017446539126980612) (lf 3506553) (lf 999890383050309670) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 136350985551916) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 96765278191664) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 738671708655091732) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 136348770959412) (lf 114361558040656) (lf 14161191059)) (node (lf 3557187619) (lf 918834386253217846) (lf 3557187619) (lf 3557187619)) (node (lf 6107586627) (lf 74771354271752) (lf 6107586627) (lf 6107586627)) (node (lf 1007707) (lf 936839987327189014) (lf 1007707) (lf 1007707))) (node (node (lf 86322065875085) (lf 123152013983755) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405495) (lf 1116998268758032448) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832804045) (lf 855758701897170952) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 909811793030365210) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 1044925280483311652) (lf 7158066364012550996100)) (node (lf 3557072901) (lf 126454307012636) (lf 3557072901) (lf 3557072901)) (node (lf 48933703852103) (lf 738671711003901972) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 7453277316283856453644) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 139275) (lf 837755301926486044) (lf 1044928579018358826) (lf 139275)) (node (lf 103915728511147) (lf 981886979388424244) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 134704134553680) (lf 1695823) (lf 1695823)) (node (lf 1007715) (lf 792714904183635988) (lf 1007715) (lf 1007715))) (node (node (lf 14295474325) (lf 12214255627) (lf 8191291221909447508030) (lf 14295474325)) (node (lf 11437512780695877238806) (lf 136351656640566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308436063486509076) (lf 7674566185375712411656) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17249018049) (lf 127555697704982) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214846491) (lf 15436177510) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 136352864600136) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708908190) (lf 8191291192222633558024) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408169) (lf 7453232291282698944544) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074117765) (lf 3211615) (lf 7453277330577507614758) (lf 11074117765)) (node (lf 127005875298467) (lf 7084387488397454164012) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107132035271) (lf 765696607303057434) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032777) (lf 8560199054298754662412) (lf 8121032777) (lf 8121032777))) (node (node (lf 1695879) (lf 94567328546860) (lf 7453376415266868084784) (lf 1695879)) (node (lf 8707709974640019669132) (lf 1008916274136809524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972619) (lf 134704133767248) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 909808494495481876) (lf 1728691) (lf 1728691))) (node (node (lf 101165808386184) (lf 12483387450) (lf 1044957166320730180) (lf 101165808386184)) (node (lf 136352328261814) (lf 8043735281518988918842) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865737) (lf 747672309497905160) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 7453205266386399789082) (lf 3178761) (lf 3178761))) (node (node (lf 999903581619609754) (lf 85768618278940) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 9445602263833815416992) (lf 9150593983432754987092) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345375905) (lf 7453151215494289850380) (lf 141302345375905) (lf 141302345375905)) (node (lf 3473717) (lf 855771896036704288) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13490069641) (lf 3162479) (lf 8560145025396877279270) (lf 13490069641)) (node (lf 1333122667527847972) (lf 9150503889449974857772) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 13893214411) (lf 792724802137096230) (lf 13893214411) (lf 13893214411)) (node (lf 129757540335786) (lf 828747003763834900) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 11879456909) (lf 11543830572) (lf 104465953390654) (lf 11879456909)) (node (lf 4362477613) (lf 1035951066443415604) (lf 4362477613) (lf 4362477613)) (node (lf 123709085573325) (lf 7453115184498247565320) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023655) (lf 999883785980035094) (lf 2023655) (lf 2023655))) (node (node (lf 6862900449933387776138) (lf 1008922873824018516) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559227) (lf 9150485886046581620800) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066955) (lf 7453277314084833198088) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 7674611231267590848538) (lf 3326223) (lf 3326223))) (node (node (lf 10805813393) (lf 102265050841116) (lf 10805813393) (lf 10805813393)) (node (lf 46734412161093) (lf 136354475212896) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859747) (lf 6272586616372495335436) (lf 1859747) (lf 1859747)) (node (lf 3350935) (lf 1044923081460219936) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 7305703376888051138596) (lf 1204357)) (node (lf 11476983971) (lf 981870487385358364) (lf 11476983971) (lf 11476983971)) (node (lf 13893181639) (lf 1103466580496564236) (lf 13893181639) (lf 13893181639)) (node (lf 135805324288199) (lf 8560027917512914272268) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 95118293082253) (lf 3375485) (lf 8560081977201117233194) (lf 95118293082253)) (node (lf 59926403964965) (lf 918834384642424884) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510062301387) (lf 1103492971191943216) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449944113) (lf 7453232284685629177876) (lf 7449944113) (lf 7449944113))) (node (node (lf 1220629) (lf 1138740) (lf 122058139484248) (lf 1220629)) (node (lf 12282388627) (lf 954863183272247350) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 74772696449032) (lf 14295916739) (lf 14295916739)) (node (lf 2105589) (lf 93464394285078) (lf 2105589) (lf 2105589))) (node (node (lf 88521223348365) (lf 15033491552) (lf 88521223348365) (lf 88521223348365)) (node (lf 105565935583414) (lf 8043699260418551283784) (lf 105565935583414) (lf 105565935583414)) (node (lf 53332690034767) (lf 74772696825864) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440925) (lf 999883785980543002) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3490133) (lf 936838888352776228) (lf 2483101701)) (node (lf 55528894275589) (lf 864785690750517292) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964745) (lf 1103492969312894996) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274597) (lf 909828289194442764) (lf 7047274597) (lf 7047274597))) (node (node (lf 647185) (lf 981870490002604060) (lf 909828291610361904) (lf 647185)) (node (lf 130303739125901) (lf 1116994970222805044) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747535) (lf 134702925807678) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 1044936278552674324) (lf 811059) (lf 811059))) (node (node (lf 1252017190627065862) (lf 900822189384204346) (lf 8560289153779092930622) (lf 1252017190627065862)) (node (lf 135802102669479) (lf 8265006138411358617658) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364884) (lf 6493992579054663139336) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3187075) (lf 1044939574134423574) (lf 3187075) (lf 3187075))) (node (node (lf 2080595991) (lf 774704901304713244) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744817) (lf 9150593979034708475980) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332689952801) (lf 1044909887320686600) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 828759099197227040) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 3342687) (lf 8781442903887011250214) (lf 73735)) (node (lf 126456052375686) (lf 102266124582956) (lf 126456052375686) (lf 126456052375686)) (node (lf 127557309112518) (lf 1103509462390210586) (lf 127557309112518) (lf 127557309112518)) (node (lf 136355080093896) (lf 1071933684510818316) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1140957193) (lf 918828887084204043) (lf 7674755358550294872112) (lf 1140957193)) (node (lf 4228259887) (lf 1008918473160097844) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 134705073340504) (lf 16040845519) (lf 16040845519)) (node (lf 958565) (lf 8191291198819703324692) (lf 958565) (lf 958565))) (node (node (lf 85232590831888008332066826) (lf 13422878792) (lf 999907975236354118) (lf 85232590831888008332066826)) (node (lf 11585104751532957909034) (lf 116560715481146) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1549304248956297288) (lf 747672310840082440) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3326217) (lf 6493992588950267789338) (lf 3326217) (lf 3326217))) (node (node (lf 53328528777233) (lf 7084369465202851627036) (lf 53328528777233) (lf 53328528777233)) (node (lf 5570601027) (lf 126458065109076) (lf 5570601027) (lf 5570601027)) (node (lf 9445746397716005126304) (lf 8559955859918876213260) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3408183) (lf 87966836359200) (lf 3408183) (lf 3408183)))) (node (node (node (lf 221195) (lf 3441009) (lf 91265371242534) (lf 221195)) (node (lf 32438747504683) (lf 954857685714108460) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893198019) (lf 909818392046288934) (lf 13893198019) (lf 13893198019)) (node (lf 893005) (lf 8559982885914686996500) (lf 893005) (lf 893005))) (node (node (lf 14026940553) (lf 112159514787892) (lf 114361557975108) (lf 14026940553)) (node (lf 4362477585) (lf 136347495727156) (lf 4362477585) (lf 4362477585)) (node (lf 123709085556881) (lf 6124985639985762959368) (lf 123709085556881) (lf 123709085556881)) (node (lf 13872496543863466164312) (lf 87966836064278) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8043618172539877081226) (lf 1117009264881107028) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559197) (lf 9150503900445091135552) (lf 12953559197) (lf 12953559197)) (node (lf 999920078253867210) (lf 8781442887394336833544) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277077) (lf 792718202718519322) (lf 3277077) (lf 3277077))) (node (node (lf 123705863938193) (lf 8265006121918684200988) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042021381) (lf 136354877866086) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076773038304280612) (lf 693631312992616460) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473729) (lf 828753601907441700) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 8560036937906308562980) (lf 286725)) (node (lf 123708011454609) (lf 7822320292945868685340) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681115943860034904068) (lf 1103490769484300296) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616135) (lf 6272613637970259607564) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1400971) (lf 3391859) (lf 7674755353052736733222) (lf 1400971)) (node (lf 10994520700901422022666) (lf 119858310889516) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535388921925) (lf 101166479269930) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941709) (lf 7674566191972782178324) (lf 1941709) (lf 1941709))) (node (node (lf 1204243) (lf 123154631229492) (lf 108863999901766) (lf 1204243)) (node (lf 11879678096) (lf 8043618185729653817398) (lf 11879678096) (lf 11879678096)) (node (lf 1008921229322190992) (lf 7674512142180183867400) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956299961) (lf 101166075904022) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 18143888187405) (lf 14228217940) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244527) (lf 116561118134336) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305051) (lf 936849886690279432) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 7453340374375221149722) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335431) (lf 3457357) (lf 855785095276511268) (lf 1335431)) (node (lf 8338730055520019054755) (lf 8486511165991677591580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503843527) (lf 792710508485935116) (lf 15503843527) (lf 15503843527)) (node (lf 131407143297191) (lf 747674509863337996) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552835717) (lf 3506557) (lf 7453340383171314171946) (lf 112711552835717)) (node (lf 59926403915789) (lf 1035927976698888244) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 96765278355504) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385143260479536) (lf 7674611227969055965204) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 46732801122309) (lf 954863185889493046) (lf 909831583300091966) (lf 46732801122309)) (node (lf 1387172460461703204) (lf 1008906378800791606) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569875) (lf 6051252706886319079432) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 936845484885409814) (lf 2007261) (lf 2007261))) (node (node (lf 6936696433977169445004) (lf 136348770959460) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356162593) (lf 9150566955237920948296) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321435) (lf 891787498916200456) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 6493992592248802672672) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 6494019617145101828134) (lf 2483200005)) (node (lf 94569074278532) (lf 1116987273641361452) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333745221) (lf 90168208162838) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258185) (lf 855760900920426508) (lf 7047258185) (lf 7047258185))) (node (node (lf 1187979) (lf 1035913685262712860) (lf 1071957878195994672) (lf 1187979)) (node (lf 130304007577741) (lf 981890277923356724) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 16442392644) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 909808493555908628) (lf 2007251) (lf 2007251))) (node (node (lf 12416458901) (lf 102261292744711) (lf 1044943972181000260) (lf 12416458901)) (node (lf 1107986675685277862) (lf 8043681238323460374586) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14899888326) (lf 7674584199774221926408) (lf 14899888326) (lf 14899888326)) (node (lf 3318163) (lf 114355115524118) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 94568469331996) (lf 6375858207) (lf 6375858207)) (node (lf 141300197695665) (lf 136353133035596) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401054597152) (lf 6124985642184786214924) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3440941) (lf 101165807730720) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1368199) (lf 3539297) (lf 936849888703545382) (lf 1368199)) (node (lf 3288653833) (lf 9150449846254446313516) (lf 3288653833) (lf 3288653833)) (node (lf 127557309112456) (lf 1103478676735262756) (lf 127557309112456) (lf 127557309112456)) (node (lf 15906463915) (lf 909808493555531796) (lf 15906463915) (lf 15906463915))) (node (node (lf 3288473609) (lf 981879286095626284) (lf 936845485422542896) (lf 3288473609)) (node (lf 4228243495) (lf 116554944118836) (lf 4228243495) (lf 4228243495)) (node (lf 6510223439) (lf 1103512766159634536) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 8560289130689348747284) (lf 2023543) (lf 2023543))) (node (node (lf 120407194837147) (lf 112159246549068) (lf 1044946171204403274) (lf 120407194837147)) (node (lf 105015911276699) (lf 1008908577824047162) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844703002650) (lf 7453250292487068925960) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293453) (lf 828753601236353050) (lf 3293453) (lf 3293453))) (node (node (lf 10625756967207516225552) (lf 100066027552796) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235342531) (lf 14630551642) (lf 15235342531) (lf 15235342531)) (node (lf 6778806339) (lf 747674506507763724) (lf 6778806339) (lf 6778806339)) (node (lf 3440955) (lf 7674755349754201849888) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 7453250307880231714852) (lf 286731)) (node (lf 2885984291) (lf 9150503880653881835548) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 1103496267042521096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 720652912099065868) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42334217805837) (lf 3424633) (lf 8781559997477323096102) (lf 42334217805837)) (node (lf 12550774955) (lf 1116987273641754668) (lf 12550774955) (lf 12550774955)) (node (lf 59928551710733) (lf 101166881923120) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449927759) (lf 738671707312914452) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570256915) (lf 136347495333895) (lf 111063023157322) (lf 5570256915)) (node (lf 1466419) (lf 864791190724673590) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 720650709317632008) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284664) (lf 792724797103849494) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1279039888305586188) (lf 119856096378970) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11732417495893935505438) (lf 1008911876358930496) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305045) (lf 7305766411889671651336) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 1044919782925172762) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3211601) (lf 1044936279626416164) (lf 1335443)) (node (lf 3557138469) (lf 1116978477548732444) (lf 3557138469) (lf 3557138469)) (node (lf 48933166964805) (lf 1103509461450686476) (lf 48933166964805) (lf 48933166964805)) (node (lf 8781695141208057757862) (lf 8560054939110678544396) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046280383705464964) (lf 774704907143184412) (lf 8191264189316566958122) (lf 7527046280383705464964)) (node (lf 11068532857727317475340) (lf 900822184887795764) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132620) (lf 16443179076) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 7305703368091958116372) (lf 974947) (lf 974947))) (node (node (lf 10537312403) (lf 100064887078966) (lf 7674755366246876266558) (lf 10537312403)) (node (lf 1499191) (lf 1116992771199893558) (lf 1499191) (lf 1499191)) (node (lf 12544308436063486623812) (lf 720650711733633032) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1810621) (lf 111063023042582) (lf 1810621) (lf 1810621))) (node (node (lf 8117414155484147122316) (lf 1117019160485757030) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691421881) (lf 1117002666804543560) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101321375) (lf 8191264170624869285896) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 8560027928508030550048) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 828759099599880230) (lf 10000343173)) (node (lf 6912598055) (lf 7822239236948668891180) (lf 6912598055) (lf 6912598055)) (node (lf 48933703852041) (lf 134705744510998) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121032777) (lf 7674755338759085572108) (lf 8121032777) (lf 8121032777))) (node (node (lf 1302667) (lf 10470088732) (lf 909823886718697520) (lf 1302667)) (node (lf 8707709976289488486564) (lf 1116998268757737524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966989007) (lf 134703462678598) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 7674737328758622568468) (lf 2023603) (lf 2023603))) (node (node (lf 12349341844) (lf 1116994971498381370) (lf 1044949469739221060) (lf 12349341844)) (node (lf 136902151184567) (lf 918836585276473402) (lf 136902151184567) (lf 136902151184567)) (node (lf 135254830104774) (lf 6494001586253917896712) (lf 135254830104774) (lf 135254830104774)) (node (lf 3514795) (lf 6272613645666841002010) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 954848888547082268) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595545760) (lf 119860995244116) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123710025113761) (lf 7010429357724455305228) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375413) (lf 1044936279357980704) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205138888510980100) (lf 3506533) (lf 1071957877524906022) (lf 9740205138888510980100)) (node (lf 7046832165) (lf 109962706092076) (lf 7046832165) (lf 7046832165)) (node (lf 12175202411205714526218) (lf 1103509463061299236) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130857723248842) (lf 6125012668180596998164) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 5436219409) (lf 94564711235595) (lf 8560289146082511536176) (lf 5436219409)) (node (lf 3288719405) (lf 119853479051316) (lf 3288719405) (lf 3288719405)) (node (lf 6510223433) (lf 6493884492663606050824) (lf 6510223433) (lf 6510223433)) (node (lf 16712130791) (lf 855768595756695574) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407194820755) (lf 981901276059746388) (lf 8560289163674697580624) (lf 120407194820755)) (node (lf 855787295844221082) (lf 12483067962) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610379350171) (lf 7010555456314998652936) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244303) (lf 6494019610548032061466) (lf 3244303) (lf 3244303))) (node (node (lf 123705863954589) (lf 8264979100320919928860) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530236715075) (lf 15033204832) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007363) (lf 76971719704588) (lf 15504007363) (lf 15504007363)) (node (lf 3211583) (lf 936836689329520672) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 828759099465662500) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 9150539909450900865052) (lf 11476967587) (lf 11476967587)) (node (lf 113812943986883) (lf 1103512759717183496) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805726957799) (lf 7010501415318493364236) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81000834017453136398098442) (lf 3539321) (lf 1044926379995103270) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 837769590141796404) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531386380) (lf 1103490772168654896) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040902862) (lf 8560027921910960783380) (lf 16040902862) (lf 16040902862))) (node (node (lf 12013756563) (lf 425991) (lf 999913478834339920) (lf 12013756563)) (node (lf 3959873587) (lf 112162400469046) (lf 3959873587) (lf 3959873587)) (node (lf 6107586579) (lf 891787497707847688) (lf 6107586579) (lf 6107586579)) (node (lf 1007675) (lf 91265370996758) (lf 1007675) (lf 1007675))) (node (node (lf 121506572230805) (lf 123154631262304) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691405471) (lf 12885721152) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832803997) (lf 8560145008904202862600) (lf 14832803997) (lf 14832803997)) (node (lf 3326235) (lf 8560199061995336056858) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1089541) (lf 3375445) (lf 891802892078989348) (lf 1089541)) (node (lf 6778429477) (lf 136349911810076) (lf 6778429477) (lf 6778429477)) (node (lf 57729796874311) (lf 1103475377126588436) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 792710506137124876) (lf 1908841) (lf 1908841))) (node (node (lf 139271) (lf 918820095219302428) (lf 855785096081817648) (lf 139271)) (node (lf 97318390292621) (lf 1008908577555300404) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 16443179096) (lf 5436465227) (lf 5436465227)) (node (lf 1007699) (lf 8560081965106489327636) (lf 1007699) (lf 1007699))) (node (node (lf 14295408773) (lf 12214951990) (lf 8560226103384309628990) (lf 14295408773)) (node (lf 105015777091763) (lf 7379562422871689527354) (lf 105015777091763) (lf 105015777091763)) (node (lf 134155184283858) (lf 720650713075810312) (lf 134155184283858) (lf 134155184283858)) (node (lf 17248821441) (lf 909831583300042774) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846487) (lf 16644104312) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 9150539935839179931724) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 8560226073697495678984) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 7674593220167616217120) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074183301) (lf 3244383) (lf 7674638259462424887334) (lf 11074183301)) (node (lf 100066766635142) (lf 8043618180232095678508) (lf 100066766635142) (lf 100066766635142)) (node (lf 114912455614601) (lf 101165405528090) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 8781559983183671934988) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695903) (lf 819749699509993516) (lf 7674737344151785357360) (lf 1695903)) (node (lf 8707709976289488437388) (lf 1117002666804314164) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714443) (lf 114357464399952) (lf 16040714443) (lf 16040714443)) (node (lf 1108019663920054450) (lf 8191264177221939052564) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1269787) (lf 12886007872) (lf 8560199086184591867974) (lf 1269787)) (node (lf 1531963) (lf 8265096210403906191418) (lf 1531963) (lf 1531963)) (node (lf 66526963769417) (lf 7305658325498614562824) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 720660608680460314) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 1035913683047710748) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 123159530176596) (lf 1597507) (lf 1597507)) (node (lf 1153045214564942032) (lf 7674512144379207122956) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506485) (lf 8191210140623480274976) (lf 3506485) (lf 3506485)))) (node (node (node (lf 900799099506311300) (lf 3285391) (lf 891803990382641190) (lf 900799099506311300)) (node (lf 1333122667527847944) (lf 112161729380396) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 120410282221763) (lf 101166210785318) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857051963562) (lf 7010456383720266088468) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14026940557) (lf 11543085067) (lf 1044939579503476798) (lf 14026940557)) (node (lf 401453) (lf 1117015860944044084) (lf 401453) (lf 401453)) (node (lf 123709085573321) (lf 7674476113383164837896) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781943) (lf 792721498568917014) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043492070650799079562) (lf 1008922871206674443) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107373) (lf 109964048269376) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 7674638242969750470664) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 765696604954247194) (lf 3178773) (lf 3178773))) (node (node (lf 12953329821) (lf 7379562406379015110684) (lf 12953329821) (lf 12953329821)) (node (lf 55530505183301) (lf 1117019159478976612) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 6493947545257412608012) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375425) (lf 8560289137286418513952) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 7453277329477995986980) (lf 1335429)) (node (lf 12013854883) (lf 8486484144393913319452) (lf 12013854883) (lf 12013854883)) (node (lf 127007486189767) (lf 1103469879031496716) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608413863) (lf 6494001588452941152268) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112710479126669) (lf 3391869) (lf 909828291207708714) (lf 112710479126669)) (node (lf 59926403964941) (lf 954863182198259764) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323595) (lf 909823890007081008) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449747505) (lf 7674593213570546450452) (lf 7449747505) (lf 7449747505))) (node (node (lf 46731190509587) (lf 837769595577647158) (lf 127555697705048) (lf 46731190509587)) (node (lf 12550824099) (lf 116560447045686) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 7305604282303086018568) (lf 1794259) (lf 1794259)) (node (lf 2105581) (lf 101166881308694) (lf 2105581) (lf 2105581))) (node (node (lf 103914654638221) (lf 15033171979) (lf 103914654638221) (lf 103914654638221)) (node (lf 105565935583390) (lf 9150503904843137646664) (lf 105565935583390) (lf 105565935583390)) (node (lf 53332690034719) (lf 1044909887320522760) (lf 53332690034719) (lf 53332690034719)) (node (lf 3490077) (lf 1044919782925336602) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 8191291207615796346916) (lf 4630585349)) (node (lf 94569074278532) (lf 900814488306352172) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259986953) (lf 936830094608564244) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032807) (lf 936849886958714892) (lf 8121032807) (lf 8121032807))) (node (node (lf 385055) (lf 1008892084880637959) (lf 936849889374634032) (lf 385055)) (node (lf 103915728511141) (lf 12482723892) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 1103509464806129726) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 7453340371076686266388) (lf 679987) (lf 679987))) (node (node (lf 1252030384766599174) (lf 954865384644313146) (lf 8781695118660283990078) (lf 1252030384766599174)) (node (lf 105015642841255) (lf 864793389747929146) (lf 105015642841255) (lf 105015642841255)) (node (lf 134155184283796) (lf 828752500516749320) (lf 134155184283796) (lf 134155184283796)) (node (lf 3195139) (lf 122052099473430) (lf 3195139) (lf 3195139))) (node (node (lf 4228112411) (lf 7084324429206577840156) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744801) (lf 123158993305676) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332287299617) (lf 666609712141336588) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 7453277327278972731424) (lf 3244331) (lf 3244331)))) (node (node (node (lf 188423) (lf 3408225) (lf 855785095410728998) (lf 188423)) (node (lf 1035927981061849222) (lf 8043645201829859950636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114362699792520) (lf 1103472079396962336) (lf 114362699792520) (lf 114362699792520)) (node (lf 136355080093896) (lf 8560289126291302236172) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 2214731789) (lf 918828891312324652) (lf 909823887658270768) (lf 2214731789)) (node (lf 7449485359) (lf 1117004865827602484) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 122054045843544) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 8560226080294565445652) (lf 958549) (lf 958549))) (node (node (lf 85232590957989897477251082) (lf 13422911560) (lf 1044943972181147718) (lf 85232590957989897477251082)) (node (lf 11585104751532957909018) (lf 8265123232001670463546) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794139) (lf 8560036922513145774088) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 828752501724708890) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293661) (lf 8043600157037493141532) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 136353669906516) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564843680) (lf 8781316788803793485836) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3424567) (lf 999887084515262496) (lf 3424567) (lf 3424567)))) (node (node (node (lf 352267) (lf 3457393) (lf 7453376409769309945894) (lf 352267)) (node (lf 32438613270563) (lf 8486457131592242069548) (lf 32438613270563) (lf 32438613270563)) (node (lf 14698537163) (lf 1103492970520854566) (lf 14698537163) (lf 14698537163)) (node (lf 892973) (lf 6272613642368306118676) (lf 892973) (lf 892973))) (node (node (lf 11879587985) (lf 116557292929076) (lf 12348751940) (lf 11879587985)) (node (lf 532529) (lf 819252) (lf 532529) (lf 532529)) (node (lf 123709085524113) (lf 6493920521460625080328) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988264583272) (lf 999887084514967574) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1286173) (lf 1117009265149542484) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 112163071557696) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253867162) (lf 855785093397463048) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326229) (lf 909828290133966874) (lf 3326229) (lf 3326229))) (node (node (lf 123708011454621) (lf 864776897073512476) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926090784102505085681668) (lf 134701181263908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678058756990325784612) (lf 7453178237092054122508) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3506497) (lf 747687702660694052) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 6494019616045590200356) (lf 548869)) (node (lf 8265006124671624773776) (lf 900805694092541980) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630279) (lf 909801899371872264) (lf 1630279) (lf 1630279)) (node (lf 61029942616103) (lf 7010483400919983849484) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1663115) (lf 3252619) (lf 909818390100131878) (lf 1663115)) (node (lf 10994520702000933650442) (lf 1008900881242652716) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921869) (lf 1103492970789290026) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941677) (lf 720657310145576980) (lf 1941677) (lf 1941677))) (node (node (lf 1543675923) (lf 9060515892) (lf 1044943977549987910) (lf 1543675923)) (node (lf 105564995944592) (lf 8264979114614571089974) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322158224) (lf 666607517547266056) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136905775456441) (lf 909817289648668694) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1279039888305635348) (lf 1008926169741606923) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356244511) (lf 981890278594658368) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832853205) (lf 101164197281800) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 855768597501820954) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3490125) (lf 909828290805055524) (lf 1204363)) (node (lf 1351717) (lf 9150593952646429409308) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 76974068891660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 828755799320117260) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552966797) (lf 3539325) (lf 909820588183814186) (lf 112711552966797)) (node (lf 11068262641749675245580) (lf 1116992771199516724) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1062970472298815690) (lf 1103509463866605616) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1657385142991847472) (lf 765693306419363860) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10182836931262867980292) (lf 981884783653765174) (lf 936853181466968126) (lf 10182836931262867980292)) (node (lf 1387172460461703188) (lf 9150593966940080570422) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1744981) (lf 6125039683181291503624) (lf 1744981) (lf 1744981)) (node (lf 2007229) (lf 96762929217558) (lf 2007229) (lf 2007229))) (node (node (lf 8117288054694580748428) (lf 819207) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 175926223028272) (lf 119860189937736) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195727) (lf 8560181037701221892104) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277089) (lf 7453223284083444187168) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 828755801064947750) (lf 4630683653)) (node (lf 11544076420) (lf 11543150636) (lf 11544076420) (lf 11544076420)) (node (lf 48933166948361) (lf 134701985955862) (lf 48933166948361) (lf 48933166948361)) (node (lf 860261) (lf 909804095509397516) (lf 860261) (lf 860261))) (node (node (lf 1187975) (lf 1116978477548142599) (lf 7453340386469849055280) (lf 1187975)) (node (lf 103915460010125) (lf 1008911876090232884) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 134705744511044) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 936830091722784788) (lf 2007219) (lf 2007219))) (node (node (lf 12416360585) (lf 102261292744715) (lf 1044946171204288580) (lf 12416360585)) (node (lf 1107989974287311014) (lf 900822186766958650) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16510599378) (lf 738665111585325064) (lf 16510599378) (lf 16510599378)) (node (lf 3350935) (lf 127550328864790) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 819740897712701468) (lf 10805829787) (lf 10805829787)) (node (lf 141300197695649) (lf 8265123246295321624660) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025212113) (lf 6272559594774731063308) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457325) (lf 909828290536620064) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1630343) (lf 3391845) (lf 101166210547750) (lf 1630343)) (node (lf 7046832167) (lf 105564659515436) (lf 7046832167) (lf 7046832167)) (node (lf 1663051) (lf 792723702625468452) (lf 1663051) (lf 1663051)) (node (lf 16040878251) (lf 81369766215700) (lf 16040878251) (lf 16040878251))) (node (node (lf 5435957257) (lf 1008900880973791243) (lf 8560226095687728234544) (lf 5435957257)) (node (lf 7449468967) (lf 1117009263874179124) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 5460866824533992112136) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 8781695095570539806740) (lf 8121147495) (lf 8121147495))) (node (node (lf 102814874558611) (lf 112159514984524) (lf 1071967769371279434) (lf 102814874558611)) (node (lf 105015911211163) (lf 9150593969139103825978) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696389844702937114) (lf 7674611221371986198536) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326221) (lf 7453232287984164061210) (lf 3326221) (lf 3326221))) (node (node (lf 10625756967207516209168) (lf 7084387479601361141788) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 14161633475) (lf 136354072559706) (lf 14161633475) (lf 14161633475)) (node (lf 6913024067) (lf 765688905285681164) (lf 6913024067) (lf 6913024067)) (node (lf 3506491) (lf 909815091565248544) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 7674611236765148987428) (lf 548875)) (node (lf 6644080675) (lf 112160655638556) (lf 6644080675) (lf 6644080675)) (node (lf 12027736542807803314182) (lf 936823497538797576) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407277777123) (lf 6272631652368769122316) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 936839987864404006) (lf 80999653353768227677749252)) (node (lf 12550758563) (lf 11543543852) (lf 12550758563) (lf 12550758563)) (node (lf 59928820162629) (lf 1103486374122078256) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927727) (lf 7453223277486374420500) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403094675) (lf 136348502523956) (lf 999910180299456586) (lf 10403094675)) (node (lf 3691421747) (lf 105565330604086) (lf 3691421747) (lf 3691421747)) (node (lf 5704933443) (lf 765686706262425608) (lf 5704933443) (lf 5704933443)) (node (lf 1121531563521933496) (lf 101166210138134) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88521223397525) (lf 14630469643) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732417495893667069982) (lf 8486511185782886891584) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305037) (lf 7453340364479616499720) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 7453376403172240179226) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3244369) (lf 7453340379872779288612) (lf 1597587)) (node (lf 3020201989) (lf 10469802012) (lf 3020201989) (lf 3020201989)) (node (lf 57729259987013) (lf 1103512759985618956) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076843046387410583718) (lf 828759097855049740) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046286980976582794) (lf 85771235524636) (lf 8560199070791429079082) (lf 7527046286980976582794)) (node (lf 11068532859376786243596) (lf 918836583665713204) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1062970472097464460) (lf 134703463465030) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974931) (lf 7453277320681902964756) (lf 974931) (lf 974931))) (node (node (lf 14295408787) (lf 1116992772206690358) (lf 909831584239665214) (lf 14295408787)) (node (lf 34638307581975) (lf 12214632502) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308436063486623764) (lf 7305631303900850290696) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1153055660864929980) (lf 114361557975062) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 8117414157133615890572) (lf 15436144742) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691421873) (lf 13422592072) (lf 106115691421873) (lf 106115691421873)) (node (lf 14967070927) (lf 8560199052099731406856) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 6494001599448057430048) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3539291) (lf 7010555472807673069606) (lf 11074084997)) (node (lf 6912663591) (lf 819749696892747820) (lf 6912663591) (lf 6912663591)) (node (lf 57729796874249) (lf 1103469879971020826) (lf 57729796874249) (lf 57729796874249)) (node (lf 991337) (lf 909804096448970764) (lf 991337) (lf 991337))) (node (node (lf 1695883) (lf 10469212171) (lf 936845484885573680) (lf 1695883)) (node (lf 8707655931444491223180) (lf 12885426228) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730831) (lf 1103509465343000646) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 8191246162823429537812) (lf 1859795) (lf 1859795))) (node (node (lf 12349243528) (lf 12483354682) (lf 122052099637316) (lf 12349243528)) (node (lf 16711622839) (lf 9150503897146556252218) (lf 16711622839) (lf 16711622839)) (node (lf 53332287332425) (lf 828753600028393480) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 7010483408616565243930) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 981870486713958428) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595480224) (lf 1008922871475208276) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345490593) (lf 666609715228344332) (lf 141302345490593) (lf 141302345490593)) (node (lf 3391797) (lf 7453340377673756033056) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9731907717) (lf 3539301) (lf 7453340380972290916390) (lf 9731907717)) (node (lf 7046733833) (lf 7822338316140471222316) (lf 7046733833) (lf 7046733833)) (node (lf 113813212455107) (lf 1044925281758674980) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857723248810) (lf 6272586620770541846548) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 9731940489) (lf 94567328940076) (lf 909831590682116158) (lf 9731940489)) (node (lf 4362477615) (lf 14630469684) (lf 4362477615) (lf 4362477615)) (node (lf 101553310987325458780586000) (lf 630578719186059272) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040055) (lf 909811792090447894) (lf 2040055) (lf 2040055))) (node (node (lf 120409073901723) (lf 981901273039798283) (lf 1044957166320730200) (lf 120409073901723)) (node (lf 855787295844155546) (lf 126456320278586) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 121510733439131) (lf 792708305771692040) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260687) (lf 828755800259641370) (lf 3260687) (lf 3260687))) (node (node (lf 12953329823) (lf 837755299309240348) (lf 12953329823) (lf 12953329823)) (node (lf 46734412128323) (lf 9150621011627589025888) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504007331) (lf 6051225687487578062860) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 8560226086891635212320) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 7010555471708161441828) (lf 1106053)) (node (lf 12013838499) (lf 116558702215196) (lf 12013838499) (lf 12013838499)) (node (lf 13490512067) (lf 1103463281961631756) (lf 13490512067) (lf 13490512067)) (node (lf 131407277777095) (lf 7453223273088327909388) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017453136196747268) (lf 3187075) (lf 7453277332776530870314) (lf 81000834017453136196747268)) (node (lf 26941055131661) (lf 864791188308672564) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124496039062568972) (lf 891809491497566256) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449976913) (lf 6494001592850987663380) (lf 7449976913) (lf 7449976913))) (node (node (lf 14161240211) (lf 1105972) (lf 1044949475108126800) (lf 14161240211)) (node (lf 12550856883) (lf 8043735279319965663286) (lf 12550856883) (lf 12550856883)) (node (lf 1745107) (lf 909801896485765128) (lf 1745107) (lf 1745107)) (node (lf 1007725) (lf 792726996127137814) (lf 1007725) (lf 1007725))) (node (node (lf 103914386186381) (lf 1117015861950873696) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911309471) (lf 126456722931776) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832738461) (lf 891787497708224520) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 8560226083593100328986) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3391829) (lf 909817290588504100) (lf 872488965)) (node (lf 6778298373) (lf 819749693805723692) (lf 6778298373) (lf 6778298373)) (node (lf 44535120453641) (lf 1103478675661520916) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274597) (lf 8560081960708442816524) (lf 7047274597) (lf 7047274597))) (node (node (lf 253969) (lf 954848891969896476) (lf 101166881472560) (lf 253969)) (node (lf 130304007577771) (lf 102261292744756) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465223) (lf 12349038680) (lf 5436465223) (lf 5436465223)) (node (lf 1007667) (lf 909828289731313684) (lf 1007667) (lf 1007667))) (node (node (lf 954848892909928580) (lf 864793392096739386) (lf 999903577189843006) (lf 954848892909928580)) (node (lf 101717107957927) (lf 7822284280641524072506) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364884) (lf 6125057697579801018376) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303889002688) (lf 104459510726678) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 4228128799) (lf 16643981323) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744825) (lf 116561923440716) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690018385) (lf 8781587002582412951560) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522857) (lf 747685504979615776) (lf 3522857) (lf 3522857)))) (node (node (node (lf 738671712145571973) (lf 3277151) (lf 792724799788285990) (lf 738671712145571973)) (node (lf 126455045701766) (lf 837764095402262572) (lf 126455045701766) (lf 126455045701766)) (node (lf 128106595147913) (lf 909811794976522266) (lf 128106595147913) (lf 128106595147913)) (node (lf 16644907238) (lf 999876089399148556) (lf 16644907238) (lf 16644907238))) (node (node (lf 927828394321723526) (lf 837764092583575563) (lf 891809489148756016) (lf 927828394321723526)) (node (lf 3288719403) (lf 13422362676) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 1103509466014089296) (lf 14966972615) (lf 14966972615)) (node (lf 2007157) (lf 8560199058696801173524) (lf 2007157) (lf 2007157))) (node (node (lf 50031738724379) (lf 12885426187) (lf 936857580050448454) (lf 50031738724379)) (node (lf 34638576050203) (lf 954865382295502906) (lf 34638576050203) (lf 34638576050203)) (node (lf 1549291054346960968) (lf 7453232278088559411208) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3227913) (lf 6125057707475405668378) (lf 3227913) (lf 3227913))) (node (node (lf 35736342749213) (lf 1116978477548339228) (lf 35736342749213) (lf 35736342749213)) (node (lf 4765294659) (lf 1035944469373681748) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714698912) (lf 666609716570521612) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522869) (lf 909815090625675296) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138699) (lf 3309935) (lf 909818389160558630) (lf 1138699)) (node (lf 1333122667527831560) (lf 8043735273822407524396) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 13758980291) (lf 134702523793446) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 7453178241490100633620) (lf 1941613) (lf 1941613))) (node (node (lf 10805715081) (lf 100064618266676) (lf 108863999754308) (lf 10805715081)) (node (lf 35737416605713) (lf 15033172020) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556937) (lf 630578720528236552) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023607) (lf 909815090625380374) (lf 2023607) (lf 2023607))) (node (node (lf 8043618172539944263818) (lf 1008922874092453972) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107357) (lf 918839883811356736) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 792708307113869320) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 7453277323980437848090) (lf 3195157) (lf 3195157))) (node (node (lf 15100813469) (lf 7822284264148849655836) (lf 15100813469) (lf 15100813469)) (node (lf 55531042054213) (lf 15435874404) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162274341) (lf 828747003226963980) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408193) (lf 6272640672762163413028) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 7674638258362913259556) (lf 1597573)) (node (lf 15235080355) (lf 9150566931048665137180) (lf 15235080355) (lf 15235080355)) (node (lf 15503794375) (lf 1103472078054785036) (lf 15503794375) (lf 15503794375)) (node (lf 131407143526567) (lf 828753600296828940) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552868493) (lf 3416479) (lf 936849888971980842) (lf 112711552868493)) (node (lf 26941055082509) (lf 981884780365135924) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 1103496269726875696) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315529777) (lf 8560036929110215540756) (lf 7315529777) (lf 7315529777))) (node (node (lf 46732801122323) (lf 900819990092513334) (lf 130854232637528) (lf 46732801122323)) (node (lf 12550824083) (lf 8265123229802647207990) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 7453178234893030866952) (lf 1728707) (lf 1728707)) (node (lf 2105565) (lf 96761587040278) (lf 2105565) (lf 2105565))) (node (node (lf 121506840682637) (lf 126452897726564) (lf 121506840682637) (lf 121506840682637)) (node (lf 105565935550622) (lf 112163608428616) (lf 105565935550622) (lf 105565935550622)) (node (lf 12913153249393756454942) (lf 1071931485487398920) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522845) (lf 1071941381092212762) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3178841) (lf 8560226089090658467876) (lf 1409392645)) (node (lf 11544076450) (lf 918828887084269612) (lf 11544076450) (lf 11544076450)) (node (lf 48933703852101) (lf 134700107235348) (lf 48933703852101) (lf 48933703852101)) (node (lf 860263) (lf 101164465717260) (lf 860263) (lf 860263))) (node (node (lf 647199) (lf 1008892084880637963) (lf 101166881636400) (lf 647199)) (node (lf 97318390243469) (lf 900825483422728244) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 134703462531140) (lf 6375989323) (lf 6375989323)) (node (lf 111830139851395718072385586) (lf 855765298966937620) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1252030385236402182) (lf 954865384912748602) (lf 936857579513495620) (lf 1252030385236402182)) (node (lf 135802505322663) (lf 8486367067296275890234) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967005383) (lf 738665110243147784) (lf 14967005383) (lf 14967005383)) (node (lf 3227907) (lf 127550328700950) (lf 3227907) (lf 3227907))) (node (node (lf 6375596059) (lf 8264916049926136627228) (lf 6375596059) (lf 6375596059)) (node (lf 106115557171377) (lf 1117004865827799116) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457315920) (lf 5682263784414951669772) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260715) (lf 792721501253402656) (lf 3260715) (lf 3260715)))) (node (node (node (lf 319495) (lf 3440993) (lf 101166210383910) (lf 319495)) (node (lf 3288653861) (lf 8265006130714777223212) (lf 3288653861) (lf 3288653861)) (node (lf 1044949476249747592) (lf 87968782680096) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16644907208) (lf 693635708220522516) (lf 16644907208) (lf 16644907208))) (node (node (lf 3288473613) (lf 954857684640038923) (lf 8191264192615101841456) (lf 3288473613)) (node (lf 3154468903) (lf 13690830900) (lf 3154468903) (lf 3154468903)) (node (lf 44535523156041) (lf 134705744511064) (lf 44535523156041) (lf 44535523156041)) (node (lf 958517) (lf 8781587009179482718228) (lf 958517) (lf 958517))) (node (node (lf 85232590957989897410068490) (lf 954875280517398604) (lf 8191291228506517274698) (lf 85232590957989897410068490)) (node (lf 11585104749883086422042) (lf 981886980059775034) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909840411) (lf 6494019600652427411464) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 7453223280784909303834) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293649) (lf 8264961085922410414108) (lf 53330676293649) (lf 53330676293649)) (node (lf 97322144410151951708749891) (lf 1008926170010091610) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1153045214430625952) (lf 693631310174011404) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3522871) (lf 1044923081460056096) (lf 3522871) (lf 3522871)))) (node (node (node (lf 614411) (lf 3482023) (lf 7674737338654227218470) (lf 614411)) (node (lf 90067113590792198824411146) (lf 9150539918246993887276) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698504387) (lf 909818392448942118) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 828750302298767380) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027071633) (lf 116557561364532) (lf 127555697705028) (lf 14027071633)) (node (lf 106114751766673) (lf 15435874356) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322191048) (lf 666607516205088776) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1693419988264583256) (lf 1044923081459761174) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 18143888236565) (lf 14227767303) (lf 18143888236565) (lf 18143888236565)) (node (lf 864795044787617948) (lf 8265096213702441074752) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 999920078253801626) (lf 101164197117960) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162391) (lf 936849887898239002) (lf 3162391) (lf 3162391))) (node (node (lf 12953329809) (lf 8486367050803601473564) (lf 12953329809) (lf 12953329809)) (node (lf 97926681079912863791333380) (lf 134705744666728) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076771388835266596) (lf 7674539165976971395084) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522881) (lf 7453232293481722200100) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p38642 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c96d52fb91024be640087ff07554bde919880ea5eb4a640f252f382024b52978c80f1037226440d52d5810a035a408c05b25a91db602d92f08ed3030c3b4876d112e221c3a9881125e301b4003840aa5df03cc976c06501ad4bae22184eea5cf06f403d92e6a5d3032c18252e782160cbc0a052e5850e00440ac52e3806e024a970c0cb06114b7e3ab87bca5b712d402d83dd25b54b7602d92db886e103296cc08701ad4b5e07880d6a5ab001c03647738ee6030a969c7bd110e1e0c09d52d185260c1209dc05b02754b3e0648304a59b0e8c18052cb8eae20ba964c76901850e361ab838c910b227c44286bea58f0d5c1c5473b80b601b439d8752a58b016c01e844900d94b0e02d813e8fdf21d43f752c185260c0295fd23906014af608581bb00fa0d5c1978159254e4aee920878ea5730f5c25b922f802a030c917873ca56f21643e052b1837a01ec9584809910e202295ac21505a1205e3f98816a5670ecc18452b1871605643f888590f25495692a80c2a55f085411e476b8ed6030a8d2c0c309de46943b452ad842648f2955c05b01b6023c03692a98eae1d82953c10b027109fe1ab827ea54b01f413f47f582721fd414152a385e60eaa950c2cd05a64a7e0798308a53b046c0a547e3913e1f8a94dc05b01c606d40f08139253349043d2529790ea1efa94ac0c906114a4e41987f30ecd4a463e088590ec94a3e06c8308a51b03cc945c2bf06014a2607e8308a50f020407982bf24b14a1610185dea50722343fc5281857e0c1293fc6fd24fb1c64445889f113949ee3e987b590fe1ed23a6c74d107549e628485c0a4ef0a04910d2210f79211e44f8846a4eb04e43fad2410f791f863f088a90fea49ce17e83a6a40348043f0488d911e22323b8c771018520de44f8836a4e31b7c18883268ea30e9c3a887e0a4df0c44192526d839a0e8290dc0f124351dde3bb88990ea949ae26780d6a4d3136c2d9526781de494a92fc6df0622497a932c281018648bc3dd47b9912e1ee23d6c8870f59498e3d28757910e1d5a930c05d0275050602e8140a4bf0c948fd835ca4bb22a43f0525b8dbe0c9490486fc8ebf22643af51918d7e1c648c88882a4b3014c054525791321eea92ac769112e1d72929c081009602a2928c04b009a06b23a3c81701861d1c3b9524f8eda030a926c0c3081a1db4925c887102149261ee8412a48f013c8da5245810e490e26480d68e831d040615241910e1e0a3a0c783110e1db20a0c0c30eda1d043c18140a47f014c11e521b8102066c90d4237912e1dfa119c235148d08be11782370466290a912c05d24494876061921d0ea548f6032833904a948ee43a8790a4730e8c0f05237837604e239dc73b0efe04ea91ac34b07a548ce44c878c901b225c406523181861db43a08811081548be44c876aa45b0ee41ce522b8f42078a913c0e9244d48a61d184b3244f0784061921d0f4105de0418176a44b042c911c0c30eda48863a0878302751ebe3c288750f5d487e3bf88970ea51ec63d1874591321dda123c7450f6108fe11f801d048d487644b8768a4370144054521980ca084c12a487d8d4a1d2e3a5887c9137226c38c521781f20c1290ac4dd094d05ee041817aa4271bdc1a5831906851f7e37185930a691d3e3a787dea3f747ec3f052118dc61c32907c21d043e1b528f7c37b0b2e47ba3a6c74d1125483604e84b0a417055c0c3520991161f3e44f87ce8e9322343a487f9074d481e17583a6a40b03fc10351fd8e32170c8fe889ca407471c01947518ea21fd2900c7510fea0ea28ffc7f50fb322a43ec51fd913e217229bc6e30a2e16540998536a3f722a43e651c9864e1f4638c91c90fa11bfe36c86fea3f30c3c12783309073223c41c4845908a22a43cb4835906a47de4548844a3eb07f42ef51f38f3647c644787d0a3df07e404e81aaa3db0dec39745158a1a14541fe8015100a225c39c51eb8d0a162423c84a6a3d316fc284c88d111e217a27fc4ff019614228f3c217042a0dc22e9c3e10ba547968f28db1086a3692388c7310e2147968ed8db50872368a8f1c37506e1478606480cb0b65477e377870e8fd7225c3f551dd86f21cba8edc44b0866369a8ecc0670de6109a8ebc81323ab21d43c2461b884e184430d86d4a3a7072c2d951d1819e034c01951cf8cf2473636d860123971c6443491c9911e22828e3c21704321b522a2c6f30a8a019c2688426a38b1bbc38551c389b6035a8e0c58f095946fe36486cf0a8d46f6376870e90a3225c42851bb8b1e12c28dcc0c701a2081a8dbca6506ea2d028dac06308b201d28d9c6890e5d46c62e691af899a141a8d6c06301f201d28d5c0fd23530f0c18451a789de20348d2c8971055174e04384d10901152e2a586cb0a8917462e985d10e5d468e2e585c70e5d4676265919ca343072c2e684cd0b65467e03184cb08aa109a8cec4550a0d466e38c83a7113a227c3fb51998b2e0df439751978b2e1cba8cac56323271c6442291919152226a8c7c21b0521463636c86fd0bf6462e4458867913e219a8c4c2a9230f1c643e3887f11454616344858f0e5d460e08981170351460627a84fd01ad45fe08b8174a2fb1b3c36582550c5d45ee36c86530aaa1c028bcc6d90dd21bfa8bbc67d05f21aa28bac715062a0e0c1ad425d8436097237dc6d90df545ce27484ed1775) (ReplayFast.packedGroup 6 0x1e404a43298dbe0ca2193c6df064d0cae36f832a8a671b7429945318dba14c2297c6dd0a5d0c9636f8324850f01f414346fd8db21bf21adc71506b515a638985688acb1c4c2b2435f8e2a0d7a1aec71506b91c0636c87008a5b1b74296428380fa0a0a300c6db0c0117e636d85f88bf71b6c2fd48738dc247123eec88f0fb921a6447886890e3227c4414823913e208a3ccc89f0f311cfe443873e8ef3221c3bc4863912e4b2239cc8970e71206644b88729003225c40c47ff90021ffa3f4c8010fd11f5e40087d68f9720043e547b790021eda3cfc8010f3d21864318860909b218c426483b90c620ea413c863104d1e76431879c87bf21fc1ef486b90fe21c2412c87f1049216e43f886a8d7f22a435f47f38fe6216a421c7f3108520ce3f9883290171fcc405485990b221da42bc87510ad210643a88408f4f21d43d3473d91321cf2403c899100d1c664538718913b229438c4883913a1c62401c8a30e311d0e45087188d7f220c35f43df90060f7a00ac74300291cfe39f80148e7b1cf400a47398e72005299ec357037a0b841c552378216017491b52b183664ac2937c6df24dd484637792108e231b8438851bd8dc246f28cec0fb233946c607f91b08903021c24040b1810202c2056c08101590956032825484b3019412c425780ca095a12dc06504b50a460428290a31f02148c7470b8dc21c2a213c067084d02ae04080aa8153020405440af810202ba29ec6e30a7914e637185388a6b1b8c29a453b8dc614ea03ac06300e91c3e370870e8e1b1b84386517f810645fa0bac08302e905ce041817282f3020c0bc533b809e46b2923c0fb248d0976032825ca66b018c99552ff852608f2972cd03030633ca963c07d1c423a6c14b810903060a0c94b8158a56301ec084817f02b149de2f88032a4eb1f4c3e3c87f0f8d49663c681e0834f12942e841a5834e1cb40d251858d120b32863d0c7030205fc6e950c79c16060c74147c180fa0d5c14387c110b21d943c88003011d1e4603e81bd06ae4cec0ac478d80fa1e9c3d1887511321efc3c692e48edf1cd41bc918481871e44061906f218e42943b78f34a15f3af43c2c14721dd1dbe7c2810b037601ec3b78293052a08fc817476f84220b6402f927685f7052487740c381863ddc82990971e4601ec0de83570216017c1728211065e49d2061c0c305f61dbc7b88f191c52037c9298fb9074a06040de923f253207823b7c2db00fa08443b78eef1bd606f41ab80df052e0a1c3e088590eca1e4c79681491dee0604047800302b11dbe108807d05b60704197876f1bfa0a5c14092590f791e0e3de877f910e1e0c91f476f865e0704108807d00be0b6c1ab934885f70b6c8248f671e22388403e81bd06ae042c14b82830f8221643c981590302060c7d981431d350bde261908508aa41f2061c2f705f63dc40618f1889cb1a2425340c3837a01ec02f804b01de0b6c031923f0efe1e1444b88750f421dbc9298fb901d20e9406181e504ce139403a90af08b242a2929c14921390bee17d8eef0f76494c0748f52a4a70cbc0e0821105b61eec7a983a524a6496644392591ef9494e03e80ef0f4a1ef40f0828102fa0a4c929525980be1e0c99487ed828e39da3ddc1491ef90bee108807d05b606f41ab82870f7a1eec44388990f061e8c3f6925901d24ac419782fb258d4ac679681491ded49660de923f1e5a052477b83a503c205fc0a38e64a47f06f402f92fe85ef41247b38f11037a496496980e91f663c44085835700fa03bc16d8283247e0bdc0be92b102924cba969c10b254f017491052599e22042c02e81bd20920d5c07782db254e05f492c52a79e22042c02e81bd06ae01f40ac878f0f1a221c44c87830f464a9c997814926023eca3c8c79126851fd603d933c8f231fd499a90532092355c7b38f1100fa0d5c0de810b0f22056499f8fb302fe3a6c969805100fa0b6c143828304120834149823d1ffd4cfe0be805b05b603c492cd221247f01f404082870506083414992591ffd1e461ab807d05b61e4443a87bf050e0a0c104820d052648fc7ff5335a66a4cfa9a3c07b02fa066c0ac93418212399299fd347267d1fd69a187f5265e4cd482990491aae3d9c71082db00fa0d5c0728037052e0a0c3e088590eca023c0c081831f66051474d47f5a6824d0c03d81bd268e414c8248d571e22388416d835700b6042c14b87f4a68f06f403d805f05ca4d1c84b8f2306ae08449a4c10b24eb49d4143534785ca017c0de807b268a0d5c10882870f7a221c3c18265254e345a9a2c2651ac94d0e83790c704ca363a9a0cf67267f347c1328f76a67b057c99dd297050d4ce62d993378a3a160294bd2970f214cd61978f2304ca345a999c0ff0a051fc642c87f0a66342ec1e8c2651b050f2e1e8872107954cbe831832f1e5920863f988208f17225c3c5532d804600b412a532b8966035a994c10702714c9e07c932586960c22991c083039e4c12990c3a3071d4c7e07c8308a63b11542a4531b839e151a98cc21304854c5e20f8548a62b030c3b7887510ae167a989c063009e01d2988c4d70c654bfe08592fea61f1dbc06152bd80be4af2986c0f9004a0074985c45700e94c2608093078996035a982c1012607133406b5255a4aa024a3bdc8750ef54c061d281e0a5ff0cbc09c52fd901a1d4a96dc05b00fe)) (q (ReplayFast.packedGroup 6 0x30c16b90df0422368407a825f04ca099c6a18d1f1b5e014c16780e9254e4ddc17a82811a3e345c0298c090f7a490491b832d267e4de4054887702fa06848f38fd6a6f30b24163872ea6ef03d40d184a301554a9e68f8d031a2e0b5c0bf81b302124a5c1aa80e91fae0a04179915503c13f5e3de8fd724820cb491b4da1a1be08443bd8da101e2097c1328d431a3e34c40d98d1702164a9a9b9c3b70e5d4a9e68b82d7254e4d7e1408293047d440630b86949b43437c108805f05ae1dec061825f04ca350c68f8da900a60b3c0d980ed1b4236aa6d6c68526bd1dee077804b1b5a44048298f77212e017c108807b02923ef40a38eaf21ba05fc0848075219a1154023852b0ef6434a984c80709060ffa880d1011ee205247dc81b3028e4b1e75190ab1e3205fc0849146a53316e40f19155a53249828a3d2c7214d440616b90df042244040a48f53028e39dc9848eef020e0a040da92a6a203437c108805f00fa36b402580ef059e099c03a814708b2115476b9165228e45540bf9100a66314ac023877aa1bf00247b34dad81de018c04080c31b5a414c7bb909721b6017c16f807b1f1e05240a38fbd1d5e43740d980eb26613e3e25c932b03a2437a6d6c0ef00c602040618dad20923dc4854805f05b201ec0768f8f0292051c7dc8ea3215606cc998c17f0b7a42b6431922a9f1f12e499581d1215936b602580ef1b5a3d9c7c8805f042201d40a48f531dde06d47c7930985260a5411f8f5e9f1f03b416b807d0502495c350876b1f2a12dc22b8f8e9b5b0b5c03e804b01de018c04080c300120b3c02f821103aa03a40a38ed51b5a0a0276ac1b30f7e495c91d87a71daa1daa92fc52b025136b614980a9015a165c0d4872b094d3686040807d1b4216f43b88863256e1e8414081e30526497a6d0c4b3097212dc6d68da103a2019c06b52e5a4c24aec0ad4fd783661efc3d38fd703c14b1e023852b0252457e99487749dab06cc76a817f0212078c0ad859b265607448af85bd22c53b562598ed109723b540e880d6a5730cb49635101808e14ac084877b87ae04a43bd80149faf0e8c1cd42cf8012084416b82651fae44047058d311f8e0a5c06f8281256e1d940a382cea203099c132825f04224c2416b91011c763adc14b80df030600fc9a6510185ae4ae414092b70eca4b9407680df220233cc70b92471ca54b960a492e4a5730a5c0a48cf2a20305246d44fd784ce099412f821100be0b5c03e91011a623e9c7e38fe901de012c03a8147248e115c7418ef71fca3f5c7f0810903764ae2880d37301e2099c12f821100be0b5c03e9331204e4444025814300ea491c75b8f2d08ae442c87c81090376440495cc0ed008e4ae29b9c14504ca08440a493731a2d4dd6012823ca6e7340c08482d726e60bd4140537383764a9a9b8c1451c754dbe1aa8398a52f056494b8286a6db471c122536b87ae10320d3c0ab034e081a9b4c4a501590b3e70590c7059e3a0a9b3c1bb26cb042c93052e599e64b941678d02a6c7178c8c6536189b2035a167c03f011d0b2e167872b05954d7e11e82190ce54d760dd8ef6a6b719e44385357905613ba9aac05301e20b1c0ce80a8a6871a143974c7da39617fa004c0c318fa3ecc0048d5701d24d0a99fc3b7267d4d0e788908726aa1d4c9a1935700d90026004906285ef023c002828080130bdc0a38008a58f0e8c1cc400985ae03a4710829703024d3c0d9807d1d364b1c084803f011e1d843ae87630ef21e2c3dc87a70252049c0ad828103c6143493780090f9a218c9acd1f70b36158a9abc03d20ed4d56085823702754d4e27181e2a6a31a1c168534f808208349a6c08f25220a0217bc08101de03a40d982d700fa3c4402e810b269a3ffc98982f724454d3616b8295041a4cd6953828085ef4cd40e8908909720bda63ecc7d1c420a5c06f930b1aae00dc83181451e223a6c0dd810b0306023c3b0934ba48249829a4c7190ffe0ea263ecc7d24423a6c831832d02923c446ab80e5007248dc8ea875900da421c9a1c44720ed422e0df886298fb03c40618c7d2616355c13582711ffe418c84583b5269206740cf934300a60b2434280aca6930ed402980f1039202a4055820705920b1c2c793438e5e4cfe3848352a65308dc930530b8292418a984c143028a4cc2975c183068d4b9e22b9312a5c7209c44e52dd8a1a0fcc29652db82924d12964c14525c94aae1328d1ea4bf05f405452558a0e069c28152498dee0d221a3c1090f210d061a086cd068d48860a29062a3cb070c91051df837e48923e0c2e10f81145603c92548a27144c28a461b80ce186a8edc4bd25b515162a285468f230b843c8427f80fa09fa8e2c0e725d522a626385a2914f0b9497348a5897e4922451c0792555228637091de913f18d48f24899836a4ca244bc0672615223e0339308827706d409d4887896e4b72441c07925c521fe38a925e90ef015411e4875889a476a036c05b00d9159e38985668ac71c4c2b145fd8db617f22ffc6db0bfd056603d8158812701e4049409780f2025a142c07d05090a0603e828082b701ec0ad415f80f6057a207c061081d1036030840c811f01e4047446d80fe11b2205c0610815104e030841288230184208415d80f60572128c05f04a104f602e813c827f017409f413980ba04e2235c07f08d5024603c8090812b) (q (ReplayFast.packedGroup 6 0x12c96982810526499c056859703520efc1854f6784221e4495e81091e2339940a38f2c9c430e3413d8e211d6f363c95e8d169c430e3413d8e211d5f390c95e8dea9c430e3413d81491c42066c63dd0ef04221e440848eb6871b002413d82df04223abc74d82df042231ec184821105be05f4933829305021efc3f78c7f07460e347e7817f215d0e3616f838c9d5f05f413d82df0422388474dcd8f06ae0a1c3de9241247e345a710c27b05be084463d82df0422499c14982810f7a49040a490ef247e3cb26abc1bd03763cd263dcc7b1c8531fe0de81b31f9d31ee1ab82870f0637aa141c17d24ce02a4698805102fe340a13dc00918f63d9c63f90490506355c7888e21006e036c7578e9b25563ecc0d9928b22c60c24080908520ee01b445187530eb20a7413d878b0f4e05640ae81e3021a16ec8ca516380123d9c1418d571e2238849558fb303663a6c06d803700b601ec8b18101210a41dc03687530eaa1d64431875f0f4e024427081e2a2c700248b18eaea5170ecc83152218202140a837c3b925113abe1418d571e22388406d803720923d9c004906f05c20d5c91090e30eba1d4c047806d052641dc842928b02023ecc9668eaea5170a0c6ab904920de0b847888e2101b6488401b8f6721c61d4c036875d0122023c1499077210a10a424181bd00b601ec00480fd25fe12cc180930f0fde4a2a97fc0fd0a0541de2219076a4433d9c7888e211d3706040c18fb324423a6a96dc5cd040d4a2e1d183c3265e4cf2788c00901e63c448b1d2b320c53c4678890491ece41bc8b18f6720924aac7d9906f05c23c441418d5701c60d5c75783a303661e340f190e30ea60024079807b00da4b6c9458ffea5b710a42da805b041a0a1c92b876b0966138c2839084a5730ee41844f11801203cc83192b3001203cc0be8f6725563ecc0bf8e9b00a202a414982831aae4a1c7ff9049041a41bc170827f0f7a490495c810b1e214ae609d8f10a55700248d59062a4b307441cc51678b261cba8b1c003000a1e42871c35705c21e2c3dc8c9d00220a1a870c3b9251932761ab81bd02b10a0e7b38009193a0a0c83150df85823ef286dc39f1ae70c5c1b842839c4203e48248283256641ba141c283028e3a6a141c18302120b841ab81bd25d60564104820d0f263ffc95b804f25fe0a0a64ec0091ece41249858fb320c632746b9906ea12f0e5406b508d83a24c12844c0f9250141f60e891c29f7b1a547c7c5eb0ce53dde28b87de9daf078495c92369dab16f42774eaf83664962719c3d7081535ce1d980f906020a4c03d808100964a340a380751ffe3a6c788820d008a042402e8d73017203ac14090850f7a115439f907d07ae41da6b9cf1100ba3a6c0bf8109210e06cc07c806300f64a6484481d1260a470c84682e31daa0a0264ec35705c206cc02581471d3604240bf9297041208347ff82bf04791cee34382d280131cec00490ba9933078c04887ed8ebe1e8a004c73b001242721e8c4db0d290b3e3bc8760818717ac31740098e763df4004821105b2030c39d82cf25b6010c87c40c38e763df439d8e3b00121cec06183d08ef7459c263916281871cec796873b00120b3c16c877b0366042c06180e900fa017c8869299221e488c0e880ef00c60204995477b859e002439d817d24ce0a4c79681b305b2084496982808e77030c1c0877b0fda414c7bb90971932327471982df04221cec7de81b3030203747578d73006e368414e8ed69e471e2c0ad4ed7a1ba3b5c7c7806c9daf03743ac87a723360782757c1471c66414c16f8f771f7a060406e8e471d5e00fc82982df03660844084929706b20e04871823724c23c8a723c299269d1cee84b8f771c6605246b9873b028a3aba39dc2df0422060c084803701b601ec02f826921c23c8c86e81bb26961d8492780910966120c39d90db01fe4cfc281473b889a1cea6d0c03701b64d323f6c77b018600246d08e4725560b647b88dfd04221fb40748185007e437a723c2651c8d0d6e188835a9c8f391c76b8f18a66b12440484ed79c8e38a40c08d65028e3a8c729d0ab021606cc8a34e47842206cc03d80e905b2017c12f82671ca600d47238d171bd60a5c0c0803f05021efc92b92b70f4e1dac3b281e3012a13840a38ed11dae3f5e07d91b49c8f0b64108825f04ce394c00181b31fae391c14b93349c8f051c7234e5381d24b6c6798e531c2e37ac9238e4d036607540858e4f0b7a45540a390c703c5391e7238dd29faf042c0d980e919e60a5c0c08281252e0d547eb4e47808e391a96dc0e90302437e14b934c9b4300246d08f5302924aaa6d0c009059e4b6c7dc4c9b8ea6302611b936680133d9c00490488ef7030c3bd8c0920a63ddc6b98c9b1f7a3684791810b01c606cc86f873aa6534ca4871c7750f42049c0f090d3864a1f3c3fb83a6a19b16f40f14da1807a43326a1c2932669326e7bb807b212e0b7c108805f1936072407883b5028a3c8c75781bb021600e46a1826104d24074870805326aa069c0be929706aa4cfc6d084cb099e0e6486990e3065a182c9a2d2610f5e094299fc45321a643341eb92a7a4c249568ea8014a1bf43747c7c447219936be26585009b4303c492a4d4381e20b7c02f808121b6039c6a1806d0ea6218c7c784b700ce434a6a1d0db08864332604c77b18124d148244c098ef6) (ReplayFast.packedGroup 6 0xa0c1ab82870f7a490491f84de9b5305f47b3877f09c3084427085628eff05242b1c2111d35138671d926705260a043de90ef0efe3cb226fcef702fe3992141cebd02fe3f3a086c27b0012043414184df09c24272271c50d0ac513867b883b304c240349468deb1c5242a42718ea31b521382271c261201a0ecc9468e291bd642a47b8818309c3355c85344df821a42740868f71214a06f413d82e5050601ec02f800904c240341c68e2909c236a427180370f0247543af8759261e024403684b3090610a426f9221215136a60c081451f711386806838d1c523dc4751810903061384271d23f1e31138601b878123aa1d7c3a28759012204a403683f3214d0a0e0868f7100123594141909d028e3a8c2708fb902fe394c78c4283821a42946b2909d1ee2051c7518109037a052478c8fb9215605fc8a3410d84f6002410882df021a0a0c2718da91bfa00dc7be83b31bd6394403687530f723b126f5c101061136a627182611ebe3df41d9928c89c7391c0d984e320de3f1a271ce47036606ec1308e5505be08441d98da91c16138c7884da98766391c0d981bb04c2395407e83010526084416f8deb1b5236840c18e649cab395481390e11f8d39561d9928d1e0d391e16f821100be391c13082691caa38ec76b80fd02023f1c88581811aae43e276bc30907723f1c0c092d11b41395672a83b300fa1dc495b8ec59dae0a0272ad2b30202032c1d98e551d8a0604788cda11daf0a4c1814ec5820203f40658fe91fca12ec25b8feb22023f8272ace171c9a0c0c25d90df1ca93ade25c88629c8f03cc130929f07664a048134283821a0a0c004827b0f0a391a728cf9108863e2a723c2611ebe37f401b82df0422391c03687530f724d7a723cf8b088e3e4a3c2c2610f091d961df872e8507043413d8009050603cc07e81010eca390c7e7912d030244946abc0370886124463fc06d0f834aa4048476598fe0b7c108807d00be0d5c14387bd0f7e495c3ab924124761e9c3b5923f09c63274001806d1dee4d4c7a044e39bd6060477b42839aae043413d826105be084403e805f00121f0427190ef1c8600dc1418fcf030236841499125257e1e943d187a10eae1d7c431806d012212cc21484430906140c896428387860a0c0c192c11b41138e004827b021a09843e082df042201f402f8357050e1ef43df9257256e1d5c92087a70ed61d9491f8e47096637ac77b80370302078c03680910b6a138c21484830a023d02723c27b05be08441ab82870f7a490491f8009021a09843e08d731b5305147964d739bd64bac73247c18f82315e1c6902e8f830b7c1088357050e1ef43df924124761e9c91f83571e0e4a1c15f817d268e1f023c6c6850ce50f7e8ff83a68507051475e410d84f60024086828307be347a270c0f925710f7e07c83df0611102695c8f5287bf0ecc7be42838506032407c80f301fa33cc69881811a2e06cc16f821102164a5c1aa839d0766360a141c2832566360a17dd2c907bd0bde17d830085070a0c95c82df0422102417b84e10f1a0744796810b1f8e443494c910e9817130c8ef4c07846e48aa3c6d2b904220b7c20482f709c2391c031878d1e5a006401482df0422042c94b8355204e3f1c11e829305021ef43df92410f4e3b5a3c6c40905be084403e805f01ae12cc431876b0f42495c143828106aa0a4c3c687c1860248e477b44e183023f1a17bc0890766051c18090c705260a0495b8765011e00fc0218ec485070bdc16f821100be10241418deb1c76042c1d9830105260a043de9241246e0cb40a390c7252e13841aa92591ca10a0e20492b305063cb4040806305be084402f810b252e0d543c681d1221e138496882808f1b0b7c03e805f01ae12cc9279241246e0cb43c68fc685074acc20482df04220a0c14982810f7a49049b28f2c8f1b035c914839889c3042c8f2440983664d721f7c39d073e0ddc6b942f785ee05f41ef81491e590f7e0e483b905be08440dd810b252e0d541cc832d07be48da17bc1c902923cb416f821100be06ec17b8e3a87bf1e04180925705f70a4c14042f780c601f4040926701ae0a4c2599264821b09ec16f821100fa017c004810d01f203cc07e81011a3e363c6988cf318fe36a41ab81810f1a4a5c14390e303c6000c92b875d0ed61384048410d84f600240868f851a3e3bbc17d8dfd0f763d4c0db8c5918ae0b7c108807d00be0cbc0ae8e77007e061444c81070f021e1c8ea80150ebe1d1492b8247261e0bdc048812904a20a741f7850f0bce10241ef880285f73bbc3dd8f5305f61e167af838d857e08fa17dc32f06b205f417d812785be084402f8899008a041c3c0874524ae049c116828086b30b7c108926705260a043de92411dde017c197889905f739dc0aec1471ef9043613d82df042201f402f8009071a0bec63f8e2106b2301c6058d8f1a620d5c3c887c10f1a0a1c086829d03c61efc92b923b0ed6226c9ac815c86b30bac75b82df1c8e31fc1088f3502164a5c1ac87851e6a042c7e78c7f1d7a00fc9944eb784224bac95e8f109c430b7c10881811f9e0d5c14387bd248248fc77b42fb9ece3adc17d821125d64af47104f6785be08440c18e9b1d5f0bec16f821106ae0a1c3de9241247e38860a18e64871b09ec1c68e211d6e09ec757827b00123d9c3c28f671e6a0b7c10890ef18fe)))) (q (q (ReplayFast.packedGroup 6 0x4aa4441538b8bc219ca9c4c9630aa2257a9c3c9250aa224a29c2c08101064e0e2c881f703554e063a6852ea6ff1bbc386537d85264dee0628304a6f31d2c40153718aa2143479ccf390e854da67f0852ca6cb1c4c438535f90ce21c435985faa6bb1bbc399870ca6b3225437e4e759cea06146fc535582fe06046e65353830638329a7cf81030638fa9a6c21b04ad4d2e9629347a43e04e29a0c22104461b5299fc21304ad4cc67f4837d01554cbe0808504a657182c2084ce981be03a4674532981ca039c80f530b80a24baa97fc5b70b414bf697e85b70b7a3f7297ed14f0b763f6a975c0f3056a02b296dc0fd25af072406b52d387860c0a968c0fd259b072c06b52c9a1fa110c88952c78996140a960c2b1257f085414852bd8cf2422295cc50d0ac94aae32186012317462c37e43e58a3e15041f286d4a5334b5406b808306e14a5e37486faa51f121c2428dcea51b0be48cd528b8d4a4a063a5889098f731ec20552778cea1a14240526d8ab6497e421875aa4b3019c2a5525381fe03c46ea5239852e023c94892a4a45706ec0858158a4534aa4047522390c222728f2c04724bd477e2e991b58d0a19ba8b1c52b0aad1dde223852b0eee01b28a3c107021636fa3bbc777025144b602e9222a257041c0c181bb26961e3c0ac51258bda1bd436a510f85fe0de4344809f05a143be16b820d052a0a02870c4c50c0a103286fc0cb04ae007403a502789a2409a3a0c1b50e8204fa865c1cd06ce0e62863c0f3015942be8f887f8a1530e4c18b836aa14f165c05381aea14b193c3238afaa13b0f4c84685dea113178c2fd50858e661cba83bc58d0a6941be0878172a093146429a502f81ea1412813c3e1084d3fae401874b0d513fa607a80ac9fcb0c3c3eb83249fc320ec44e4fcf8b0e146429d4fc7906e219c2fc86b90a593ee603c807d05553ece33d8e769f4f1bdc2a64f958a2e14e27c5c7350ba93e2623c83c09f0b1f948f892709efb1bdc1a14f71851a478a7b3c1fd07993d7e2c484790af53d4e3ce889c9e831bdc2a34f39907214ba42fc85d10be20dc79ac88d0a5e1abc37f4f2d89d619ec24a4f198aa214bc08d81af0962075426e85c49e2305ac783c51d0af93bde1ba872e9de74a0c1d44eef83f607b406b42ab85f20aaa776c12303153b5e41487cb05593b161c083a89d7b0a343374eaf8e321aac37f4ea391360c4492e835e9d370a341b5484b904a212a747c31106bd39de03f80791ced3a0e93e86fe9cef13ac24a4e6580f601e472ac1dd0311394e28685689ca30d9c9364e4d81024b5a723c59723de0dec06b80810355390e2c485809c4307843f6808e9b5301541214d839b5206ec6c14da99b523bb40e18f889b5307040de81c51de5363e07f92da9b0706fc0de8f389ae7072c07f93029acb017445291d70271350e01f805d01ba347c44c8d31846e1d7268fc185011d0e2e16d83a50715345e2f5866c9a070b6c1d287710fe20e2a679c0df0916010c28a4cb18b2206ba643c03d0862103463dd2fd00d9315e3dd90d7088e432a3ddc431087643423d5c04b01551e462d7851d0af51e1634484ae8eff15d48bf45dd819617ac34a45d78bba1c7c2eb44e1811e1fb40f1440983820cbc09c43c18a3a16142d2857a871b043c0e3818f02e50d6616f821126990c2e07080430922024a17dc17302ee045c2bd42f782020c12143c5f324ed09ee2ca872e821b04343d5412787ca0f8c36a410da4ae0a1a004c00904f6043406c812705f6359407180e701b63ee48548e29190e0984806928700a6158c17b42fb824e043405b82fb0616051c84e430b9f724b1c7b842fba4a6049e086827b0012049c06d82fb0f0a37f217dc10d024e036c07380e3017209ec00482fb1c1639349b8830b1c860ee46f5430b84220d5c14387bd248248fc6b942fb821a049c071827b00120bec130835924360afc8d5902685f70434093800906160bea1acc38d1f4d0c2e07380e306163f947e38347876637aa185c0d925710bee093827b021a02e4004826105f6042462b821106ae0a1c3de9241247e1e440be92871e0d0bee1c68e8e85ef067c184828387920f04397415d8996109a093c10d01b209ec00482831a3e049c7c2815d1bfa0374204415da1123d7c02580d90f763d4c0758f9104c646d47ca412782ba049c6fe80dd0f763d4a093ce7701b21eec7a9835902fa0c2c7af8eef065e049a141c10d01b209ec0048283068e0bdc2708cf301ba34c46c182fb1a2d13860a3814309c1137e28b853485ef0d1c26f8d831a2e042c1d98211016e0bda26fc0d901724ae40a380b71f8e03ac885814700a24ddc2b1877f04223cb408584de8eff0ebc1dd8cb10e5d158e162936889c338ec06e8fc685ef4d2c05c80d90f7a0bda26fcd4306010d1e06c92b9029a0ecc9474283868e0a0c13d810d0172158c0a390ef257a3cb21a3c27b021a0a0c26f80b902360d1c710817d09c1137e05c81470ac50d1e757877f1b050a0e13d8211021a02e4141834709be31ec681430b80964a1c15f80ad0b2e06a41bd830a9a07340c08487911c8603747e74d039d0603746e94c7b842202cc06c805f009601d463d8ebd1f9e44bc08480eb225a11548929331225531ee10892bd26821e4226fc27b021a02e41418c7b04f6084408680b9050605241a3cd8f068e340a141c2111b52) (q (ReplayFast.packedGroup 6 0xa6e470829b0b6a2392152c59709590a6e11e88e10dd21b6438a8081010a22e42a888af0dfe222c3e7887124de0a9414d8e2691cb0c5436c8715019e0334010808101060dec0fa81ab034a391c2c5811b11f60c9c3eb87190d06259a470c5b50db21c540408083272622c41bd88dd270e249444e883b03ea06ac0d2858b02364ed246ec37b0102020c46ac595275922d645a8985275e16d406780cd010e021428b85b30a8e46fc37988d38d2a19d245ac8ad0db21c5411e8551116a1ba437f888b0cfa21c245ac5510102020c9c9934f1e6922b611e88d5116a23844a588ad062a1ba438a8081004e006404188dd11d2234c09b8123040639fc73981811b95237636c8087010a154437f888b10e219dc47788dd11ca4e2c44248e5810e020c285850d1c8623924a5c6e906f624fc474894b0a1a39b42c588e492971544043808101061bfc4458893106e21846f0852f0a5a075408d85c5035a165c46e8491090a38ea45ac8d5047a02040148083275e239412a894b116a235418a86e90106055c7758f65065e38524a5d3af11ca0c5436c8715010616542c988ad11ba055c4778eeb1eca1c641979394926b222c3e79270916b22b41bd894a916707540c3423d86a226e445a88b3126a2354014825519d637d411e86e90e2a39ac9c44e6d810e020c285850d0b022392735c087010219dc47784af11b908f618a86e90e2a08f4470859311ba23bc9c4423d915a006401480830a4e4e5c737855111d2080c7a7823d11a6055c0918e6d1ce2097c7354e6f91a6048c6fcc3270fae225437f4df591aa1ba41bd893f1c6223a447085510dfe222c41b81f51bc3020404181ab034a162c08d93b711c933ae0148255126a235406780cd0042020c1e283b3077e4b4c6758de1115a391c46e88ef8cfe23ba6f0c677010e0204042808302fa250c9c793970e5e4ebc2c988e511ba055c6fc848d001133ae49a92d3077e0ecc014825511aa0c5438a8ceb115a250c08d86d90e8647c419388d299d70204041893f1c62069447488e102363cd249ac9350dd21c5467583791a1f020400c808500524e924a1ce6f1d020d5c6fa4941810202149cd82ca927717ec47cc85b0fa522ce45a88d911f20d444dc891d1a1e22cc1bc86e901020214014808304aa193c9b888910f6a24ec113868705a20bac1d983c304e63a046fa832f1cbe05fc0c18de092770de404080850e7523e61a889b9123a22d446c8d0f06f21ba49c79397275e250438988f912861cd42c68ceb0e5d23e608d893b11161f3c47c8e7d861e0c9a687c93f2756250c1138d0f023623e418783290fae225449d4d0f86f202040428083034a06b41e1872905a122d61a889b9116a343c48e4e318102020c2ca894b826606b249fc37b0102020c804493b8dd245e48bd86fd0aa224ec320893f1296383e28b8d618de64c5a6a5c6811291343e37488f9045a0c3c9de832499d719dc9c448ff8b1a14f245ac351137223fc45a80290526006411e8ceb05263fdc04180851eb200a412a83b325a6383a675c02904aa0a4c0628085045a38c473e8ceb1a9609ac182904499d702040428261200e343c67583b325a63584694832f030222c273ec149028e39bc4574e3185260314040808501063db46f948b58526031418288b49bf3377c6f8832f1bf137d604080831dd23a0245ac8b50e5a1c7c0668df51cf938567d1835c9beb0a4c040801900520ed46fa83571c6208f470a4df5852600640148df4a00f098412f8d5e9c630a6414a8e309eb71f4493748b586a226e447f88b51eb53fde04282f5200d383e7fb8e0f116122d69c688b50dd24ecc45848b5810e0214067937d116a1a149d048b5916a055c4b0537d8d064ee280bc88b0f9e49ba7adc293003200a480b937d1beb37d411e8f5aa02f0a4c0628081010a020c6f993a91eb23db614f83051ed937d6040808305320a546fa4e159c2a0a5c80b53bf915e1ba4116926f277b1f5c44a93709f471f9444693709cfb0e841e74e6f810a39bc7d18181030639f27d1ce6f010202146e3817f1c09383e04080851c1e06047d153b98e2a4e2636c927d26e3193c37e50098b2207f40d54f358db2154444e874310763cd24b3c68112cd23fe1bd80cf019a0084040808303ea4e140d281ab1c8e046c099858b11f649c43ea87d7107623fc9c4895f276e258247fc7150db24ee247dc7150db2241447d88ff12061a0c9b84ff7a0123c041978ff6a777191c2fd53b98d061c629dbc50d0a5d4ed6297850d124d4ebe04380830b0e4eba9d9c157124d39861e089269cbf397c6de81811cc14ec62978327107b1f5c41e4f5b810202140418def1eb20a5c7ad53af8a3216029d6c1f503554eae1bd8081010a020c16582d307861ca40d553a9803200a411e4ee99cda0cbc72f8ee9030a377a7a5c3090595183e30786d49cdb02040418f4b1cda06146f853a790061d2c35153a584860b4a43ec87d10053d36401885b0bf139be0408085010637cc7a681851cdd4e8e04280cf010e4e867de8670a73f0b449cec0c506114e6e00c802904854d5638a88709e9f021c47283c111d13a0604080831ceb39d4703d3551d02060c7034e759cea3d3a9acc7d726b14e6699d83d2a72f009c00c8136a72b1fa41ae53938d0224b29c8c31123914e3e01380190dc604da9c6c08701064cda954c03700da) (ReplayFast.packedGroup 6 0x18c6088c03980a10b460143079eb6172c2e383072686018c6a380651ab6344c12f8d76860f3d6c2e685cb0b8e019c03183071a821a148d18cef1ae2344e1df8dea99df0194033806304be3552183c429018e0194031842d0872354c6968d3f1b3a0c1c3978689060a097c6b7430780c6344c0da8d3f018e009432f923902fa0df40d0837b06ee0c1c1488cef1ade03749de804109c148e60118017247204da9e2c1372787145c83b53c1836a07929dec297053e34e26afcced1a760a646af538b82d60c5c1b651dd84c240a28acc4290cbd41fe35883269e9f26b44cd4ecf80ce0194840938b20fd3426684844d089e4572684d15708a2456267fcd0900ce3b3c67f8ecc9d9f019c6848ecf23ba4ee2684cd0908524ef47a78431086e3b1a9decd09086210ec21b8ee11d8e477603185cd029534260318d0923ba10a47a78cff1a094776031814b0b9a341c2198d04a08b204c92591d5249e002c93049ad8b6a4ef4276842901a6031c0338063135a141c6d149ada77a10a406980c70a0e26b26dbc6cf0d9215226aed0451ab926b627690a701a601940318d591b6215548ee89ad0c161a546db53bf8aee16ca9ded3bd087610c4276842901a6031c2839148a77b429c9de855513694ef62768429277947762aa854f12f61bcc8ee53bd81a6031c033850722ad18c63e7832a8c5b18c4364862ca77310a47a742cf830a0b3a9dac5170b2614ea9d9c4790cd94ebe19782e50e814eb634480a709611d1e3a38412a7570ddc1ce53a987ba11aa912c1bb24494e9644590078f9e0c9249ac9350e013b0e11c86810c010b3e04882cf025134061bb900691571a04455491f849e247a67fc06719fe10dc2218ec299ff019c0318d01085633fa9cbc753101a102a9cac52d0cf23f82869c30f21a54e4e3e7938f8fee4e3617e83aa990f0f5c643538b80ce01940318433089a35529c3c0670a91267e495824f133d4df612f82611aed4d3e95e923b91f20c928cbc0d301a2019c8cb52398dde477603385170a91465e2a491918a3a16ca854cdeb21d1429e92c80d301a2019c2d986ef0a3a1522822c25f1af140261be90a6a00f162c0b581a89fef031c1844fa386e60f3a7c7c58b0e5d33f675a8cfd04d23a5a7b7c83d24e13db6132826120293d7613290b89eb7005c01282429e9f034c06385069e3b1c9c9d24eeb803a09523b6c759102610dc3b6438b836e0e2a774d19f0dee049a740d1ff075139fe18b8e7386ea0db2738c3d7085a102a737c809103939b68e884269cd713642134e618c3a4cfa723c2b70609389e2ba817a8f27483c12a415986ae0a5c3c98159000600446fa47938f2648ec95b876304fe00140474e1586ee465a6fbc55f02bd37d616b923887d3147c1f486d49bc315dc2e94ddf85be09426d6c19320dd352e0e0813899d716242388790990b03bc03a4c559de61c02624c5d524b246024cac37d035632c44c6c10f02f526261b990a892ef018c101814a92e308c4116890692cf019412b802901ad2116422818892c70dcc39749618a2e257e37b86d4924f19fc493494d8e6a47724a5c6bb065124a635786b12761249e1fa86490bf11f4e32187d310b617ec35686bb0dfa482419447d38fa6224419486b10df924960e492d4924319e42a7864507ee3f1a294c6b90a5217fa48ec8790d5124160d581a900a202b2481c479095d12664018825093123ee1be8689014e0b42477c087010a3e3a474c2eb0d49239636f8f5a91c3353c82f843120c121ee434887a91bb093c83548d9883e18ba3fac64713490a6e36f874323e20c92004c0090536253411e891d0dd223741c093710dd21b6446c8d4b010a020c44588890fb221c438986b7190a312462a833105be08440dd810b0fe92376004823d123a2364062802905ea095418288d59e3a413419790b4918316642e148b1a146390414b90c28013002414d89b8915b244c09188ca915708c430044698bc61b6c8c8429d8052095214dc23d26b909f691185c0801308f404388ad0536235400488b112520a747308925272622ac36c8715010201dc042808302ae1c6444d879f23ee394c4578921011a11a46f98ddf0316062413e8121023a495444c48af8b1e22ba14ed3af124e055c0438081003202140418f6f1bee023414c89211b5a3d72004c23d115a0a6c46a8009275e4efc14e89890cfa4ebc48186d90e2a1c643eb9271023622ee101814c853b1b6404080850052020c0ab83150e2a3dbc6fb8eeb053a1c643f4835d065e09547b248b984060f4a004c8ad05361b6438a8009132a1a0438c87d711c224122b0c4f70bbd0026456829b047a23542b093bf115e00243958735047a03341d08203079900260438085010619cc3678581001122be04380810d0a12ba2b0c8ad053608f446a88c10b1e161439483150dd21b6438a8009010e021445788b91176143433985e12321002618a87150dd21b640438081010a00a404186730bc217ac12c800911ba1a0c0468743232237dc434856112e2263432183f90bf123764b3895f232214344b048c18e520c5437486d90e2a021c0428977118216244c4850d0ce626542f086812321230611e88c112c602344bb8081132a0fe471c48d5927e24a446e88e4916b20ec296429b915a020404188b5053623a41bd88d491d322d446848e1847249ba457c6811185))) (q (ReplayFast.packedGroup 6 0x20a246fc9190dbe19dc97188d78cee1c74394891911b6261c2b3807900fe39dc473849509ba4a123e1c07f00f219dc46d849509ba39dc47386870e521c7403d807d0bbe14f483b81cb243614649e78dfd0cca37ca2b3c6df0cee255c34385670e321f2c7dc88f48acf19dc46d85670d0e1ca403d807f00f2314c0e7877f2802125c4a387c90f3a233c4d5818b07f2046c29d89828acf1a1c4ab859911b61b7c33b807b00fe01e43e18fb912ea235c401889b104a47dc73b84970ace239c1fc88e327f2237a46bc6770e261c5462988e302d6235a3e1c5990dbe19dc03d807f0f861f2c3e391f70e324fec2b38c53131e31660b5895098a701ec03f807d18b219946294987930e24624c9c829104a1f2c4c9498791b61ca438e867700fe01e4a01898727fa1252a01c68711b619dc4738e77280320a43e58946a7ff1c4c4c753fd89ba17524c3c8290f96261a4c9c68713254fee36f87151005264e36f867710061c5446b49878cee1a1c4a3c07900fa23d44c389aa91af01e403e894711ae261e11c82ac92eb1a1c47648e791b61ca433b807f00f201f434388e7132608e415687c50f861f248f891f7104e125c1fc8975130e14ec08d832a930f01ec03f850b0a3215a44c348db93564fec34388daa7f719dc03e807904720ab43e291f10f961b7c19286b70e31236e34288daa77708d49dd53f98a3241da9fbc63b04621a0484453f590ce1eca9f9c52b02554fc6016801b04851da63b48001001e31ea9f7c3c3040d4fb633c85f8a7d71b4431753e98182104293bd2770cdd4f9e3698344a7cb487c036440f87ae103a9f1c0f5015d4f8626d93df83a216ca6efc2111bbd4d4e02a81369a2b34549a98f549a13163429d489f820203f42eb45c78b8e227a43ac5c71b6a21d46dd45c78b8e34229eec6510c9e2eb2713c1171c4d4f6e03180ef23854f663d7813e8f5703bc3d553d7839e41ba2f7c5ef00654f561ec848508d54f4e1d0839f06e60dc2735c6171cd54f4608b857902f54f3e0c7917ea79b012422085f507fd4efe26993bea7971a142f884770cd926ee9e589bb046a27029e5c22d0462274a9e4c6f30c514f1e14682cca7731b2436186cf241e095a9bad2bb02bd4a7603d810b037648ba941c67f0bf148e62cb81aea447064405552098a1a14b28d9c6790d45326601f8c98a2d3046c47f515f8e921c028aed2230b89456e0d781749c4315dc0ba4d418d8a1b042a64d2f903611b268ec1b522b525ce06e8e208813475c2094307881225cc21d8431086e4524183811b00c634740a54d15830a05fc700499780ce152c06980d1132d25ce20480631a8210cc21689731b31265e7e785b292e70c1c6a0811b1a5e345421480d3018e14049da90a712e6153c2a989969a830c1c08d80631a82052a8adc0e92259350620480631a3a3502767c3ab0b8a21843fe4da78d961b4c1a44d8d836a358e08392609aab070c9304cffa5061c024b6c1c3027110264b6840900ce33fc68ed3b91a2b173492c493d857a24f267fcecf19fd33c633c8718980b1624256496d9a5e0c1a49ec01726e910260338063060e36042048da48947061425148b780fa084439e44a381ba0242204c06300ce10242958d968813018c033811b01a2008c8ad840919e2128c68e81750322052a251c06300ce046c8ad840919e2301406380171a2a02ac0548d2f116e128c34480670a964ed44b68157127a0dd439783c70b9e46e2251c06700c6128c6d348b7a76a22da697c0632539345603180671a2a041c0dd92610f021d140be8129008e365a204c06300ce345408384091a3a06ec8af914e881300fc03180671a2a041c0328d5501a2008c0ba817b02fa04a43ba8779046e1d8420492611b1a02dc0da8367011e34bc6b18293052e4b4c6b8515b80ce3f3c2a585a5214e25ce4b9855512f5453e01f818302511e3e09487790f1d32660c28c98a28b122c0485143807e037416750f78de6153286cc29f012543562cf87f30f111d967fb83c5878a1d923a6c74d0e0142a63eb832aa10749843c487f30b41420636986cd0a9935fe6bf8d81088e43da6bfc43b085a35fa183c30720eb166492c4f4f8dfa48241934c578e6a0e7a21cc439088a365a3ddc7bb228211448a247bb888e11248ae45cb886210f421d91508b8f10ec21b843d22d50c1e7a783070b96315c21b84310876171c3dd9075222646ac2ef5075885210dc218843b0b8e172c66280d3018e43f46f590750a05171e8a785c722911eee1838c57087610c4032907b04ca1eea81ac8f90c0134b621b914898af0c1c0338c571a5a3b3e223844d227d34b60338cffa2ae110c8a04c57860e019c62b8cff00ca420401282611b5240d262bcf4f060e34b42e6806302a20c1c2238f4f1a5a171c2e5842901a6031c0338503197e3b3c62b8deb20eb0efc8d983049d9f019c032826520e934b6033915b088e450a2e5c0670e6a34b476790830b9637ac86c508380ce3fdc86a844d21ad3b3e39a843708763b3c2e58ff721c93b3e85491689a5b019469684370876099484985cb211d34b6033806504ca420c2e58ece860f019c03183071a5a36946d3cda3087e365a696c0631a5a35066d8842b1b3534b60318cef886610b46cc43079e9e496403185cd02a210a406980c7060e140a4d6cda7085a3672183cf4f19fe49644d6830700ce) (q (ReplayFast.packedGroup 6 0x53e606a8504a9ef147c20b83eaa9eb0bd435254f38a3e1b52a78c745101d53be1cf836ca9db0be43524a5f85fa297aa75c2130c5d09f62a8827c91b31bcc46c54e9883e118aa73c30f2391539639c880507fd538e1a58f7ca9c3107c9e454df831e05428f4d1e90dfd464e8c992b8a9bb14dc57454db835206b407880aca9b31abc9b44eaf9d5e1f5c19286b70d623a0aa6bc6b70649535605184b0a9a7534c5ea855517410aa617a82a8a9a715442a98baaa9a30c3c3748330a6571b9c57f4ae785e60e9a56ad32b15aa2bd42a78ae6a6575344995855515a15346569855315c5008604180212265533e8b58ff30b7645baa66d4c306d5532e37486e71661532627586a2a98f193456953358db24cd2899c36d06de0214a614fd5810602141b74fd19fa244cc2de8fd49fa316e42db8fd0a98b16ec8724fd39fa644c42dd9136a9870c7418f8032a983020c04081aca97f07cc0d780ef0295472636f91c89d5f225475754bd895e03d428354bb87d600caa5cc36b0cce1b523d8c1290f62078aa5bc11b25554d3e9a78564a91b04cca4654b5845a0c92a59c1550ad152c611694749fc31ba47f054af90e252b63fb83aaa7e71a2c352449589d6023424a52aba7e61aac35b8df88fa7046c3e95007a31a222c35d90069d8708e4321867d25563b0c91dc6b1247552ae02880a8a95307742e054a78dbe1e6c3cf91f10e321adc19354a18d9e1b2ca5053f38db24fcaa52c6d91d05528e83282651b0952861298632a93f1b441b55279a4f21bfaa4ec58720914fce7f087430d624fcaa4dcfe10dce28caa4cc11b0a75525e2c3851900aa14ea7f2c6df1fc9525637083170de21b52a49c6df10e11d263a486fca8f70baca3d54918d0221c245ac23521a521b645a886ca91f0f9c2a1520d8b2e4832a46c1f5035d3cd60918f34a917153c1fb852ca9130fe47e35487901e39c2a42c5511649436e0ba90db06dd481e1c09206a90723e41955481862e51fe37a8344a6d31b749b4547d820e34729d2d3a522f151c61bb816b28e122ce3ce88b2a8f707541d554798de6107c2a154598dce5162a3bc5511fc151d6187832491af162c1bb88d6a15342a438c5473a8d62fb2a38c57d0d8a1cba7f2cfe50e3151be26a80d6a8db0dcc18b839306d90ab68c382ac892f023444e8827092d51ae2a89469824650a2a33c053015551960ee9348a8c70bac16654618aa250a64949428a8bf1af4298545d81ea02aaa2dc2270649516631c86fca8af1f543eb883b0e321ad42985455a69e14c27f0c6df1d0514ce7f08532a1b705d486d5453838e07241b7545186d607340ba544fa39617ea9d2c30f2749513637986d4a89713242835449a4e20c9c1878b08a88f03541cf45098b82142437d54458db21b6c57d5443860e256aa20c0fb00e93a3e0aa8e8ea83f19e4a0f4f198aa23c64380543f805a05eaa1ec30f065150ee27c80d6a8731b84398872ea86f147c019543583d2035a78cc5971116224c41b88611e3150ce07f81aaa8631bcc319542f8e2a4e4636f9390a85b464c729542b8a4200caa14c6ff0a5f222c3e788370a5d509e07f8506a84b4e9438054238c861a92a10c4f70ba9507e3219334a83b222c380507f90e21d0c44591f120fe1bf2a0dc5e30c6e19e47a64835906a14c2a0cc1230655505e7f08530a82b013c16a541390f21a8aa08c3970685503e3768628a81b47c4195435183de0d441e654058246501243ac5210da9171e2e38874a8173f1c44554098a420462a02c1dd2809501e09194059cfa500e85783aaa5934b246c35401803e090a9fec2ff05a942163709084a7f7142438051fb9d1e47ec93753f99de645e29f9d1f1064d4fbe36c86dd15cd4f6e0e380d6a7ab47c473e474180ba1d029e7c2fd1fd54f1e37786d4a77f222c37d53bb824614cc41e832aa77307740c353ad821e04da9bbc1c7040d4d767438ed90b763b82297c52f269f1af41934ea38e2a3a8a99ad27d0e014cc63748aa8a657153c2a88ad4a5ff18dc9a749958b2226520acc2db02b1138606e84e0a5c7011c9f94c9981ba326278ec7231e391db6073876c9beb037c6fa52c78a3a3d023e9c6790fa5237632088dca57b038c0f1521b89724bfa6b2c1c31ac9476e07391daa29f19e49dd50d981fa4fba83bc08127b53ee634393c69e2304248a748b7808243623ddc05f116d172e2e587ba9bef06fc6fb49038b12240a4b0c6e312c13b5e262932a9cef038499a4e2782024b1a68fc03f1a3d355e0708d5684ff0b8413f48a9838a22a2452c0611149228e01b88a291b7162c46d4d8f896a4f52674c1cf277d32260e78e20932f23fc4cb44a3807e128a642c597275931660728ce898a718dc95e4c2983a20e7a4c9c0f52661262e2c58f10930f072c6c7456381ea158a44cc05d1131225e07c88969107036c4414975839e389a309c613277125be398937e928f012c64248e786a24d723bfc1cf0efd238e028937691bf1ae42b448db82d615fa46bc16b0afa1b4c1b8482980f601f474747c389d616fa2b3c9871232236c33b807f00f201f434388df0e26159c471898b0f8608e41fc82ad1052125a2b3c919130e237c62987150d0e159c46d84830e561c7403f807900fa15dc62c8c891852235c057899301e203cc1b383ce8f871a1c33b807900fa238c4c5896f04723b5c3e148298f96) (ReplayFast.packedGroup 6 0x58362618e70ac1712dc73856098f021d14095530381f6018c0e89302ac0f12f41ee840a98ff111c2458c7e84470a44111866ca57b16e40dc92bc8eef00e43bb560387ae10b429583fc9a63128c6988898aae703d4264849f0156007c24054d1ac061fdaa09c4ed0cf2504a8dcc23525fd41d63ac806c929f17ac75e485f82d61b4c1b646ff8dde217c37f91b90dee018c1a981508dff1bfc29b95728dff1bfc85389b48dff41d437f48cd870657fa37fc85f12aa1bdc42f899b0de61b9437f889310c21b34a5494d11262034c0688067070623344a7854b2a5216caa68c6ff11121f6449889af122e093ca68560586ee0db2b01c7e32bfd58060918e7cabff0c441ae4fb781a2008c4b1872f06f605ca42fc85f01a6034492c8f15a93a16ca48fc1d524f1217e379899b1f6e26bc18395ff24b2166437b83a300ce018c01180170296046c09b817d1302154442f8f150b7e137422e891eabff49640ea85990dca260493cc55124f13ede37789b49e2b01940318f151ab63edc07181b503c21e943ab924100da000c9305281a5021bf2afec0652bf71b443648344abf3353c3058d80a7034e0437d55f7862a0e0c1984e9b86ea3a6aafacebd051a527a75ec6871d7957ce1a486d30a9157c6312825686a31ccc1a85559814e556227dc58f09f554de2c59536aa131654a84507783a241da7dcc3751f7122de06f88b692071a144814e2788a6389a68fc0dd1a3d56de2c295b6aa9b162caa654458dbe51129d7c6f10e620d3c38641a781ea069a822c05f275d340e0db8d028957017482242cf807e0b3a254c4ab0e5212a263dc443007a01b23b6c76d086e475409d8013000631eaaf7c07b244957b60279202a807500c93854918db65242299c6dd0a654d7e36d935eabd70bfc06b55e9824649c28f9d1f324e13bce77986fca7fb026c9fe55e78cde463c31955e59a463d841308f6aabc7020404384aeabc3020c0438580ab1b172c6cd958d1b75577e2a495950a8d57768399580abb73d04aecc6d31ef9575e36586cd0231575604e84ac80430ddc0418085019a0fbc01055d3a98600cc09681672811574607780ac82b3037c0ac55c38b16570aae7c6f70a91573636886c90685572e9198754ab93188c36a55c786f607f465855c583a20e72ae1d5550b021e440e780d6ab831bd43175591ab222e62adfc03302ce44caadec3172ad953ce37b94f2ab77410c6dd8261212956e60e494eeab6f169478355b580ea052aad9c1331f9d563e116958eab630a541d34b638e261c545b148758de621d2ad7c083010a0dc280ec721035d385e70b901d052e403202bc13100ad50fea1f8290ab5b16c406b55ab83a20db284cd5ab213238d414c9020ab5756ac14a829f1c5556ae70c8297202156a61c18aa8ab4f41cc4af554d82d255324afc51d12bd569699c857ea9f70324a7d54c5a98a3efaad1c2f304ed39de0218e76ab4307340bd5087a10e36ac13290dcab3f4984acec00b10c50f9e1f38480ab37361c85f826520cd4fbe36f93eeab33095cab655979ef60e947aa559589ae109aac9c34906a556465b883831665563e57390af24dd3fc67f89137074a43a2ac6c42f1b49562e0b2857ca8fb01fc260947cab131bd483986d4ab0f06d48965563845a47ea7b6d5631a7a3db47fd5585845a09caac1c22d24dd560637b88749d071b64a658e82a0e70c64839555180ca5542abdc51d2aa9558eabd9562a0e70c6c0194501899a14026cad0c91b2a09948394357a16644e41ab8f9c9f8743c42de8fc2aaff139c2e2557da0ce40ac1308d86aaf709ac12f8d4eaaf305940f481a8aaef0d4c88e55759b12430c132906aaae726044da8551133544ee37b852106361b52876d0ed22760e947fa5571835e06b40f4817aaad3534cab4556fa7c24922ab6c6f7068955ae5ad926f15d10a9605382a49d471b7c751556997662f742a78bf2aacf07dc2eb5565a1e642fc1d28fcaaac741347b68d6a8ed301843b455618b2250e25a5c67b1695557e08881130da950d60f99434aabb07241ce5549aa9241341348d6aaab70bf456755598b2e1e12aabcdbb11463962aaac58b0af50fae28f83ea960f0c441878b06aaa712041f38548aa8f551c339554189ce55025f7c24f17dd5546068839d0681553e04d81aa932b3bbc06b809b13295536292857caa97154c57446318c6221e2995d32b0df9552613382711a9d551e26a8694aa8b093c54a55438cf62b7aaa0c3f30a9e4522a9fc6870b222532a9ec37d01360bfc168553b906a1592a9cc6f30c5540d681a8324aa6f05ac2c0553581920e7a6fac0431be954ce2c8873103ee177a568cad907ea2b42a98c6ed0e62195438544fb8e621582279c4fb09e6035aa97c55117b154b62a88ae88a77165429d523ba47617eaa95c6f30daa17be2f685eeaa530ddc0b5898b0b6253baa93c51f0bda5132892c51f2249549636d919aaa471b449e45521a3ee4ae2a8fc8010eb9547641e8530aa37046c29e5519814648e2a8bc86918a5545611c8232aa2723e48a755118caa21caa87c3f7176d543617e86470d49542e17e84ed25f55426099853aaa0f1f2c437550587ee482297dd2fb0d51540ea7e83a690f721ec35454139242504aa1dc41507d513c6278943aaa0313ac7f54a5d84622972a7fc5470a92135c2d954fd8e961feaa7dc0d50a01))))) (q (q (q (ReplayFast.packedGroup 6 0x45645d686e1182631346538039020e03941da559382522eb4b5d8149183e5b3c60950d98e4a1c9c86c80fd2982564ab67c039175a04a43708ad12d76456462681072d9e335c07383b580da1d4c11b96a7027a32f419683b506a55b3e36086c50a8e152426b9426ab271b0436386e125b60f0c9769592a2b32b440948bad0d821b1421485490a8e135cb5d814922b2304c226942719ad5b26083813cad771b8432f8cb8a2b31b848ac4ad18dc65b245ec8bad15a25b24b6796b32d925aeab67c6e32d9b08d45ec56c995a204a40fb81232d925b2e11a8a2ead9304a40fb8ad1024614ac5d696b5145d4d66374935928e92b460948203175a046c37096c906a6053c65c87250d821c8c36285490a8e115c2e68947195a12c42958ad0ad9304a410081f1040607545d68acf0dc22c043718ae90d821b142a3854909ae154c56b841f265622543ff86c10d8e0ea41c08967069104a608d812902955b1e33c82fd10f55b1611a822d150d5af635d832490ff08d443f56bb8dc21b8c5ee531d8dc2195a634c4530cbd31761e783529887591403647b181c601b2094cbad025214ac66386c10d8a307c167c4570a9104a65d686c10dc21b140948c630a92115c32f41298f6204a4b5d85bd175a1b0436285490a8e310c4a38c1f185a335c62680dd01f614040838483059d310e22b845519ad307e370865e82532eb462e931d18da310c0838d8d0f021e243a2884318d2251c60f803f030a04a2634c42908b2155c2de8c68a63b2eb436086c52d8610a4b5e8c4d1b1a1e2442185570b7a4c7466b56bd809e090c10a823f2d7a5afab61c04f0486085411f87270e46251c99d82d0ad83203441f56bf8d821b142a44c5d8d821b146318c5d047e013c12182150a925af6393872308ae225c4a382d08f632eb4392871b0b6a177cb5e87b118c6491c62e47b181f65afc989894700ea307c01a80dd030a1ec462156bd8e4a1c6c2ef85b5175a1b8402296bd2d7e251c32f8c2d01ba06143d88c4cad7f2eb421484590aae20fc11b8d8d18995af63708c6308b2197ab5dc6e3179e08d457156b9883e195ab5bc2352d6b19e4300886f0fae535c8e756b38cf2401a624c49f01ea1324281497d8d025a0a0fdc97d2d3a07ec62456b183fa1762b57c28d13115ab636086c50b62151a624c7250e36312406b56ab901a2012b54c453198d5a9e0e08d62ad4b039c63d56a38e4a1c6cb50c1f10b5a1762b4fc7250e3607c40e885d895a31b8c5688ae49de71ba47795617ad3a4e1c36086c52c2e035ab4ec6c10d8a072c2a34c498b5631224bed3870e4a1c6c2ec85df0b5a4602456c11b0e4a1c9c37086e3298222b44be53878d821b149c3569b8d821b1498b4bad8c8e194436086e10d8a193c5d68549083e5a663708912ac07011cb01438f8fe20e3ab4bc4250a955a5637a8348ad2754e4a18841f0cbd5a4634385eb0cdd5a3e146828f0481561693d9584a9730da43bf94b8ad1b043c644568b870645d41d3827928c55a261c18715233509ee371837d04f55a1eaaf8032ad0b390c9eb857aad0708e48034fc79f8e4efab3fc6d50c66483cb3f56818512478a353c68b0d4d59fe19e8254acfb0144058567b846a401ab3cc7130e855776aee8032acef136c968487b90f61802b3ac47911b556ae0e795aa9abb14741f34d49acea35746a45675acea09941309022aceb40141359058ace71ca439581aaace3084c6d4566f8a2e573ab36c6e30b0e1cba3d8c107036a1ec2b35c7290e5a0b42737c3d908da39bc1ff55d1809657427f4c0531fd128e652b8235147159a628b8f40accf1ba49b856658d0e0a341b7836b0da204546448672ac5b1c9c39281a8abef0a64245962c9ea31bac12795f68ea345d41c187509c13382481690c304be41aa704ce0904da098c8264e09a02a099c7fd4c4f8baa03fc2ec4c1d8dba21c260dcc1d189e061460d4c1d830605fc60e4dfb9bf6060c0bf8e089bf737ec0c28f50acc7030c34a5661803e01d2b2fcdd71cf206047435281885a14ac50249138c9e244a5fac22d04622bea51bd2810d51269611a8231146d244e323863f17e91fb64d288f10472244a0f3c0dd030a128c3f681e6853b0a7406b565d807601b2b2dc25b04ae0cee19d920eacb3471c6d456578216056ab2ac37b03550bee0e6836705f5594e21d843d1dc5594610d964f8c32095ab26c55d02e9592e9a08290ac930cbc09f56478f4e0792b22c7591082155ab21c03700d9590606480d50a0558fe39a963d8b1a177ab1dc31506b958e60e781729be701f403d8df2a5eb06d497a8138ac6f202c3b3563586fa1a1cab050cd8e62177a7e9c0eb21993f467e88fd2ac67086c12a563197d22f5c2a88bf4ac5f115403a5255a5c21a5276ac4331da90cce26384bb0b7d0cc6199833100ba495291dc4791c85401e80386ad2475401e80386fca6c71b9c9b1562d8c8e29c2b15c73110e558a62f684230c5d0cc6198833303824982b13c4d30901589636986cd0a8d214e2cf815b2466214ab11c47f0af558862908548ac3f1894230502f893e40bab0ec7310e15458625f84b9098e4582b0dc37706da1b1cb0cc6851c29585e6b984cb0a85490e0e3808301fe490ab0ac1c702e5584e1ec8049002948b60e4922cac23064c0ba47118e22141aae5c039021205fc071815b2b9601b2b07c1c31ac5) (ReplayFast.packedGroup 6 0x37246ee8101099e4bb2992c0f9264a372abb3c4b507b211b2bb2c4b7105e492c738440981f65cec6e081b500ea373c00e83d704ae180c204813eaec71154b30919eaec31a646ea575f8d3637229a2c6a11ba900460e0805d065e003492781410f5a0044128400d801600349a2575dae7e3752b2ec0f919ce04046ea82611b8a5974bac8256aeb7487c961565d81f2339c1308dc52eb63744b2e8256aeb703f46e080f919ce04046ea80d90ed9597606c80f919ce04046ea80fd1b8200c40da805b0196109c2148dd72cba16f43a987590eae08dc3d3974b027e4f046e6832d074654d2baccc17096e12e46e88efd1bb15d5e0e18dbcac93305c01681152c921b54ac086f304b15926016861f2e6209629ecc0631b7a06d4baa8dcf2b3e116422a8ddb1ba2152c133922b1b92204c84693d8ab3f373c07d8075262646946e18dd104be48ac6e58dc910260d1c9ecd1d52c9237328d2c04f1b86097c6e48dbd1b9603e40a48dc1036a098c6ed820b00be373c00f8e6b1bba0b9c8d28dd5068e05746e68603065e4f6412851a59b7a06d46eb80eb234a10fc2de84bb1ba6134481386f32bde36fcacf84ef090637846ae8546ab3f20bc41592412b3d469625a807f01d6115c03a8dcf251e007c7358ddd21be371402f82e71bae36f42de843f036a469286fc4570c3a437c21357558032021c06287f51ba6376c03a84591baa115c76a8dd0aea7018c07c80d6aea30d54ba7c17d02e55d2e03e82e1249d4bce16c82df1b924bcc6e356dd8d42376a76ad73901d612d49478dd71daa5b74417565185ae0b6416e8dc71b8a59446ee573d8d3a3722b80c21b04260b2c6ea84b700c20a4cb9e8dc101d65d2c1bc82d30e5206bcb80974d8766372ab80c21b1b8e01f410e8209005a37341b5973705c205cc3b597011b7d5d2e10d8213263e0b2aba4c4bb1bb95d1e6e1826d1b915cae261972b1bb15d1634e8dd4ae874a24ba0c3c31b955cfe3508dc8ae7b372c07b91a8ae7705246e557398866375ab9bc1c11b793bae7758074ae6b09a41378dc52432370ab99d6332e630ce46e550cb865a371c8658dbeae5f491c34d8ddaae5b099c12f82651bb6370c673869d248e3752b95c4bd096e374c6ea808726055ca60da8dbcae4f370408181b720fa3732b92c26b1b855c8e1d28dccae4310ec6eb571f8d3a3772b8ec35525494aee6438dcea457182c1eb84c50825185691b92bb2455183e30a860ea15f0df404d81ae95cf2b9c85794b49a5b5c746968d9aae3b10ac2188db0ae371a0433f8a74ae332e342a88b80ae2f08c4750c22d15f93a367468ea1052a3aaa5b7cb9716de0e0c5985715965e2e541c18b6cae27299c528838314b53bf629f8541241d3be677c85b71df945e68bc8b2eae232e145c8855117315c3e549970d9512154454051e381c607826f4c37523c5378e6f18299052a37a26f1cde3052e3c0ab85cb831402048c566558b8b16562ab84c597094d5c1eb838ed109163752b83c491090a374ab82c10702815c0e3c09701a4ae09fab7fc1b5027d4aa606d92a8adfb014409b56fb9a5e20b2b7cc12919bd5bde9a6933f05a55bd6370835319715bbe89684ab2ddb004c2054d899a7a40b483582611b1134f6b76826904c634f2b76cffb04de353a8f1d1e3039a0daab75c1f10bad55d60f885d8aa935524aba456d839e15b40bb4e9f8daa0d8c3394d0b844e3ee267ec5b31366035a67dccfd19f6342c1328e9e9ff304540b94cfbadda099c67d4d499a925bbc7fc96eb1a925bbc7fc8d3aade7095c1a456f1963a2d6c1c18b84addf3524136826f04c63532b75c2671a6d2d2638a8b48a8bf048ca2f91c8add30774905544d8a2e51323fac64f0fe95b9627585c4acbf048c8e44d159a2a597ab0ec67711dd230e36c94ae8feb230c3fa55a5810e021404189b30b061ca436786729367033c066808701065692461d6e5019a03140138085005218d4b7488a110e61c7c39087332c3a5bbc10390db073a137c1a796eb04ae26cc31d88c2addf1bbc29b870b0e1e1c7c39096eb29815ba606786ed2dca03340438029010618d4385870f2dd21c7c1a7933904aa46fc31556ed84d209c474b56eb8102009c00c8083026e05140d556e98dda033c04380850e161c747de56e785320a5c74556e58c6a58ac3fa56e38d0e23ba8ccc68923315b8633e928c9ff309a4138826f1ff15b7e38a81dd295d5b769259606adb70c5cad753eb810a020c18b91e292931f3ca3a49438d9a4faa461c0810106069449688c312862522b0ec0cf019a021c04186ef2c3a1c2c38f95a491a7033c043808511a55b660c081e2adaf021404192f786e60dba452c8a525ee37dab6ac031005e0c82b1cc02f0a46390cb1c857aada70dd415a8371039a035ab3dc64b2cf511c634495eb09e611c48e056d1851a0dd47dc96cf85a603cc055569d8db218f443e5593a69a184c33755078e4a1c6c2ef54238cf2508a568cc1315a2335a86cc681055e541c2ff4f1d8886331a5d6c4730cd9002636387270e46021404095af05a20022568c437199d0ed636387270052021400c80812b5e3c740044129a70e2eb408d86c10d8a564c094814f059e32e2094d59315a204a408d86c10d8a0ed4b4e854908364362b5cc41b0a910ed61da959322b31b0437086c52d721522626c0e701ca327a1dac1290292)) (q (ReplayFast.packedGroup 6 0x18c0358c171a26375490d83bf1dae376c30886170c36377417395ef002236fc6e691a501060d94ac483a0a47f5d4c6e4521b9a26375425d8ddd1cd6376c76bc26304ce370c99d8dc89a27135c031806b01f60d446ee8e6b2eda376a1a8d73b27b23702035c06b06a237546eb843f1b9d09362218dce80d7375c0358dc506a2375412684b91bb207446e68dbd065e072c6e081cf228e0efc2de8ed725e909361a88dd5036209346e681cd03a236f48a38dd91bae49843c487f3243509361a88dd5077e09346898dbc9daf03241d183a506123722689c06b1b8a0d446ea83bf18330b940084b9ba49e1d5c63d47afa49e1d5c1f1cc7b1b9d0efe07380eb264d093630183bf1ba20d446ea806b1b8a0934673973b1b820f8c22b8ddb1b9e375c30385bd1bba1dbc1df8dd106a237540358dc500be06c43d78b9b261e218c42b882b09de120c2e9855d0b62167c6ec4b9b80d65dfc6e247af86a237546e9970707b25bec27743e3ae7637041df8dd106a237540358dc501aa109c81383e31ba612a403f928f1b7a41146e681cd03a236fc2c18dd90abe2e6a126c7af00d609346e247af9b9e0d446ea806b1b8a017c0d88c7b0ea6093c11b8863001604e46de476f80fa01fc6e386691ba519762158e32877f36f46eb83511baa12dc0358dc5077e3704b9d81c70392339c6df8dcd01ce229a1dfc3511baa10cc25b806b1b8a017c0d88c1901d616f41df87892482205c41988430816104476b84ef0ab6003c33d924f05b25a721a8c06b1b8a03249908ce72e7637041a88ddb04c6370c989865d1b7a204c8ea83bf80d63714b7f83bf2ee119761a88ddb2642339c0358dc5085211546e88dcf0c12103a1a8d32119ce5cec6e0806b1b8a305c32e8dc905b203a41a8465d88b2035406483051bd6141c3b7964086a34c84673845900d637143d78dd90cba5e0c03d800b1b7e07346de8dcd27ca0cbc1a847af9b7a073c6df81d11b9a01ac6e2832f247e0d463d783508cbb130cbc48dd086a301ac6e2932119ce491c6e1820b08b2094412f86031b9637246898deb06a21972bc1c06b1b8a017c0d8930f23aa36f49908ce72e7637040358dc527ca451c0e690451b994f960d89260a6434c846e681c9039a37046de914727ca475409d53e5af06376c9908dcd03a237646de81cd228e07246e080e327ca5e2c6e897891b7e01ec0358dc500be06c41308dc32f0e4c3abc4c4c7097e3774bc48dd2af0f01ac6e282df05b25e1abc5d3211b9a07346df807b0392370407181d11bb236f40358dc5098609949128dc905be371c13097851b854f962148dcf007a4f946aa5321a64236f2bc4c3e11cd54c860358dc5065e06c409f806b1b8a0cbc17281b10f0e1fc41328dc9264237aabc3cdc71b925e1615882f6af0701ac1348dc4a58b4b146e7577f85be5df63348dc6aee30cbc6e6575981d20394993cdc12e76339a1dfc1b1039a0efc6de473bae623732204c61d04ad0efe8a3926080d736f41df840900d50efe12a8031003a096c064806b00ea0efc86f862508aa376cbb08ddc877f095400e80c900d601d4214973b1b8258cc6e3807d0426370c12d86030362374499386191bb609b46e58dc9077e375407584b708225bbc40982e123aa373493081cd228d0efe12a9633042637ac90b83bf0e754c9e6e88255003a032403580752c66371c03e821f04b606c46ee84c505c64f24214973b1b8211646ea80eb2ddd102699386032eb2186430e8ddd1ba213146e7832d2e763704bb88dd508b21022bb8c4c507ae03ac215977d081a373440981cd03a247548a3896d1bb15d661298ddb264a37241368dc32697013c121532781924cfc12b825b1b860074018832d00ea4d2c6ed826d1b964c9c6e45733898a37729a5d73b1b82437c22c8dd71b9e37446ea96ff23ae582a035c1b119ce01ac99f8257269a096c6e1977f1b8e0cb41358ddd00fa0b8c6e48dbd1b964d2c19c8deb2ee237546e0975901ce071c8a3814080d701ac6de52bb81c64aea8d4c3051b9101ae8d48ddb0c32377430e8dd1098a339c0358ce7019209541098dc304d63724184934b99ce372c1358dc907860eccbb88dc080d737446ee860303620cb409f8789102e1044209806b001e004c0a082e905c65ccc6e651a999ce032413782711b86372c6e49219067236f49a591a91b815dfe6e1826f04d6376cbbf8dc8af031e2440b8410aeeb58342d0885710255dc69a58ddb19ce038cbba832d04b6180c30e86192ee23742bbad34b1bb6339c0718dcd182e5dd46e1826b1b925dfc6ee82e92efa374430e8257269a371c77e807d1bb2131c3a0577f819218641828309269a0de439d577d83620ba4262977b89561d0403e9777801e371c209860326995dd69a58ddb19ce038c730933f1ba2180c30c97719bba131495d534b99ce038c6e681b1269637741378dc324325df41968dd12ef637640e791472eed56761388ce6a697339c07197751b7e073c6ec84c72ee206c402d826f1b8648641968dcf258a4d2cace8752aefb189499f577b81c606c4064843d09861da416d82e11b92371cbbcc2b106095dd60858ce72eea06c46739219065a5dde9a58dceaee3339c17182e905ba371c6e68dc92ee25dd61378dc2aee70cb412a5771a4320e5c960576f80ce5db63fa80d6ae675ccc6e3576ba64a58cabb4c2db05d2) (q (ReplayFast.packedGroup 6 0x3702962cd131bb61864ba180051ba2377490fc4c51b7a01ec0dd8df7820a02e40a04d13800a3744011802700d6344c25984b71bee035a689c00502aa18d468995811b7a06ec03d805d01724c3c8ea9743246d344eaeb95230c521b3c08c463d84ca3722002cdbd000a344c6e28dcb065e3734196806b0c7a3724846c3b3073d18f631e907584ca339a689d743000918f631e841f005e006c6898075019647642908546933309546e2463d9b7a041401796fb084e18f46ea845519ce266405f80bb24c2487c9624999805e5bec213863d1baa11546738dbd0046009c03589991bb2070c83a80d901ad266631e8dd52df600146de8023004e01ac4cc8dc9211a04046e692ed065e37124ccc02f2df6109c31e8dd508aa339c2298ddb1b7a01acbac9075036a3704929976e8c7b5bec6de8023004e18f46ec8999036a07046e08dcd25b6372434e93209333266467383bf1b7a041493089b1a3aa1d641f14999805e5bec6eb8427085236f4082973b08ae37046ed8dcf036a16f434c92611bba1e24acf88330fe63724b4e96608c7b0efc26e802f2df6109c2908dbd017204142cc81c3097241d4673973b08ae37046ed8dd70a8e175c89685b90dde26c431e8998a0eb00bcb7d8427085236f405c810524c244b48ea800120e95bee6de80b9020a12cc26b84d1099637646e98dd5038601fc1df912c800b36f405c8105000a12cc26b84d1099637646e98dd5038601fc1df8140800b006cb7d80051baa5d24a208ce6ae935d246e4802f2df6109c1328dc50c3a09c46ed5749800a3754013806b111d001601796fb084e180c05c83bf2e9237646eb8d1319ce5d6cbb6844d1b921e1c8ea974f048e1d646e2806d000a0942badd76d23aa1d64bad5749877e00bcb7d84270c0614846de80b9020a305c0e184b9028201ec0068dbf1b8a045497956fbaeda47543ac96fb19ce5d246e2974f1b925d649628dd52eb75d641f152c588a64b146ed574f805a01acba7975aae935bec673976d23aa1d6413297711b9202ecbad56fbaeda1e2441984292e7611546e08dd51b9e375c2de96612df63724bad959f2e915dc61348ddb08a60f8c6ea576d9b7a041409e575b9b7a02e4082802f0046009c0358c1701ae223cba980d901fa37546738dc1036a04e40a091d500f600043ac8dbf00da045408b8429089e186c6ed574fae5257c46ee5743805a5dcaae4c32d04b1502618d9408ab3b01ac13382691b925d4c67355818046009c03580d9077e4cb606b84cf1ba94bce31086270da937de6ea810101f656746e44821805a095a05cc0b910421cec18d8c1705d20b846ee8dc70cce5602410d32d0171187e30f95c88173371416f8dc705ca373405c8367005e009c011801b0f2b530ca0440b99b8a0b646e4806b004e02e41728dcd0046035c16f8dc705ce37740168c170522199c17f913b073102e60118dc525e6375416c8dc905ca37341738ddd0172041403584db1bb21e541d0922d073a0cb46e083a30b764bd46de479585ce377426a8dd309b6376401192f31baa0b7c6e382e51b9a04141aa83671b7e157c6fb87951042363c6e752f385ce377403584cf25e531ee03384290b6e0efc0df81b9038a36fc6e08dcd010631ec3ad88332cc2134496d8dc9083e134434e86951bb95cde02d85b709720efc431882b238a598424185d30aba4c525cdcc171dfa376410f8ddd0436371c171807d09760efc0189737084e115c6e78ce700b636f40e18b9aae6f134433a5729897613142608dd51ba2374c043888e910f0704443975b049b0efc126806c910f070402e83bf0002001c001803b0272370c3c49241267e205c30188871ba218946ee92a589760ba4927434780be371c03e875310c60bdeb9b8dcc83c31d541a384531b9a37446e782e507ae5e146e382110f760414bc28dc7068e37343ac87a70ea61ee40358deb05ee46ac1d182931b824a9413f81b706aa36fcba781e0ae4716ec0dc8dd1096e5dd46eb565d810e01ac2699753010e134cb918ddd1ba2373c0358ce72e52180c3058dc5267e4bb46e1934d1b8e59746de5729896e0efc64357239ba25c8c6e75727ae863702b91c06b09a65d4c67384b7077e0f443018c86adf71fcc40b8dcf2d3a582c6e8569d885216f41df969d1bb212e40dc93e589de120c9f285d2ad3b5b74b8f84290b7a07541df84dd00ce0bac22b8ce70206373c63d87590eb61e9c4199661010e5c9c83e972303c959861df84dd1ba65c1c25a84eeab3f1364035975300321fd444b8ddaa7cb15742cf53d981f24aca923d73b1b821164080806b00c65d549358ddd27b23714b9d8dc125b237640dc9246a7b3040422c931f1dd60d2c6e553cdae9a4a22993c2e305010d3630193271b8a096c1848657069a372a993c6030c164c861e88ddca5b303ec266928fae763704031806b2eaa035a923d59f1b7948fe96c8dd29daf12ac2054d139a26007c76b8ddb1fae256600f88971b925944b9d8dc101d20f846e9807f1b9e37542549707096a375c2de843f09de2564415972910c53b5e68983e11ba6373c1ea8ed71baa5c1c25a8dd508820efcb9d8dc11bae16f4277882f10124f346e1933b2e7d3b5e68980fb2cc1344e26b95951a263714312861d1bba376c34c8ed71ba9486e03582dd247d3b5e6ed87f500d603ec9764d1389ae36f429f95950c06) (ReplayFast.packedGroup 6 0x4c9a209c41309963754255c3510f29104e1a88ddb2ebe0d446ed87f500d65d4a1c5c38b02e50d461a888a51bba104c6e8845712b239aa209c4131b9259446de83511baa5cec6e083bf1bae003e25b81b5086612ac00796ee914b104c6e483512e8912ae21988a488275cec6e097550956104c6ee44ab86a23754b9d8dc100d6567c4538dd11daa374a209cdcf01f25cec6e09755095601d400f84131ba2437c49e441386a237546eb843f09760efcb9d8dc11b7a06d42038ed507ae3b5c209854a8957373c1a88dd52e76370422b8dd12e463b546ec965d1ba5104e6e984d324350d461a892471b910d46209863503c2377422c80fb00ea007c86f835088275944bac863503c237746de973b1b824b646ec84c7036a37447eb801d0956373c91583d71b8a104c30195c92ef524f68d28dc4914f1354ba948a5836a3b5a443c4b708564daa410cddd09aa374c26d8dd92e720f7403f8061077e12cc10d8dc705ae5d5c91847698ed213646ee876f0f2b1a646ed476f973610223b4c76900d6259a05ccc1701710e2e1aa838a8ed3096c0808dd50ecb372c19683391b7a221c6e6435186a237120f0cddb03c237243b4876502951da67eb8459003e39ac96c854a8ecb133c035973b01fe339c1328dc50e7718644b341e19bb6133c60b81010c3e078431ec5030822372c0808deb078a1a2418241e18c3237149238ce70852373c01e8dcb2356370407187b103c2188e1308dc28c3f133c34a44118a06163c28341179b7a1fd4bac8dc9077e3754035888f1ba210f405d80b70c3e045c20880650c12371230fc81323aa04fc196973489375d046e0411780d603641df8dd50fea5d646e4926b1bba223c06b8dd10992045c1ee8dd2867f1a1c16a4117887a4382008c10124d50036673800d002237240338dd1097a374c0328dc51b96031c2598c1704c2370c182893d05821d948d1849b0a09003608b806b260a003208bc0050052006401580870fea374c6ed84bd1ba2185c2298e6c802301941328dc4801b37046738dc9017602fc25982651b8a00346e683a5022e0cb400885b525ea079434a80030f4a189430c87571ba2594c3d84011865a37041d28ce7017e12cc0358c170b6600446df92c30f0e1fc499e8dc70cce257c19b8dca822f339c90c97248023305c08b400d9b82339c1328dc5182e0044006811799d2374c25e8dd10c4a02e677e8256801b01ac8a38dbf001a0d54b9883a0802312cc03584f307a218943118dd1097a374c6ae8548801b02fc9f0855d26ea04ea002c06b004e008c01780051ba21e546df800d0966130c25e84b71bb2374c6ea8577090213cc674400d8022377408b8dc5001a3764011802701723704b9d96770c7a339a05cc0111bba1dbc0068dd9067e36f405c81052b0d00460068dd9067e1e546df80051ba236f405c81050046009c035861f1b924c8c6ea80111b8206d43b68ce72ea6134c6e9807f225900460068dd90c3e37246de81171b8a0cfc05c80051ba2182c008461f822e5cb46e24117801a37643ca8dbf022e04546de80b9020a00b460b833f0e76377430f876f04b20cb40a081c12c92373239dc769000a37446de8105005a229467384371042180c208881323aa09541968d4b0e7522960168255264a5cf23b4c00d1bb20cfc6de8023004e01ac6ea8d73099a370406b81b501f6339c0028dd101725c843b4433f8046009c03580d9077e035c2668dd4801b00b40068dc52ee600346e288a51b7a070c0028dd10f2a36fc08b8115017204140168c1712da1e2440b88a7028201f403f800f1b8e374c209860304b219ac19f86d4914f00b468948a5801a371401688a5114e344e6b2860304ad229e6e688a7000a37440828dbd114a25b43c48817001a37140e187951b7e045405c802d0282003c20986031efa0962453c0051ba204146de88a512da1e2440b9241001a37140e1805d0172229c0a0974b2eed229e3ca8dbf022e305cb2d86031ac922960068dc5065a00142cc87951b7e045c01690f704b100366de800d065e229c6e6400d800a37444528ddd0c1636f40e180b9020a35940068140914f229c6e4806b065a42346e5401180224f346e648a59b7a070c05c81052b022292453cdbd038602e408297592e5a3774452c76f22591e564538dcd114a37246898dc5000a37443ca972b20e91e564538dcd004e008c0358155005e006c6fb832d0f2a0e826fbc07b1b7a06ec4528dc92eb237da453c8a5114e3722452c8a51bba36f403d80051ba202e4011802700d6560490f80d70202375425b9224a43f22946ee8dbd037601ec0028dd100ba02e425984d5099e1dcc6e98dd5102e0f74b9c840a914f5d646898dc51b7a229c0028dd10046009c03584b3096e035c6ea80fb20e922960028dd11a2637143058dbd020a008c013806b258a487c06c83bf2eb2359406b8dd51b920cbc26684c91b9a372c6ec8dd307664dbc452521f9a26371490f972d1b91487e6de8d131b8a487c6e5832f1b9a4b14035908ca43f001490f8dd0a58b00146e884c51a2637143058dbd037601ec05c8105065a05046b2c0051ba236f40828023004e01ac06c83bf01ae375426684c91bb235946e94d1382aa344c016940904b1344e0168d132e620952689c1552bae00b46898ddb258a0efcbac8dd51b9209549238deb06360d0c67383c301c6)))) (q (q (ReplayFast.packedGroup 6 0x1d9400540058002030409c4001801a37241a88ce704ca37140068dc900020d4467380052e490036000800d1ba2045c06580c500d60404b948dd51bba02e46e2959d2202376a05cc00d1ba212e425d8dd91bba189405c400d9b7a045c1a884b7098a130c6ea92531bba00346ec400584260d446738257000a37241388ddb1cc21864b998dd0800b045c03581012e5237546ee84b70c4a3742000c001000a371409cd7311b7a045c06c835119ce096c90c8dc304d609bc6e48ddb020203f430e8dd51b821db46e84005800236f408b80d906a2339c02d82651b92372c08080fd076637546e081b50272218c3a98004827336f408b80fd1b8206d403e807b21960d1a002c1e1022d00066de811701b20d44673805b1b9a07040028dc9020237540008dc5065e0d32000c0051b9200046e6800b86a2339c90c8dc30076045c6de81011baa070406c805b2c66371cba5875704990016000835119ce09ac13280051b86084c6e2400586a2339c1328998800337341df8dc51b9e0f8c0058001065a36f40e0811701b20d4467380051b9204046ea8443268e01b2002c3e300f636fc03e8dc700160cb46de81c1022e0d44673800500d60b8c9298dc1074a04e494d878702fa1fc41c542e386a2339c1388ddb05c64d321f1c32d1b7a070408b80d906a2339c02d8863249e1e8492083e31b7a070408b80d906a2339c02d800500d6375492981011b82372491b83a51a0636fcba891e287c70d443b28ce6877f0cb46de8dcd0382045c06c835119ce016c1328dc9020237541a6c7af068f045c0808dd51b7a03641a88ce7001626c409c42f785620c0a11ec5bb0b41078606c835107c6339a08bc11703c237141a8907483c3019408b975906a2339c02d806b047a37549228dd300fe0bdc6e884bd07ba09c413581e11b86372c6ee933f255a0b743018dcd1b7a07043a342f7847a3754032806b0996035c01587f51bb61874229815c847b045c175823d2e7e376a11ec117047a0b8e30c971e847b08f46e8811705d601acb9e82571042259a11ec61d0ede187403584d912cd045e1a88ce71b92045c6ed834705c6375411e8dc50c3a1da211ec2e31baa37241a3806700d6104c11e84b5247d08f617b8413081a371c16f807d06a2339c6e582e31baa0efc6e4834700ce0d3402d806b249e1eb46ef832d0612035c11e83b32dad0bde6e58dc925660bda209c40d1b8e084416f835119ce0b8c6ea83bf1b920d1c02d84b309ae13646ec8ddd2eae01f43b892b70f2910361a88ce704c22292171cdc90612045c6ed83470996114c0f08ddd00d6019c96a8dc705c610447138483069a10d424e8dd31b9e13041ec846d103e21643484347869a045c60b8dd109360d1c0f08ddd061218f46e783d706a2339c6e7803d0852131420688170eb610ba1a3c49b1ba20d340358dd5068e374c2f68dc7010a4bb46e286231b7a0d44673841323b60b942554413836a070420945ed9ba20d346ea83090c2637142f68dbc8c2709e41a3849b022e376c03586130e7619d21a3cdd5068e0c22311c06b1fee4b521a3c49b00d6021c9768dc51ba20d341a38ddd1b7a5df42f6c4b706a2339c1df805b1b960ecc6e682f7065e5d2c3d68dde868f12dc1a88ce7086e0efc1a6805b05ce09846e18dcb07860ecc6e08dcd036e5de46e383472e96492c408840c8937126c6e844abae9a373224dc34d09665c9c1a892bb19cd10d660b83c51b95104e2098dcc869b0c241a68304885f1ec424d434d885e371408b835119ce016c03584351baa0efc255834d1ba2019c6e7803d0bda371c03e82df0422188c6ec84d701ae020c0438dbf1ba612d41ec929d1b79188e6e78dd708520d446738c7b2e6d17b6033806b08364b521a6c117085e371421a8dd50526376c1a88ce7096e0d342f68dc70562188a2f6cdd9077e0d44673805b00fa0b7c108974d1b9a071493244ab822e180c32c8dda886b180c6ed806b03c237743058dd10996223c229802b084d10be301830506120de434396f6822f045c301842e822f1fd41a88ce700d609a42178dc525da12cc08b8dcf089210d46438dd0886b373c26884cb083a12a4b838b9e885f0d44673826904de371499f8dc288270ee46e04351885e180c2f68351086a37221a8c5ed082637741a88ddb0fea018c035932d06a25b72217c3511bb612ac2178dd106a2376c40a8dc50c12104c6ee87f500c601ac21a8dc90d424cb221ac42f1ba2104c6ee83511bb61fd4b9d8dc100c601ac00888a70612375406b8dd307460efc25b843509b60f746ec840d037216ecb238812902b10bc6e884131bba0d446ed87f500c601ac12b85ed01ae133c6ea97010d4246a22f6c3511bb612ae07c80fb2eb910be1a88ddb08263774acf8dc9085e03ec9a2442f8826377426c928e88270d446ed84130c0618146e8976101f65d8a209c3511bb617b46e2841304c6370a209c4ab1baa104c6e884c506a2376c6e7842f07ae103440a82470bda371449e972f1b92372c6de832f27b2373249ec0fb06a2376c6ef826704c6371c452cdc92ef2370a2f6c5ed269a4cfc45245ed88260d446ed868b0fea018c002862d127a013c10980330bda4f2249ec68b06a2104c3168ddb114a5dacbaf48a586a2376c2558dd51b86104c6e884c51b9e10bc1eb840d101e495c07d8dc72e8e08343cac3050526) (q (ReplayFast.packedGroup 6 0x4aaa76bc3f90aa23f1a76ad40b0e013b3e0ee8ece9d6f0bf47674e6d826a14e2730d34d06d538b633d94c8885f1cd42c8837b213a10ba713d28b0df938762c891f49c2f1644b584e118aa64b72702c6891ded380e33e87428827104c8ab4df78caa46f26f8d49726d90aa633e82a89bcf313c28185d49bcb048c0c34de3a6aa222a6eec5fb11f236926edcbe702ae28d26ecc475095d375e26785069bab0c5c08a96149ba71bcc2a44dd1970a048c5014dcf8cf227f26e6d5c308fa035c6e5c5b12b1537260469187055d371e37086ef1aba1b526e2c6950cd9370e03e926499cf339c6f18de69b833f0c8794dbf851e08926d2c311065135ce11a9483229d359617e92f89a53178c3b24c078dba3ce25c1cc0717062a0454788e7060618d46948a469abf0e4c18b8f7c9a7f1ba469cc6d924fd34de0ee92fa9a573fac43885bd295934a611a894b047e319a4a5c2350cf21b744018743239e216c8f8852b1296453a63dc87927e5301e6038b8298b308d44ad4c0785fa301a60bc51d1ebd301e4738a66970716d4b87498180860ff4b1b809092b71b7c401871910b61f5c4ad49718d0208e443387cf12b75af42fd48f3868e1b3c91d46639706183e1a7937e8bbb21cc1a945759d2a3eb470d8f0b207240fc2438d30850b3fec812832f1e0904362ba871b0e460a1469f81d11abe3594086837b0106136c2ee860f19d23ef42568e51020248d2307c4f32a0d17762ba86c70e361c8c14281d11abe3594086837b035e020c26d85dd19d249a47de816b1ca248d41d995eb231e55b22eec6c10e461b1408781d109b616940bd83671ae63ef22bac2851a7e07446af8d65021a0dec0d7811b02aa1a2c2cc8575074205ac1b293e10e6a0f444d886f30cee1a142ee86d5289a142c2ef84dd09fa183c5d78bd91782198c5f2460f8236239c41a860f0d4621e442385650955183e5f38bb3178a183c5ee48358c8a190c5d9466387e654ea307c56507ea20d22bac1d11abe3594086837b035e043c1c995a1050a34fc04186f70aea0f442ee895f067a58a409895a68aeb07446af8d65021a0dec0d7810f072656842bb8975050a34fc04183d10bba185c3078319026252ea142c1d11abe359408682850cc649a42ba816b07421bdc1e8899b0c6a0dec0d7868b02664c5c4ad89a928262602331d38703a2357c6b2810d0e6a3edc14286870cc619dc31a89b511e6245cb4189a88cc7031c1bd8d5f09b64214853873107a254c434285030bbd0a161e884db00ce01943799662821b357c0e8839d06ee35940b593e109b634e49c383d10c0630a406385b506ce0d54196817d061204348d18fbd09623692086c06500c6005c01286630d0e09140868285182e301c63d897111e5301e06e80db1a510a1662c8d36821b0a1462c8c071bbe0b7c108810c980f380c6038de498b3316470e8e1104c233b2142cc17050a037462c80db1a5534e61e88d5f03a235940418c29073a05ac0b38377035e4f8469f8dbf062e1c8c8928dc09a6f38146038de698f7403469c901118fe402a142c2851a6e0d6463d82971c2e426463f90189a6f34dc7fe8fff18fe400a142c299041a023c9488284980f06d4603813e9b831c8c38e8131275e00cc2f795890bbe094c29f84fd0cbe57026dfc1d11abe35941ce816b27c230a426d8367010617ac3398da509e612c26dec1b503c5369637b83e71ae737842a44d65835659549d54d5f8b1616449f04d3f83a2136c83e92d501060fbcb2a893f0b1649a2693c3112069349630c825a8c7318e4373925a9a2705cc0bc81cf0af5339e0448de31e020a7c78b4c7b81124ef46af4c17806e01040218d3e973703c405749b18e6a258a4ccc0f7124925b626185b908165b042ab49678ba624f422e49599be23d8c14c8f56927b13242404921888e4af493187b08eef04243bb48e9835601440d4478384221e0c13f48a7818a033410348a58e861acc2fc4511822650da11dc5ab0bae132c2a541d98a9e1b7c27683f70cf219144909413239a4da48ae8feb10ba0ccc115823b0a1e14440ef81d905e248ba42ccf53241520860878174903f0144a2e4815821e071c0ba481180a202aa3e8c5a92b151ebe34293b28bfb08d42fe832a8f5b17cc1a347958f2a1eb469582611f5d1eb6135825f1a4d1e567d28d2504ca3e823b7c687051a0dd4169476d8dbe466a3b4c31728211d961fc92828e8f1acc8c6473b8e3e12c231ec37d0351188e11a9513064917f647c85fc8c27147c21185488bdb1c8439696a089830154027814e89572bbc5f2849d8cf259ea24dd5030d49125e043806528dd0a5604384d32599045e08b8e371c360a54716443589ee46ea1e6c373079910be39a837b1ecd104e69684431b491036344850287c71a0c24b42ad8d06023415642a7854e49d419243bf8fa252c21c5c10b25c90d463439691059a1a2c474434d8d0e0a34339434788f21e3217bc0f501510b8e38982a58dba464a137c6890549093625c81c510c50786087961082730dec1e74117822e426c14c9022822f0a7c14b901281831c7c80e40b981d63ada006c08106ee0032035c0f3056a0c12006c0a32b7d002e23980058d0a345a000c00106a2339c0028dc505b20b9416f82611b9237346e38dc31b960ecc17b40058002030408b80c506a2339c03580051b9a0b6cbb48dc91baa) (ReplayFast.packedGroup 6 0x6ec08d81550b6a3a4c7068d1503c603a471a82b3057a38ac1068e189d27046c0a5837d0e4236ae3d58561128d35a60ed8ee926ce49048ea87a51b563a4c0a38cf705720b1c6b4820d1a8d3a4e00082b9058e3a9c1068e929b573acc77481bb0216017403d8dab028e3a1c76980e903c536ae1be8cf72ae60b1c6d58d472c26366a769c07b02aa0df468a9573058e3b4c74996131d913ace79a814700020b0c7594f3599ee0b0c6bb4c5f8b9a16d40ed837505263cd462f81810366368c27087a5007e00dc92093671dd3399c0a38d1a98bf2d8c2e6859918bd34d67748a0298bf3bec9b3878123aa48cc3af87450eb2317c0a38d3511063ffc2418fdb091610c47f385d31fc5317e77d81bb0216317c04481551a2a3a1c0ad8f11007e3f6c28680970926122c8ca4f359e624d9c92087a51b463f2a741c517206a18446e94b07890e2c1a602cf551de23e4c7bd947d1f3d2c1e25a8514830f061c3cd879723e247dc9a748c19ede4eda42ec123294e37920edc7210e5a076cadb85a5078217542ec92592485076e396851d0a6a076a13ed5a91579076e1bc837506fa301446081db0dca1bcc37b827d15ee28a45b48bd5160e1c54b2f427da44a4fbc13e871523b62af213ec27d14062b3c79a8b8484fb09f44ec9477142d09f60ee8e8326921544b7841db91820de41ba837d180a147439681db0afa1664824922527de147442e8af713b22b3c55e8ae903ba1c5413e485d90ba28a45b4919317a921768ed87151fc221c442e888b1e6a2e145ad94a92dbe2394ab48d6117b61b9c13686fc9fc327cc50b87150aa251dc47293350d5e480c9b441db86fa0dd491893d71182076c55e8b691f9e476a0edd2350db20dd41be92310b6205cc082857727ae16640aa88c106f2301438a889b24ba3fe45678ea32bfe0b844ab8b9114061b6444e879d10e221747e78b852e2237446f28fe11cce16fc76981b703b646927fccc05246a1b641ba837d0e2a21c442e923127ae16647fc8af713b252a42a88fcf15d1480e2fa91329ff31c54602837506fa48d447282270db2226c92e81552bfe0e047518279062248c42d88ff927ae14742a48fcf240628a47748a170aa2486ca4d52038db222743ce837d2cbe480c0c488c3011248fe17582caa46b0df41ba923127ae05544608379180a28d45f98b0117322dc40ee86df0e2a22743ce8fcf1bca2f72918c51d0a8d489651a8b0116e22f748c9c7152325488e06e8092a28f0e0cb1d51258dbe048ca0f89f09dd30e0c4f248c1918234a63778ceb8a3a16942a348c186ea0df46758c0506f234a455e837906ea0df46028ceb1a521cb426f8b5b1a522d0c390872d1a5227cc28e88c10c1e3ba2460c123294e1adc5a88b69064e07749dc87d51f6e06340aa8861092223042be4ee982461b7c38c889d2cbe1f5c41d830f28be2c541fc94489a531c8439684df1dd2276424cc71509322ba436e8af709cf0bf4b6f449995822b1c56186dd1006216c24c8abf2a2221cc5648acb0c6a34a224ccc1d10ba1b741f984e70a9e14cc2e2818509313ba626f87150c1e3ba4b6588e49dd30c4436f87152cbe1c648e487ff1ba2480cb7883a899d71c84439837506fa3ba4675872d08ea1bbc28e8727228e16c491d8ff92249451e28e9146a327048c9c84ee98dde1c847748872980b1c848c9860f244616941be949d0cf630149128bc49dd3147423c92350a913016393837906ea0df48c992230b6248c428e8c052476261c37b93d71ff2052c7748548980b1c9c1ba837d2326488c2d892310dee147439695e10e5648ec23c8ff902e6301401680230572027c338907d2de548d6396872b08a6129a918c51d0bd648ec7fc895ea44b489456f522fa2662bf2915caf728d22f52912cbbd141e51ac5db4ecf85fa13b47675223a58e464a90fcaf113a60774564521b8e4e4bcc1a4520397aa077450b51f5824628a28f1d1f31bc9476e4f98b5b28d62dc28a3d1470af53ade2768eb6a3530bf4a015193a93a19ec1be837506f2464a8d2c4b50281464e33c8bc1172a14745ec8a2f16da2bf45978123247651240aa87cd24ba2332824c72d2091457633d86791781455e3778548a28f14742a251418d9a152289fc335073544ce5ec9473145d44b637f9196a24b186c2a45101956e2d5c5b289ef28d62daa689cd130b0143de08a8178a19704bc09a80329d872f7c5f18aeb1d862a0a6d1c1b31b45427633e94eca11b19fca4450858b1e508283ac1b32b95248601e8920801f03ac0075039836a4b0a81ac6e3289911d623a9638a05f0dd4b32502586f64ff20acc1bd02b1407625e93a8a0271214bb34e178e6a385a4ccc0631331197625b865ca02303e4775500d82020c02805c08125dd3ffe06d96429ffb1bccb144ff7899240ba015c06525a900860158020902b063c40a4df380f237ca7e3c0632bd93f0e1bb95be9d5f1b7c7574fbd87c2523a7dbc6dd28ad340e0748d028043006401045618b1e15827d7c58b2af13e862c594709ecf43546b14f63a6c219b27abc37322653d4e11f8243042a59aa79cc0f124453c5e02a92029b470374b6c4d978b1e177c38e84a69a5b0d9c06495a1287e043c85743af875e0eec3974cef8d964f9a209c4131a5a10ec67744138826365c223843f1b45365e89f844d1b2d104e20991409e0b11646424f01a932))) (q (ReplayFast.packedGroup 6 0x341e1ba83790bda341c3df872d0e4235a42ef85ab029603ec06b4db986ea36e26edc64327b936e655e8b6d1b0659ea6d5c02f003e04da6b4c5ed06ea0de43df82011ad1364e33c867b1699360e33c8b6c9ad3341c2d585ed01ad346e3bd832a9a0f17b439687210baa313c92c93070a950b1e00b802300c60b1a67bc14d02a2317e0268136980b0e747be4159a78605624fac379159d261e5c082e38cf231620acc379170a056439687210baa496462787270e5617b417186ef2c56152cb1291bf08a6049c9228e6b0cd90b8e1bc837506fa076c07a815917161cb439085d903aa0a4c17189f5130e46dc566970b24161e6c8f895e8930f154c59a8abf09eb055c09191e285c7076c0ac8721210a1c8439685d509ea152c8df841f0ba61cac6e241598b3203d40ed837d06ea0de43908159130e183c5018b4317162e145cc81570aa62dd427b8b7d0cf60b8a4faca010aa627d24c3c1db06ea16641be8379130d2e266b487a4930f2c3c5018b43159e2e2c5c28dd10a1a055c2b293d5109105662cc81db06fa0dd41bc872d0e42177c0ea815892732c0cb008aaa830f1be41a9415994062d0c5678b8b1ba2055c0c340f586f20dd42f681590f7e03d249bc5d32aa5198e3318acd17125c2c46047bf8dee01940338549073a369a07ac5ed0e421cb407a85d50bbe16ac100815906fa4f0c30780d71372261448d946911a10af6489865706ad0ae61bc8375028a55441ce814506fa1c9cae68341227600ac09b96fd26a6006496882ca82b31cb439080f50bbe08042ea85ab06ea076c1be85ed02ee0de41cd815912de05140a488ff05720af43bd8e791a0e399c76c936723aa1d64b528ec88ef72af44f9812316b50af615e849707063e1c8988f371b264d9c8ea87592d4a44a224bcaa9071f27940918b1c857b39e475f8d350706055c59142b9853a24dc49c80d682b31c842f6839b0e5a177c0ea85d50b3205dc0ac8b4316162af45b889f3061e4fe43748df902360ae20acc1d502b20af41c193f91bb63e1a15ec1d516462aa44f281571f0e3e040c381450573048c47f96f082b305640a288ff053b2e2c5678b851ba223020accf8121e634d40ab8b8a81eb0dd40ed837d0bda05dc07a8f8102b20acc1ba81db06fa17b40bb80f51eea0af41bc8293053a0cb41c7922d05710e3e7788f61041a3d541ce81b51f0e04fc170878124ae0a0214ec37503b60df42f6817701ea05641618e01057a3d8402081010b6a0de4396872105260e6c7c382b90bb23d542d581b709c234540a395e500ca0a7215cc0f506ea076c1be85ed02ee05641598f751f0e0b841618df31c0204041bc8987028a052492c8f9b1cf23bc46c18d232d4e017492280db24820ae47c942c7826e053a0acc37503b60df42f6817701ea0564778832d1ef616d47c0877b058e1efc6918497038204fc1c78786892f125c7c047bf8292051c7aa8e7901d2041c97a477b85b60b647c383391ed50b1e1ba81db06fa17b40bb80f502b23bc4196872d0e420a4c1638d230292051c2ec8f552b2e39e46a18f871c0255cc83b8c04858f0dd40ed837d0bda05dc07a81591ef6039416384979f0e0ce41328f6a858f0dd40ed837d0bda05dc07a81591de2017437b832d06f20e040e09597027e08044c3924124b23e6c2a5962509960d24922802b1f263dd425f974a82b30dd40ed837d0bda05dc07a8f7b0b6a0de41cd8f8702b23e0215cc4bf249d05661bc8721052617740ac8d2302923f5c0a38ef11eaa00d402581c11c023454270415984d609947b092191ed503d60ac87210e5a03d4aba9259189e16d41bc92451bd643a486e82b91e4d0566390872d01ea55d41ba8379073a056215cc1bf18bd0566396872101ea17642da81db06fa0a4c0ac957305720b1c24b81bd0ef633dc3df90b118be3c6a67bd0411e12317e2af84bf21aa4d9a3dfc20d04fe1ef4920826b26ce346c0a48f308ef742ac81b8f43041a5c0c9b34497a26e44bc0df855f097e167c42a924126ce3cda0acc7210e5a03d4aba9259189e16d40ac9137037e3cdc9b392450f1244bc3f9855f097e167a0acc7210e5a03d4aba85d9189e125c06f81590ef63cc416d95ef097e446a3bdc1590e421cb407a957524b2313c922910c82b3037c16d81bd05d61c8439680f52aea49642ec8c4f0b6a076c0a281490a9646fc26581590ef61efc92290868ef736e4132909282b3037c16d81bd05d600ac16582132be2477c3bd87bf1dc242c40c181588f7f01ec2af84bf262a57bc02d8d1a8ef73d0c3bd95ee892f0b6c72b8e3f029237b467b80e52bde12fc26382651c9e396c24b8e2481eb317c07a8e3f0b9a03d41be87211b56054207acc5f0b9a1efc07a8e0d058e0b0c7d5826b1f7d03d62da85ad18be1efc1ba8379052606cc07180f51bda4d9c3c0924124ae1e940f28e451c6a0acc15e8e2b1c3208347534e4584d60e9470c8e45255a099471240f58b9a1efc03485ad0b56052c9e1837d01025bf407a802301ad35a692093668f7f317c2e685b51ad23acc3df91d526ce3a4a759c5cd18be1e94920936706fa1c8468d8dab1bd91efe2da85cd18be35a43df8e939df606cc0bf81e301d237b41618f268f7f1efc08d8c5f0b9a16b42da837d0e4206ec0a58e931b5605541ba83790526383468a81e301d238d41598e2b1d4f09fc1ce8e449d27) (q (ReplayFast.packedGroup 6 0xdf409084ab0e26226c4e489c70706274c17e86792a49226e390837906ea0df409084ab113627c44f183830dbe1c4c17e919b130b19e4516489b8e420de41be81210956544443986350e260df41ba8d691136252e17189e091370e0c1be889b140e0bf42768751074e09e43fd96910e961a9a44dc71305c512ae38989cb140221cc31a848d9b9e31644fe418b8dd23d3a090c72d09be062c0908db9095649c43ea879d091a076c4a596e91135252e090818b091a0df4a308db906221c548e486791425226ea308bcc90cb13ac3544785829a33dc016852102223584acc44ab86f212340c581210e5a137ca308b84891b03d45f68679031636e4090942e854b1b6483f418b86ea2af407a86d90e2a12ac0c5889b0cf22bc20c5c72d03b603d409082a5095621645758ae30a1a055c36c91f71ca61594233859910ca222c3cc935503160224246878515b52196432894b0a95219637c8ad510c9252e20f88c315e52196a63870090b31cb426f44ab83b62bbc1bc8121054a12ac0ee89f489571c5436c920b10b21e6c3cf879d107221943fe88b3159e0ea41d5838309562ba4b348aa8916715449db42a586fa2762090c74d01ea0a940c481208d3f1ac49b8438795d615445704189aa5a2bda090c74d01ea0a941be812124562742090c2a503b62bbc1bc82a5159e1a7c152874d15d20df414989d9122a04840ab81dd11661c0462a888b112622541c283870f32211c43087ff0312394c2e283ab01be2c1a459c2a50c962bf23a6c72d2a350a9608d872d0a7a0a941be83791ba10a9634f811b0db203d40ed872d0a7a1d3409188b3054a1efc0ab967b1791234633c8b1a854b076c08d869f054a1cb429e874d0246234433c8bc891a303d41be872b11a208d491748d1a4de1f5c44a88d10a161abc6b086fd0c9619045eb48d1a4de1f348fb815723f609e42b285690b32119c8df867291671c544598bce91871b9c32086fc9167192c171474d823603d41be872d0e9a14f45148551142d1d361be874d0e02192c517474d8d3e222c3e7926f06fa5b2a152c1db06fa22cc46182a50246282c510850d145e19243a6948a854b1cb408d853d06fa285c0ed872d023614f45e688b30d3e230c0ee81db06fa1cb408d853d02ae234432682a491a307741888701284a222c44a82270f321f8c3ff8e5506be0eac0448e00918703d41be91f501ea1cb408d853d17a922ce37c80f50e5a046c29e95688fc353441d447bf8e2a5b7c47287191d460bac113879f04f20b2c0448e548d3f046c396853d06ea2af41ba837d0d3e076c07a86f90f7e048c4f58713224a44023dfc37506fa1cb41bc84970d3e0dd41be89e901ea2d540ee864f19fe4e3234fc72d06f20dd41be849703b603d408d853d0d3e2d545a989e903ba1c4c3df82fd11851efe1ba837d01ea1a7c08d872d0a7a19e45ab469f8aa227b40918ab48957166434f85c2892f046c4f38aab024614f459b435d8cf22e02108c2df04220a0218ac3530299056626a848081eb03d40ed837d06ea0de4396872102b22c2c59189e51552055c1ae9271062a1f5445985d886bb046c47f8496862b1664554831113ca2c8c0ab92710f9a47dc92e856506ba14349e196f082b305640ed837d0f7e0e0c18a89d915de055c3f0963a862b0e0c18a82fd2d96434a18ac383062a1fdc9394315862a1f3c3f183272c76046c0ab88ff09551efe0ed837516c62af45b686df046a51d48f88d830e850ae6031814e854b2e845058ad709ea2e9a07ad3c30e42183c55d871501ea0df41528a17146a2764327894b145d0a9655d81db057212ac0ab87210c1e0dd41be85ed02ee1c5407a87bf16022ba42a9852b0c9e2b5c4688599054a19e457e48d18e5a1c842ea854b08a63e323dfc2b906f20dd42f687bf0e421cb43958123130a23442ea8c4f0a9646fc9228f6291a30ae409187210c1e2aec0ed84ab02ae16644c896cd24dd12ae5e6812315dd0ae61ba81db06fa17b40bb87210c1e2aec07a83791bda166415c852106360464602814511a212ac38a8157132249c45808ae90aa60a9433d8ad70ac22b7a4c8c7cd0fae47dc44a85650d5e14349b88bdc91a31c5451a89d91bf20c448e485610cf6283a15cc37906ea17b46f687bf0e4216ac1be872d0572341c2ef814b01f6264446880d693231c84396837d0572341c1bc83750bda37b43df85df029603ec2d581db02ee2aec06b80190fea26447eb81571cf5341e1bc83750bda37b43df85ab03b60df455d81d50402341c06b4df9942e154c5054d0791a226144c884f512350ae66f685ab0bda341c10082b89a0f17b46f6837d1c1a04dc00c801d06f20dd43df87210c1e16ac9f78abb0e2a1bdc0ed872d0e56177c26e8df90692095c8c084f31a0e345c345915d244a376c9d34df98e561c84307837d26a61cb42ef837906ea17b46f687bf1bf21bdc369854918d21b4419b8137009a00646d581db1c32158427e85d31ec53866aca953900223522706c37506f20e72700c279247d37e667b831b180937b60ed837d0bda1c843078abb02b21cb439585d5189e176492c854b237e07549228ded1bf2246c7b14df986220c9c3ea879d241612ae2558be69bdb46a44ec4abb8e42183c55d4d6985c627ba683c6f7126d2aee1ba895303b60dd45b18db915761b7c683811b16d608d419587d719e1) (ReplayFast.packedGroup 6 0x1b7c1ba8de50f361e5c3cf91f1107247dc1ef87130e32476c2448da487bf57a45b041d790b204845ee818d853a0d741ba872d0e420a4c26f81d707be12340c68b5b0e420de41ba835d053a1cb426f81d707be1234149818d0c1e07740ab96f10fc10636091850d03ba1c4c36f84970faa1f5c3e7879d10761c643fb818d1bca4edc29883ab0112037c0aa854f0086124c9bf809325521d84920936709ce05140a48cf889cf397c0a38d0c892f048c195860f046a5122246c3df0e260a741be872106ea07641ae860f10e618d44a58713092e12346b4449785c628aa1efc29d03b60df4390837503b20f7c4f58a1d0c1e2774246c3831ea21f743fc927287bf075c396837503b2137c14e81db07be2d4c5e581dd0e42183c2738b1687bf075c14e81dd03b61c841ba835d0246183c8d48b0505fa50120ebc1db01ea0df4390872d06ea076426f829d06ba0a4c0eb8be116ba28645e395e90f9a1f647a8860f163d075e39684df16d21c4c39081d71422289428683df0c1e277c93887cd0fb23d421efc8bf117a0c4436f8125023e183c4ef86eb07063d443ed87dd0f9e1f8c44287f928ea45d42f485e70e7e1ef487783a683af1c840ab81d717a2183c58c88cd0fca1f747a841d782ae143409184f52bd2075c3e687d523ee1e7441d8e530aca3bb429884bf0916010c91185a110a21d7214ec35d03b203d41be837506f21cb414e8b3b13f62e3c26f8b7f02462e342f182350c7619e46ee429d853a076c1bc8b8a853b0a741bc872d09be2e1214ec50d0e260de41be835d03b20dd4390829d092e1bbc385863507be198c24643df967e183c5818b3d061e1bac1ef466382ae13d4af485b92a421f3224bc12106f22e6214ec37906fa076c14983750242149c3968721053a183c33191b6853b125c293829c892f279c24b893908d320f49db435d86f20d7456743df8cf211a21aec72d06ea07641ae84df01ea076c1ef87210c1e21fc44dc7130e2a2aca43fc2fd10fe226c3fb83ab074e07741c18aa091371f8c3df889b15d62a840ab914691370bf40ee83ab0ff21f745518f5115f121fe17e8ab5156207741d587f7183a19e455b47bf8db619e49aa43df86ea0df44e481d913aa0d7439082fd0c1e271c1c183df1ea1139e1c18e811ea10d760908b0083b304841ae8b0106f204841ae8b9910b20762244c50d276e4ae472985310a9e166c24485f7009239ba0ecc4e701ea04840ed835d03b20dd43df8b6716c22d640ee938f0a1a1c4c36f87cf106e21c419585310bee2daa3dfd2710faa1e743a6815717cd1d369dc8bf289cf04841ae81d902461d345ee435d83b21bcc07a83790e5a1c8444d871309ce232443f870b0c6a0d7445a811b024614f43df82e3179d1efe396837901ea076444d84e711921c8443f835d116a046c29e812302ae1b7c3df88c18cf22f6245ac15711690d76379870b0c6a055c1888713118249c43e687d523ee1e74905835d05c62e321aec7130b72472495c84df06b9230608d81230a7a261a43fc8c909ce076444d871303b60df41ba83790e5a1c9c390887f1182046c091853d10e618d44c348c182ae23045c2937f10e61bcc28b853d1322455a43fc89b03b223240ab84e701ea21fc45ac8b523e64ee245ac1570e261b7c390860f24e21f348f8925d228e231c592487f91360764464815709ce03d439687210236048c29e88b50c1e2c641c1887f179d22d6396811b0a7a139c0ec8123113623240ab86df0e42077430787bf116a2342464c4e703b2226c07a837506f21c8446489cf13a21c4c43986351395274638988732a2218d40ee8eb705c62d1a4e7c7132a222cd459e864505c52326273889b0e261bcc1ba83790e421c2c31a88c905c62cf2464c7210de61c2c31a84e711361c4c07a83751192272e1718b6491931c84379870b0c6a139c0ec889b2a220dd40ee87130dbe0bf49c68d2b0ffa19e44308b470a9e13b42f58b570b8640d42cc962489cf076444d87130de603d41ba83790e42139c55a8aab11921c2c31a8ab705fa1b6c33c8d2a91932aac0ee95111d6e2ab2273c89b03b2055c390951101ea0de42738ad3157e077445a860f1531139e44d81d901ea076c1be837506f2139c564837906ea0df40ed80f503b21c8444d815709ce487c45a860f1545139e39688c913962bdc36d867909cd272e563854f09be2b0a464cacf02ae1c84379872d0e4e232428b853d22ae21cc90889919d06596430e90f71ec23dac13081471a45232636d87131d9e2b8c28683f72729231e33c8742916b0e0c90091469137076c1ba83790e42226c59c8ac50e2a21cc31a82e3170d226e39081d901ea076c1ba872d1136544430788730c6a231c5ae8b1f17be0e0c45a48c783ba231c5af8b2105fa5014a01951b1791231e36f81dd0cf2139ca858b4491371c845598aeb0e2a183c54f838315da19e436d946483b30de40ed837d03b227e44e78121143e0dd44f587210c1e27741c188b51435076609080f506fa1c8444d81d90c1e289a255c2fd04ed0766390837506fa048444d89910e260764a8889f1145a19e411a88e483b31c841bc837d024212ac44d89910e26272c46488c71412216450a81d91459272e390860f1135264630789d691371c841bc837506fa03d409084ab113627b44e889df0706288c45ac2fd1169226e390837906ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xffa442c885027d272603c807f1bf915ce2b984d307cd271ebc0926093330dd41b549918dee15246db86d31309261e25a848709de4a4c049493987ae24e24c2d4f32bb9256603d8c0a92973bfc79d83a51e5124e603084c5249914e68658538880314ac02384008b7716642dd85b91df116ee2dd8f4491a33c9477a85bd1e4d16ee2dd8efa917f149445f48cd9ac2147ca1548c983ee164431e48bf8a4600ca45ec213269522d68c8854a886b1a2421a4885898a5e0243fc81323aa5bfa42cc5df0396175241ec34d09aa3af2412c05304851f9610081028fc31c545b847dd85c20a023edc6870be60a2c33747d986ea0a349a847cd8dbe048c85445e9a1be187401882568b4302148e1456b80f6422a283c0c901aa141a24acd3513e5109e1f184df0e52145c3718673268253dc86543e38be217cc86542bda02e1bea112c6e322cd05ce1b9836a82bf14742d0856b0cde1ebc33b871d0e461ca4395868702be089431a8063003a569c01695d10a3a0af4379952b241e471c186831d28625a4c22b930d11ce4dfc26f80752a6a05240a38fd70192177ca5f817307c6426468a89c487c71f341f184271cea1f642a78a16884f5c4cb78854f07ee17a46fd8a2887c72d2456b951512b50af632b86590dde0b3a112c66f0e46018c2b5851d0b42057c00e95a70f5e1a1cae8871d0cea11f4233872b0e5219dc43981bd04b60af406485b12aea562c2be96250a0a05bc0e681c7044a089c4898305293a0f3c1ef84952de20f8c2a88426892b44f4864869d2269109e1f18bf126c62fb21efce59299e2a24514808d17790af62b5851d0b4219d43d7866f0e3a1c8c394868708fa057c031801d2b4e06f412d88732ba2244c24a8427293a01d406c80f701f6177c2a285490aee1b346f993d307be0af40a39117097641ac7998fcd208a43d215ec9130579125628e85a10cea11f403187da84b312547f785b7299d06f6a9c86f3241d057e33a847d0cde1c8c28e85a10ad6057c0de953904b21474031806f04aa56b47a0425980c6569c12a41bd8ad614742d0866f0cea1a1c23e815f04b206f403884270a9106f62b5851d0b4219bc33a868708fa057c12c872900c600cc0de8549084e1f6e03980d68f2f018c026968684b31ca43cb86f30dee147412c87db0fba15dc2a247dd8d9a14740318f070b6204643f08032857b55a415e8ee31cb23d1c8958f9c8fb701340a38075048203e470447978e52018c0398071006606f406b449984662fb224ac5b9299d0fbe772916f22a63fd472e916d0b7a12440f341bd82da16c4783415f82be1bcc377865682bf18d43d7866f0d0e574438e867508fa119c39587290e4619dc28e85a10ad6018c36a8797059e0c34301949d07de1f74adb8f0706de13fc2d8854921be1f9401995a7112e09140828111035a035c07b83cf0cbe1f6c3e6815f1c0e12544ec89c52b1e280a0afc55d037a5c4c67393670f0248cc0ad815f0e2a126411c88e48fb71f343ed971319ce25641978d4b0f0e08c41238ddf1eb11f9603187e180de035a1f7c51d293a1c8c36a846707de1f762bb962487df14743cb87291e0e0744adb871d0a3a1c8c36a87e1059e1a1c39586770f5e0fbc3ee47e1867a183cb4947dd89fe0e0418686352ba2018c32f88e726fe1d340a48147009e49443e687db8fb21f6c4ec8ad715d2153c68a47dbaa2a31444ad47d995ee2a245738b9087df56dc3d7851d059e1a1cae8871d0e4619dc1f796730cbe13fc36a86352ba2239c9bf860f2cfe051c89f953525ce0d5424a87cd97da2f645d795411781125611986db0f9a256c4018af713b2291c56f882509291f366198c4522563082119c23104651e5e16786588b43021caf087290ce1160e09681a487c72e645ee8a93146a2f145fc86dd011a0fe417c8c2507c515ae2f8847f0ce90fbe0aa83ef0286052407b81c900c6168410383b9076215ac2c1899901ae021c4d995a50e5223bc1e886708b0711f41d087cd0b02160c39484db0ce219b436886c90be204643cb83448f9b11f403186cf0a4a148c67787970cc61ca433947978436463c8e88687009650522b5c06328da15ac28e847d0b5e160a2b5c0d70f2e4a6404395a500121ca42b586cd0da23a7a2d0c0f70392018c2c282030b42266406b80872bc21b3c369839d0ce61cac94c479781ae4a6436995e08b4311f42d045e98002426474696e7087e3a921f7c15500c603dc2f483ee8e9b0e6ca6194ee87df162c33181c925ae26cc0fe83ee8cc7033c23e857f0b0241f436786748bd3162c07b8063010a266423e857f0b0241f436787af0cda1cac34392510286536a2d0c5850b4e15fa273c1a5035e162cad04497a3ae4d9a246c07d05ae493a244c1010a0d0f7eab4917086bb2e0c53c429da03a4bc4b0341dba4f609da0ecc1d9177e1a0c54641d98d0219fc53941d7846a191c693418d8c8e3162090c28b0be6089207ac18d06ea0df409080f513e21c540ec8a3106ba075c516863b18b1075e0c680f502420df44c240f581ea04840ed818d053a0d741ba81d716ce1cb41ef84df17a50f7e5f18157024657a43ea879d0e99075e09081db031a0a741ae837503ba075c244939307bd122614e81dd27260d741ba848902ae06340eb81230a4e03d41be832b046a4402244c35d03ae048c293829d03ba04841be81db031a) (ReplayFast.packedGroup 6 0x243c11a83a70fee019e43387cf2d7a453a02cc6792cf6245a012c01700ca0e04b4a80238da60b1a00bd4431eb6016401280171eee008a031c30f0315008e063806500c60c2401186351a91008e15c802500b2005c031814b06a6118c08d893100ce008ca4e845d09ba1b6c4aa80d105fa1aa443c87cf1cfa24043898fea8047031c18480650712241c4cf830f01a231cc8e4401780c6008c00b85c280b30ae40a2899700b1034633c867b12c9016601280591262255406880c7040e16d40ea82fd07561fe4446966712f6118c1838978804b0e2401244638caa15d20c3c37d030d016602c838985fa25520c3c0a70d120b52069c6ff00ce465c2a54059830e009623180671b6e05f4498895501a603440638017004a1bbc85383090a9216d4a9881f70da626bc1cf869509f6090c6e3806700ca018c02c8795049e3c348288d4d209e416c82981b5098a038c1c4807f2159061e0c385271262255406880c700c6008c00b85f9026e052c10385b505fa0c1e00b8023026e031c184830700ca189c1278e968c4f0194031824f1e1a353482b81070072156c41f8841046e1d649308621816e01b22fcc93108c6149c4aa80d1018e018c0118017026e052c0ea82072a62231448582fd280d170e09b814a8b7719fc76b446386a60ae20c3c18705710b1e03395ce857317b4310899b0b760b1ca21806700ca018c2a585f9057216640ea811b11fa1bfc2a48cef12461ba41878e7d1e9e1f5431a886108c613742e1462181a2031c03182b902a204cc10345eda78617b22ddc5bb136917e603181508bdb018c2f642c78a4e018c92c8151058e07dc89645ed82a207dc16345bb80ca16ec67795fd292a55422ddc0c7061225540688065073e24c417e88d48aeb019c03286ed018515167378e52898f09ac6ad44a98bc618dc2fc43ef83f2553a1e9c28f06e10c161468f7106de0c5c61442238db6506a0b8c6d506d2592a0afc6d10d9a1b4c3c9862e82833edc19386b70d7a505a08bc04d00e9037e04193da8057037c07c931f060a01d400c804d0056018c21295eb03de053206fc117065a251c01586250bd2018c0af817101ee050c0e48075237a00643bf80d70966132c26b91232186390475d8f3301be448416e8079020e070c0a04171822e094c01586210c4e17a41118171237a0cde3bf8cb8844700ac0a640df81be38f40768e2e81bf037c07090bc82bf057c31386210056045c1298f7d0d8e05c40a6421d8d0e27420dece41030a3f320b8c04d0f2e031403a415f822e00ac03180f700ea006421292cd2bb5045e0af802b2022045c31296330c4217a412a801d00ea03dc0b889d3037905c638d872707a5057e12a85e90056045c8de877f2dea1894b1986210c4e274c907411781963baa015c15f003a09540b8815f003a48f40a48147065a0d2c1a7802b128e189445e85e9263e1dfc1658117139e3e5429f83ef095214ac2a2402b82e2057c03789470c4a0874395872d1a2e134419b802b096217b4283421d869e0d2c196817102be007403789470292051c45e85e9043a1ca4111821b0ae90fbe000807907de3b047738e691d12131c17480dd0e8115d63bf8f950ae9088e31287291a2e0cdc3bf8483109908761a7834b065a48f44a38149028e189445e85e90a7a088c38e821d0602345c19b84830962137444e85ba909b5c5c426489d8efe213444e822d04622b2244ec67d12960be497d8e371a623ad2426cfad1d2a3c2c6988e1a8eff191c9ee45bb869e0cb44a38149028e15d46ed865114d515d62a289cf1526154c51e849d14d1151653f8a41093a29ea10ec71d128e0872254ce4b1fbe350c79f43ef9e923fd472e8d431dc90f7e7fa85bd22d90cde2688d5c84471b1439782230d0e463a111c6c50e5e391c3128627035e14f4369850b06aa0db40aa877f0bb2088c19b87d91c8e1a143328daf214a45842b3956907be5b1481d86a120410f7e7e885bb26ba53140e0805d020e0b6c681814101da3fb219bc5d9066e1a143328daf0aea09641ef96c515a90cde2ec82932ad2273a111c5d91c8e19dc29e8337052638146d783ef214a258c2a29445113a21341118565246212a24b1ce491e7a3f746a18eca866f15147238677288a1a146d783ef113a21342b283368a8b55a466e43efa1da0fba19bd0a5044648c419b84a9888a2e94b3d8ba2866f3b0c97e914a84473b847f88dd082e3057c00d801d0bd2088c25481712c660cdc97944a98c4e1cac390872d0e164bcc19b832112c60d4a0b8c22302be007491e81490c4e17a40b8871d25e61c2c19b901118b9088e31086250e4619bc4a387270292051c39281af0d8e1c8c0af801d247a006c31296330696088c8c7836d1a2e32242a242238e4e1c8c10ec8bd04374c7c16a41718c421894337415f928e05240a386270c4a22f42f4806300ea031406480cb01f603e40af802d0a42095491e854720e6486c08c92f30e461c94a8382d5096216cc6748171044627740948cd319be1a84651415f828e01d4065862501f617a407c80c9018a251c0a48621117a018c019821d043627540af82cb0c4218948ef84a925e61c9c392915b034a277460d8129137631aa4eecc35188230ec0008c392bee30c24eac21b0c4218944e9c51d24ed274607a82d4939f3d1c7f98e591a863b8a4e5c491008610ac1eb88872d56)) (q (ReplayFast.packedGroup 6 0x8f256ac6872da12b4e2c49684958f03fcb0b48e58e2a2392562c6ef1f7924967ea8924957f108c1f54abb909a06a255bc1fd0b22571c0879654956b1c7439082cc83a307441d04ab3857e431a558c7352509158639a82030ac12ab628e94789557080c0a94aa1a4de51d45844a9f82de2a7c2bf86d32b552a7e0b7858082bf1b1c0af4a99883e358436995ab0a952a1e039810294f32f6c2a88bf08c83192c37c8640944b2ca42a88b1c8ecb53ac3b240c38de6107c061452d944a0b32112c689044912b635a852c82db22fc0b68e42813f027c2564a7380a601540d74a6b921606ba514c521145129a62c8873523d91a0e38e8682875b0eb49b94a3d872e0d02518c71516b528ae096814a94531bdcaef4a27a9f64812512d46705a1288606580d5040d287e33f887094370c5c50d4a1d8b0a1cba50dce61249119063209630848300c400f824094334d3499f82cc941f290c53d946b150d282e1bd948c940f14746e54a01829a0544026944093f728bc547808d178127e61cb80d693eb164c29a85930a36259429e49e7859a209416846298d9e14fc31446838e52177a28cc51913cd08163cb820501ad0f363418dc887270e4c1e649f18b0a177c2ec85a90f2d27b618d834493d70d2c217457b8b4e11f42bd49e78dc637c24f1c41f2cdd277e1ba95f493bb147c4a549d58a1a547493849d38b1e177a4e8c47f0cd926d61be80a70b2e06aa4d7cbaf093a2b5a09cc73503fa04e241ac835176526a60918f4e91731cd445c483582e22ebc58888350cf234fa217c1fd127e10bc70b46378b2e18da41ac835175d267e0fb814c93371a4c06b49978db63d32422c11b1f2915a64228568932b058c4914991850e19d24c2c9851322121c2428e38932343e42488e3a930b38f4885848b21f50d66720803701b60d622c1c11b201251ec0c3442786fa160a102c2050bbd005e00b84268b43005c2d040df802e037a4bdc017132122fe00b88be92f3005c4c24539802e14e2466c01711990f8e00b83e292ef005c78b4965802e432a4b1c0171ead198e00b86628e9b005c3a6495d802e3d8a4aac0171b9910be00b842e852b005c14a4511802e14422f7c0170bdd252e00b952a801b005c006493b802e4912008c017002124c600b92d6925f005cb694471802e11c2495c01719f907ee00b81fa924b005ca664923802e57aa48fc0172485245e00b8fc2921f005cae9490b802e50d2483c017212d13ce00b84f29203005c83948fd802e2652278c01709e123de00b94c291b7005c49248d5802e4b42462c01725a9227600b92da90bf005c726484d802e3bba3e9c01720f9035e00b80d68f2f005c8c04033802e00ca3b2c01722f91abe1438ebc85c7191c17145bb87f216ec35686af10da4a0a3a0d08d277d1bfe2a88eae8c6f0df40539559035a119ca5946278bd6579a2edc52b2391160e34480a705a514260ab808d1bdd0ef633c8d38860b0dd41824329851a527c1a641718e262e9ca4e8713174e14745d085db175e160c3138b49077a1c4c5d384790dfe40bc5368a0b0b32142435b87170d6605c42f58bb10c6e2b5c091823912760ca20b8d23b0dc211e43c687af02e2136c37686948dff0ddc42f95368a132eac5d08713174e2d2435a86ab176655a441a850927022b5c0ea811b0246340450546278e26305c5d345db8e262e9c2d280170e262e9c2c2895d16922ebc2ed84790afe05bc27991ea8bb72e843898ba716921acc5cf83f90dfe1cc42ed862706e60dd45058b7514da2b5c17c808d0472436237fcb9f0d561acc5d9883523161d921e8c3d106ce48ea1dec713174e52741de43c189b64ce21dec3bd07821c4c5d38b490b06162423c83d106ce4cda1e8c68508f20d1c33885eb07a10ef63898ba7077a1474353c6ef0a8d0bee7af96750d9e0bea2c1cbaf17422eac5cf84ff0b050f063898ba70b4a0f022edcba116921c4c5d387310c4e282c2c286e1287217b43438b9f175e29b41fc808d184e2e6c9f185da877b1c4c5d383bd0d4e1bfc38985a5174d1bfe1de8713174e0f04353d49d2ad10f063898ba70b0a2d2428e8f892b6e0f047a0816f08fa315c6f343bd97661a9c5d58ad7077a166437f8ba10e262e9c2c3851917661c5c78046ff8e262e9c5a486ab2852046c0918a0b123e34021dec6a717561c4c5d383bd174214647af8b9f09fe13ac66a43bd95ae1a9c5d98713174e2d24a14811b0246282c3138d01077a1cda353cbb30e262e9c38b8ad70d4e2e8428c94b71a111a9e3898ba7169250a408d8123141607dc680458389d6160a17dc58908f20d1c17d857e8c5f005c45f96230065189e46d8fa10cca235a2fcc6d5050f005c143449b85fa126a2f6c5892685170e95194fd2139160e1fc8cc28aeb1a1c39744fb82ce160a231c71323290e2619c9632860f0d9c0bb40c782024bb200bc01711ce031a163c3d707f90ae688290670c16447a069c6d32281031e06380d281a31a1c33740c7802e031c1a585ec818f031c495892f11ee034411a87d283171c4c69c40d192ee005a063c01712ee046c4da966711161f3c73e891680cb0ddc9c540598aba1202011c3832b6245d200bc0170dee008a012c4dd0d4d008e15c8017069e26d401289af12aa0bf446188950ffe005c03283a70702008c1a440259352255417e82b9002e00941a7895500b2) (q (ReplayFast.packedGroup 6 0x2ba433f8d23173a2af2691c6d90e2a4d5499a8d3911161554998932b13c62b5a5ced6af1f724cc41758d2a924f2bf432589270dfd0e4e1a583928c0f1b8c303492795be2bf433f86d904062e7455e87151a721d0c356933110d2249c1a58ad727861e125cecafd15be19fc48d96af1f722b545b2876f26620bac00f804b146e259c2748ad69737358432b4995851a0ca497b89df09aa2652555c687051a3af46f4899b16fd27eea9f81391f725a7c1d049f1a6aa2aba4b3c73504062aac4f8896707660ca2303c6870c0d27ae3a389ea8dff1bfc32782330e8e2e8c4f5c6d923961d1c2fd86ad27111bfe6e58ba315fa2a3c11689fb173a2bf45ec89eb0dfe2fb24fdca8f1b962bf41168ba31b9e348c4fd8bed1d5e15544f18bae93f7372c6e789fb151e2bf41168b9b0696384a691ca8f15fa2e8c3278bf70dce348a5cdd3e3173658fa6e7ca2f15fa193c5ec946b0a5e2fb42a98d5b175d37365d188709b97193c6e5486585ea21926e5cdc90466372c3a39491111636e26e5c2330e8e2e8c69f8a509b932bf4684cb2f1a122a3a6dcc6fd12fa4cc25d0c3f907ea2e826d7c3f90c01369612d8d8899f3369424c855119f136968448a788fcb31b46418261182513f627e80730fc9367636c86fb10e1360e04180870afd12b62a983f30959148637b852129fd015e0508056930f03844c34d7f946221c2542c5170a711bee3898a84895b1b64256888b0df61aaca6c44ad906e12b26b4cdd1159d357e12983489ab70d2c101878497072b9c5c18e16973b0d2c09981f5141657440a94a0b8b2a282a45dc20311762e740a84d4b8696357a6a3c3b9068121d643a80330da6108c2a64b61869622e2494cb6102f514be09189290a5e1bea4d4c6e9135134de091951d2c0134d633d88649a631c4c99a4d2b8dfa22443a588649a471bf444587cf296a1adc69c4d1595ae13a456f438f871e0a92686c1cf01ad34261169358895b12b44384d07a69a4a82681c09b014227464cd89d0943b1cd450e4cff8aa6482259ac67f0d02292a4d2cb350e2a34e435686e9134a2f3259acb0b14b61ba41188b3499fb070c7b34cf997b62f649fb8a8099ef0324a7c4ceb813650ca673c4f1096133763088db699871864b0f4c7f810a02040628f4a98fb45fc2a34a6585fa2992239c47301ad24f66f481748b8f174c49e85c708be26ba639c64715192ace0298ab298bb19ec5dc4a6585ea29925b5c64716d521f636c887c98af0bf469b45df8f2e177a62ac6cf0cd931460a395ba94ab1c4c38a8a54989f0bd4713453388b611842648532988b13dc49e4c21851a308261dd5170e8530d636d8c7c976b29fc5da808d142930ce33786710be212025b2cad500a21dba4e8cb65010a0a1c4e88032984f136c6e24a578cf2295a479d14711e645d252bc67d14ad30962cb84792baa2552479c27902aa23ca5f3c71317cd30861b88c051041306e3e880d698170dac1cf8c0586d607341b84bf18cfa19e454642f780a20bda330c5f30cc12f8ea2584ae8cc30a1c330808516c92f86342847709ee5c225e3c51f278d216e69f8b388a6703ec2824529900614cc9b4885b0a510e0e5b48b9107062ca2333c0cb0d2919863338661178d2c8e3898b22882b0f8420a8dc497bf5b3c1664bd78c8616ea148c2910f192f4e20b8542932345cc4c84bd189ee1a148dd4bcf8e621c325e6c6db289d2f2e23a8589136600ca5e3c5f116ca474434a4bbf88ee1e325d8c4d30ce12eae20b8460974f24f42e9845a8f2311f43c84ba58e2a2db25d1c67d14e319ec33c8a70973f532c37e4b9d809a46b2093c1270a912e3e47789dc97070404266850296c3073c2a549ad84c2423a2e5cb8316c21144222844b1b3110e6ac685cb087226b24eec5eb10eb21d44ee80329717041cb048d62970f17ac81a4b8396c22e0c223843f1b692e0e6ce844d2299139e06084e7079d2d865b08b830882110c6dd4b839b6211248b54991973a13ac5d44609ac822642303c58d129910c66bf84308c0b1814303860922111816830860520d92e0688b90ff092239024c8c503099e24ec067899096ff551c3374b7588f619b25b3cb650d2a551c2f891d096cb19bc3388087050d2d868a89149089e366a263c4c726fa351c1329020898f415c263900285333fec70f8299208d2d7e01c8037000126b62e589ac8ecb1b3c3658764886310c487e4b5981fe14125aac143273110c66c3843122092d263d98276968f1bdc6754b45909a23a259ec67d1a712cee2a994689673521458d48a58dfa222c446886711492cd63a38d3896430214040939e963f089c9af4b19928e0b523e1c8451cf91ae635c8530866713ac33d8e2d2dca1f0c354833305ba06e49134b178aa61d0231bd3b7023618da588c08501020b4a583c22726b126a618789a8960b00dc4b94b038102243a579c38324e52bc61c1914702fe3bca576c23528e9252e43a894a9597093c5654aeb84ca42d251dc235046228ea526c97d1499214e06d88528c531bcc31445bb8aa216ea1f7c37907dd1d1e3558746847b12e411e4ae78e6a3872183c1cd060d12a633c84a886530dd41944ae38b5a5baa23ac58908e9272603d89c895c31b7c9aa4adb86ce52e2452c6db114924be040892e90a7010c63f41bf837e214a4aac51d12a91d1e38b8746817306e405c423d8372) (ReplayFast.packedGroup 6 0x40e0b6837b08ea208c09c84af03a208fc2cb83a302fa1be41e08471117602748f7923909f623cc345847305d6040c1e5830706ca2aec019823315b63494816410385d6051c08184f90cbe3d1c7f9904322de39640e18041053e25ca479d3cb11e646d2238c16d08ea12bc1bd882308e21a1404e866716fe13ec9e588f3851e00ca238c6f90cae11d4238825b11e64ba434a48f3847e410c84a825f21d522ee4cd8470904704c4a8c44af8cf22692006c5f30be21b44342859702e6003433584ae8ac311e4a9b44738e0222443a5942288e31a14239866c87831a142d99269175907462cb84790f5e59d40b58a9f078104e60b684750ac2165c05381fd2caa2adc49f8d311c2e073c0e8817b08e204e22b0c47502da158457384f7135e154c304cae912fa2a022b0c16d08ea1be439a837b0b2e4d0c2b0857b8cbe337a23ac4751ab607ea23ac1fb044e19e4998918d0bc20d440b684750d0e1bfc9f8837b0b2207f4573953f14e61b1412182152a7a19cc304857b18891bfe01894008df754f448344758a6e22ea199c89310c222443a5888b10463ecc199438f9b4a245a1a8c23f03f508867bb8a2482db190c0b6864b04420d441c7897d26b2089c1de86fb13510ef61ba828d1f721dbc55d8081014a23dc4929447125d0e3e37486fd111a1b6c5678679071e291c17d967915dd0e3e37e88910e961a1423a91770b1211e490a43518442192c554897d14a219e417d8b230dfe0e3a110c16d0c96373c47982210dd2018c37e888b0fc60d441de8af1178e1dea1dec6e90dfa222c3e79601077a2f1c59b435182da1ba437e88950ffe222c3f19359044e192c3428a0313e603d4b45422191e6373c3258a9510f2222ca2c86fd13ca2cc435586b10cf2597c07a9007163a089c5c393b506a208840888320952b1efc58548f382da192c99886fd111622343f18a95159e23cc5b188c78db6231a54ad3310dfa222c3df8a949b9f05b44b386fd11161f8c6e7897d14a2018c53389c515e2296a6e7c16d12ce1bf4445864b1552373c52ac67914a9373e3f18acf11e723cc55e4db9aa36018a6d2c28f1249259e3748dcf266111d637e888b05ef25f4a48871315dd05b632182f6813f17ac342858905f636fc23c8475000a0d1c145803302da266c278809e85ef0bdc4b3864b1b4a2f1e33c8593178d369632586db26621bf433c888b26aa2af417d936515dd259e24e89669a631a242c788af129a1b1c3618da492cf0bdc4b3864b15d2374457b867905f615446988aee92cf192c344858f115e253436386c31b4a374217bc96705ee1bee33c86fa85ef259c32586db148e36e433e888b10e21c4c577890323d60bdc7e749679bb6291c34089669bb725f44d4ca51150226a44e24dd1a6622af41dec7150779373e4be8a5094ab1b6c438935f113608e452a4dcb90024d5a6dfc0a512050bee23c834d06521b3c17d4da5851a3a6c41e910f120d360e36d935a98170a346054cff87ee33fa325c6430c961f946adc2272d65192e32587e5044e550c4f54d2d8c8619fc3f2822713d51f9650087e51781348e18e8ada977f093c57c4a01977e348c33d864f1401348e3f28afc977f19ec3f2864f145e2f645df8afc86ff03d41bf460d8d1a18325e3d51b05491f963f2867913e359ec56f491b82460cac2fb94548e930e0417587488fcb27c45e383170c9e0e4c48d864f0cfe1f9437dc2a502363f3c4be86fb0dfd246e33f891b1a721b9c5c38afe92371c4ca4e8aee8727193c1c9891a978f0e4c3278bc70cfe2af448d87150db21c644ec879f293a4f0c7ca8aef15ee046cb74491b8cfe246c4524bc783f619fcb3d8ace9403211415249f19402192c0fd8d230dd21bf444587cf15da27c45e38d2b8ede4a7c7dc4bc78c9628fc5e3896693e31b64aa189f09a47127454d4c1b8aba174a500c67f0c9622941fc89eb2cf619fc3258a0104661f945744ab1ac665a42452c6d9114a1ab43558f4c94031b6455e93311bc61bf245dcaf715d216ec56f48b98406356c50088bb15621cb445c4bc78d0219fc51f4bbf82460a9615286ab0d6e3d3a5cec6e1178d2b6e2f98dbe82db006c0b64a29805e28a255dc5f1177d005e00b8f9486c30d8456d4a6b8b222aea317d4c114d505b6066816c84471c5411143d19b0618ba17dc3d105f5075e33c81d68cc7032c33142598b320962183cd2d060d24be079892e9707596c1a44b6184b6195c5b092171c112d8632b8da490b7216c99a4ad58aa614ba4b3c23113d507ee32781fa8dff211415243938cfe59ea0fdc39303f64574b3d439383f61bfc1c98bed22ba259c5b687151a7e4cd469c8b2f0aaa15443738baf17b2278c5fb496793f61f94517946b17b10e4e0fd86ff22ba0e4c5b687150622181c5ec965f266a472451781292a7d0e4e37f8967072527ee3438fb90ede409404080a1132a241c41e86d1050e059c7b8457b927e16442bd8c1a92cf24fca9f86c70d862e72493c34d107a12023f2cb651f29171e33f949287271cd410183930df23ee456a8b650ede007400c801f009609544b3865f1f721a1c1bc87e51b1228741d985c7065107ee57e8adf0c96249c0fd8af70b76537248dc3f915d107ee49386ff13f654fc48d81fb170527ee1bc8b6113f52e7634390251f721dbc41e892f1329249e57e8adf0dfe249c57b864b0b76)))) (q (q (ReplayFast.packedGroup 6 0x199e61490650d3a1a84836906b0c2e199a431cc2920ca41a425c8d5f01b201e4787805d0386218a415c82b0ad713bc1b3c49120bd09366a7803700b6413403c8c2920ca12e46af80d9090e261c2778293052e20ac7b690470ad6093495f8f6506ce4172431c863262a20ac2ae84ef0906121c6924d5f985241948338d5b887e417a6a8d04d0d3a41b2698ce991882418a692c5d320c533e64009012988b30a434e9064988305f40c08f65021e388261dc297185719a48234c2981f603fc0a84c278b7241a249acce91ec9235e620872e835b06b413c8e8e8b0705ac14688d686230c443808935284a160c44a4c2582d2149491d4c11847e0c0c81148d7860a235a2c1c2270ffe160a0a0c6dd0281302e3438e9b051a1b445bf46b990761ae25fac0e3215923be477899a97c7423c87282651b612f862bb9626978f547c04841198d9e1b4408c4bad83023902538c6fd111a1b6469c8e0314e125f64be8a4483f307e406b4ba1847e31b45c1cb8317ea08d45224b8397ea2a325b0c67d29e921a641b87cf123630723e2c63f05ea093cac294b0855308d415487c523e221a4a5a86bb229d298617e8a608d971b4c3658d5e94c30bd45304b5d86ea0a3486d4b538d921b445c195cc966f365459b827104d2413a59bcd6d04ce3542598c6f72be52c8e3b0924b110e180c32b473b8e3a1cea582c635114128ee51d8ac9045a298254fc5490a9614748f0456194f608b457244398a7e186a0aec5cb02ba10e2239c67918750f461e883770b161a1423c85612cea2a7c36286cf234611ca578c8f718152b9e36f90a88a83150429f91c69327014c4c98fe90592468a56dc2b1047d2ade24891a7110d2aae9a68b7e952b12d424291c4950708dc40684c32dda355253bd29507312976160830294b756e473943e987d2120252ac6f1179d29464478632944b136c98843cda0c2130c83442f385e60f3250fd28905a9280e42f82d4917310bc45c49f38b1211e468949e58cfa4de4a7a49b38e262f924d7ca2f15fa048c5ec49a98d0e11fc20c83ca934b0c0c3bf865f204522e69e188b8933f18d448984f90efd265636d8a1e92fb29fc09189c292e71c5452d45298db614a24b3c6851849258e5f184fe88f711eca1d45ff8d0217fa4aac37b03ea208a436c3171d3517fe11c8bcc8a5314a435986b510da17fa49fcbc507f22f72492cba12a1d245e1ba8c208c57266c31548af9ac223341298cee858f5aac16348a38d120b043f246298a3e00ca27cc41f1ac2152c28e95d927c218a2257c1cb29fd11d633c86a8886b029421a43e7a7e24d4a1d6d6910ce61a4c1f343878d0a11dcb84413982061a140b686f902720e1c1be847509ee197c32196f50ba240246f583ac88eb0bdc13784790d0a13ec053837d0b2e07dcab393f1048606ac10b81cf02f630a474d4387870e107629b816c870f04e420e84f7095e0e1a20ec13902da1be4ab3841d27962aec5f084db0d2a58cc32f8ffc883b05b408181392ace22bc0fb89d30e42208c20e84750c8613e2304c5eb1336538227dc59729a913e64b386fd14aa222a257c9af0aa619243044387820605b425786f906a60e1c327911c895f05b429b810302721be425784f70cbe190cabb44af827205b434286f9095e11dc5f091c1135e197c4a385ca895f05b4081813903ee274c45785d70e42208c20e83030df20d4c11f864320561c04445883708ea07dc1cd899f21e6559408d96f1276e297223acc29071d11ce34291c10cda1e3404e85a088e3059c1b8441d8d0a11e42d385a92382027406b4419984e19b209cc6430271105623b803285ef029c3428597030e37ac258413982da14dc0b682f7014e240c20a813905ee19e420c441582da0bdc37c810306a60e1c65c873723310e1e05382930906197c2148f051c7e4aa46c342f782da0bdc29b868502da165c33c8139070e534c4d98a0709e2309217bc67902da0bdc4b383d108290bde33c82f6883305b405386851a7227ac113876f0d6a1c5438980a706fa2d4c78c8b5c870f34e4389841912fa0e1a20cca770aa22a0a20ad4a50e2a2af44be8a5a87a30ddc2b086cf03a10bde380888b05ee36721e5c58b2a9a0f421e0c4770be253da081c643020504b60b3812d0351040e0b685370205088620c8414839b197c32b841d08b9040e0b681f5020504e63748220820711d4081868902da029c2cb9655039a1b0c09c8e51075e23ea1d0c4f119090d9637f8976839b05b423a8103014e165cb2a808306f604e40e68e51221e109c1d08a730486085c555413982da11d408180a70b2e5954041868902721be41e0816306ca339ca6943c5932a1f621e0c16d08ea165c08180a702724024b2a810f01060f041e582ff12aa05ec0a881cf0a96467464243c1a012029c2cb9655021e020c34483ad05fe0f144aa86c50d824c6c0bd4365814e402414983a302fa0d9432f8f0508520f046c388a31c7d0f0634480a70526165c0be83ad078a30444518c2a875b23ec0c3828b1b510d9688e81471fe644e472c8dbb036e2c12081c16d03ea12bc11f84750d0a05b42cb86f902061b0c2f5800d075a2d82081c4750d0a040c183c8ef11a5040e0b68475027212bc3428597060e040c33c94d306ca22ec04e8ce686cb532c8c58cf8860f0dec41180d5072a058cb0289630da64f2c34a84231ba5) (q (ReplayFast.packedGroup 6 0x1f0214cc0f3105a167a049c59f01e602e4049849f1021024e079859f20be069c2148e1f058e353c22c845520d641840a18fb101ba0bbc7fd85f507ae387c02184c90172141424183ff100a2024406876121c2024c836866905310bbe1638d4f034e03cc22a845920d601342cf808718ee22846db899f1226250c3b2894a83cb1e8417781e4858f387c163810f1eca069c2148fff0ea608dc4c342c781e6167c26481a7058e4d4c2148e1f1ffe1d543af80b91ff6141424192a9116e0a4c14c904d259e23122cfd06320be03cc0d3842901723c3c399845308b2419c8308d4f007a167c33396071c3e204c40b881123aa1d6c24193670f620a747b28fb10aba071c0f04733a0ce1ccc02680551b111cce787906320be03cc0d384290e6611548309607101e204c3af91d526ce3d943b3817d031e064c7d88e1f008603748a24767834e10a4079845520c2581c40991d526ce3d9482f81431f6206d4b7f9261065a000c3b3848309161eac70f4767834e10a4b0388131082203c403905f07b20a741ff855d02da20842ad81cf184d1cce7879063034e10a41638d4f0b3e192c3a9823726ce1d9a325cd4f1ffe55246c492871c3d167e82f803d034e10a40be88531c3e066c0c98fb11eca326c3d8423d901a08dc205801324c103ce82f906720ca069c21480f320d2167c7d88f0f097216dc11e80eb10ae1fcc41887a909de192c6de459fa0ca03cc83484b920ce16dc787873303863d9440a855d0b3e050c42a8d4f0eae5a92399d0651e1e4d9c8ea87592d4a15ae0a18d4e81e715ac7d881430ad63ec478790651a9e5a943a98237100203cc347456b9e1e419483385bd01d6069c21488510a0e1ccc7b2810f039e32242b581748e6741940d387331a9e419c2de842926ce125c3c490611086115c2ad864f20d521460da906520ce05f47e987a30ebe39dc70f819317123d92399c1d50cbb01a40a8464b82fa141a24bc4970cb9141e05c84830922204470f41a7834e197c3bf906a834f069c37c906720be02e49bf8733235e419421f8a951a9e5a943a98759046e21042ad85bd1f623c3c0e59367040e063c7b241a78df202e49bf86ef0e3a1c7c3908733034e045e08b8d4e834f41a4833905f017231dc01e844710a23ec432585b720ca258c28380510336069a325d06720d2417c01e844710a23ec42ad883f1e1e48c411b864a90a316e493687b08ecf4eb47b242c7858e353c428906520ce3c3c6ad852720be5274b528753046e2adc2de8766956f5914b5242c7858e2a5605c81168ecf3ec4325d367102a3d92163c5172a122144325876720c23ddc21490650a4e02e44088e1f058e417a4c3d3671e1d0b1e32e804309220b1a3b3cf770852419429380b908ae353c82f949d0a6e00f4b5285d310221d548318985100e1d9a325c42920ce21448328527017241ac3fa81331eee22844088e1f08b6105c4b2898710821d647ff8d4f028652747d885bd0c95261e63b85570ab216dc3f2854120d1192e3d585d3130a2eec3258bb890a33ddc27f885120c610a482f83d90a4e137c4718e1f0086122c1fe8805101620343ad96071ffe41844c0c4551a9d21467bb882d81721324282482bad8215623b3c3d907f91a3e9b38f648ccf0f7425e93971ffd0d9e0a18fb086cb4e6c1b242ed8cba4182126c24d10090b5e2488980852f042c78740f3902a15742bb8d8f20c502e682f80b91c3e03cc826866705d902e682f82d7018a032c05c868f1f62235482683671a9e357c61490651ffe4aa43a982971002411c34e906d0cd2404c831468fa0be0d9c6a79067006e357c3d8875b10661d543af8c2920ca16f405c80c9092239dc54a84a31a610d9e83380b91abe30a483280d9019203bc07b8e1f1f6216f482f849106ce05f40c281811d323d9462088210ad7418c2ae84b51b96363a1b3c0ef1c3e30a4832905f0922419c07b8fb10b7a357c06c8e770ec61d9c3d3883309de02fc7e942ed81de353c8308d5f01b200f4036875318524194126c80d0cb902e6614906520d202e42db9066817b1a8483540b9985241948348d5f017a41844288e1f01723ec407b80fd1a9e413401b836720c60934176898686cf03dc6a780fd209a1a3c61490650972357c06c82d709de20b43af8c3b11050b5e614836720c902e603c80611852419425c8d5f01b20b5c05c882a85af1a3c61490650972357c2b58d4f01f2413416b9047156e20bc92586692c0e418a55bcd5f1852419406c84ef090e19a4831456b9852419425c8d5f01b22adc417856a956f357c3ab8ffe8d1f41b4622904d01f203f40308c2b1852419425c8d5f01b21a3c55b905e9857353c7d88079185241946af80b90ea63ffa428c0bd20c241a4428906301de353c614906520be218e54a882d1036404a428c0f11f6206e4079904d00c230a483284b901b2218c3ab848d0d3a2142431c0f11f6206e4079904d00c230a483284b901b21a748368669208e1234615924b10c530ae0788fb101de353c6af80070f61218e6af8c2920ca12e420540bd9a4a41a44318d6d20c602f46a780f9209a0b7416b8851985641b205ecd6d20c602f461490650972357c06c8d950ea61d6c428883327c936566af8ffe9adb30a483284b91ada20b440d8c2920ca404c82f4d6d9abe30a483280d909de121482f486390c6349670f80f3209a) (ReplayFast.packedGroup 6 0x24c74c80470906499c2db84b902aa02d405980eb01da413415a92871e1e411c7fd820d19fa144c2b441979a9e039c16b418f8112387c23380b918ee127c0c79069032e15c40d3817d0f564f8c6a782d701ca038c8268fb10d0e0a0c16185d126ed069e0cb857918ee02e40448e1f031e41a424f906703c2562c0e387ab1f62353c490905e832f31dc05c80891c3e063c834849f0992419c0498e992ae6174c240819120be41841ea8fb10a5610b44b6418f893e15dc0e78be12ae600bc00f85f1032e05ec05686871d7a468c9344089834e022405fc093029d022683380931d32417c29580891e1e247c7b2818f1e21022605f905f09a202240498e9918ee419414c849102fa060c7b281c71e1e044414b90691bc215dc5e885b282230f8426891d90222322491881748223409c043802d003604544ee40bfa0be418483380bf1e1e024c74c81c302220bbe8d89068817f419c214811109ba116482f906b1e1e41841eb80931d3214ac03081d5007e01e405c8c7518f2041c0e1906903960bbc738840f017e18146b18b8b254e16843c087890626411c4038843041a100431c855885df14ac01f880f1026201c42083fd0aae124c8fe41c3ac1e475cb064111a0c2419c0498e9920ca0a640c18f651e1e070c17790690b6e0442177c57709a6474a0e1c0931d3202e42da8111052a41a2088c4b703860442176c49f1892114c22a906b1a9e03948268ab31a790b5e833906301263a646a7803905ae419422685b700da1d64420916320bd0b5e8338d4f0172132416b85050992024c74c80390172120c24f8e1f20be111c163818503063ec406f8f6485af353c2da906701263a6401c905f088e14ac6214299a0ca417c14c843f20cd0a66832905f01263a6483380139cee1d843bc80e10a56479400982d6852f024c74c80b90386358c3c080df0ebe128c7d841e1817224ea0dfc1d5034f024c0a6419ba3ca063e6048774822f03a49804111820e420a079c0931d32042482f960d29e24792049cf0f034e41840798c77022e00bc0888113021e3d940c78093033641940df8c9b0c9506fe26584530c35066e0498d4f022e043c7b2905f19365a92049c1a720c2045c0cd81bf08ae41ac049818f021e3d9483385b526ce1e24421864f0ab506fe0d390610126050c2eb8111005e006c013802d18ee2774aca419b8126045c0c78111034e418422a896f2ada20d20c7c113022200bc0d3906120be419c63b8429087e11140cd4117a0be419c05c818f0852111c08b418f81e6024c0c7865d1a9e01349e2418f831e3d9483380930b6a4d9c3c491d510861d642ab85270ad603cc7ff96fd1c3d063e82f81bf20d207840a18d4f052e419425c818e852f069c83080b90996037a0f0c1bf034e418404980b90bae0544026962e837f020c0d390610172135c68641b3807a1ec20d3c09327863c3c0d980b901e6069c70f94ab0d12101c82f809318ee152c2d285ad01ea07848d18f65092e41920d3c40701e6024c2da81a720ca3c3c2a585a50b5a17344108fb1037e3d920d9cf0f0366418c25e80b901e6204470f905f0916010c1eb9067085a024c2da8e33053a203c409855d100e475442083ff26ce156c7b2816d021e208451e8178836702e407988111c3e069c8328407012616d478781b3079a17347d881bf2d1a3d920dfcb891b4506ce079906720be10b404985b51c66204c8ea884126ce156c7b287e5021e4d4a0d3d06720be10b407980930b6a12dc28380e12eca13ba0cdd06520d6132c30d418f81e6024c2da85072d4a4b2c8e240f3a0ce024c0798e1f037e417c0c7906503363ec40c98f65036616d40be80eb03c61e943ab96a51a9e1ea4419924b0f4210fc2eb829705da069c2e984ef090a418a14bc18f20ca03cc70f819b1f62064c7b281b3012616d40be80eb03c61e8c919855d2cae3c3a0d3c4bb096a41b40d39062837f417c0c7906501e6387c0cd8fb103263d940d980930b6a05f407581e30f4a1d5cb528d4f0f5220cc3d0848320ce175c6cb843f09de12ec83681a7a0ee19a482e90e3208d063e82f80f31c3e066c7d881931eca06cc049817d0b6a063c6a7803d01c6078c3d2875700da111c833418f81e6387c0c98f65034205f404980b9031e132c22a8f0f0a06042c2da8c77093e129483191a320d2157c25f81be831f03cc70f81a1012631dc830818f094a468c2a5418fa0be0f5c833806101e6387c0cd8fb103263d940d9807b034201440be8093017231dc056818f0ac60afc97591a31ff6411c8348049041a583440782970e79063e2da80b918ee413407481e30f4a492cb0690691326133428184591c1103ce82f80f301b603741b38d4e81e7419c7878093085e010c0be81a710261d8c0798e770122418483284830916418c2e9855d031e3d940dd838a831f132c0be80b91bc2063c8348fb11242260428141a782fa024c2da91d50f4e4d9c6de8f65031e3ec2079c3d7085a010c2da960b2c1a102cb03906520d202fc26290630b9a41b47d884e10526403461d904c8127069c21480f320be167c049817d0532120c24f8e1f00860b1c6a7845520c23c3c17780910ec21d749208a8326ce24d483442ef834e03cc214809302fa0a64241859f093e387c82f8043058e353c22a906120ce3c3c05d80dd1ce23ec4409818f23aa1a3a163cfff01b6))) (q (ReplayFast.packedGroup 6 0x32a451d8353002a04ac7948197028e056a0cbc23f1e52408c1178d7901c60cb40cb813d00d9065e11f90230aaa154c24c93c30ac1056e0ea9445029601a4301815b030b19f4547415b8e32466c7f5887d0f6e12ec0758c1904e904f63a98237207104ae05a830314c2430c7e08f2906a608fc8118a3b065a05246bc83ab028a3ad4083813d04c2416419c90c90382490402e87fb0e962a3c11685c322ee242407392a4802b08fc811801507561fe444686fd0dce056a00ac32d025608fc811801502b72a2c1168af8802b430c6bc81471d6a3ca444c91d5020e017411f9023008a32a437388c3112222243da827504962cf452188ed1a860c8c00a8e370bce574435f93b50a1e1582095c1d5218608fc811806900b600ec071814b1e52046c0da812b04920ce49a690c9213601f4170818514862be433e86e71c4e28dc346844d02b50616106822d15161b9c4618f4f1122370c35d886b0c1904ae0348d48823f298405a8303023e195c875411f94c20c0c85f8a61011602d40958a3b06060d4c08f865f21d5047e652915f07024cd4b0e8ba30cf619f41178a430452047c53d89f50d961f7a08fd429023e434447688eb085253941eb841f21ad04ae530823f017f0c0c81040b98b1e16443f240b58c9e022e0458c730606299411f8b83202a0d4c0458c6717e24294a2287192312239405c87ff0f961f5c13c8b6b2dc24a8c157832b062e0e040c2836b06ee191c516408b847e29945c189a517e2511405a80bf14ca0c0c633812b0b6a10a4633895b159a2434488808a8257063452240bf94ca08fc5c18303134a02d42da842917e2511454689a313422e4c045cc670e32462494689e51fd61ffc3db87cb05c212ec26e92a304ee0abc99481b717ea022c0ad40b5860608fc5328b83134a10a46338bf1288a1c6440180b9017e1ffc3db87cb0fae1d2c5468afb17d64a8c13b82af065621940ee80b4817f0c0c11f8a651706319c5f894450e32200c8e6895b01721ffc3db87cb0e96291457a92a304ee0abc8bb81dd1aad02e656682e3172502d601c82c6812709641ef94ce804f009c016897a80c303340e781190065012e05f906700964194044906301263a6482f804707b210fc242852b07fa33e4402404b9e1e419c82f804b08aa02e49898ffb016a024c74c810700ba022483183d9008e06fc7d8807f02561cf43c080608257022483183d90916024c74c852b008e067c2018107037e3ec4115812b032e1dd20cfc0931d3206fc7d88805032f08dc030d60f05dd012e830808920c60f7425e804b033e022483190611e1e012c0d3960708520f7425e819701263a64083806100fe02e4b6493672d4e0cb47b2905d26263fec022846d103a1cfc1068e51208d069e044906307ba12f4697880e832f3c3c830808920c6024c74c8d4f007223840cb9606833f34bc3c0404b81263a64787808920c6418425e848320be122c70f804b1a9e23840238e33032f204c40b91d50eb618846b1404b81263a64083808920c612f40df8fb100961eac79c817d1eca419c0dd842d23ca08f43ba418f8b9a14020bfc48b1931056e02d921d0f6103ce02d844701c648740d940bd89ae035a05ac9471c3d02ce26880de815f10ac25b8d550f12205c7194089a0be02240be80b31eca02bc83480931d32042483391e5016a1dd2044c0891c3e02f402580af20d2419c0498e99017202ac24f906520be10fc2db852b0aae024c74c883f016b08dc05a40bd815e41a40598f650112387c83384671a9e0b5c0cb80e520ca413424f82ed1566418421d80bd02fa03ca05ec0931d321f9482f852b10565832057c093029e02bc0448e1f20be127c832848320ce024c74c80bd031e418205ec0af0112387c0ad80a5014e024c74c906720be14ac023849f20ca10fc9da848302fe02cc7b2810907c202f47fd819f23ca28143be8457101641ac2fa8404833f41940cf8457112e39ac6a8419f81263a647fd906720be14ac9da906b0bea2d5c0ab91eb179102f605780891c3e056c053849f20ca02e494392e7017a41320adc23f0126022470f80af20be02e474c80b31eca0424241849f20ca067c054817d20ce4794023843f0a561df440583fd07b610143ba878b0b32119c63a8ffb0bee118c0ad81bb1e1d067e0498e9920ce14ac023843f0096014c6a78ffb2d4a1d544038745080a08d497140af89a6024c74c80b31eca04240448e1f20ce02e482f819f015e02b4ae8817d003e353c8f2877709021dd405b855d1e45067e0498e9920be134c0598f650112387c83380b9033e007c02584811a9e15742239075052a3ec20cfc0b30112387c05c80ab037e3ec40cf809301720a5431e417fa0ce024c74c81a702fe14ac82f41a781263a64023905e82ff0d540498e9901663d940bf8fb101720a520c7c24d2c0505fe084817f0f1e4ac2059c087017202cc83484d31a1902ce0c790650112387c83380931d3216dc05981e103223ec40dc80eb03c6069c3d241e18166022470f8467031e41940cb804b20ce16dc2cc80931d321eac250905f276a14ac5088f8b0baa1cc44fb8a151e1e0bf432781c3209a41ac44b90608167022470f8467031e41940cb90670b6e12e40498e9902fa1eac241905f087e02cc277882f034f490405ad60f1e1d02ce0c7906520ce022470f817d08ce065c3d5905f087e) (q (ReplayFast.packedGroup 6 0x32440f87ab0112145c9e1949d29fe1bcc1cc883487c7040427f868912c50e6632d85ca86434ad416a42ef8cae1192044d49d1eee0224097c03102b1022607a85171cda137c0978a8527863ddc20b8f9501ea145c73684df011204bc1f194f70a66239c5cd412f8052156a044d3c301ea15ac04489410aae4c7c0a84089a93a3ddc28b808902b214e2044cf9507c615ac190822709be1c7c908811b0a2e4f0ca4e85371eee146c07a841729ee14cc31a80890286116445e8d610a92012c36686e518420e6c2b895911b820bba044d3c31eee105c7ca83e329ee14cc31a83fd0ad60c8411384df0e3e4844097811b0a2e5274736851b01ea1b8c22e88e319ee4cbc9a887d907325b545c385f904ba1b942b89591011115c65b18d390dfa222c3e7832b2a850c8626f871f24223e5409787290a2e4f0c73685371eee146c07a86e316ca2c445ef83e305162a141909527082e53dc32b85328ad73e5409784df0e52145c73685371eee146c07a81471ac22c841f1856b16ca2f7c1458a8506422eac5ce86568ad73e5409785170a361b8c1a986ef06c9056634385f3051605622b1c03311ee5a02273d5af09ce00ca2afc4df0e3e183a2adc72904862c422abce31114d146e28d83190636155c2ad808700660f84b37455b8aae146c18c831b0d0e1b44339808500660fac21084231b89105604384148aaf04d47ca41598cde0564339451b9f2a1bdc4b0812f0be217cc34380f50a2e1b8c1b28b1112c9089639b82248a270984818450f9a0e4922283c04f08b9141620d96210c521522280cb23061513be109882489cf085c10a893d23cd1296483836c893f551455c44978a3a45fa054c0a9015603d48c2449385aa013c7a944919466048c5ed43cf8fa60f3a242d27116d111ee8ee8d8488d31c6461a87d72d790d5e1fc96b4867349bc5b4403f9e8e020472c80852166020c7ce911d065a48dc0858781246600fc7718357067244e464e8181028a3fca1abc0831f3a48dc3c09257010a42cc014909518a221dc1498210807f0cb40418f9d246e1e04085808722ca020472c8085216644740c1803f0c2a0d5c19c90950f760f648a844638bc617fa217c37d0ae9103e36c84eb2a021aac51b4407824608d419585fd0d721f52202d1f1111a1a7c1924403845a239205bc67d016d05c60b882e28803154c76a40c18e3a287c06043ff88d239f208bc1b7022d009e00d8026827b0df409e43fd8a3611ea096c37702590f7e32191b287b70df467541b3888e06ca0c7c0ff031d002e349800a87ab1bcc43a43cd8d0e340a102c73504090e2eaf18ce6824f147c093438586f6139a1b5c14716a90aae33e82aa844317c411043678bd61982191c34b22390c4e36f8e03045a5032177cbef164d0bb656a8bd485af27e44364185906e211c0c242d18d162792163c67918b90b0ea9e872907dd0a8e970922083b70bd411681db29690a666b986b305c50a5e31f90c285070fd4452425989062802128c7191fd61ffc26e83ab03aa4332126c6790db64d92123c58f1c0908be6a581028457048c0a0422987e64eea0f0cf83175a3f320efc3951f4502260448aeb1af906fe1198ea1151d06ee0948c6a835b16bc4c541a79336253a0cfc4eb1629065e0ab94a903ba3954729859b0b3a0ea41d58385054633ca0c6c34b11710616286863682b7165c1be80a7035a109a09ec0a105a104ae6c582652189047eafc8d8a81770e0436540b78dbe0efa05ac679046a063435b92fe80a308d4844886f0fae0c9435b895a807308d417e867926be2d2200ac039002a02d404580498cf227aa01cc233002b022c05a9445047e0c0c530811f002a195c32f8603009201441a9832d02563e940a281491d163c0c69d8107007210a4b6491d50eb201b405b80bb2652271c229901a8257511404580b50092298451d83ab0ff2223437e86ab030a52ba028ca61047e0c0c80a8fbb14760eac3fb87f90f9e223437e86b10256046c028412b991a08fc80a8ea9025612642a88561276a3732095c23f03ee056a028c32715f9012600a865f0852195c53080b5011608fc18180490256014469d81971e0610a409e87b0832f00f480c4051947608bc0ea80510295056e3f28153a76a26ba028c15301b203ac06e80e303be35d4676849900a213dc05641538852180c0a9815b032e34446bd8d710c325bfc6a687870f12082c123881727d209420cbc7b104c21d4c11b81970c325bfc7954197adfe3c320adc6170c3a35ec130905a82a710a430181531a2206d4442841f1ae1054e21486030f6209843a9823702b6054c30e90391e19056e26296ff190e3c7a0a9c7b10ea608dc81c8f208257075411f832d0dd20d4c37e901502a635ac44888951476046c02d803b01c61ec43a587ff00c61d5c1d38a43121206dc33e8c4f254a45da024c0150cbe10a432b860314c208fc181845908ae01241a9832d0255012680a90b7217a42e402489cb110e0f5c717880f26125742095c0150cbe11640ea811f14c208fc181814702563c0c7318f1f11a214ac24c88ff0ac104ae18180150cbe115c530814708b2195c301823f025622643c48817032e067c0ad8a3a833f406480f88872035056e00a865714c2022c05a815a832f324c6508887192d04ae7558ead1d6221fc4434015823e298405a808b288a08fc18190232186) (ReplayFast.packedGroup 6 0xc8aa404d802601bc07b8fcd01f2251c7208ebb009a347c3b092411b1a3cca007d107002603ec88b84b701ee3f3407c90c301b244742de84331e66003c0da823d03c901368618e4100570a4c14f88b1255e40b2009c075009a43fc75d8013224200ac883911d03863cca015c013224201d4026803500364c4c4a3802b21fe3aec88e852b1c8232e404b8f332c1e1e0440d87451e223e0c0e3817502221574888848b07b212fc2354097a1fe3aec88e852b1c823f340de81b90b723264270817f09062e0412c82932222174c26587111f9e2ed2015c075009a006404b80bc802701d4026801b0032251c015819b002602f6485814c80573aec87f8e4102fa06f40c181cb1f0644740ba8c890aba4444245802b220e10b414e402b839602f2009c07700ea013475d90ff262640b401a801f0032007400991072b2a2a14799911d00560174083852b23ca284c0258a050eea082c1f68738802701d40268ebb21fe00d400d8019003a251c72083d70026445c0c78fcd01ba04247c181cf02ea32242ae9111097a122c5e3846a8213251c7208075003a006487f804d1d76004c88b818f1f9a066c9898109223a14ac216871122860964504418f831e44744fa92808337135c26691070026445a04bc075009a3aec87f817d012e3e0c084911d03363cca04bc17d00ea013475d90ff262640b401a8019128e390415391070026445c0ef84c92242444424582ab0ec2128c04b88b71f9a0a4c86181f506010aae925960d2239004e87f8075009a3aec4a38e410856004c88e42a7896643fc72084d10996444488b8b8107b239dc3ae880108d908b6190934a83bf1334686419986f60e540b181df035206acb0d930b25ed045608d815a80ff2b744eb808d148901f6aa58ad680ef01dc4d5849d123101ee013892880f3222c36c936480ef156c4ab807900ee23d203cc079045a246203cc9190dbe0be403c807d054e1adc2ce4077822a01dc03d807f00f2263c46781991306394c427879f055506660cc93c31339066603b88cf0ab6045403d807f00f2263c4ab89191cca07743cd856923e214344c1851b0f8624ca08ac919071a26dc2ad8957022a1cc44ce8e6503ba1e743fe938c822b06644a883750ab6255c1c6807b022a267473281dd05761e6c4c191f11072217448d89aa822b06644a88375022a26da1c6c077119d0aee2b3966c833301dc46781991f9e046c1e5419980f601e44c181990fce1e74155ceed1231064636d8cf0822b16142b3943880ef26dc2ad857700ee255c08a93ff00f201f447a89190dbe15e208ac11500ee0f444ab899d11ea01fc03c807d05561f2441383e8822b01dc47a895100f601f4ab1891880ef01dc1c6807b00fe14dc15d4077832201dc0b181e9136901de08a8191190a01dc1d0859707c61f620c8c191071b160c1c643cb883a24621c6c38d022a240a1c6c58b022a0df44ce838d035625ac4e4807b00f213ac23e8b591bfd0e3603f83cb022a01e42d08e0b071a167a2d0c1d502d204542d083cb99d20f2a2d0c58b06fa06bc03f807900ee01f4714828b0b42169609880328b43007c2f88abf1351167e08a858b0f220df431743cb8b161e4428e811502d201dcaaa847f0d0e162c1be86e10c5e04c41e5828b0fb61a542cf82d282cb1a1c0b4836702ca00c44e889a88b3f1bb44bb42bb92a2263c4c18e53109e1fa40ccc829123104560538115032301ec03f81911339045608a858b133a066405382bb09d625aa15dc37d0dc201ec03f807d1f223dcc15d82b50cd23e3c7bc8f990d363dfc3848f9683333fdc99b41158b3e1c7408a819902ca05a42a6c09b01420d9c3368673051616841e543e99e5a25aa12ec367069906664ce80a700f601fc0c8c07912d614dc4c789831e5a212c7294115822a167c674871d0142029c0c8954d079611f41b382171b8d064667480a7032233a42e986e10dde42042a683e901aa4f420c8c0a7025e028403b8167158a00ca0acc09b0142029c2c1816302ce0a340d3812f16cd045603b859f19d21c740c881930142029c0ac81151fee1c74110845b0e1205320acc1910326026c05095b4822b045455a815907964b8424041598136029c0ac87db02ca11f44778694822b06440cc80a106fa1b8414582b50cd600cc8c181150daa1c0c37886ed0e0a0974704459f83321b842174577ac6a24642bb837711ea01ec03e956312a1167603c807d0af30aac33e91868aef159cab045718d0e0a3437d455b91ce26da20ecf85105110063248400881f15c420e840f16522f5c58e440f8aee19fc299855b17aa2a04321840f1a7e4d641758d0b1461156e33f83f90ab515de57b8bd715d115c633c813913e1156e32188a48147165c34297090962028c20a45398df20052299d7170c9e1a044f544858cfa290a218c48515ed0e660448f950a66050c08d83990a6e146c9e18a27026a0514a4e853902da2ebc21892c9130a15545dc45338a360d4c299453997ce2fe45998bc5160219fca7345338a663e541cc85370112146c9e18135293a14e4218855b0ad613fc4c2456b941a2dec0ee8bba8ab7527409a85370fca155e09782428863174c218854b23c201d229ccbaf02da2ea450481dd16e514ce29b80890a3614cc5d7816d176514ce04493c309fe3f247e2843f1f950ff69e184fe87333e5428d85371022))))) (q (q (q (ReplayFast.packedGroup 6 0x235a045c011263a329c609808b02e709ac636408b82e61b8448981730116107c31a846082e7022c00887250e4e1c6c391817308a6304c653819911ae59c40d8c26519050666045817308a65be20b9c08b02e611820bbc9e7047d05ce370865702235a6c045cc1f02e2040460980bb01150406370877e81d7131464340bb88a2111c663408b998a112466f406b989631846698c811976333461f832f01d60b9425b81de80830fe4294401180d6004404580410d821b1c1a283b32d2901ae008804100d6187405d40e187860ee47be406b8022022c1a580410dc21b1465c8d610efd004604580e10206193c57e8b2f160e022c1da801100820384081864f165e599c446888b0f9e1f8c080892315fa1b8c5ec9601145e1b0c37081fb084e58ccb49806b09aa09ba080cafd0dc62f64b008a2f0e4a1c6c36b81eb140e06645b18b6d26b249c43a182270236056c8ae40e18dc22fe432380e11972197cb4d804081c31b845fc8679160208d432386e317ba022c00882ff00821b1c36283b301c25de40b98b711a4e0fdc6b0817081c31b843628c6d1ac2197a008c08b076a010436186e10e464b3c080811116022ccc549830f0c8e0aa407081db04f2197c034866f083e004422e4111847e1b845c18bfd17e21b5c57d8a8d077e2cb2080c1030c9e372204ad35915f9022e0208deb263e1b146b086e102e2197c3bf8cd71e3a304a035c6c30d82004452840418dc2195c3708913011632e41e18c63076632f40db86e1012a2fec361872301c20a4c08080d50d2a2dfc6e28ce5269a01ac56d8c83185a31b402f860b0082037466783e10d1a0ba406a8515031e120c3f984810aba16c44548ce28203022c04a80e1052632e41e18c63076632f40db84c90e4a1b0c36387270e46248c2598b7f1d361e449a6806b15b6320c61683e918da017c172804101ba05dc0888c5b0ebe060404740e18dc22e82045c6e112265bd494a809501161b0c363872324aa2aac75e839d249102560809699071a22443a5888b0d861c8c5bf81b100d630b49a68c8317fe0bac33c94230d52106404a810115fd025607084bb05ce25c443485c7012a1d7440c869088331b8c5ed41b197ee040637089130d861c8c5bf84c9083219a467284d3269a320c173860b199e409c1f084e1020224ecb54919f158e06c466f8c1318c61a3407944e18cd233943058ccf07c21c94391806b15b631b41308c132ea65ab42588ba689a713442698d4088331b0c39186c10d8a10646e2866d09b2150a264c6c30e460c1a25fc0d514d512d62c58689014e3762251d38d0ffe06420b8c17115ad12760b580068917026c050886d062e27e47b8883d02ce0a1a0b8c171175d121e2b885eb10791216181901488db1bac93991ff23f111ae57b82ed14451076024888b0f9e0a9c9378a56810b0214043878c87a70c741e942c795ee2da41638ae0880b103c42d4403844e0ce202bc55300ad0e8633c83a087db226c43843a18db20e821f4c1ab131a06ba1f1d3fb0b810f663f282270f9e1b64438954324de364a102c85904090f4624c8338879725049cd88a316210e8693e8048871f133c999438d80922e7a19cc33915ed0dee1278aa681bf0dd451080df040e296c1cb836c832f012444a87ff112621844458847106e1f3c3cc829d000e55ac1bd8af7159e2af44ec89150aa2065c904437ba4de346a03cc07900910d5e36c9678821303b425c810886630ddc1c7406f847201ba180c67d08050b268a788f901790aee8e486bd180d0aae5658a96854f19e4242429d8092222c36c823d90e21c4c003404980924f0c024851b04160a74024851b0c9e1c042aa89e304790a76024851b26e21b9c548853317ed015e2aa8bd480934dc437386b10d561ab4327870100922f6c1538bf70cf20a72024c64f0e02012403e93710d56015c0e6c8c10601015e2a982e3175d012620f80490a3e573a024c2bb055601240e680f51622107c9b886e501a6588402b803304a6048202bc07100ae10d43f241cd857602e415580f50e3a1a243f281f7270a107c2a585ad0bbd012615d82ab039a5b8c02482c10592107c2a584fd0b5616b406b41cd883e02ee36295ce8093089c3278049044e107c15d82ab01ea07345ca854b2b9e2bf48d184050a0e1fe446680bb24e50c065ec967b15d10aee327870126e21aac15d855105f32f64178c2e315d10aee5f682e315ed0aae0e68538854f193c995429d8bb6265a12cd52f041507361a5818d0c9e1c049b886e70dca1be4ab48a79083e13e46b0854b2c42147428f95d919de4f7c12984cd23a201c40e6423d975e14cc536420b97da14cc54441e58df258c42998a7c83c308fc3f2407780ee4a9a0efc0772e0903ce03b80f2838f01dc85641c380ee24e20dec0770661066e03b8d1c831f01dc3b9417f80ee4c3a088c0770ed5042603b877081f301dc39f40f78d4232ca06cc2f505fa299a05ec2e3046a535a04bc51d083616bc2a1406f8d02256a026c0cb11f900ae11a835680274e343238679046a4d7c3fb400f8cb22282003cbe515de0b8c35986b70c45000e4a38e410026032406c80fb01f203dc88b90c3001e01bc026802b00ee3f3479981b500ba44742de8e411972000c0be81e1104204442ae9111096a121c00387a30ed60bc49e0400790361d7c23580072445000e0da84e11b7a) (q (ReplayFast.packedGroup 6 0x5dc0c493b50a6e1f920bbcaf70aa2012444887b50c9e089c7ca813389562b0a03ec589000d008e4928170802304cc0bb819902e206ec008811b033204e40998171038605c432486e90dfa222c3e78e7d15be2ba403e87408023103c0b681f70b22192401190090c7a05540e186e90dfa222c3f18837228e00441028cff000e160c5a840118dd205b4207837d270a192433c8ae916b6004480341c3963a19e41fb84008047192401181c30272154c3248b35095a073ca0e41c3949a2a72011c40f02da07dc09c971b0386008a102c649162d008e32486e90dfa22543ff888b106e1f8c433820507ee33fc30080071a0208a451f8023155d08a64b88a74840b2b644b88a6e839f2a6c4b88a4a8387192414141bb833205b40dd95b302e206640bb8b850aa6070c32481390e822df20e1c6e9161d06ee0b881990c9205dc0038133170a154c67f883b11264a5c5874133833205b4099819911fe103a0ccc1990363018c59741998a6e05dc0b8819900c627845518b3b163506665ca8afd0a721a1c1be81b12e2a06648bc888b112a1f3c3f187ff15420e9c11382eb059a09e41ad8b6c836300840d8855316361ba4326801126b106c68bc888b17b220dc2c180071c2206145e0417782ee06c437c877f020634220bbc1b1020605c40dd81c3039e1f9411382050aaa2c940bb9358840b1f941138103274a2cba0e7c1c3020606ec0d88171039e164c59786531b71073e0819132838706ec0d8810302e22cbc5f6855522f6222c3e781c3014e282c0fa8bd9201226d40c2811b000e49c40b58b6c838705c45f6917b1126218444588370f9e194c2aa86e903f62f04113957f057a50f40ea8b6d023614dc6808bd91c22001a0e0c0092a7d06ee004953f00121cd41bc81b1020605c430385750b1e02e41138a2f17b22f042a982288363040c57e41af864200ca0ccc55317b105de326817082e719e40a9c64700ce0bf448e412989161dba01cc647007100461138fb90e920042088c4e902e1041e1fb8170820319e414e40fb86ea139a07bc67d053903ae004824680cf08d403340af8e6a0812045c2312b4501ae2f9802d051e0c741e9834728a1018e327806b065a4d6411387e500c6046c0b6815280d70cb40b68afc80230a34343837506de0ef43b781590fc90026035808b0d821b14167808b015e051c004806b0d861b8400894e1122502be07b806b8dc2307c3bf81010116051c008c0110e4a1c9c38d872303310046370801100d61dfc66f406b983e00460048ce10022328c045806b08b21a74669406b801233840088ca30d36337a004c6c50d82151c04580eb0e461c9c035823f009e090c0a38011064203bc9cd8149117a044436086c70fa60d24004406b82e604a40bb80fb02e622b408d811101d6022c00887270dc21c8c6358cdf08b2115c6698ccd198a2e0c16a80ef0292318462581b5020e02bc66d87d300d6186450c4177802205dc651826d18d505de09481738222022c36086c5059e03ac04580110e4a1c9c38d8723028e30c461b826d11ad044604580110e4e1c8c0b98b19022105ceb61808a8223022c4a3808b01d6051c08880fb0e4a1c9c0d7817302ee06ec07d86e1170505de0088c31186e0a7c000417382e21b843718a8d14fe25f41fb8c38822303ac0a4808a81f703ac04581490d861c8c183811101f6046c0b9800901d60d2c045807309b61b8c3e980d7039e58b46b48129002232ec65183a518c10026045807300221c9c38d86e1062a00241e7417382e2194c07d8129011600443708ca319be196cb61861918d6097c64040fb81d6022c39287270e361b8439180fb02e2051c326865f11ad03ee32780eb01f6022c39286c10e4e1c6c39186c5059e235a088c6c10d8a151a07dc147011503ae07580f7a2b232e4370969b122503ae07b808b022232e407d8cb302e632bc0758cb482e732cc0b8842b195903ee07d8dd6822305c46568445196903de0888cb301ee05c40b98441195905ceb5d80f7811603dc65c84572d7d03de0088c8b01ee0446045810108b232e43fa96a30f2d0406370865f0dc20cda075c08b08ae32b405dc43f02e1022e088808b00221b8432b8913182606c4653408b80221b84045865712264d346098ca702e600443938723042605da045c1c10176022c13782a9038608fc0e080bb0c06022c080861905ca03ac66542e58d3a09ac63842a9838202ec045861d0c4a335c34e8ce48387070405d808b038609be6098619182a1a7460641c3838202ec04581c31996333c30c869d19a1070e05d808b03861864080cad10201070e14981c10c06022c07581c31992221c407875f061609ac61784ef18e1070e34e81c081d700446268cd901d633020e0c0bb0c06022c00887270e46329c64f8c010c3a18640738c95195610dc13782a9059a322c1c48c8f188e0ba40e081c319210aa6008808b0176329c30e8c95193e09bc0df8c6484df004437084ef047e324461182930a0102ee00880bb1802022c64f844f02e218d434c8cab0c4a117a05dc635011602ec34d86a119b21894665843d0203117c0b840bb81161a84606408b8202022c31a8461083e02ea0efc52b285d0406080808a81775a64045c0bb2d36022a05dc0bb0dc215ec0b88c0302e2111c21d8cbe8177022c05d86e118d102ee6098cdf083e02ec0b841998252) (ReplayFast.packedGroup 6 0x2a410e419d80c60d2c0b48097033a13041a580f50fca1a2405282571a8e0b520cec0630696067418d9598833b07bc0318d4b02fe1bdc04b80330a3e090c3f28bcb29fd05fe0b480f5012e0f2a0b4c0b300c6025c0b48599258e001c9178049111620dc299820b138a291c5408123116505a605980630092224c430888b10ce025c0ea8169041614cc2e0810903ca290411a8c5282d3012444a87ff1126218444587cf02b605a40848ae52546560c5c28d4b16ad05a657b8bd514461264a0c415b941e2702084c5510b810406327805707c62bdc176846b0a6626fa059c0630dee025c28d96690a2e072ca7f85191eee1f92031c1d5012e02cc0f88201040605b4031892d161a004437c81011656107c2f5899b002a2ac4a1841019186359444a40b3812e02cc00880891eee0782059c09702da2bf404b816d2265025e08081f5012e07dc207853703e607a40ea81090da21b242f594cb02b65c540b4858b2bc202cc5c28b8d24f21664918416983ee07a4a7f415b83ea025c0fb81e92a5253fa084c097002204240808d6111a6242a084c1f50df2025c0fb840f0a6e07cc0f481d5019e2e540599715107a0052080c1f50df2025c0fb853703e607a400a81d52512103c3698101172a2504059c011081e0ea43fc888d22f22ce40598ef282030e0474d9714816718d43048640812f07d40fb853703e607a40ea80491116067408080b30aa2025c5188d8317b1025e29b8b8500ae05c40ad8533012e063c0844097809222543ff888b108e1bdcb5c83d1012e142c2cc80070aca05540bf8a8082b714dc5ec41018092222c41b853703ee2f540ad8169035a0694003841b02e2154c080416983ee14dc57b804911161f3c0b441a582b607dc29b8bd503ea07540d680070a1a06942cc854a8203541408041a5809222543ff888b108e15940aa8b91041605fe7628e7e82b714dc0fa81f703d205fc0c7815b0042242a0c7c05702e2358420f88b482ff07dc29b8af7033a012444587cf03ea07cc08481698672056c11a83ec82b707dc57b8b690a6e2f54024888b0fc61f3c32781010a6642345448115177904260108168820307dc5f680b383aa07dc29b81f50212012444a87ff1126218444588370fc61f3c446864f065a1b642e283e3097202cc57e89a7172a50a41d583a9023603b416d81c5031e05fc3f987ef0b460e44b3c920924de123c11382a11782056c54740b383e6193c0ea83e30b32040428e957b0b163e9c059857c82132e145ea81a517b2193c1f18049112621842e288950ffe222c19683a907560b6c0e28ae912fe04243f883910e2a0c444ca8bb6834b2f642998a80833b012444681f70a6e075436c872b0e5a0ddc07a819d034a14cc4b9874307ee2a24024889310c20fca1fbc5332e190696024888b0f9e223436c8ba50e862f640d28049112621845f683f38b8a13742588ba287db2f642a88bec87d305b40d843e5ad9627621eac3f302e1025604a8b2e87a3106c2a542c383ee26d212ec167051a09741a68671027a17ac92a416b82d6162c146858325ee0b0c3318906879f1ba42a88bd9011229c21e1c37525410efe344858f04410ef607a8120876b34a400343af882611740b84115a4de49c4113811480f70dd41b04009801201ea1d3c009085d009e0048026874b002421c4389801215021b2c00906c90d86004857486b700241ea43498012287219dc0090bf1049e0048126866f00245c74315801229a2185c0090bd90c1e004897885ff0024b0c42e980123812172c009075d0b3e00489b0859b002477e42bd80125962154c00906c10a3e0049198850700247e34275801244ea137c00929e50926004895e848f0024aaf423180123852114c0091ded0886004894c840b002490741cf80121e4a0b2c0092681058600483e4826700248e3412180121cba05ec0090da9024e09086f9069605240a38073012602f42a580150d0e4fac436828d05ae1f4c5d840bd8a963e540348049111602f40b087151b0604ca0b0cb690aa22d6a099c1332e3102f6039807100d2012444a87ff11221ed43278161017a2d0a0b0c0090092222c3e786f924de089c00a868718fe03d44bd91a302c904ce02488950ffe22443da864f017b0bf4939827507020924598409382420d2c0a481471f2a01cc038804911161f3c22b84550126175c34180bd001208849d18901009222543ff8b950dee107c29f86d5001249cc1c08b528127193c049823f02665b142a882350ac104ce8198e951f5a40fc29585bd17a9024e04993eb10da106c4fc40938012012444587cf0c9e1bdc20b80f5039e046464283cb120201842fc853f012610c45ea833902465b2a030c009005a44ec2908061237d0466004812f0266155c01987e5227604640b08520839f47ac09981c38dee106c91885b101ad06962a883d082ef03d49f5816993f2286a0b2c02904762b8c06b4133810602049cd81a50fc904860bb812102920d2c0a388ff044e2d1c14e864f009222443da806902662d1c33d816509562b020b2c00709ee175c2cc80491116211c27184671b2d04860bb834b00e205240a38073024213dc2eb85ad0df2005463f823b01ad048600486f90696005463f86870fca550c1be88c9196205640dd8faf02ca05a42a6890100664f4419d81208377012444586d907d905de034834b028e))) (q (ReplayFast.packedGroup 6 0x92413a83bf021203d43428085206a0e74aae95c5252a045c1458307014a0cfc9a593530295045e07a85eb049219cc9a895730bad04261468de916b9018601f83bf0b1e03d400585eb010a09d402488950ffe222c3e780a705ee21344da9239044e29cc08d851106561b2c56480612b4103de2f58249007e03dc54741038202040c2f58249206a09bc37a80bd007e5b8c0978307245e17ac34383ad124e09d4050800303f64b0402a81f50709040e0c6800282031be41a8801481fb05740b840fb807e48ba04ac1fb044e0252032c049112a1ffc44587e30f9e00fc5ca8afd24e604541c0806516d901863ec920710d9015e34392a0807f00fc29b816d01f600fe3218393007e040c0308b7d0cf20e4c01f816d00ae1a1c9d18061162a1ba437e88950ffe03f45798b5081fb2c54374816b0316001a01fc109020203f4024888b0c9e01841178b51045e015c34388670b7600fc5b4822701720882084c0610005040638a83a081fb03f40308bb681fb03f4080831700ae4fac33c80491116211c433864f0d0e08bc7b8812902d6055412e8227000e119c46f85fa820319e4024888b0db235fa07ec0611a590136064804c81bf037c48180a5048503ee28d805681e336fc17d847901be22fc569406180c208d409c80491116193c3a38d8281db12d41458c25006501e627b858f08ee129a030c1390092223402b86f900c201e433c8357000e03d439b830a81c34e6c63f40798cf204e403c8f890375037e14587ac81a715440c24061827208bc0248061111501e6024888b00ae0bec126800680c31efc55e40578cf214e4081864f0092222c43380570bf617841a888910e96018400387af23d61a2c26e83de80c314e4081867900f1015e29c81030cf2015c024888b0db2352c9aa8a3880af015c34585390206193c024888b0d02219c36c8351046617ec2f087af0479015e29c8103009222443a5864f16c100fe33f8dae8007034c01f817100120184327832d0df2005432f894705260e640018057028e273a069c03f00c213fc0b886f90cbe172a01fc00900c21bdc37c8015073200fc0a580b30262034c63f80df0c26107c6b088cd1202152ca50851d04a655ba06fc0090df20054030864f073200fc0a580b3026228ac0698c7f02fa046c39b80f5052610a432b80df01c20d840d1955681bf04c437b831701be049c0c9856281c3012444587cf0c9e10c40c48551054a49c45a540df81ea1bdc18b8a1b072e049c019846108ca0a2444782ca81a71be400a86ff273636a410c8901049204ba059c3e70fc900fe37c80090c9e00541cc80b30526018419681470126034c32b803f1fe63b8c7a387ab1a863962069c07100121bdc3098d610a3a046201fc17d0df200243278015073202cc0498147065a195c7f98ee31e8e5b2492087a5007e44e408b931f21d500fe37c80090c9e00541cc80b30126195c01f807100e6051c03086f7066a049c069845b03860462069d19d2606152a059c015065a05343c2815102fa04c498f8941115e195c7998fcd223a430c0da813f01d249043d28fd303c6045c88b85b921ea4c0c89040618df2005437b800904762d1c49b806115c616b4b20854b237e107c14e86771b8901869e180f5001208ec5a386f70166025c38e8b2100c2034c18b812701ae026c8578131121e0a2419083c31bd65d4c44f8389075d034e00486f7168e03d49e180b3012e1c745908061047623f2030c0610fc902ce39480b90b222c84030d3f10dfe05d49a9814b117a013c1418da70ac60e72004c6f90012080c03085cf0b92005404bc0f506c1018600481f10402152c8df8203012e01841bf80b307961a1c4ae84d101ad02ce00482030a71018604b806300122d1c0f886f718fa589410186f91ee2005200dccff0aa627f42978ac88013038405980630dee193c04b801b001252046a5876904a62884103818f00c22a7a004c01b01c202cc03186f7012e075407881ff03de034c1dc83b1001251fc4f68cef2bf63754b128d6129fe166414a8a2502e2390c68988db02021ca42964009877207bc07080b300c6193c19e80df06463cc485f8cdd0c3a1864124854b220a002488f91a11f020b74262911301da57ba06fc2530dee015c0c78171019e5a5c21284cd0a0a01c422e40d38c9e538c90983412bb6034c06f84d7031d03c600d80e10166018c37b864f2aba0d0c1a095d9063235840b8805701bf034c030c4092239006e07080b300c6025c37c8149028a0d2c06f80150dee28841bf88a70092224c430888b0f9e075400d92310b32072c46a885f031e0cfc2e0840280371bdc00d86d3095e589200dc8a72aba1bdc030801b2c2a0074003864f2d2a03c410381cb0a96107c204817100ae3b8c7ce877b032e055c1f240f181fe2a7c20f84090b9605c2030c6f70c262404030969504a600ca06fc063069614e40318317012e0d2c07880de81c3018c04b816901c2288407d817701e303c407e87d881f703ec12b80e1012e55740318a2102fe05a407a80b30092224c430888b0f9e07546d38f410b32072c46a885f067e089c19c81092ad503ee04b80e102d2018c00e802d00620c640ce82190426092492480fb2ab906760318319012e0384510817f02d203d43f286890a1e072444e8a0281c305a40318097069607fc0ce801d063255b4070934d2632) (q (ReplayFast.packedGroup 6 0x270a04fc00311e102560018b988127000c5e2407980062dc2035c00317e501960018bdc80c7000c5a7406180062962026c003146901260018a44807f000c4eb402580062a4a00dc00316010046210846f07d5002617e8b0e8007004401f8ba50012006c00186d90c9e0e344458049004a4574438402586fa165c05382f7004a4fc4121805501be55c2024c0030c9e0e3444587cf00921f8c3e7801b0022002401f8b6d022a2bf2024c011007e07ec1138b6d24de2bf2012c6870be61f6c145954680370044004803f0df2006c5d280250c9e19f400a81010d0a3ddc18a8404804b00fc547401b802200fc5d2804911161b6443881bf08390046001806100220c0c9bd92e90d2a08fc004837703f60bfc9e583bb0792208c19840118006002400d825b0df2195c0308011009a08fc080868505fe165c9d18e091a920edc1e38071025a0094006861f11e501861468687001205f400186f91226195c9d1816b071a22443da804d13f6018447d813d0aad0186113828d05260bac15f827304ee302c1d983592145013637c8003007e195c00d825b06a62fdc46e8b2e8037006c34386850201006e001800900360ddcb6d83171a96160c146848b1ee21f640b38060802300241bb80030022352cb6d804d0d0e160c146812909164fc43ec806196fe49549708deb06ce13ec619404d8022006e6a58538801300fc0d8801b01ea0f2c28d86f700c200243f280b327e21bfc0268071050614742ab400980c2012444587cf0036146c32780f500061be4004878500c601340498657007e26bc771406380360f2c07b8003007e1be408d80f1028e49c4193830d122e27bc5ab946b16d213dc17740618036146c00186f90cb601846d58a2918be03f2030c01b0a36018400480f7007e44cc07a8687077e052c4a38057263e0cfa030c6f90006196c00d80f50d0e1f9437f80fd00af251c99d822c809b00240a5401b80363ddc080401b8c9e000c1c6888b0f9e00fc57e89af037e0caa005c2f505fa298a002c2fd1491000e00180050201000e01f80030332002c2f58085000a1be400d84f70b1e02bc00a401b800a3ddc00d803f04b1006e00d8685000a1bcc01f80030332107c313868b22f222443a5864f01ad009634284fb070e0cc200dc0050df20054012803f00060664342801b06e617ac0e884790f5e0d1c2c48aad266e1bcc1544025804a0bfc001803f03320dcc2f580850782018c4aa8a99066222ec27883bb013a2a1a012c03f000606647bb89b30d0a006c1b980050bd61be436c806b04aa056c46c96930c6a0b4200dc58f059d001600285eb069a20f401f80030332006c6ae8d60803717ac002834d06ea5b8c01f8003033211dc00d8435077e2bc200dc005051a5b8c37c801b051e029c47d873707760f1200dc03f00060664044922e800b00fc00181990852001400d8f77077e2db45978bed17b2599c2a8888b1126211c43080250b7e1374026800701a64ae40ab8a2e809b5b8c4b3809e804b211c41b8551090600fc2cc8c17000e166c0699209116628bc02381570a89006e343800506f2006c1a4803f000606645d285eb0de6147420f80bd02be18d45568599165e2f045f684eb0dd20f3c8f4401b807e000c0cc80050bd604bc12a88d90c6a0252002c003000a00940978255007e000cb8a85eb0df2006cb494025800a000c01f81990df20fa4147873706fa029c00596e30d0e10d44268079009a40244da8309021e06ba002d6e3007e000c0cc85eb000a0d1c6df80ed013d0016001803f2e2a001400dc68b007e2e54327915d0935001637985eb00060344b19803f0332107c3194003800a04040018061062e5b8c002831b061a012444587e30f9e223400d800700ca0a74aa18325064e089c08d81fb0fca02e41be80572ae209e4050835f1202055425f802480cb1b646c99678804b5b8c02686870bd623f44cd8b748037000c03096e30d0e001418d8319061a1b4c024888b0f9e161411080f7064a089c3f283a70fa20f341be8325064e089c08d80c0800b000c030831b062e1b4c08183bf000a01944f9400580c2000c2f580850206006c0b883bf062e163c18d86d30dea0014053837d05ee0d94ab8401b8d0a10d403c8900800b012403080fb0006040c1df81cd000e163c36988910e96222c41b864f0212006c233800509ca0bf40124109800e0124445884709c616647a04103807e018418b8319000603ec342830d0092222c3e785eb0df20a4400a8479062a0a74153841d064e158409189ba81f7000c2c780610da614d2001c061061a012444587cf01f6000c00580610206146c01f922f0df20c64147873712aa090c6428489030d040e3698d6081f700fc54794b515f9000e030831b062e1b4c024888b0f9e1bd4327803f058e2e941ec817d00060e8c0fd822706ca14ec07b926f169a25145ab8551066503de01f8afc81af2d845474061820603dc07a800b0bd602141248007206a09d4024888b106e1f3c01f806101ae032416b80fb0b2e029cab8811b086222cc5ec40d7820603dc030800b0d0a17ac0428249206a09d406b8109051a05ec07d859707b64832084c5eb010a002c06b803f0df2443c39b828f245d018608180f70bd61bd405e83bf0d0a0214124827500c204240bc81172492094c18380a5023213cc8dd41198b5a00240e941178bd6) (ReplayFast.packedGroup 6 0x8fc09a80170dde239c00a8517007e051c03a854911424054a9a85e9050a001201fc23f007e00bc024c0170dde145c2a3854909ae137c3ef816b29f6067201fc23f002e239c01f8f6d098e05140d787951a7616f452f403f8a2e1bbc00a81ce805f145c00b86ef1a8a40ec80f81ad04ca152481f90010c3a1962010c1c91a89005e3778f770a2e151c2a496b92786137c0b58c1b033a033400b40198e3e137a00ac4df0e3e183c28d8015003200b400e851709be146c2c9859501621bdc099816501be000c0b5898902f2008401f40198a3600640178241150900be26f859502d61cb40248061062e59a401795ab2c9900be00c802f150901862ca856d2cd1012626f85930a361654024967d1f2900fe2ca851b007d012626f85930a36037c2ca800300c200fe01f8049015d018628d802181f60082024c23902d61c4c030402189be164c28d80df0b2a05ac389858d0e5a00840248061908a2b9a010c0df288a1c4c0108061062e0db4a368371070209e415680b280c31c4c03080631c260d2c17980b88043037c0ab8def11ca01fa00cc4df0b2605ac2ca872d0a36020c014801901025b6c122855f013e254c06980d70a120342008c65f207d003629f83ae800f02541bb81f5000e12740b6809b07a659544748b02800f01ac0038d4b00ee1bcc2f5853706ee01bcb19800d00422a6412a802900620814008867500b215cc1e84011933601cc661400d800e352cb1987130bd6004400186810db6165c342878d001a01942338155285901be035800700ee17ac11f80111a4601bc2cb868512aa0214006890f066e0da455d406f8bd6000c01088d90c6a1c4c037801a804303c43bf802080ef01ac6a5825b020203ec11f80030022244c32b8c6f200a118c08440078036000c008823900ee1a1434080070e260784573916901ed01de18a8094800f16441bb849d000e026c1e980772b5e0dc4332808d032e061c0ba85a514d501de1bb849d07a6164404d806b0da60c7c0cb8087006623a40fe80148043197c27f80fb047e40fa008c06b0049001e24e8006801b01ac1bb83d32746003406581f511d22414096890f050e0042006c06b06ee001c9d180a1035623a40068ff700420274077805907c20eba010c37707a602b40ad831f014500361bb806b2746028447481ab000e00840ce80c9072a02b4006833102723712010c377274602840d488e907a6008428893a106c60ddc47493a3025a0cec14386f31b8900861bb93a3014223a41e9836d0da20c7c03b8dc4800f05b40038087018a03340678021011a0c54495400786ee05b409080a701260f4c04d800702ea2d14019400786ee05b404d83d3000e173c060409382da061c04940a786ee05b409080a7031a02340cb84db18a9029e0b6809b06ee0f4c05380c191d204b401940a78e6e02860f581f8813705dc0c58196812b0054035c37700d607042c88021012a058c0b380a101360e7c0a887d925120c2453986af021a227a050c06b27863a6c0358095093a05540e080a110921a1c12e84671ca60192050d1f100d6006c18680950382516c04dc687004205643b7409586ee0254146836e812b01ac04a81c10609025603582c300d607dc03581c10b220ddc0d5809b02a2511c04a85030bad0256035859106ee23a4050809503820084a77874d0d9a2f4a050c06b038200842c8837701aa07b447480a1025a158a050c37700d6164447481c1004200c401780770d2a1aba04ac51f00d6070401083770b224e0c050856303ee460a049c161000d01ae035816d01261cdc1d3409380d605b406083ef02c205ec003406b8e26030400180a7012619fc03583770d0e0a347b8836f061a0e040ae810f0036025411394630ed90306053806b02c6127414685eb0d0e052c41e86730136016437f876e80d7000c05380930cfe1a1c08085e300d603040cc8913024e21e443393ed18a603dc113827b13f61cda093c28d02061a1c3518d350d160bac09e86ae814f0a3434380a70b2e0bfc47d873705ca049a0bdc17b02fe24aa0ccc4eb00d5023624e816d03310186030808d00c5013600d81230099078e71e90bd053e40a20f0c6db08d107660018235003501b6214806c817b10a405e41d38852102a0b8c43302e107462218170839b113c0b841c9888e05c20e2c44b02e1070e2768170837710b40b841b1888a05c20d7c44d02e106b62288170834f153c0b841a58ca205c20cec55d0b6505e62ae8178800f15f400341998afe001a0cbc581000d063e23c8006831b11f4003416f82de001a0c5c47f000d06262b78006830f169c00341858b52001a0bfc5af000d05ee2d8800682ef148c00341758a4a001a0b6c58b000d05ae2c3800682d3161400341618a3a001a0afc16107490576b71848682b70dcc25241518102122a0a6c6792a19052eb7181a682731bcc30941318d0e4e8a081c377020501de2f7835a80bb017403b412f8db611ca094c67910f5049eb6b83c4823319140b84117811652443d9411587ea05c2087c29b0035040e18f84708167040c9a480b28007000c5fc410980060dea03fc00300fd040e001856a8203000c5fd40fb80062e0a07bc003127d03c6001899081db000c3f040df8006076206bc0030fd9034e001896881a3000c46540c1800626e205ec0030ab102e60018b408167000c5bd40af8006)))) (q (q (ReplayFast.packedGroup 6 0x3ac400080071a0a090c02980f504ca3a749a69350800f00049a580568003000c0008ed1012a3ac402b809d012602640078ed90e121c1c0998213042a3a74752805f006a341422b8149012e3b347638e851db6583407481b90986001a01ac05704263a7404a82651d61000604a8eb100ae013c68280010426099474e40018126015c0278d05012a3ac40728467013a0a4c121803500a63b1c000970711061d843ab806c809f015c02782430126026422b8ecd097a028492b80951d62015c45e8e9d05b202741498209042a0a0475240a18126026422b8ecd1d8e521c76c40978ae61a1c04b80f50942124a04ac063012a015c04e82bf0002024c5af80db00da000c049809900ae195499f8e9d013a0ac475282930ea61ee410840579d22028475880990c6a001461e80a3046a015c57440a380c6000c04980990caa495476f809d17ee1a1cac98e9d04c2182c68284571d9902860018e910126026432a800f04be3a7404fc34f04b5027603183031d6208fc748806305fa28ea04cc06300063b7404c8eb125c24a54007834f013a3b6c3fa86ef2c5606740b081cf1d3a09a41318d051d221bfc9f88282813b3b7404980991d62027404f8e850b723b6204fc06301324a24758409d8c8e000c031962b0c7e2fa498f94e88133099c138826d1d3a341445e8e9081270274001800f01263b7476c8ec7039234140dd8ecd0bd23a7404c8eb1128e1c2412f8e91047e3d4c04b409d81323ac40498edd1db23b1c0e48d0503763b342f48e9d009e097c748409980c63b1c76c81c9012b4c7c68240939d8e06c476c4091aa66000a046c16d012d02260398a12810f000c1a7800e80e30ddc24e836e80af19e43548047983a21e2021d62b0005006603989cc801f000c007803d0caa006481481bf0086446402b8235008e2fda02bc00300864464007803d003240a40df865515fe011e3439593009611ec30584572205010e0018063001e00f432a80192052495402190bd046a556a021c00300c6003c01e8655003240a492a90bd04be298402586872c9e087c555403d9142000a00cc0470a9600140078043222e006422b90fb1b0a00f40a794df275900f601e800f2226014c02a8e3d1d72036c295806d24be02f2023c00312de1bbc00c8ce92216011c1c484c10485011e11f82930032003c8818507097a0f7412181d3041208541098133101e427c025897524ae0b7cb8e4043960a000a00cc0031142006481481bf00c6006481480430096097c23d931f2179010e0018019001e37dc34380f50067018c6834019a7361bfc9f8823f0032158c0198209042a084c84f805700c6003c9cd93f10dfe006401982130096017c10a909f042e082411f856305263dfc22b90fb22060f5c038804301f21ef413f90f12ada0e6a021cf7f00e20b7c1498043008e38f475c82bf028642f47978fc901d21e0c4ac819b21e244542629077223101c60858f2e80af018c149800f1efe3614a5190bd252a0afc1ce8e3d21e2036c01b827f25be01b200cc00f22263dfc038805300aa361487d8e3d00323ae406d8776801f000c031800f0dda1c3438e8721010e251c02b821b0006018c00780870dda1c3438e872100ae40a44a38bcf237a444c181849903c6069c002835c80af015c11f4087a22636140e490fa801f003c001408589b21a52041c06301b2121200ac063047e06fc06c8303002a01fa040c063047e06fc06c830318cd01fe031823f037e036405f4079800a2f5457b8bed00ef041c08c96b68037069433d801a80e701cc5ec406f834a01ba039c07317aa01d438982f080eb0ed4001407380c619e45c281dd0946191c62b871309ba13ac5db8685005d01be0e18c568027018c5c2801315d101ae4b7800280cb0464455406391ce000a030d4bd09fd0166001825b039e1b3ca07404d86ee3f54343828d0ede27ec0ac836e809335ac0e490b6807f000c32a80c2804b18ecb8a401b82224f3a008caf705c6288a003d24b0919000e002801b0006001c03c400386aa000c008803e80070094035807900060764472403f800603b40ec8ae6804b001c012830100f1007e36f87190fae49bc7f281b710061f1c5739189055e049417080dd01220e443f5875c800719e40014017851a266418e831f13be0ca426a837506de1a1c9d18017007e05bc00f80a50829007e055801f00b100fe4ef832909aa052c34a4017851a266418f837506de0ca406480992c9a062c47b4007800e005a017c07d031e129a00bc01700360a640014017800a00460268064800b001400b877f007e00bc7ca8011002e1bfc9cd8005007e197c07a89650432085c81a80fd00ae1c741b5403f847e0042017c005073203d49e182248023004400b800527863ddc07840119eee004400b83fc802300140ec8017000a004200cce3d1efe060c75c40179c1e00140448f7701be040400186571226178c00280030db603ec11f85fb18de472a002c0051f29005680f81af1a7500169e18517002a374c28b86ef0a8e239c002801501c2108c4b28425026a542415e81651e2a03d4064929501520cfa00ac0170dde196400a4005a7861bbc002801580321c2a002c0170a2e1bbc00a81bf000a00fc2a4823f0d4e135c0a3815f061a18d40a286590c3a131c0248795005e16f40d781db15ed00fe11f82f5202900564738302800b) (q (ReplayFast.packedGroup 6 0x29c02b80af000a01e485f8c8d034e0be2006c03d0c6a003457f803b17ee0bf433c8c8d18b10036006825704b6087c05580570e3a2aaa006c04b049e003402f80ab00120a5a006c04b049e0034034865908b2115c007802d015603dc02b8027000a0274275803115fa024c17e90bf191a16f425140318c6a00c4027867900a100c6030845900d20bf401c90bf216e2f645e0852b1e0a1cecb7e8ea8805b2aa4597803900a500367b6959b005a187c042800f001a141c1218061042a08643438b7e805b566caa4804b049e04ac04180311ad60124229800f216e021c025824f01520304035871d0e3e02742de85b71f7643040e5885f071600b40cf409d95ee02d45f6408789ae134486090bb0b6e218a018c009015603dc02b871d0e3e1a7400784530061020e025812b023e182c7ae4061847e06fc041405d811e02fa019c72100fe4cfc01940318996409c030402d868a0d0418b80e28053070c007402580e6285a010c27d012500760188029003a0cc2006c1af02e23602003c1c317c500060078001000e051c0a2800d015e1a0c06589d30122175c06d963d02d236ac1d78e6b2b2a306c68b400d804200040078147075e009406d80870c3a01740028677001a2bdc5ea802d19aa0aea02ecd9920f2017413280fd219d00b60068bd5000e003c00081470cee2bdc05c810703922c9460794e6801b001c0078001028e009406d80ad013a03440e481451a6616e46d9800d005a00140508c0f0c6a2f6415e8115022e35141ae823515b2321400c40d1813a003c0008147004a036c0568145075e3f642dc914b001a0084043861d057a017204ec005005a335417c402d800e003c0008147004a036c0d38db1075e452401080870c3a2f8c07e802c810f001c38e865901b5008600780b9000a003c0008007028e008404b80872292449c06881a701d1021e04b8063226207246c8406381a2041c06b402d839226b481d40218002003c0038147004a037405683af0cb21844123861d0c2e00b49a9805d129e01b40df802117c5008e0118bd8807f00fc050405d9b32144c83c403f820e0f5404e402d804a08c41bb812102da306c3364025800e000400780b1034a003c0a38db522d607248a64007800a00040078147004a00b40008007007e017202ac37500aa1bfc9f882c126a6158c0ca812080bb35641aa8d7504be351402a8da90dfe4fc49cd823f26a6158c10482151b3205f40c98d671bea33d201fc46501f6023c34a806d01f2009400780b9012a277a012c02d0002001c00780631ab202e40a28d191a66025c6c880d1065e021c02e8db5004a00fc06a405d812e364419780d7036a023c07c806d01aa0a4c1258d9907f60fe41f8813f00ba1e04085875f1a42488c6d68cf4810f00246ba40638002051c007402d8002003c0a38001000e00b40078063011e029cb3880872c6602cc38e872100da041416940638172096a004c0630011009603180248223018c950400b80c6002a087c0631a550436031939c81b3018c06c410980c60a8a001c25100050416031929e8203018c60840fd80c6297207dc06325c103e6031929481ef295400140f180c60dfa077c06305ed03b6031944681d3018c1c140e580c62882071c0632ab90386031839c81bf018c24a40dd80c6177206dc8730005035e031971481ab018c5b740d380c628ea068c0632de1033e0319254819b58d400140cba19a000a064c0631bd503160319534818750e400140c1a6fe000a05fd1bd000502f6031928881730d3c00140b38e16000a058c709000502be3988002815b1c1c00140ab8de2000a054c6ef0005029e3768002814b018c4ed40a380c627fa050c0631709027e0318b78813b018c5bb409980c626f204bc06307350256031839e8127018c567408f8caa000a036c0630605017e387800280af1c34001405380c62c3a027c063172900ee0318b96806f018c529403580c62cfa016d6711a8a35d41368db50006003c32a809e800f001c0348464800f000c0038001001e00d41a7800300c6195400787090e0e051402990551e263ed494a830301c600dc15e8005009e00ec03687530eaa08dc3af802d0006038c007870900ae5bf40d081a3058a048202bc2931c46023c0be81811ed21dbc837403780c64154181829301c6044c02b82bf1c46001401b935300da05f4914405780c61b4c82a830301c64b8494a804f007601b43a987550f721d7c02f805714ee24bc3b7405f85260ad415b82b31c460484047817d03023da4b26818880af41c4149904b041a1f72029c0030caa096a027c25b200100d60038001006a000c03182610caa003c38487070c6a013c070808705560514029867902521aa443c888110ce1ffc62985fb154a1784343824700ae2bcc02a86ff057a127c2b1968f11ee0dd46028229032a125a02bc06305560a4c130903b1f5206cc3a987b904221d44807828d093d014e5df8aa2809f018c181823f203d00d6130800f000e18c431a8475000619545fb8003049e0d3c597400784ca0014003402d820a04ea003c007005a000c138826b207e400432a8256805b00b400e800700d200040078137028a05f41d7826b207640048188fa912420b3481e400780d2000400780551b5259c49f8814520f23ed409b83af211e05f449083892121000600180930132195404e8057012a) (ReplayFast.packedGroup 6 0x48c80480188053001400380130002013c33c80090c6a004411a860110de1f5c3e581d70042120c050806d047e0cac0918029006e0bfc04c4029800a028417a82af20423e940d381e68043001402780090c6a028401081072d6e0042010c005001218d405080170022023c015809e802f005c010804e804719ec1ea822a8033009c0524017802e00845178027002200a40108b2f003211b41138022802f009c0be801100520084597801908da089c1c080d7002e1dba014c0270042004454787c5165d001e0038008804302d400840138cb20022008cafd00120044009808f010206fc0978afe8027004c083809300220bf4004863500fe06fc5238129035e0082009c00515d1004600880090052023c0498aff095221bc43387ff10f2053434592730702277c1118abc80230014004800715d20fe456f802d0052023c57f85e30cf2004431a8013179a276411380ee805b1c4c38a807d05d22af2009c6790012001c31a86db01263fac25184dd03aa07740094029800a00a40838ae88053001400480070db6024c0088ae90cf2009c554802913b25a240378abd15ee0dd4001816906c100a60028ae90052069c0668af680530024003828f1a2a452408490d08043046403293f50115007604780088027274c57b401185fa024a006c00300e90026002800901260bf457486dd004e2aa457e8679001a5a2455e400d800a002457e8647002219e4009809315d2009c006868b008e0532009c00901260bf401387170e2a2af40408afd001a0dd414686870c8e1a2c3528879163e0442004c01d0d66004c00482c9009d004e00e80810e2a1acc38980af02d20b2403d8b6c8013007404081310e2a1acc3898009004e0bf400982c917da2db4a028375051a28bc081807102da127406280ed12620082009c0050e2628c45ec801500260dd4146849d02da07540818021813623a42b1401d800a00741718bd8803b0b8c0168043004200a40008009016e009c5f6804f151e0bf48698fe5280a0e0406b915d145e00748048da901dd00b60218009004e089c0df823517da013c17e9405145e03bc8ae876d00470e0402680d68043010c0048027013a18fc0088019044e08d402782fd08da50141c080d7009a28ba00cc24f0c7e0c3c4a487b304e60bf48dc804e802303640084015800a0092004c015004e002438b871516160204597800d00ce191c63d4015804e0b8c5974011837e0402007c2bb0d6a1adc9d8400d8fb61a1c1ba828d13be003c4f3400781620032000c005001a00cc010808f02920ebc30e80010022005400391ab1ade06bc8674015a0f206bc6a94007801a000401081490066001c01882651b321a746cf4011801a0004010814900660ebc30e8d9b20f602f413290d080030034010808f0292001c01d8001002207448d58d76802300340008021011e001c01d803323564392000c021011e001c01980bb000214ac0114007801a008401f802d000e163c01981490022023c00a40118d1203c40614007801a00fc0168005006600840a481d5017a00f4003807300321c544f44007811e00440d383af0c3a001a008c68915ee2da438a801109ea00ba016c045017a039401e8375005901160068021011e00cc0a480b101d6005201fc00d004202c4147803d801a00cc010808f0292005201dc2fd007d00ce00680ff0042023c05880330996104401d840d077900ee01d802101fe19dc01986171a2e023c265942703e224ea01dc00d00424b4c04784dd029218d40ea80d9007a08fc01d9021039234ea01ec00d01b2008496984dd0c6a075411f901900774bec06940338042023c8d8854a8043029c0598721015e00cc01d80bd01ca0084016c7d9051a514c42f4021801a00840138097014e02cc05e8149006600b459b4021801a029c059803b017a05140a4802700661c7c06f8021005a33ec091853d00e500ee05380b30066009c016800d028a00cc05380b30e421c7468781e90e3e52fc05385eb0c5500ce00681490066107c2304033804e029c05980af0066509c26784cb00b218b2019c00d029201b406c80330076439c0d68d74807706bc0e28d78806735dc87281cd21d500c60478617071e0eba013c0b90019000e389850d004e00c400681070dba02e40c888c7034a19e43a78839239e265c29886ad0d76083c2f28045023a2aa40de825f00063fac2c78d1480632bf4013c00d0172009c01883d50246149c389803329ce580433e8bc1151e1f3c3fb80af0b1e0ba403192728067003405c8027165d00c6091850d015e050469b89d50cf62c4c584867d01d6293a013c123004d006600c82e3011100b6390871d2c6648640884027820e19e40a0400f81f20252006c00d004e017407c80fb00da003c00280c1007a03d438e86350066012c0168aff17b62fdc11a82990a565ad2016c24f006200b2019d00b2ded00c61a095bd01c100b655480b5165d003e006802701f203ec086802d001e031c65b805d019e00f422982b9005100b6013800d00ba033c88f8cb700da0a4c26e86990d2e447400280c100d61c74019804b05ce00a415c824b013a115c275957d1b0e089c15882bf214238fc39d8da1176e1f3456f402995fe0b8c5fb4027801a01ac03c80c90051003600680a7017e023c02b80af00f2001401382fd009e028408381a721f9009e00680bf011e))) (q (ReplayFast.packedGroup 4 0x84009800d0002000c0be801100161b7c17e801b004a08fc03681bf151e3e9433e801f2dc1009608d90091781008e01080030022002c36f801b06262a3c00c8bc080430b8c008400d80060044005800d0cf2054c26e81c301220082003c007011900160028490804300145ea4019800e0a3a00ac00517b500360028bd88007005400280890006004451780231781000e00c8a2f000a002c00c80890006069c0068bec80070014008800b0032022400981230002003cb0e802103ba002c0088123001e000c03f800702460ffc007867700fa0ef2001c007004e58740008b250b1e000c4e985d9030a13ca010c007000a002c008808902460bf49c68e871f7e1fdc03687cf004e512402a810e8033004c00380050032002c008800113a613740128235001218d408396c68033002431a8011001608d400c800517aa070c0b94015802a01dc0084019820e5ad2005c005000e002402786790042028400b8011046a0064083808f0052165c17f8035074e01b411f800b03be4082014c0050012013c0508019020e023c00b80110146048c14c4019800a001c008804f046a002431a86790042028400b81d70c0221bc3eb8019011e00d417f941901450066008804f004219e40048635046a180443787d7002600040148005046a0284576832b0236) (q (ReplayFast.packedGroup 2 0x440018bf7002a001c0028679001d001e008800317ee005433c807f046a00640208bc280072fdc0018011046a0054005805b001218d417e867900ce054c3d987f710f2039c1399273271a053417381b70b7a12ec0798407038d000e0058001003a004400b803917ed000600180010e26001c04040018046) (ReplayFast.packedGroup 0 0x801d002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38642 : (runProg 6 (evenMask 217) (s38642,get4 s38642 0) p38642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h75 h76 h84 h87 h90 h98 h107 h108 h114 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38642 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,Z7496,(R u1 Z4 1)⟩,⟨(R u76 Z802 76),Z4989,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1736,Z5986,Z1736,Z1736⟩,⟨Z2586,(R Z6928 u108 108),Z2586,Z2586⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3832,(R Z7614 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z5276 u63 63) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1919,(R Z6434 u108 108),Z1919,Z1919⟩,⟨(R u62 Z2790 62),Z7073,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4282 u90 90),(R Z7748 u28 28),(R u71 Z370 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5417 u63 63) u90 90) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2078,Z6741,Z2078,Z2078⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7203 u75 75),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z654,(R (R Z4586 u63 63) u127 127),Z654,Z654⟩,⟨Z1553,(R Z5611 u114 114),Z1553,Z1553⟩,⟨(R Z2346 u125 125),(R Z6841 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3424,(R (R Z7358 u28 28) u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3670,(R Z7518 u108 108),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R (R Z5035 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1802 107),Z6047,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2655,Z6965,Z2655,Z2655⟩⟩,⟨⟨Z290,Z3876,(R (R Z7648 u28 28) u108 108),Z290⟩,⟨Z1089,(R Z5320 u90 90),Z1089,Z1089⟩,⟨Z1959,Z6515,Z1959,Z1959⟩,⟨(R u56 Z2897 56),(R Z7110 u98 98),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z458,Z4328,(R Z7766 u28 28),Z458⟩,⟨(R Z1282 u90 90),(R Z5482 u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6774,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3203 126),(R Z7241 u75 75),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z695,(R Z4685 u114 114),Z695,Z695⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5671 u63 63) u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6863,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3469,Z7398,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R Z7561 u108 108),(R u1 Z41 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5198 u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1830,Z6162,Z1830,Z1830⟩,⟨(R u20 Z2675 20),(R Z6999 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z316 7),Z4096,(R Z7694 u28 28),(R u7 Z316 7)⟩,⟨Z1115,(R Z5341 u90 90),Z1115,Z1115⟩,⟨(R u7 Z1993 7),(R Z6610 u98 98),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),Z7143,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4392,(R (R Z7799 u98 98) u108 108),(R Z519 u43 43)⟩,⟨(R Z1388 u75 75),Z5519,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u107 Z2232 107),Z6799,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3322,(R Z7278 u75 75),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z722 7),(R Z4931 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1646,(R (R (R Z5742 u63 63) u114 114) u127 127),Z1646,Z1646⟩,⟨(R (R Z2477 u46 46) u64 64),Z6886,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3524,Z7442,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R Z7590 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z973 20),(R Z5241 u114 114),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6334 u108 108),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u117 Z2746 117),(R Z7038 u75 75),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z338 7),Z4216,Z7721,(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R Z5374 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2032,(R Z6698 u108 108),Z2032,Z2032⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7167 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z626,Z4524,Z7836,Z626⟩,⟨Z1481,Z5564,Z1481,Z1481⟩,⟨Z2313,Z6820,Z2313,Z2313⟩,⟨Z3375,(R Z7316 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R Z779 u12 12),(R Z4960 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1698 65),Z5818,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R Z6902 u75 75),Z2507,Z2507⟩,⟨Z3589,Z7468,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3635,Z7503,(R u1 Z10 1)⟩,⟨Z811,Z5000,Z811,Z811⟩,⟨Z1777,Z6006,Z1777,Z1777⟩,⟨Z2623,(R Z6938 u98 98),Z2623,Z2623⟩⟩,⟨⟨Z247,Z3858,Z7620,Z247⟩,⟨Z1054,(R (R Z5297 u63 63) u127 127),Z1054,Z1054⟩,⟨Z1930,Z6471,Z1930,Z1930⟩,⟨(R u126 Z2818 126),Z7080,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4291 u90 90) u114 114),(R Z7753 u28 28),(R u1 Z392 1)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5425 u114 114),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2082 u120 120),Z6745,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3115,(R (R Z7211 u75 75) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4624,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1558,Z5630,Z1558,Z1558⟩,⟨(R u126 Z2382 126),(R Z6846 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,Z7367,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3679,(R Z7526 u28 28),(R u65 Z29 65)⟩,⟨(R u20 Z866 20),(R (R Z5041 u63 63) u127 127),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1818,Z6079,Z1818,Z1818⟩,⟨Z2660,Z6976,Z2660,Z2660⟩⟩,⟨⟨Z294,Z3881,Z7673,Z294⟩,⟨(R Z1098 u30 30),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1972 u98 98),Z6527,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7118 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4344,(R (R Z7772 u98 98) u108 108),(R Z462 u12 12)⟩,⟨(R Z1312 u28 28),(R (R Z5493 u63 63) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2145,Z6781,Z2145,Z2145⟩,⟨(R u126 Z3207 126),(R Z7246 u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z701,(R (R (R Z4690 u63 63) u114 114) u127 127),Z701,Z701⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5691,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2431,Z6869,Z2431,Z2431⟩,⟨Z3475,Z7406,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,Z7572,(R u1 Z45 1)⟩,⟨Z917,Z5209,Z917,Z917⟩,⟨Z1834,(R (R Z6195 u28 28) u75 75),Z1834,Z1834⟩,⟨Z2680,(R Z7013 u98 98),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z320 71),Z4115,Z7703,(R u71 Z320 71)⟩,⟨Z1121,(R (R Z5346 u90 90) u114 114),Z1121,Z1121⟩,⟨(R u71 Z2007 71),(R Z6626 u98 98),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),(R (R Z7148 u98 98) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4400 u114 114),(R (R Z7808 u98 98) u108 108),(R u76 Z589 76)⟩,⟨(R Z1393 u75 75),(R (R Z5531 u63 63) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z6804,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3333,(R Z7290 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z739 71),(R Z4938 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1652,(R Z5762 u114 114),Z1652,Z1652⟩,⟨Z2484,Z6890,Z2484,Z2484⟩,⟨Z3533,(R Z7448 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z141,Z3778,(R Z7594 u28 28),Z141⟩,⟨(R u20 Z980 20),(R Z5252 u114 114),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1876,Z6382,Z1876,Z1876⟩,⟨(R u117 Z2761 117),(R Z7051 u75 75),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z342 7),Z4228,(R Z7727 u108 108),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2042 56),Z6716,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3022 57),(R Z7173 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z632,Z4548,(R Z7843 u108 108),Z632⟩,⟨Z1490,(R (R Z5571 u63 63) u127 127),Z1490,Z1490⟩,⟨(R Z2320 u46 46),(R Z6825 u108 108),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3382,Z7327,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z785 76),Z4969,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1704 65),(R Z5838 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2522 57),(R Z6906 u75 75),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3596,Z7477,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R Z7508 u108 108),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z5014,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u43 43),(R Z6014 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2642,Z6948,Z2642,Z2642⟩⟩,⟨⟨Z269,Z3862,Z7624,Z269⟩,⟨(R Z1070 u87 87),(R (R Z5306 u63 63) u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1937,(R Z6502 u98 98),Z1937,Z1937⟩,⟨(R (R Z2851 u53 53) u63 63),Z7090,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4307 u90 90),(R Z7757 u28 28),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R Z5453 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2093 57),(R Z6753 u75 75),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3123 u108 108),(R Z7221 u75 75),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z680,(R (R Z4648 u63 63) u127 127),Z680,Z680⟩,⟨(R Z1579 u63 63),(R (R Z5637 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2390 126),Z6851,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,Z7383,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3692,(R Z7541 u98 98),(R u65 Z33 65)⟩,⟨(R u20 Z877 20),Z5049,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1822,Z6114,Z1822,Z1822⟩,⟨Z2664,Z6983,Z2664,Z2664⟩⟩,⟨⟨Z298,Z4064,(R Z7682 u108 108),Z298⟩,⟨Z1103,(R Z5330 u90 90),Z1103,Z1103⟩,⟨(R Z1976 u98 98),(R Z6546 u28 28),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u57 Z2941 57),Z7123,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4366 u63 63) u127 127),(R Z7787 u108 108),(R u76 Z477 76)⟩,⟨(R Z1363 u28 28),(R (R Z5502 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2161 u46 46),Z6787,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3302 126),(R (R (R Z7253 u28 28) u75 75) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z705,(R (R Z4707 u63 63) u127 127),Z705,Z705⟩,⟨Z1635,(R (R Z5701 u63 63) u127 127),Z1635,Z1635⟩,⟨(R u107 Z2440 107),(R Z6874 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3505,(R Z7413 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3750,Z7581,(R u65 Z66 65)⟩,⟨Z943,(R (R Z5221 u63 63) u127 127),Z943,Z943⟩,⟨Z1838,Z6239,Z1838,Z1838⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7024,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4120 u63 63) u127 127),(R (R Z7708 u98 98) u108 108),(R u71 Z327 71)⟩,⟨Z1126,(R Z5353 u90 90),Z1126,Z1126⟩,⟨(R u71 Z2016 71),Z6650,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),Z7158,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u108 108),(R (R Z4419 u63 63) u127 127),(R (R Z7813 u98 98) u108 108),(R (R u76 (R Z597 u75 75) 76) u108 108)⟩,⟨(R u76 Z1439 76),(R (R Z5541 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2254,Z6809,Z2254,Z2254⟩,⟨Z3341,(R Z7299 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z751 71),(R Z4945 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1657,Z5769,Z1657,Z1657⟩,⟨Z2495,Z6894,Z2495,Z2495⟩,⟨Z3566,Z7456,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3789,Z7600,(R u76 Z182 76)⟩,⟨(R u20 Z989 20),(R Z5262 u114 114),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1899,Z6398,Z1899,Z1899⟩,⟨(R (R u117 Z2769 117) u125 125),Z7057,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4248,(R Z7736 u28 28),(R u71 Z362 71)⟩,⟨(R u56 Z1191 56),(R (R Z5397 u90 90) u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2057,Z6724,Z2057,Z2057⟩,⟨(R u121 Z3048 121),(R (R Z7184 u75 75) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z644,Z4560,(R Z7851 u108 108),Z644⟩,⟨(R Z1498 u125 125),(R (R Z5586 u63 63) u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2330,Z6832,Z2330,Z2330⟩,⟨Z3388,Z7337,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z791 76),Z4977,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1720,(R (R Z5846 u63 63) u127 127),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6919,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3611,(R Z7483 u108 108),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R Z7514 u98 98),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z5029,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1794,Z6031,Z1794,Z1794⟩,⟨Z2646,(R Z6955 u108 108),Z2646,Z2646⟩⟩,⟨⟨Z285,Z3868,(R Z7639 u108 108),Z285⟩,⟨Z1082,(R Z5315 u90 90),Z1082,Z1082⟩,⟨(R Z1950 u46 46),Z6509,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2884 56),(R Z7097 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R Z436 u75 75),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7762 u28 28),(R Z436 u75 75)⟩,⟨(R u121 Z1276 121),Z5466,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),(R Z6759 u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7232 u75 75),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z687,Z4667,Z687,Z687⟩,⟨(R Z1600 u87 87),(R (R Z5652 u63 63) u127 127),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2401,(R Z6858 u98 98),Z2401,Z2401⟩,⟨Z3452,Z7391,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,Z7555,(R u1 Z37 1)⟩,⟨Z882,(R Z5194 u90 90),Z882,Z882⟩,⟨Z1826,(R Z6138 u98 98),Z1826,Z1826⟩,⟨Z2668,(R (R Z6993 u28 28) u98 98),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z305 7),Z4084,(R Z7690 u28 28),(R u7 Z305 7)⟩,⟨Z1110,(R Z5335 u90 90),Z1110,Z1110⟩,⟨(R u7 Z1986 7),(R Z6562 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),(R Z7132 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4372,(R Z7792 u108 108),(R Z514 u12 12)⟩,⟨Z1372,Z5513,Z1372,Z1372⟩,⟨(R (R Z2186 u98 98) u108 108),Z6794,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3317,(R Z7262 u75 75),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4732 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,(R Z5732 u114 114),Z1640,Z1640⟩,⟨Z2461,(R Z6878 u108 108),Z2461,Z2461⟩,⟨Z3517,Z7428,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z7586,Z88⟩,⟨(R Z967 u84 84),Z5233,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1863,Z6271,Z1863,Z1863⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z7032 u108 108),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z334,Z4200,Z7715,Z334⟩,⟨(R u7 Z1135 7),(R Z5363 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z6686,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7163 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z620,Z4469,Z7825,Z620⟩,⟨Z1464,Z5549,Z1464,Z1464⟩,⟨(R (R Z2266 u12 12) u43 43),Z6813,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3355,Z7308,Z3355,Z3355⟩⟩,⟨⟨Z768,(R (R (R Z4951 u63 63) u90 90) u127 127),Z768,Z768⟩,⟨(R u1 Z1666 1),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2503 u108 108),Z6898,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3572,(R Z7463 u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3827,(R Z7607 u98 98),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,Z5270,Z1023,Z1023⟩,⟨(R u117 Z1905 117),(R Z6411 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7064 u108 108),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4260 u90 90),(R (R Z7742 u28 28) u98 98),(R u71 Z366 71)⟩,⟨(R u56 Z1197 56),(R (R Z5403 u90 90) u114 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2069,(R Z6731 u75 75),Z2069,Z2069⟩,⟨Z3071,(R Z7197 u75 75),Z3071,Z3071⟩⟩,⟨⟨Z650,Z4570,Z650,Z650⟩,⟨(R u126 Z1541 126),Z5603,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2339,Z6837,Z2339,Z2339⟩,⟨Z3415,Z7348,Z3415,Z3415⟩⟩,⟨⟨Z798,Z4983,Z798,Z798⟩,⟨Z1729,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1729,Z1729⟩,⟨Z2581,Z6923,Z2581,Z2581⟩,⟨Z3616,Z7490,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3627,(R Z7497 u108 108),(R u1 Z5 1)⟩,⟨(R u76 Z803 76),(R (R Z4990 u63 63) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1737,(R Z5998 u98 98),Z1737,Z1737⟩,⟨Z2613,Z6933,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3833,Z7615,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1047 u53 53),Z5285,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1924,Z6442,Z1924,Z1924⟩,⟨(R u62 Z2792 62),Z7076,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z386,(R Z4284 u90 90),(R Z7749 u28 28),Z386⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5418,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2079 u120 120),Z6742,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3102,(R Z7204 u75 75),Z3102,Z3102⟩⟩,⟨⟨Z657,(R (R Z4587 u63 63) u127 127),Z657,Z657⟩,⟨Z1554,Z5615,Z1554,Z1554⟩,⟨(R Z2347 u125 125),(R Z6842 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,(R Z7360 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3672,Z7520,(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z5036 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1805 107),Z6058,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2657,Z6966,Z2657,Z2657⟩⟩,⟨⟨Z291,Z3877,(R Z7650 u28 28),Z291⟩,⟨Z1092,(R (R Z5321 u90 90) u114 114),Z1092,Z1092⟩,⟨Z1965,(R Z6518 u108 108),Z1965,Z1965⟩,⟨(R (R u56 Z2899 56) u64 64),Z7112,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z459,Z4330,(R Z7768 u28 28),Z459⟩,⟨Z1296,(R (R Z5487 u63 63) u127 127),Z1296,Z1296⟩,⟨(R u121 Z2126 121),(R Z6775 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),(R Z7242 u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z696,(R Z4687 u114 114),Z696,Z696⟩,⟨Z1606,(R Z5681 u114 114),Z1606,Z1606⟩,⟨(R (R Z2427 u43 43) u63 63),Z6864,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3470,Z7399,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3732,(R Z7562 u108 108),(R u1 Z42 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5202 u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1831,(R Z6178 u75 75),Z1831,Z1831⟩,⟨(R u56 Z2677 56),Z7003,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4100 u114 114),(R Z7695 u28 28),(R u7 Z317 7)⟩,⟨Z1116,(R Z5342 u90 90),Z1116,Z1116⟩,⟨(R u7 Z1995 7),(R Z6611 u98 98),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),(R Z7145 u98 98),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z583 76),Z4396,(R Z7800 u98 98),(R u76 Z583 76)⟩,⟨(R Z1390 u75 75),(R (R Z5520 u63 63) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6800,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3323,(R (R Z7279 u75 75) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z723 7),Z4935,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1649,(R (R Z5746 u63 63) u127 127),Z1649,Z1649⟩,⟨(R (R Z2478 u46 46) u64 64),Z6887,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3527,(R Z7444 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,(R Z7591 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z974 20),Z5242,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1869 u108 108),Z6342,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u117 Z2748 117),(R Z7042 u75 75),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z339 7),Z4223,Z7722,(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R Z5375 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,Z6702,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7168 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z628,Z4528,(R Z7837 u108 108),Z628⟩,⟨Z1484,(R (R Z5565 u63 63) u127 127),Z1484,Z1484⟩,⟨(R Z2316 u46 46),Z6822,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3376,Z7320,Z3376,Z3376⟩⟩,⟨⟨(R Z780 u12 12),Z4964,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1700 65),Z5821,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),(R Z6903 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,(R Z7470 u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R Z7504 u98 98),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R Z5001 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u43 43),Z6007,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2632,Z6940,Z2632,Z2632⟩⟩,⟨⟨Z264,Z3859,Z7621,Z264⟩,⟨(R u117 Z1056 117),(R Z5298 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,(R Z6494 u28 28),Z1931,Z1931⟩,⟨Z2825,Z7084,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),(R Z4294 u90 90),(R Z7754 u28 28),(R u1 Z398 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5430 u63 63) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2083,Z6746,Z2083,Z2083⟩,⟨(R Z3118 u108 108),(R Z7213 u75 75),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4627 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1574,(R (R Z5631 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u126 Z2384 126),(R Z6847 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,(R Z7371 u98 98),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,(R (R Z7527 u28 28) u108 108),(R u65 Z30 65)⟩,⟨Z873,(R Z5042 u114 114),Z873,Z873⟩,⟨Z1819,(R Z6086 u108 108),Z1819,Z1819⟩,⟨Z2661,(R Z6978 u108 108),Z2661,Z2661⟩⟩,⟨⟨Z295,Z3914,(R Z7674 u108 108),Z295⟩,⟨(R Z1100 u30 30),(R Z5327 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1973 u98 98),Z6530,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u57 Z2938 57),(R Z7120 u98 98),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4346 u114 114),Z7776,(R Z464 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5494 u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2151,Z6782,Z2151,Z2151⟩,⟨(R u126 Z3208 126),(R Z7247 u75 75),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z702,(R (R (R Z4691 u63 63) u114 114) u127 127),Z702,Z702⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5692 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),(R Z6870 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3500,(R Z7407 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,Z7573,(R u65 Z62 65)⟩,⟨(R u20 Z921 20),Z5211,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1835,(R (R Z6218 u75 75) u108 108),Z1835,Z1835⟩,⟨(R u20 Z2681 20),(R Z7014 u98 98),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z322 71),Z4116,(R Z7705 u98 98),(R u71 Z322 71)⟩,⟨Z1123,(R Z5347 u90 90),Z1123,Z1123⟩,⟨(R u71 Z2010 71),Z6634,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),(R Z7149 u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u76 (R Z594 u75 75) 76) u108 108),Z4404,(R Z7809 u98 98),(R (R u76 (R Z594 u75 75) 76) u108 108)⟩,⟨(R u76 Z1426 76),Z5532,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z6806,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3335,Z7294,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z740 71),(R Z4939 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1653,Z5763,Z1653,Z1653⟩,⟨Z2488,(R Z6891 u28 28),Z2488,Z2488⟩,⟨Z3534,(R (R Z7449 u28 28) u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3780,(R Z7595 u28 28),(R u20 Z160 20)⟩,⟨(R u20 Z982 20),Z5256,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1893,(R Z6386 u108 108),Z1893,Z1893⟩,⟨(R u117 Z2764 117),Z7054,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4229 u114 114),(R Z7728 u108 108),(R u7 Z343 7)⟩,⟨Z1182,(R Z5390 u90 90),Z1182,Z1182⟩,⟨(R u56 Z2044 56),Z6719,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3033 57),(R (R Z7178 u28 28) u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z635,(R (R Z4551 u63 63) u127 127),(R Z7844 u108 108),Z635⟩,⟨(R Z1495 u125 125),(R Z5575 u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2322,(R Z6829 u28 28),Z2322,Z2322⟩,⟨Z3384,(R Z7328 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z787,Z4971,Z787,Z787⟩,⟨(R Z1706 u98 98),(R Z5841 u114 114),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6911 u75 75),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3606,Z7478,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,Z7510,(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z5015 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1791 u43 43),Z6022,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2643,(R Z6949 u28 28),Z2643,Z2643⟩⟩,⟨⟨Z270,Z3863,(R Z7627 u108 108),Z270⟩,⟨Z1076,(R (R Z5312 u63 63) u127 127),Z1076,Z1076⟩,⟨Z1943,(R Z6503 u98 98),Z1943,Z1943⟩,⟨(R u117 Z2863 117),(R Z7091 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4308 u90 90),(R (R Z7759 u28 28) u108 108),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),(R Z5458 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2100 57),(R (R Z6756 u75 75) u98 98),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7222 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z683,(R Z4651 u114 114),Z683,Z683⟩,⟨Z1580,(R Z5641 u114 114),Z1580,Z1580⟩,⟨(R u126 Z2391 126),(R Z6852 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3447,(R Z7384 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R Z7544 u98 98),(R u65 Z34 65)⟩,⟨(R u20 Z878 20),(R (R Z5050 u63 63) u127 127),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1823,Z6115,Z1823,Z1823⟩,⟨Z2665,Z6986,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z302 7),Z4068,(R Z7683 u108 108),(R u7 Z302 7)⟩,⟨Z1104,(R Z5332 u90 90),Z1104,Z1104⟩,⟨Z1977,(R Z6550 u28 28),Z1977,Z1977⟩,⟨(R u57 Z2942 57),(R Z7124 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4367 u63 63) u127 127),Z7788,(R u76 Z479 76)⟩,⟨(R Z1365 u28 28),(R (R Z5508 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2162 u46 46),Z6788,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3303 126),(R (R Z7255 u28 28) u75 75),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4708 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R (R Z5707 u63 63) u127 127),Z1637,Z1637⟩,⟨(R Z2451 u127 127),Z6875,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3509,Z7417,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,Z7582,(R u65 Z67 65)⟩,⟨Z958,Z5222,Z958,Z958⟩,⟨Z1850,Z6247,Z1850,Z1850⟩,⟨(R u20 Z2686 20),Z7025,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4192 u90 90),Z7712,(R u71 Z329 71)⟩,⟨Z1127,(R Z5356 u90 90),Z1127,Z1127⟩,⟨(R u71 Z2018 71),(R Z6674 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R Z7159 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z4420 u63 63) u127 127),(R Z7815 u98 98),(R (R u76 Z598 76) u108 108)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5543,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2256,(R Z6810 u98 98),Z2256,Z2256⟩,⟨Z3351,Z7301,Z3351,Z3351⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z4946 u90 90) u114 114),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1658,Z5772,Z1658,Z1658⟩,⟨Z2500,Z6895,Z2500,Z2500⟩,⟨Z3568,(R Z7457 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3818,Z7603,(R u76 Z185 76)⟩,⟨(R (R u20 Z992 20) u28 28),Z5266,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u117 Z1900 117),Z6407,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7058 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4250 u63 63) u127 127),(R (R Z7737 u28 28) u108 108),(R u71 Z363 71)⟩,⟨(R u20 Z1193 20),(R Z5398 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2058,Z6725,Z2058,Z2058⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7185 u75 75),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z646,Z4562,Z646,Z646⟩,⟨(R u126 Z1530 126),Z5596,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2332,Z6833,Z2332,Z2332⟩,⟨Z3390,Z7338,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z4978 u63 63) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1723,(R (R Z5852 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6920,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3613,(R Z7484 u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,Z7515,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z5030 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1796 107),Z6038,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2647,Z6957,Z2647,Z2647⟩⟩,⟨⟨Z287,Z3873,Z7641,Z287⟩,⟨Z1083,(R Z5316 u90 90),Z1083,Z1083⟩,⟨Z1952,Z6510,Z1952,Z1952⟩,⟨(R u56 Z2885 56),Z7101,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z440,(R (R (R Z4312 u63 63) u90 90) u127 127),(R (R Z7763 u28 28) u108 108),Z440⟩,⟨(R u121 Z1277 121),(R Z5467 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),(R (R Z6760 u75 75) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3200 126),(R (R Z7234 u75 75) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z689,(R (R Z4670 u63 63) u127 127),Z689,Z689⟩,⟨(R (R Z1601 u87 87) u127 127),Z5655,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2403,(R (R Z6859 u98 98) u108 108),Z2403,Z2403⟩,⟨Z3454,(R Z7392 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R Z7557 u108 108),(R u1 Z38 1)⟩,⟨Z884,(R Z5195 u90 90),Z884,Z884⟩,⟨Z1827,Z6146,Z1827,Z1827⟩,⟨(R u20 Z2670 20),(R Z6995 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z306 7),Z4092,(R Z7691 u28 28),(R u7 Z306 7)⟩,⟨Z1112,(R Z5338 u90 90),Z1112,Z1112⟩,⟨(R u7 Z1987 7),(R Z6586 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),(R Z7135 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4376,Z7794,(R (R Z515 u12 12) u43 43)⟩,⟨Z1376,Z5514,Z1376,Z1376⟩,⟨(R Z2187 u98 98),Z6795,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3318,(R Z7263 u75 75),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z716 7),(R Z4921 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1641,Z5736,Z1641,Z1641⟩,⟨Z2463,(R Z6879 u108 108),Z2463,Z2463⟩,⟨Z3519,(R Z7434 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3757,Z7587,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5234 u63 63) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R Z1865 u98 98) u108 108),Z6286,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7033 u108 108),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u7 Z335 7),Z4211,Z7718,(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R Z5366 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R Z6690 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7164,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z621,(R (R Z4510 u63 63) u127 127),(R Z7827 u108 108),Z621⟩,⟨(R Z1469 u30 30),(R (R Z5550 u63 63) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6814 u108 108),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3359,Z7309,Z3359,Z3359⟩⟩,⟨⟨Z773,Z4953,Z773,Z773⟩,⟨(R u1 Z1668 1),(R (R Z5782 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2504,Z6899,Z2504,Z2504⟩,⟨Z3574,(R (R Z7464 u98 98) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3828,(R (R Z7608 u98 98) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,(R Z5271 u114 114),Z1025,Z1025⟩,⟨(R u117 Z1909 117),Z6425,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7066,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4272 u90 90),(R (R Z7743 u28 28) u98 98),(R u71 Z367 71)⟩,⟨(R u20 Z1199 20),(R (R Z5406 u90 90) u114 114),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2071,Z6735,Z2071,Z2071⟩,⟨(R Z3092 u64 64),(R (R Z7198 u75 75) u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z651,Z4582,Z651,Z651⟩,⟨(R u126 Z1542 126),Z5606,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2342 u125 125),Z6838,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3417,(R Z7349 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z799,Z4984,Z799,Z799⟩,⟨Z1732,(R (R Z5868 u63 63) u127 127),Z1732,Z1732⟩,⟨Z2582,(R Z6924 u98 98),Z2582,Z2582⟩,⟨Z3617,(R Z7491 u28 28),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,Z7499,(R u1 Z6 1)⟩,⟨Z804,Z4992,Z804,Z804⟩,⟨Z1738,Z6002,Z1738,Z1738⟩,⟨Z2619,Z6934,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3835,Z7618,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1048 u53 53),(R (R Z5291 u63 63) u127 127),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1925,(R Z6455 u28 28),Z1925,Z1925⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7077,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z387,(R Z4288 u90 90),(R (R Z7750 u28 28) u108 108),Z387⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5423,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R Z2080 u120 120),Z6743,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3104,(R (R Z7205 u28 28) u75 75),Z3104,Z3104⟩⟩,⟨⟨Z663,(R (R Z4588 u63 63) u127 127),Z663,Z663⟩,⟨Z1555,(R (R Z5616 u63 63) u127 127),Z1555,Z1555⟩,⟨(R u126 Z2377 126),(R Z6843 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,Z7364,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3675,(R Z7522 u28 28),(R u65 Z26 65)⟩,⟨Z859,Z5037,Z859,Z859⟩,⟨(R u107 Z1808 107),Z6059,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2658,(R Z6967 u108 108),Z2658,Z2658⟩⟩,⟨⟨Z292,Z3878,Z7654,Z292⟩,⟨Z1095,(R Z5322 u90 90),Z1095,Z1095⟩,⟨Z1966,(R Z6519 u108 108),Z1966,Z1966⟩,⟨(R (R u56 Z2900 56) u64 64),Z7113,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z460,Z4332,(R Z7770 u98 98),Z460⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5488 u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),Z6779,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),(R Z7243 u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z699,(R Z4688 u114 114),Z699,Z699⟩,⟨Z1614,Z5685,Z1614,Z1614⟩,⟨(R u107 Z2428 107),(R Z6865 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3471,Z7400,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,Z7567,(R u1 Z43 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5206 u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1832,(R Z6179 u75 75),Z1832,Z1832⟩,⟨(R u56 Z2678 56),(R Z7005 u108 108),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4102,(R Z7696 u28 28),(R u71 Z318 71)⟩,⟨Z1118,(R Z5344 u90 90),Z1118,Z1118⟩,⟨(R u7 Z1996 7),(R (R Z6614 u98 98) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),(R Z7146 u98 98),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4397 u114 114),(R Z7801 u98 98),(R u76 Z584 76)⟩,⟨(R Z1391 u75 75),Z5524,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z6801,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3326,(R (R Z7283 u75 75) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4936 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1650,(R (R Z5752 u63 63) u127 127),Z1650,Z1650⟩,⟨(R (R Z2480 u46 46) u64 64),Z6888,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3530,(R (R Z7445 u28 28) u98 98),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3764,(R Z7592 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z976 20),Z5245,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1870 u98 98) u108 108),Z6358,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u117 Z2755 117),(R Z7047 u75 75),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4224,(R Z7723 u108 108),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R (R Z5376 u90 90) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2038 56),Z6710,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3018,Z7170,Z3018,Z3018⟩⟩,⟨⟨Z629,(R Z4530 u114 114),(R Z7838 u108 108),Z629⟩,⟨Z1485,(R Z5566 u114 114),Z1485,Z1485⟩,⟨(R Z2318 u46 46),Z6823,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3378,(R Z7322 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4965 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1701 65),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2515 57),(R Z6904 u75 75),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3593,Z7474,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,Z7506,(R u1 Z13 1)⟩,⟨(R u1 Z817 1),Z5010,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z6010,Z1788,Z1788⟩,⟨Z2635,(R Z6942 u108 108),Z2635,Z2635⟩⟩,⟨⟨Z267,Z3860,Z7622,Z267⟩,⟨(R u117 Z1058 117),(R Z5301 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1934,(R Z6495 u28 28),Z1934,Z1934⟩,⟨(R u56 Z2831 56),(R Z7087 u98 98),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4305 u90 90),(R (R Z7755 u28 28) u108 108),(R u1 Z405 1)⟩,⟨Z1235,(R Z5437 u114 114),Z1235,Z1235⟩,⟨(R u57 Z2089 57),(R Z6749 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3120 u108 108),(R Z7216 u75 75),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4628 u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1577 u63 63),(R Z5632 u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2386 126),Z6849,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,(R Z7375 u98 98),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R Z7529 u28 28),(R u65 Z31 65)⟩,⟨(R u20 Z875 20),(R Z5045 u114 114),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1820,Z6094,Z1820,Z1820⟩,⟨Z2662,Z6980,Z2662,Z2662⟩⟩,⟨⟨Z296,Z4056,Z7675,Z296⟩,⟨(R Z1101 u30 30),(R Z5328 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1974,(R (R Z6538 u28 28) u98 98),Z1974,Z1974⟩,⟨(R u57 Z2939 57),Z7121,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4348 u114 114),Z7782,(R u76 Z467 76)⟩,⟨Z1341,(R Z5497 u114 114),Z1341,Z1341⟩,⟨(R Z2157 u46 46),(R Z6785 u98 98),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3209 126),(R (R Z7251 u28 28) u75 75),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z703,Z4702,Z703,Z703⟩,⟨Z1633,(R Z5696 u114 114),Z1633,Z1633⟩,⟨(R u107 Z2434 107),Z6871,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3501,Z7409,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R Z7578 u28 28),(R u65 Z63 65)⟩,⟨(R u20 Z924 20),Z5212,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1836,(R Z6226 u75 75),Z1836,Z1836⟩,⟨(R u56 Z2683 56),Z7022,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4118 u63 63) u127 127),(R Z7706 u98 98),(R u71 Z324 71)⟩,⟨Z1124,(R Z5350 u90 90),Z1124,Z1124⟩,⟨(R u71 Z2012 71),(R Z6638 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),Z7153,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u108 108),Z4416,(R Z7810 u98 98),(R (R u76 (R Z595 u75 75) 76) u108 108)⟩,⟨Z1427,(R Z5536 u114 114),Z1427,Z1427⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6807,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3337,Z7295,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z745 71),(R Z4942 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1655,(R (R Z5767 u63 63) u127 127),Z1655,Z1655⟩,⟨Z2489,Z6892,Z2489,Z2489⟩,⟨Z3563,(R Z7451 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3782,(R Z7596 u28 28),(R Z163 u12 12)⟩,⟨(R u20 Z983 20),(R (R Z5257 u63 63) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1894 u53 53),Z6394,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7055,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4231 u114 114),Z7730,(R u7 Z344 7)⟩,⟨(R u20 Z1183 20),(R (R Z5391 u90 90) u114 114),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u56 Z2047 56),Z6720,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z3046 121),(R Z7179 u75 75),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z638,Z4558,Z7846,Z638⟩,⟨(R Z1496 u125 125),(R (R (R Z5576 u63 63) u114 114) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2325,Z6830,Z2325,Z2325⟩,⟨Z3385,Z7332,Z3385,Z3385⟩⟩,⟨⟨Z788,Z4972,Z788,Z788⟩,⟨Z1715,(R (R (R Z5842 u63 63) u114 114) u127 127),Z1715,Z1715⟩,⟨(R u121 Z2547 121),(R (R Z6913 u75 75) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3608,(R Z7479 u108 108),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R Z7512 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z5019,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1792,Z6026,Z1792,Z1792⟩,⟨Z2644,Z6950,Z2644,Z2644⟩⟩,⟨⟨Z271,Z3864,(R Z7628 u108 108),Z271⟩,⟨Z1077,(R Z5313 u90 90),Z1077,Z1077⟩,⟨(R Z1948 u46 46),Z6506,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z7093,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4309 u63 63) u90 90) u127 127),(R Z7760 u28 28),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R (R Z5463 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2102 57),(R Z6757 u75 75),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7223 u75 75) u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z685,(R Z4652 u114 114),Z685,Z685⟩,⟨Z1582,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1582,Z1582⟩,⟨(R u126 Z2393 126),Z6854,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3449,Z7386,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z35,Z3707,(R Z7548 u108 108),Z35⟩,⟨(R u20 Z879 20),(R (R Z5056 u63 63) u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1824,Z6122,Z1824,Z1824⟩,⟨Z2666,(R Z6988 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z303 7),Z4080,(R Z7688 u28 28),(R u7 Z303 7)⟩,⟨Z1105,(R Z5333 u90 90),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R (R Z6554 u28 28) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2943 57),Z7126,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4368 u63 63) u127 127),Z7789,(R u76 Z481 76)⟩,⟨Z1368,Z5509,Z1368,Z1368⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z6789 u108 108),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u126 Z3306 126),(R Z7259 u75 75),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4730 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,Z5715,Z1638,Z1638⟩,⟨Z2454,Z6876,Z2454,Z2454⟩,⟨Z3512,Z7418,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3753,Z7583,(R u65 Z69 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z5227,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1851,(R Z6255 u28 28),Z1851,Z1851⟩,⟨Z2700,Z7026,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z331 71),Z4196,Z7713,(R u71 Z331 71)⟩,⟨Z1128,(R Z5361 u90 90),Z1128,Z1128⟩,⟨(R u71 Z2019 71),(R Z6675 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7160,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z599,(R (R Z4466 u63 63) u127 127),Z7821,Z599⟩,⟨Z1447,Z5544,Z1447,Z1447⟩,⟨Z2259,Z6811,Z2259,Z2259⟩,⟨Z3352,(R Z7303 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z758,(R Z4947 u90 90),Z758,Z758⟩,⟨Z1659,(R (R Z5773 u63 63) u127 127),Z1659,Z1659⟩,⟨(R Z2501 u108 108),Z6896,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3569,Z7458,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3823,(R Z7605 u98 98),(R Z190 u84 84)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R Z5267 u63 63) u127 127),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1902,(R Z6409 u28 28),Z1902,Z1902⟩,⟨(R (R u117 Z2771 117) u125 125),Z7059,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4251 u63 63) u127 127),(R Z7739 u28 28),(R u71 Z364 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5401 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2061,Z6726,Z2061,Z2061⟩,⟨(R u121 Z3059 121),(R Z7191 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z647,Z4563,Z647,Z647⟩,⟨(R u126 Z1535 126),(R (R Z5597 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2334,Z6834,Z2334,Z2334⟩,⟨Z3412,(R Z7339 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z796 76),Z4979,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1724,(R Z5855 u114 114),Z1724,Z1724⟩,⟨Z2576,Z6921,Z2576,Z2576⟩,⟨Z3614,Z7486,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,Z7516,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z5031,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1797,Z6042,Z1797,Z1797⟩,⟨Z2649,Z6960,Z2649,Z2649⟩⟩,⟨⟨Z288,Z3874,(R Z7646 u28 28),Z288⟩,⟨Z1086,(R Z5317 u90 90),Z1086,Z1086⟩,⟨Z1953,Z6511,Z1953,Z1953⟩,⟨(R u56 Z2888 56),Z7102,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z447,Z4316,(R (R Z7764 u28 28) u108 108),Z447⟩,⟨(R u121 Z1279 121),(R (R Z5472 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6772,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3201 126),(R (R Z7238 u28 28) u75 75),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z692,(R (R Z4671 u63 63) u127 127),Z692,Z692⟩,⟨(R (R Z1603 u87 87) u127 127),Z5661,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2405,(R Z6861 u98 98),Z2405,Z2405⟩,⟨Z3456,(R Z7393 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,Z7558,(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5196 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1828,Z6151,Z1828,Z1828⟩,⟨(R u56 Z2671 56),(R Z6996 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z314 7),Z4093,(R Z7692 u28 28),(R u7 Z314 7)⟩,⟨Z1113,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1113,Z1113⟩,⟨(R u7 Z1990 7),Z6594,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),Z7139,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4382,Z7796,(R (R Z517 u12 12) u43 43)⟩,⟨Z1378,(R Z5515 u114 114),Z1378,Z1378⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6796 u28 28),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3319,(R (R Z7269 u75 75) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z719 7),Z4924,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1642,(R (R Z5737 u63 63) u127 127),Z1642,Z1642⟩,⟨Z2472,(R Z6884 u75 75),Z2472,Z2472⟩,⟨Z3521,Z7438,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,(R Z7588 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z969 u87 87),Z5239,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z1866 u98 98) u108 108),Z6294,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7034,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4212,(R Z7719 u108 108),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R Z5371 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,(R Z6691 u108 108),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7165,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z623,(R (R Z4512 u63 63) u127 127),(R Z7828 u108 108),Z623⟩,⟨(R Z1470 u30 30),Z5559,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2295,Z6816,Z2295,Z2295⟩,⟨Z3372,(R Z7310 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z774,Z4958,Z774,Z774⟩,⟨(R u1 Z1672 1),(R (R Z5788 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2505 u108 108),Z6900,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3575,(R Z7465 u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3829,Z7612,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1028,Z5272,Z1028,Z1028⟩,⟨(R u117 Z1911 117),Z6426,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7070,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4274 u90 90),(R (R (R Z7744 u28 28) u98 98) u108 108),(R u71 Z368 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2074,Z6737,Z2074,Z2074⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7199 u75 75),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z652,Z4584,Z652,Z652⟩,⟨(R u126 Z1546 126),(R (R Z5607 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2344 u125 125),(R Z6839 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3420,(R Z7356 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z800,(R Z4985 u114 114),Z800,Z800⟩,⟨Z1734,Z5899,Z1734,Z1734⟩,⟨Z2584,Z6926,Z2584,Z2584⟩,⟨Z3618,(R Z7493 u98 98),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z7501,(R u1 Z7 1)⟩,⟨Z808,(R Z4996 u114 114),Z808,Z808⟩,⟨Z1765,Z6005,Z1765,Z1765⟩,⟨Z2620,Z6937,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,(R Z7619 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u53 53),(R Z5292 u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1928,Z6470,Z1928,Z1928⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7078 u108 108),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4290 u90 90) u114 114),(R Z7752 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1232 u87 87) u120 120),Z5424,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R Z2081 u120 120),(R Z6744 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3106,(R Z7209 u75 75),Z3106,Z3106⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4623,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1556,(R Z5626 u114 114),Z1556,Z1556⟩,⟨(R u126 Z2380 126),(R (R Z6844 u28 28) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,(R Z7366 u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,(R Z7525 u28 28),(R u65 Z28 65)⟩,⟨Z864,Z5040,Z864,Z864⟩,⟨Z1814,(R Z6071 u98 98),Z1814,Z1814⟩,⟨Z2659,(R Z6972 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z293,Z3879,(R Z7661 u98 98),Z293⟩,⟨(R Z1097 u30 30),(R Z5325 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1971 u98 98),Z6526,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7114 u108 108),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),Z4340,(R Z7771 u98 98),(R Z461 u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5492,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2136,Z6780,Z2136,Z2136⟩,⟨(R u126 Z3206 126),(R (R Z7244 u75 75) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z700,(R (R (R Z4689 u63 63) u114 114) u127 127),Z700,Z700⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5686 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2429,Z6867,Z2429,Z2429⟩,⟨Z3472,Z7405,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R Z7568 u28 28),(R u1 Z44 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5207 u63 63) u90 90) u127 127),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1833,(R Z6190 u75 75),Z1833,Z1833⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7010 u98 98),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4113,Z7699,(R u71 Z319 71)⟩,⟨Z1119,(R Z5345 u90 90),Z1119,Z1119⟩,⟨(R u7 Z1997 7),(R Z6622 u98 98),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),(R Z7147 u98 98),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4399 u114 114),(R Z7806 u98 98),(R u76 Z586 76)⟩,⟨(R Z1392 u75 75),(R Z5526 u114 114),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z6802 u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3328,(R (R Z7288 u75 75) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z733 71),(R Z4937 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1651,Z5761,Z1651,Z1651⟩,⟨Z2482,Z6889,Z2482,Z2482⟩,⟨Z3531,(R Z7447 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R (R Z7593 u28 28) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z977 20),(R (R Z5246 u63 63) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1871,Z6359,Z1871,Z1871⟩,⟨(R u117 Z2758 117),(R (R Z7049 u75 75) u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4227,Z7725,(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R Z5380 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,Z6713,Z2041,Z2041⟩,⟨(R u57 Z3020 57),Z7172,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z631,(R Z4532 u114 114),(R Z7839 u108 108),Z631⟩,⟨Z1487,Z5570,Z1487,Z1487⟩,⟨(R Z2319 u46 46),Z6824,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3380,Z7326,Z3380,Z3380⟩⟩,⟨⟨(R Z784 u12 12),Z4966,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1703 65),(R (R Z5837 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2521 57),(R Z6905 u75 75),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3595,(R Z7475 u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,Z7507,(R u1 Z14 1)⟩,⟨(R u1 Z821 1),(R (R Z5011 u63 63) u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1789 u43 43),Z6011,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2640,Z6947,Z2640,Z2640⟩⟩,⟨⟨Z268,Z3861,(R Z7623 u108 108),Z268⟩,⟨(R u117 Z1067 117),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1936,Z6498,Z1936,Z1936⟩,⟨(R u56 Z2832 56),Z7089,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4306 u90 90),(R Z7756 u28 28),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R (R Z5442 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2091 57),(R Z6752 u75 75),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3121 u108 108),(R (R Z7217 u28 28) u75 75),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z679,(R (R Z4647 u63 63) u127 127),Z679,Z679⟩,⟨(R Z1578 u63 63),Z5633,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2388 126),Z6850,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,Z7377,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,Z7533,(R u65 Z32 65)⟩,⟨(R u20 Z876 20),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1821,Z6098,Z1821,Z1821⟩,⟨Z2663,(R Z6982 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z297,(R Z4060 u90 90),Z7676,Z297⟩,⟨(R Z1102 u30 30),(R Z5329 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1975 u98 98),(R Z6542 u28 28),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u57 Z2940 57),Z7122,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4362,(R Z7783 u108 108),(R u76 Z470 76)⟩,⟨Z1358,(R (R (R Z5498 u63 63) u114 114) u127 127),Z1358,Z1358⟩,⟨(R Z2159 u46 46),Z6786,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R (R Z7252 u28 28) u75 75),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z704,(R (R Z4706 u63 63) u127 127),Z704,Z704⟩,⟨Z1634,(R (R (R Z5697 u63 63) u114 114) u127 127),Z1634,Z1634⟩,⟨(R u107 Z2438 107),Z6872,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3503,Z7412,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,Z7579,(R u65 Z64 65)⟩,⟨(R u20 Z926 20),(R Z5216 u114 114),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1837,Z6234,Z1837,Z1837⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7023 u108 108),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4119 u63 63) u127 127),(R Z7707 u98 98),(R u71 Z326 71)⟩,⟨Z1125,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1125,Z1125⟩,⟨(R u71 Z2013 71),Z6646,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),Z7155,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u108 108),(R (R Z4418 u63 63) u127 127),(R (R Z7812 u98 98) u108 108),(R (R u76 (R Z596 u75 75) 76) u108 108)⟩,⟨(R u76 Z1430 76),Z5540,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2253,(R Z6808 u28 28),Z2253,Z2253⟩,⟨Z3339,Z7298,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z746 71),(R Z4944 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1656,(R Z5768 u114 114),Z1656,Z1656⟩,⟨Z2490,(R Z6893 u98 98),Z2490,Z2490⟩,⟨Z3564,Z7455,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3783,Z7599,(R u76 Z178 76)⟩,⟨(R u20 Z986 20),Z5258,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1898,Z6395,Z1898,Z1898⟩,⟨(R (R u117 Z2767 117) u125 125),Z7056,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4232 u114 114),(R Z7735 u28 28),(R u71 Z361 71)⟩,⟨(R u20 Z1187 20),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2052,(R Z6723 u98 98),Z2052,Z2052⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7182 u75 75),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z641,Z4559,(R Z7849 u108 108),Z641⟩,⟨(R Z1497 u125 125),(R (R Z5580 u63 63) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2328,(R Z6831 u98 98),Z2328,Z2328⟩,⟨Z3386,(R Z7333 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z790 76),(R Z4973 u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1717,Z5845,Z1717,Z1717⟩,⟨(R u121 Z2548 121),Z6918,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,Z7481,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7513,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R (R Z5020 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1793 107),Z6030,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2645,Z6953,Z2645,Z2645⟩⟩,⟨⟨Z272,Z3866,Z7637,Z272⟩,⟨Z1079,(R Z5314 u90 90),Z1079,Z1079⟩,⟨(R Z1949 u46 46),Z6507,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2881 56),Z7096,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z7761 u28 28),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),Z5465,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6758 u75 75),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z3181 62),(R Z7227 u75 75),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z686,Z4666,Z686,Z686⟩,⟨Z1591,(R (R Z5646 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u126 Z2394 126),(R Z6856 u98 98),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3451,Z7390,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R Z7553 u108 108),(R u1 Z36 1)⟩,⟨(R u20 Z880 20),(R Z5193 u90 90),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1825,Z6126,Z1825,Z1825⟩,⟨(R u56 Z2667 56),Z6990,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4082,(R (R Z7689 u28 28) u98 98),(R u7 Z304 7)⟩,⟨Z1106,(R (R Z5334 u90 90) u114 114),Z1106,Z1106⟩,⟨(R u7 Z1984 7),(R (R Z6555 u28 28) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2944 57),(R Z7131 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4370,(R Z7791 u108 108),(R Z491 u90 90)⟩,⟨Z1369,Z5511,Z1369,Z1369⟩,⟨(R Z2185 u108 108),Z6793,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7261 u75 75) u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4731 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1639,(R (R Z5716 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2459,Z6877,Z2459,Z2459⟩,⟨Z3515,(R Z7419 u108 108),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3754,(R Z7584 u108 108),(R Z87 u98 98)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5229 u114 114),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1854,Z6269,Z1854,Z1854⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z7031 u108 108),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4199,(R Z7714 u108 108),(R (R u71 Z333 71) u87 87)⟩,⟨(R u7 Z1132 7),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z6682,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2965,Z7161,Z2965,Z2965⟩⟩,⟨⟨Z609,(R (R Z4467 u63 63) u127 127),(R Z7823 u108 108),Z609⟩,⟨Z1461,(R Z5545 u114 114),Z1461,Z1461⟩,⟨(R (R Z2264 u12 12) u43 43),Z6812,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3353,Z7307,Z3353,Z3353⟩⟩,⟨⟨Z761,(R Z4950 u90 90),Z761,Z761⟩,⟨(R u1 Z1663 1),(R Z5774 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2502 u108 108),(R Z6897 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3570,(R Z7462 u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z194,Z3824,(R Z7606 u98 98),Z194⟩,⟨(R (R u20 Z996 20) u28 28),Z5269,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u117 Z1903 117),(R Z6410 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2772,Z7062,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z365 71),(R Z4254 u90 90),(R (R Z7741 u28 28) u98 98),(R u71 Z365 71)⟩,⟨Z1196,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1196,Z1196⟩,⟨Z2067,(R Z6727 u108 108),Z2067,Z2067⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7196 u75 75),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z649,Z4564,Z649,Z649⟩,⟨(R u126 Z1536 126),(R Z5602 u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2336,(R Z6835 u108 108),Z2336,Z2336⟩,⟨Z3413,Z7347,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z797 76),Z4981,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1726,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1726,Z1726⟩,⟨Z2579,(R Z6922 u28 28),Z2579,Z2579⟩,⟨Z3615,Z7489,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,Z7517,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z5034,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1799 107),Z6046,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2652,(R Z6961 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z289,Z3875,(R Z7647 u28 28),Z289⟩,⟨Z1088,(R Z5319 u90 90),Z1088,Z1088⟩,⟨Z1954,Z6514,Z1954,Z1954⟩,⟨(R u56 Z2894 56),Z7105,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z450,Z4322,(R (R Z7765 u28 28) u108 108),Z450⟩,⟨(R u121 Z1280 121),Z5481,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6773,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3202 126),(R (R Z7240 u75 75) u98 98),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z693,(R Z4674 u114 114),Z693,Z693⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5662 u63 63) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2423 u43 43),(R Z6862 u98 98),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3458,(R Z7394 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,Z7559,(R u1 Z40 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5197 u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1829,(R Z6154 u108 108),Z1829,Z1829⟩,⟨(R u56 (R u20 Z2673 20) 56),(R (R Z6997 u28 28) u108 108),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4095,(R (R Z7693 u28 28) u108 108),(R u7 Z315 7)⟩,⟨Z1114,(R Z5340 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R Z6602 u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2948 57),(R Z7141 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4384,(R Z7798 u98 98),(R (R Z518 u12 12) u43 43)⟩,⟨Z1385,Z5516,Z1385,Z1385⟩,⟨(R u107 Z2226 107),(R Z6798 u98 98),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3321,(R (R Z7270 u75 75) u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z720 7),Z4930,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1643,(R Z5741 u114 114),Z1643,Z1643⟩,⟨(R (R Z2475 u46 46) u64 64),Z6885,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3522,(R Z7440 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R (R Z7589 u28 28) u98 98),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z971 20),Z5240,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1867 u98 98),(R Z6333 u108 108),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7037 u75 75),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4215,Z7720,(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2031,(R Z6694 u108 108),Z2031,Z2031⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7166,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z625,Z4516,Z7834,Z625⟩,⟨(R Z1472 u30 30),(R Z5560 u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2310,Z6818,Z2310,Z2310⟩,⟨Z3373,Z7314,Z3373,Z3373⟩⟩,⟨⟨Z778,Z4959,Z778,Z778⟩,⟨Z1680,(R Z5817 u114 114),Z1680,Z1680⟩,⟨(R Z2506 u108 108),(R Z6901 u75 75),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3579,(R Z7466 u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3830,Z7613,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,Z5275,Z1044,Z1044⟩,⟨(R u117 Z1914 117),Z6427,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 Z2789 62),(R Z7072 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4276 u90 90),(R (R Z7746 u28 28) u98 98),(R u71 Z369 71)⟩,⟨Z1222,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1222,Z1222⟩,⟨(R Z2077 u120 120),(R Z6740 u98 98),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7200 u75 75),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z653,(R (R Z4585 u63 63) u127 127),Z653,Z653⟩,⟨(R Z1547 u90 90),Z5610,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2345 u125 125),(R (R Z6840 u28 28) u98 98),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3422,(R Z7357 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z801 76),Z4986,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1735,Z5947,Z1735,Z1735⟩,⟨Z2585,Z6927,Z2585,Z2585⟩,⟨Z3619,Z7495,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38642 ok38642)
