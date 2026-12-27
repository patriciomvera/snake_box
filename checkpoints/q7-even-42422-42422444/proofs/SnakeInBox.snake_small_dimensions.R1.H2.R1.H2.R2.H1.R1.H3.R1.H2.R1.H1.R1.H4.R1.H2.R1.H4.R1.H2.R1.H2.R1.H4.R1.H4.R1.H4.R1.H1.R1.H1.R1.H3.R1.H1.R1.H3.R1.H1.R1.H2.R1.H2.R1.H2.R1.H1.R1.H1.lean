import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s38737 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94566456066059) (lf 882806693846089776) (lf 90117)) (node (lf 106113677893785) (lf 864785694911365164) (lf 106113677893785) (lf 106113677893785)) (node (lf 117111478853827) (lf 1080983765792981082) (lf 117111478853827) (lf 117111478853827)) (node (lf 4353927054535982596134) (lf 1130525565549002822) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 221195) (lf 1117009264881107028) (lf 221195) (lf 221195)) (node (lf 12416508069) (lf 9150593965840568942644) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 1130534357481406472) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194289) (lf 8781415865796572561416) (lf 16175194289) (lf 16175194289))) (node (node (lf 10403094675) (lf 864774695634288664) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333661712) (lf 136347898544186) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5704933443) (lf 16845176854) (lf 5704933443) (lf 5704933443)) (node (lf 3187075) (lf 101164465848332) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897477251082) (lf 7822194192156302082076) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 8855473093253559795784) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 1130514568285077542) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 7453205266386399789082) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 109960223064122) (lf 111063023288394) (lf 1204359)) (node (lf 2886000675) (lf 1035922479409578028) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 1080989262411546724) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 5682227753418909384712) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552966797) (lf 1117015861950873696) (lf 112711552966797) (lf 112711552966797)) (node (lf 58826892337187) (lf 918839882200645690) (lf 58826892337187) (lf 58826892337187)) (node (lf 13758980237) (lf 138001058463756) (lf 13758980237) (lf 13758980237)) (node (lf 2056403) (lf 8781532959386884407304) (lf 2056403) (lf 2056403))) (node (node (lf 117108257235091) (lf 8412580072309605793816) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607889) (lf 8265123235300205346880) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916741) (lf 134700510019610) (lf 14295916741) (lf 14295916741)) (node (lf 3178765) (lf 7231844334202947633172) (lf 3178765) (lf 3178765))) (node (node (lf 17594132414476) (lf 8412580074508629049372) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953575583) (lf 8855464088253328293964) (lf 12953575583) (lf 12953575583)) (node (lf 14967070879) (lf 138000118644778) (lf 14967070879) (lf 14967070879)) (node (lf 3162467) (lf 828753601639006240) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630683653) (lf 1008911876090232843) (lf 4630683653) (lf 4630683653)) (node (lf 55528894275619) (lf 8043645206227906461748) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503777987) (lf 1103458883646619656) (lf 15503777987) (lf 15503777987)) (node (lf 16175177933) (lf 666607518621007880) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302663) (lf 8456585227) (lf 1302663) (lf 1302663)) (node (lf 26391299309604) (lf 109959619084346) (lf 26391299309604) (lf 26391299309604)) (node (lf 1695947) (lf 1130494775867523092) (lf 1695947) (lf 1695947)) (node (lf 8121139304) (lf 7010429357724455305228) (lf 8121139304) (lf 8121139304))) (node (node (lf 7822230218758660702340) (lf 9150503878454858579992) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557064724) (lf 1035933474525855808) (lf 3557064724) (lf 3557064724)) (node (lf 2040009) (lf 1103503965234642976) (lf 2040009) (lf 2040009)) (node (lf 3277079) (lf 8191246162823429537812) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 8855419025868775440412) (lf 1302559) (lf 1302559)) (node (lf 869299194036617376) (lf 1008922873220038740) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 17248821409) (lf 138001461477438) (lf 17248821409) (lf 17248821409)) (node (lf 702645113813434392) (lf 8191237162221244547104) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 581639) (lf 1117002666804314123) (lf 581639) (lf 581639)) (node (lf 15369281669) (lf 8265096207105371308084) (lf 15369281669) (lf 15369281669)) (node (lf 1646789) (lf 1103478674856214536) (lf 1646789) (lf 1646789)) (node (lf 132507192058063) (lf 7453205256490795139080) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879456909) (lf 7822194189957278826520) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 123152416636986) (lf 11879702695) (lf 11879702695)) (node (lf 16174915785) (lf 137999715434518) (lf 16174915785) (lf 16174915785)) (node (lf 69826975227999) (lf 6493974566855176880140) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 101715094446217) (lf 9150593950447406153752) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515701) (lf 954873080621727816) (lf 1515701) (lf 1515701)) (node (lf 51683154083914) (lf 1130512369127571492) (lf 51683154083914) (lf 51683154083914)) (node (lf 3260711) (lf 891803990382395414) (lf 3260711) (lf 3260711))) (node (node (lf 14966841503) (lf 1116978477951549468) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 8412724223781565628506) (lf 14161600707) (lf 14161600707)) (node (lf 55531914428452) (lf 1130525565012131902) (lf 55531914428452) (lf 55531914428452)) (node (lf 900805696441352220) (lf 882806693175001126) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 286727) (lf 954862086109429812) (lf 1071957878195994672) (lf 286727)) (node (lf 106113677861009) (lf 9150503889449974857772) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377182403) (lf 9150612004428334268512) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 1130534361642156102) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42333143965709) (lf 1035947770123173978) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416508041) (lf 9150611980239078457396) (lf 12416508041) (lf 12416508041)) (node (lf 119860593524939) (lf 137998104707084) (lf 119860593524939) (lf 119860593524939)) (node (lf 974947) (lf 7453277314084833198088) (lf 974947) (lf 974947))) (node (node (lf 945853788618653843) (lf 981868287690752024) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12953460911) (lf 900825485704495168) (lf 12953460911) (lf 12953460911)) (node (lf 14295916739) (lf 1130493676758532122) (lf 14295916739) (lf 14295916739)) (node (lf 3252619) (lf 882782499758440460) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 8043591149838238384156) (lf 120407060603027) (lf 120407060603027)) (node (lf 34088820228122) (lf 1117002666804592712) (lf 34088820228122) (lf 34088820228122)) (node (lf 14832738461) (lf 1103512761730449446) (lf 14832738461) (lf 14832738461)) (node (lf 3162439) (lf 828755800259641370) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 125351036928011) (lf 8191246189211708604484) (lf 1597587)) (node (lf 11208532131) (lf 1080958476085968940) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1080989263351119972) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 7231754255613330292744) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918828892453732493) (lf 125351439925259) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 10994736881380184383498) (lf 1026926274868150330) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 13758931085) (lf 1130512367516958732) (lf 13758931085) (lf 13758931085)) (node (lf 1728691) (lf 8781541966586139164680) (lf 1728691) (lf 1728691))) (node (node (lf 99516339658901) (lf 864774699795087384) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187619) (lf 8855419045659984740416) (lf 3557187619) (lf 3557187619)) (node (lf 14295802005) (lf 1103473178908606496) (lf 14295802005) (lf 14295802005)) (node (lf 3162383) (lf 7453223277486374420500) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397517) (lf 864776898818342940) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362584112) (lf 9150621000632472748108) (lf 4362584112) (lf 4362584112)) (node (lf 6510329888) (lf 1130507971886301232) (lf 6510329888) (lf 6510329888)) (node (lf 3244399) (lf 765699904562872352) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074084997) (lf 1080969471201902603) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 8855301945472603127860) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259987013) (lf 134699301388296) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906480301) (lf 882780298318888968) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695903) (lf 6641530511643681980440) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 112158642372666) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 134702523645972) (lf 13893198023) (lf 13893198023)) (node (lf 140754200461496) (lf 8191020978444014092300) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10256524826167014998022) (lf 8486457120597125791768) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1098979476296319124) (lf 1080969471202246720) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711950549) (lf 1103512761327796256) (lf 16711950549) (lf 16711950549)) (node (lf 3195163) (lf 1071938082557460500) (lf 3195163) (lf 3195163))) (node (node (lf 6375612447) (lf 8855446047466539712540) (lf 6375612447) (lf 6375612447)) (node (lf 1153027619828400288) (lf 9150611997831264501844) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7181492323) (lf 134703731900490) (lf 7181492323) (lf 7181492323)) (node (lf 954846692946640920) (lf 909815092638990368) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1122313) (lf 1026932874287022156) (lf 1122313) (lf 1122313)) (node (lf 125906229436549) (lf 9150539922645040398388) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 1103486371437723656) (lf 1663051) (lf 1663051)) (node (lf 1080995317645164718) (lf 7231862342004387381256) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187977) (lf 7084360455804573614104) (lf 1187977) (lf 1187977)) (node (lf 12819226795) (lf 125351439925306) (lf 12819226795) (lf 12819226795)) (node (lf 16174915729) (lf 138000520839190) (lf 16174915729) (lf 16174915729)) (node (lf 69826908110942) (lf 8191075021639542636556) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 10805780617) (lf 8855464059666025971736) (lf 10805780617) (lf 10805780617)) (node (lf 12953526425) (lf 9150566955237920948296) (lf 12953526425) (lf 12953526425)) (node (lf 122610245001371) (lf 134701181108260) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195179) (lf 108863999754262) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293663) (lf 8412526040109193527340) (lf 53330676293663) (lf 53330676293663)) (node (lf 1613893) (lf 8486529214475047567450) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260004) (lf 1103490773510832196) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1035913685262712860) (lf 101166210678822) (lf 1035913685262712860) (lf 1035913685262712860))))) (node (node (node (node (lf 286739) (lf 1026919677798285323) (lf 104465953521726) (lf 286739)) (node (lf 8264866511433774596240) (lf 8265123224305089069100) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 117111478853765) (lf 1117015860944126048) (lf 117111478853765) (lf 117111478853765)) (node (lf 127008761233574) (lf 1130534361910591562) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 81000834017446539126980612) (lf 1080983764853276683) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589961) (lf 9150620987438333214772) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 1103472078054785036) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 909828288926007304) (lf 811059) (lf 811059))) (node (node (lf 29139004497941) (lf 83569997725720) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686289) (lf 8412634137495366893632) (lf 11879686289) (lf 11879686289)) (node (lf 1728659) (lf 138001058578458) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 8781559983183671934988) (lf 3318163) (lf 3318163))) (node (node (lf 119857237680274) (lf 8855247889082935050268) (lf 119857237680274) (lf 119857237680274)) (node (lf 69823350956091) (lf 1117002667207360584) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701903) (lf 134702523826218) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293511) (lf 909828290133966874) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 136347495383047) (lf 1071964470836527172) (lf 872488965)) (node (lf 11476983971) (lf 1080958477025542188) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 126452293779558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860028488) (lf 630578721601978376) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 647185) (lf 125352782102539) (lf 647185) (lf 647185)) (node (lf 11678351531) (lf 105561572507706) (lf 11678351531) (lf 11678351531)) (node (lf 8707854107422429315212) (lf 134699570495500) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007253) (lf 666609712141336588) (lf 2007253) (lf 2007253))) (node (node (lf 117110136316053) (lf 8412616101106624823320) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 8486511185782886891584) (lf 12148170915) (lf 12148170915)) (node (lf 14899888326) (lf 134702523744288) (lf 14899888326) (lf 14899888326)) (node (lf 3293455) (lf 7305703368091958116372) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682645) (lf 918820094346887196) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691389089) (lf 1117004866230616140) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843423) (lf 1130512369932877872) (lf 1843423) (lf 1843423)) (node (lf 3162487) (lf 891813892027105312) (lf 3162487) (lf 3162487)))) (node (node (node (lf 13221601413) (lf 918844284206678088) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499043) (lf 8265042163909842763828) (lf 99517413499043) (lf 99517413499043)) (node (lf 57179504164932) (lf 1103469878763061256) (lf 57179504164932) (lf 57179504164932)) (node (lf 69826572574827) (lf 828747002958528520) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1140957193) (lf 8043483061248158040088) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577741) (lf 1026940568519524410) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 1130512368053829652) (lf 16040714439) (lf 16040714439)) (node (lf 2056413) (lf 101164465176588) (lf 2056413) (lf 2056413))) (node (node (lf 1253401) (lf 8265123213309972791320) (lf 1253401) (lf 1253401)) (node (lf 12819308711) (lf 1080969472141819968) (lf 12819308711) (lf 12819308711)) (node (lf 16711852185) (lf 1130496975964553252) (lf 16711852185) (lf 16711852185)) (node (lf 3178785) (lf 792721498568917014) (lf 3178785) (lf 3178785))) (node (node (lf 4228112407) (lf 9150611967044938924060) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 9150621005030519259220) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 16443179112) (lf 15369789603) (lf 15369789603)) (node (lf 1035911484024225803) (lf 828759099465662500) (lf 1035911484024225803) (lf 1035911484024225803)))) (node (node (node (lf 9740205138888510980100) (lf 112158642372619) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1324114368157466630) (lf 8486484157588052852788) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 58829979623499) (lf 1103490769484300296) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 828753600028393480) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 8043591147639215128600) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 1080990361923141690) (lf 16040583343) (lf 16040583343)) (node (lf 1080987069697327304) (lf 134703328296982) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 17249018097) (lf 828753600296828940) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269787) (lf 9150620972045170425880) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 9150593976835685220424) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029609626) (lf 1130500274633703462) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211569) (lf 999906875724562454) (lf 3211569) (lf 3211569))) (node (node (lf 53328528744465) (lf 981879282807029804) (lf 53328528744465) (lf 53328528744465)) (node (lf 46734412161093) (lf 1035947768177016922) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1103503967650562116) (lf 1892455) (lf 1892455)) (node (lf 810742494416699403) (lf 891803992664358950) (lf 810742494416699403) (lf 810742494416699403))))) (node (node (node (node (lf 1106053) (lf 1116991671687872523) (lf 1071964475802632260) (lf 1106053)) (node (lf 8265006124671490523280) (lf 981879285223211052) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 125907840311429) (lf 1035953265735155812) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755045) (lf 134706147213416) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479126669) (lf 1035951068658057312) (lf 112710479126669) (lf 112710479126669)) (node (lf 101166211170440) (lf 98964503085108) (lf 101166211170440) (lf 101166211170440)) (node (lf 5167939596) (lf 1130496974353940492) (lf 5167939596) (lf 5167939596)) (node (lf 2007267) (lf 7305793433487435923464) (lf 2007267) (lf 2007267))) (node (node (lf 83417800140907063963435012) (lf 7379562404179991855128) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030833297) (lf 8486457142587358347328) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704925252) (lf 1103490770692259866) (lf 5704925252) (lf 5704925252)) (node (lf 3227913) (lf 81370839957524) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 981870486714007580) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732696719620923932702) (lf 981896877409255500) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 15101321435) (lf 1130512369530224682) (lf 15101321435) (lf 15101321435)) (node (lf 3260747) (lf 828752502127362080) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1409392645) (lf 8456192011) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 98963160514612) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 1117024657037197418) (lf 127007083520195) (lf 127007083520195)) (node (lf 60480320978986) (lf 7231790284410349322248) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1187975) (lf 1117019159478976523) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 1026930672914726970) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 1130488178797658132) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 6124985642184786214924) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136283269) (lf 9150485864056349065240) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 1026926275271098432) (lf 1482805) (lf 1482805)) (node (lf 1745049) (lf 1130511269347491872) (lf 1745049) (lf 1745049)) (node (lf 3227925) (lf 1071957876316946452) (lf 3227925) (lf 3227925))) (node (node (lf 990879889489084564) (lf 8855392004271011168284) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115288670369) (lf 8486511196778003169364) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843421) (lf 134701986414640) (lf 1843421) (lf 1843421)) (node (lf 83571943604235) (lf 1071957877122252832) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1105927) (lf 1035937874518523976) (lf 1105927) (lf 1105927)) (node (lf 11611185285) (lf 900818889976905780) (lf 11611185285) (lf 11611185285)) (node (lf 110514274869385) (lf 1103473177297993736) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324327) (lf 828750301493461000) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473609) (lf 9150287705672744402968) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907596) (lf 1117012562409111610) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16174932173) (lf 137998642249748) (lf 16174932173) (lf 16174932173)) (node (lf 2007277) (lf 7010456379322219577356) (lf 2007277) (lf 2007277))) (node (node (lf 18143619751945) (lf 981868290106933272) (lf 18143619751945) (lf 18143619751945)) (node (lf 12349489318) (lf 8043735289215570313288) (lf 12349489318) (lf 12349489318)) (node (lf 1794139) (lf 138001058660388) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 999887084514967574) (lf 3195173) (lf 3195173))) (node (node (lf 12819112095) (lf 1035913684658733084) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 116556689129556) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1103489673596534846) (lf 1876069) (lf 1876069)) (node (lf 774704900767711243) (lf 8191246171619522560036) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 10268844169) (lf 1035944471588290644) (lf 10268844169) (lf 10268844169)) (node (lf 1433767) (lf 8412724202890844700724) (lf 1433767) (lf 1433767)) (node (lf 99740291179273090748661770) (lf 1130525561388253192) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584202800) (lf 747672311913824264) (lf 7584202800) (lf 7584202800))) (node (node (lf 5570207763) (lf 810731502924365848) (lf 5570207763) (lf 5570207763)) (node (lf 62125695672337) (lf 136347495776314) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069697294480) (lf 138002265882646) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 17248952513) (lf 828759097855049740) (lf 17248952513) (lf 17248952513))) (node (node (lf 50031738740763) (lf 83571340296216) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526425) (lf 8855464086054305038408) (lf 12953526425) (lf 12953526425)) (node (lf 14832853205) (lf 1103489671985922086) (lf 14832853205) (lf 14832853205)) (node (lf 3162431) (lf 108858631045142) (lf 3162431) (lf 3162431))) (node (node (lf 87046200935750735069642768) (lf 7822284272944942678060) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042021381) (lf 1080983764853407834) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273252903) (lf 1103512763743715396) (lf 57731273252903) (lf 57731273252903)) (node (lf 94565113888779) (lf 999900283755282474) (lf 94565113888779) (lf 94565113888779)))))) (node (node (node (node (node (lf 155653) (lf 98959939239947) (lf 891813893100847152) (lf 155653)) (node (lf 123705863938201) (lf 8486403088396713525292) (lf 123705863938201) (lf 123705863938201)) (node (lf 125907571876035) (lf 1117012562812010586) (lf 125907571876035) (lf 125907571876035)) (node (lf 4058752127208773959718) (lf 134703462809670) (lf 4058752127208773959718) (lf 4058752127208773959718))) (node (node (lf 352267) (lf 116556688949259) (lf 352267) (lf 352267)) (node (lf 11208532105) (lf 1008905281033994292) (lf 11208532105) (lf 11208532105)) (node (lf 120410416439491) (lf 1103463281961631756) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175177905) (lf 828759097586614280) (lf 16175177905) (lf 16175177905))) (node (node (lf 12013707411) (lf 900803493190123544) (lf 12013707411) (lf 12013707411)) (node (lf 1369155863667154960) (lf 7822320312737077985344) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 5704933395) (lf 134706147213334) (lf 5704933395) (lf 5704933395)) (node (lf 3195139) (lf 1071957875780075532) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 8043555121041219354652) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 9150620998433449492552) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304989) (lf 1130525563401519142) (lf 15101304989) (lf 15101304989)) (node (lf 3178821) (lf 8191075029336124031002) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335431) (lf 116553870163979) (lf 1071967774337515594) (lf 1335431)) (node (lf 3422871587) (lf 8855473077860397006892) (lf 3422871587) (lf 3422871587)) (node (lf 8412670170696942895236) (lf 1117018059967381604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642341) (lf 5903588682303826657288) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 774704907479523460) (lf 123153758814219) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 58827831877675) (lf 954868679756480570) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 1130507969470382092) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 7453376393276635529224) (lf 2056371) (lf 2056371))) (node (node (lf 99516339626131) (lf 8486367048604578218008) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497320592) (lf 8412697187890150195264) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916693) (lf 137999044902938) (lf 14295916693) (lf 14295916693)) (node (lf 3195149) (lf 7305631310497920057364) (lf 3195149) (lf 3195149))) (node (node (lf 15944663597068) (lf 8486367050803601473564) (lf 15944663597068) (lf 15944663597068)) (node (lf 105565935485086) (lf 9150611993433217990732) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926708908190) (lf 1130534359763107882) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3228009) (lf 7231871362397781671968) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4630814725) (lf 1026926274868150283) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 8265006135112823734324) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503843527) (lf 1130480481410842632) (lf 15503843527) (lf 15503843527)) (node (lf 16175177901) (lf 720650709317632008) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433735) (lf 131950456062064) (lf 1433735) (lf 1433735)) (node (lf 26391299309580) (lf 981896874993221690) (lf 26391299309580) (lf 26391299309580)) (node (lf 1695943) (lf 1130496974890811412) (lf 1695943) (lf 1695943)) (node (lf 991350) (lf 7231790286609372577804) (lf 991350) (lf 991350))) (node (node (lf 7822230220957683957892) (lf 8043735262827291246616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 8855473088855513284672) (lf 99517816152213) (lf 99517816152213)) (node (lf 1646745) (lf 1130525562998865952) (lf 1646745) (lf 1646745)) (node (lf 3293463) (lf 891794097059708948) (lf 3293463) (lf 3293463))) (node (node (lf 2214846491) (lf 9150566931048665137180) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231119024) (lf 8486529211176512684116) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1859683) (lf 134703329247300) (lf 1859683) (lf 1859683)) (node (lf 810731504870522904) (lf 882793494874718240) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 1122439) (lf 109960223506504) (lf 1122439) (lf 1122439)) (node (lf 99517413499013) (lf 8412670159695316156468) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490495625) (lf 1130500272620437512) (lf 13490495625) (lf 13490495625)) (node (lf 132507192058031) (lf 720650714149552136) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187981) (lf 8043555118842196099096) (lf 1187981) (lf 1187981)) (node (lf 12819243183) (lf 1080987063388209210) (lf 12819243183) (lf 12819243183)) (node (lf 13758963857) (lf 134701314785302) (lf 13758963857) (lf 13758963857)) (node (lf 69826975227967) (lf 828750301761896460) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10268876937) (lf 1008889887871205400) (lf 10268876937) (lf 10268876937)) (node (lf 12416622745) (lf 8265123239698251857992) (lf 12416622745) (lf 12416622745)) (node (lf 51683154083866) (lf 1130514568150859812) (lf 51683154083866) (lf 51683154083866)) (node (lf 3309863) (lf 91266444738582) (lf 3309863) (lf 3309863))) (node (node (lf 999903581619609754) (lf 7379508371979579588652) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 15235342531) (lf 8855446081551400173658) (lf 15235342531) (lf 15235342531)) (node (lf 130307497681093) (lf 134702925938750) (lf 130307497681093) (lf 130307497681093)) (node (lf 954848891969896476) (lf 891813892429758502) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 155659) (lf 954862082686615563) (lf 882802290967740464) (lf 155659)) (node (lf 123708011454617) (lf 8265096202707324796972) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111747322053) (lf 1026943868799320160) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143297191) (lf 1130525565817438282) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42334217805837) (lf 1035947767908483083) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589989) (lf 1026919679543509044) (lf 12416589989) (lf 12416589989)) (node (lf 119860459299010) (lf 1130488178260787212) (lf 119860459299010) (lf 119860459299010)) (node (lf 974931) (lf 792708308187611144) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 1008889885857628184) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 9150485886046581620800) (lf 16174686383) (lf 16174686383)) (node (lf 14295916691) (lf 1130494776270176282) (lf 14295916691) (lf 14295916691)) (node (lf 3260675) (lf 7453376395475658784780) (lf 3260675) (lf 3260675))) (node (node (lf 86871888846994) (lf 8264952078723155656732) (lf 86871888846994) (lf 86871888846994)) (node (lf 32438948806682) (lf 109959619362888) (lf 32438948806682) (lf 32438948806682)) (node (lf 1826911) (lf 1130534359494672422) (lf 1826911) (lf 1826911)) (node (lf 3211591) (lf 7453250302382673575962) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 9060565050) (lf 891820485338775620) (lf 1597603)) (node (lf 11476967587) (lf 1116987273641803820) (lf 11476967587) (lf 11476967587)) (node (lf 56629748359235) (lf 1117018060370149476) (lf 56629748359235) (lf 56629748359235)) (node (lf 13282196226605860044900) (lf 7305541231908302716936) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 918828892453707908) (lf 1080989262411497483) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 10994736881380117200906) (lf 105560230330426) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832738445) (lf 1130514566540247052) (lf 14832738445) (lf 14832738445)) (node (lf 1126034062429536434) (lf 909801898499457032) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 117108525703317) (lf 7822320290746845429784) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 9150566950839874437184) (lf 3557187603) (lf 3557187603)) (node (lf 9003002017000365523092) (lf 1130494776672829472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211535) (lf 828753600833699860) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 9150485866255372320796) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362584096) (lf 1035940072937799756) (lf 4362584096) (lf 4362584096)) (node (lf 6510329888) (lf 1103489672657010736) (lf 6510329888) (lf 6510329888)) (node (lf 3285391) (lf 8781415878990712094752) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 1116998269764829248) (lf 13221568645) (lf 13221568645)) (node (lf 11611185315) (lf 9150449850652492824628) (lf 11611185315) (lf 11611185315)) (node (lf 40136939708425) (lf 137997836271624) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080994217999302828) (lf 891787497707847688) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1695919) (lf 702645108646051864) (lf 1695919) (lf 1695919)) (node (lf 95119232770189) (lf 981901273039798330) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 138001058529300) (lf 14966972619) (lf 14966972619)) (node (lf 2056411) (lf 666609717644263436) (lf 2056411) (lf 2056411))) (node (node (lf 1252013892092182534) (lf 8855392002071987912728) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 9002839869819446395028) (lf 1116998268758081600) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101239449) (lf 1130534359092019232) (lf 15101239449) (lf 15101239449)) (node (lf 3244315) (lf 720660604922314774) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 9150593952646429409308) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 1026937271729553492) (lf 1597507) (lf 1597507)) (node (lf 106993846205060452603936802) (lf 138002266783818) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 1008889888475185176) (lf 828753601907441700) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 40133852274697) (lf 1026932871938015243) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 954862085505450036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 50033081294923) (lf 1130507969201946632) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957436039342) (lf 7305649318299359805448) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 11879587985) (lf 7379508360984463310872) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 1117018059967332410) (lf 16040452267) (lf 16040452267)) (node (lf 16175079625) (lf 16443179030) (lf 16175079625) (lf 16175079625)) (node (lf 69826908110910) (lf 720652913172807692) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 12416458905) (lf 9150611964845915668504) (lf 12416458905) (lf 12416458905)) (node (lf 1515673) (lf 981894678385999944) (lf 1515673) (lf 1515673)) (node (lf 120410684874907) (lf 137999715991588) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244331) (lf 12348882966) (lf 3244331) (lf 3244331))) (node (node (lf 35736342732825) (lf 9150395803058917769260) (lf 35736342732825) (lf 35736342732825)) (node (lf 42336097181763) (lf 8855464095949909688410) (lf 42336097181763) (lf 42336097181763)) (node (lf 1099004218327990436) (lf 1130512371275055172) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1035913683047514123) (lf 1071957877524906022) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 548883) (lf 98963160465419) (lf 1071961177267748926) (lf 548883)) (node (lf 8265006124671624773784) (lf 8486484153190006341676) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 125907571875973) (lf 123153758896224) (lf 125907571875973) (lf 125907571875973)) (node (lf 130857387475110) (lf 134705073422430) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 81000834017453136196747268) (lf 119855828156506) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 828759099600830600) (lf 1035926878798266420) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167988804) (lf 1130493675819008012) (lf 5167988804) (lf 5167988804)) (node (lf 679987) (lf 999900281473581064) (lf 679987) (lf 679987))) (node (node (lf 46731190542357) (lf 1080947480969297944) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686381) (lf 9150503900445091135552) (lf 16174686381) (lf 16174686381)) (node (lf 14698569923) (lf 1130507970409906202) (lf 14698569923) (lf 14698569923)) (node (lf 3350935) (lf 747678904554274836) (lf 3350935) (lf 3350935))) (node (node (lf 119857371898002) (lf 9150395794262824747036) (lf 119857371898002) (lf 119857371898002)) (node (lf 69823350956063) (lf 9150539935839179931724) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701855) (lf 138001058709546) (lf 69825498701855) (lf 69825498701855)) (node (lf 3342663) (lf 101165405372442) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 136348502523962) (lf 909835983359918150) (lf 1409359877)) (node (lf 12013854883) (lf 1116987274044571692) (lf 12013854883) (lf 12013854883)) (node (lf 12027736542807803314182) (lf 9150666050922397696102) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61030076604459) (lf 5682263782215928414216) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253963) (lf 126450951569419) (lf 253963) (lf 253963)) (node (lf 11544125602) (lf 954873077803057210) (lf 11544125602) (lf 11544125602)) (node (lf 1695823) (lf 137998105378828) (lf 1695823) (lf 1695823)) (node (lf 2007221) (lf 5682263784414951669772) (lf 2007221) (lf 2007221))) (node (node (lf 99516339626117) (lf 8486403077401597247512) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 8855446067257749012544) (lf 12148170899) (lf 12148170899)) (node (lf 1843413) (lf 138001058627616) (lf 1843413) (lf 1843413)) (node (lf 3326223) (lf 7453277320681902964756) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682637) (lf 8043735265026314502172) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197744825) (lf 8412697198885266473044) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321377) (lf 1130514568956166192) (lf 15101321377) (lf 15101321377)) (node (lf 3252619) (lf 909828290536620064) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 1008916274136809479) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 8486403092794760036404) (lf 125905692565667) (lf 125905692565667)) (node (lf 57179504148488) (lf 1130491476527284232) (lf 57179504148488) (lf 57179504148488)) (node (lf 62129856929871) (lf 6125039683181291503624) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214731789) (lf 8412417942723020161048) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 1035947767908483130) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 1130514567077117972) (lf 16040845519) (lf 16040845519)) (node (lf 2105589) (lf 891789696731103244) (lf 2105589) (lf 2105589))) (node (node (lf 18143619768341) (lf 8412697165899917639704) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819259559) (lf 1116998269160849472) (lf 12819259559) (lf 12819259559)) (node (lf 15101141145) (lf 1103478676735262756) (lf 15101141145) (lf 15101141145)) (node (lf 3211553) (lf 101165807435798) (lf 3211553) (lf 3211553))) (node (node (lf 6375596055) (lf 1026906485403975708) (lf 6375596055) (lf 6375596055)) (node (lf 5570650179) (lf 1035944470984310868) (lf 5570650179) (lf 5570650179)) (node (lf 15504007363) (lf 16845832296) (lf 15504007363) (lf 15504007363)) (node (lf 1080947482513244184) (lf 792723701350400036) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 9740205143286557491204) (lf 1008922873824018516) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 161635054706694) (lf 8855419039062914973748) (lf 161635054706694) (lf 161635054706694)) (node (lf 58829979639883) (lf 1130512367248523272) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856913457) (lf 7231871349203642138632) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1543675923) (lf 8264952076524132401176) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 1117019159478976570) (lf 1450033) (lf 1450033)) (node (lf 1008919579920498832) (lf 138001863180310) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 17249018081) (lf 7305658327697637818380) (lf 17249018081) (lf 17249018081))) (node (node (lf 32437539397651) (lf 1035911485635477528) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115288703129) (lf 1008916276150272072) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224362949183415074970) (lf 134702523793446) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244337) (lf 107759119400982) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293657) (lf 94565114003500) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530505183301) (lf 8855473103149164445786) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 1130525565414785092) (lf 61029942616135) (lf 61029942616135)) (node (lf 94561892663307) (lf 828759099868315690) (lf 94561892663307) (lf 94561892663307))))) (node (node (node (node (lf 1204357) (lf 98965107228724) (lf 999907981276201030) (lf 1204357)) (node (lf 1335331) (lf 9150593961442522431532) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 8855473108646722584676) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273498697) (lf 138004682096744) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 95118293049477) (lf 1035951066443415563) (lf 95118293049477) (lf 95118293049477)) (node (lf 101166882275464) (lf 9150666023434607001652) (lf 101166882275464) (lf 101166882275464)) (node (lf 13758980293) (lf 1103478675124649996) (lf 13758980293) (lf 13758980293)) (node (lf 2007251) (lf 7453367386077380771848) (lf 2007251) (lf 2007251))) (node (node (lf 83418980732527781374738436) (lf 7527136356769936703512) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460881) (lf 8855392024062220468288) (lf 12953460881) (lf 12953460881)) (node (lf 5704925204) (lf 1130512368456482842) (lf 5704925204) (lf 5704925204)) (node (lf 3260681) (lf 6125039689778361270292) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 1116978477548388380) (lf 15944730714125) (lf 15944730714125)) (node (lf 1432213955031851038) (lf 9150593979034708475980) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 123710025195727) (lf 1130514568553513002) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244383) (lf 7305649331493499338784) (lf 3244383) (lf 3244383)))) (node (node (node (lf 2483134469) (lf 900825487650652224) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 1116991671687921716) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 131949851967594) (lf 127007486189767) (lf 127007486189767)) (node (lf 60480320782378) (lf 7305577260705321746440) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1302673) (lf 126452293746695) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 109958276907066) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 1130491477332590612) (lf 6375989319) (lf 6375989319)) (node (lf 1684415537923154022) (lf 6272559594774731063308) (lf 1684415537923154022) (lf 1684415537923154022))) (node (node (lf 6641530511650192507012) (lf 900803496814116888) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557179428) (lf 8855464081656258527296) (lf 3557179428) (lf 3557179428)) (node (lf 1843401) (lf 1103490771094913056) (lf 1843401) (lf 1843401)) (node (lf 3162391) (lf 7305793440084505690132) (lf 3162391) (lf 3162391))) (node (node (lf 990879889489084556) (lf 9150539909450900865052) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 141300197695665) (lf 1008922871877861460) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101304993) (lf 138000521297968) (lf 15101304993) (lf 15101304993)) (node (lf 112159246352395) (lf 7453340377673756033056) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 73735) (lf 109960223342664) (lf 73735) (lf 73735)) (node (lf 15369347237) (lf 8265060178308352278580) (lf 15369347237) (lf 15369347237)) (node (lf 1646791) (lf 1130494775062216712) (lf 1646791) (lf 1646791)) (node (lf 69826438324303) (lf 7010483398720960593928) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288604689) (lf 702645113209454616) (lf 3288604689) (lf 3288604689)) (node (lf 1062944631225090188) (lf 119855223881786) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174932169) (lf 1130534358286712852) (lf 16174932169) (lf 16174932169)) (node (lf 2007261) (lf 7305604284502109274124) (lf 2007261) (lf 2007261))) (node (node (lf 88520954912905) (lf 8412724187497681911832) (lf 88520954912905) (lf 88520954912905)) (node (lf 12752191654) (lf 8486457146985404858440) (lf 12752191654) (lf 12752191654)) (node (lf 52232909905995) (lf 1130507971080994852) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162407) (lf 87967909806102) (lf 3162407) (lf 3162407))) (node (node (lf 14966595743) (lf 1116978477548781596) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 9150666041026793046100) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 1130511271360757822) (lf 57731139018789) (lf 57731139018789)) (node (lf 810733703893778460) (lf 828755801064947750) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 13490135177) (lf 1035944469373550603) (lf 13490135177) (lf 13490135177)) (node (lf 15503581351) (lf 8486511179185817124916) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385855918090) (lf 134699302060040) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584153648) (lf 828755799051681800) (lf 7584153648) (lf 7584153648))) (node (node (lf 1812127763) (lf 8855247886883911794712) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446929) (lf 8456585274) (lf 62126769446929) (lf 62126769446929)) (node (lf 1080987069563076752) (lf 134705073340438) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 17248821441) (lf 792710507210866700) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738707987) (lf 9150666008041444212760) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711688377) (lf 9150611991234194735176) (lf 16711688377) (lf 16711688377)) (node (lf 14832853197) (lf 1130511269750145062) (lf 14832853197) (lf 14832853197)) (node (lf 3244351) (lf 122052770775062) (lf 3244351) (lf 3244351))) (node (node (lf 106113677910173) (lf 8043645201829859950636) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926090784102505085681668) (lf 1117012562409242714) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 56631493189671) (lf 1130534361507938372) (lf 56631493189671) (lf 56631493189671)) (node (lf 1116987273641295879) (lf 101166479114282) (lf 1116987273641295879) (lf 1116987273641295879)))))) (node (node (node (node (node (lf 286725) (lf 864790088797028363) (lf 909828291610361904) (lf 286725)) (node (lf 106113677893777) (lf 9150485875051465343020) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289283) (lf 8486529217773582450784) (lf 117111747289283) (lf 117111747289283)) (node (lf 4353927054535982366758) (lf 138001997692998) (lf 4353927054535982366758) (lf 4353927054535982366758))) (node (node (lf 614411) (lf 1008926169741606923) (lf 614411) (lf 614411)) (node (lf 12416589991) (lf 8486529193584326639668) (lf 12416589991) (lf 12416589991)) (node (lf 981897982156300482) (lf 1130484879725854732) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 17248952497) (lf 7231916385199915925512) (lf 17248952497) (lf 17248952497))) (node (node (lf 14161191059) (lf 918817891968040984) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 8412616123096857378880) (lf 11879702701) (lf 11879702701)) (node (lf 1745107) (lf 138004682096662) (lf 1745107) (lf 1745107)) (node (lf 3219847) (lf 7453340366678639755276) (lf 3219847) (lf 3219847))) (node (node (lf 87421711769747) (lf 8855211860285916020764) (lf 87421711769747) (lf 87421711769747)) (node (lf 34088820293674) (lf 1035937873914544200) (lf 34088820293674) (lf 34088820293674)) (node (lf 14832804045) (lf 134701315325990) (lf 14832804045) (lf 14832804045)) (node (lf 3195205) (lf 828752501724708890) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 119855827861562) (lf 130854232637544) (lf 1597575)) (node (lf 3422904355) (lf 9150620983040286703660) (lf 3422904355) (lf 3422904355)) (node (lf 8412670172895966150788) (lf 125352782151780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454227529) (lf 6493884492663606050824) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 918820095555379332) (lf 1035953267681312868) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10994520700901422022666) (lf 981890277923356730) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14832738501) (lf 1103489670241091596) (lf 14832738501) (lf 14832738501)) (node (lf 1859795) (lf 8191246156226359771144) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670547) (lf 8855301930079440338968) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 8486484164185122619456) (lf 1466419) (lf 1466419)) (node (lf 14832804037) (lf 1130534358689366042) (lf 14832804037) (lf 14832804037)) (node (lf 3244301) (lf 7453205263087864905748) (lf 3244301) (lf 3244301))) (node (node (lf 17594132365324) (lf 8855301932278463594524) (lf 17594132365324) (lf 17594132365324)) (node (lf 1581121) (lf 1026932873683042380) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 134702523875376) (lf 1843297) (lf 1843297)) (node (lf 3309929) (lf 7305658338692754096160) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9463472261) (lf 1035933476472012864) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275589) (lf 8412580087702768582708) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486430125394151096454) (lf 1103463281693196296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676941) (lf 747672307484508168) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695879) (lf 131949851967499) (lf 1695879) (lf 1695879)) (node (lf 24741830492172) (lf 112157300195386) (lf 24741830492172) (lf 24741830492172)) (node (lf 1827023) (lf 1103478675661520916) (lf 1827023) (lf 1827023)) (node (lf 991336) (lf 7305577262904345001996) (lf 991336) (lf 991336))) (node (node (lf 7822230220957885309060) (lf 8265096191712208519192) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 9150620994035402981440) (lf 101716973625493) (lf 101716973625493)) (node (lf 2039961) (lf 134700912672800) (lf 2039961) (lf 2039961)) (node (lf 3326231) (lf 909808495569223700) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 8412724189696705167388) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231119008) (lf 1026937270387376212) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6913040483) (lf 134703463465030) (lf 6913040483) (lf 6913040483)) (node (lf 83566776221707) (lf 8781532972581023940640) (lf 83566776221707) (lf 83566776221707)))) (node (node (node (lf 1368199) (lf 954875280248963148) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 8486457135990288580660) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490495625) (lf 134702523547656) (lf 13490495625) (lf 13490495625)) (node (lf 131957436235982) (lf 8781370829800298774536) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10805715081) (lf 774702705905336344) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 1117015860944044090) (lf 16040468655) (lf 16040468655)) (node (lf 16175079629) (lf 137999849668630) (lf 16175079629) (lf 16175079629)) (node (lf 69826975096895) (lf 7305631306099873546252) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12416393365) (lf 8486529178191163850776) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 8486484168583169130568) (lf 16711622837) (lf 16711622837)) (node (lf 51683154018330) (lf 1103503965503078436) (lf 51683154018330) (lf 51683154018330)) (node (lf 3326247) (lf 1071950177184858134) (lf 3326247) (lf 3326247))) (node (node (lf 1318945) (lf 7822230229749414133804) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 9150593986731289870426) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 138001460822078) (lf 125909316706469) (lf 125909316706469)) (node (lf 981870486713761803) (lf 909828290939273254) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 286731) (lf 981883680853491723) (lf 891809490222497840) (lf 286731)) (node (lf 123708011454609) (lf 8412670155297269645356) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840344261) (lf 9150621011627589025888) (lf 125907840344261) (lf 125907840344261)) (node (lf 130857387704518) (lf 134703731245130) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 80999653353768227677749252) (lf 119855827992666) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879620745) (lf 1035926877456089140) (lf 11879620745) (lf 11879620745)) (node (lf 119860593516738) (lf 1103469879031496716) (lf 119860593516738) (lf 119860593516738)) (node (lf 974899) (lf 882806691161735176) (lf 974899) (lf 974899))) (node (node (lf 29139004465171) (lf 1026904284635545624) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607919) (lf 900825487046672448) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794259) (lf 1130496975293464602) (lf 1794259) (lf 1794259)) (node (lf 3285391) (lf 891789699013197836) (lf 3285391) (lf 3285391))) (node (node (lf 981871590655615122) (lf 8412526031313100505116) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564735) (lf 9150666034429723279432) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 1103478677137915946) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227975) (lf 828759098794573850) (lf 3227975) (lf 3227975)))) (node (node (node (lf 873787397950718084) (lf 7114014731) (lf 8781541999571487998020) (lf 873787397950718084)) (node (lf 12013838499) (lf 94566456573996) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 1080990361923174502) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282160193960349040712) (lf 7453115184498247565320) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 139275) (lf 1117018060974129252) (lf 139275) (lf 139275)) (node (lf 95669055742114) (lf 1080969471201902650) (lf 95669055742114) (lf 95669055742114)) (node (lf 15906480269) (lf 1103503963892465676) (lf 15906480269) (lf 15906480269)) (node (lf 2040053) (lf 999873891047030792) (lf 2040053) (lf 2040053))) (node (node (lf 99516071190661) (lf 8043681219631762702360) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959840787) (lf 981890280339488832) (lf 3959840787) (lf 3959840787)) (node (lf 1728711) (lf 1130496975696117792) (lf 1728711) (lf 1728711)) (node (lf 3244303) (lf 747678908983590932) (lf 3244303) (lf 3244303))) (node (node (lf 121506572230797) (lf 900805695837372444) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362469408) (lf 1117004865827848268) (lf 4362469408) (lf 4362469408)) (node (lf 794656) (lf 1130511270421233712) (lf 794656) (lf 794656)) (node (lf 3309935) (lf 7305703374689027883040) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000375941) (lf 105562176995392) (lf 10000375941) (lf 10000375941)) (node (lf 12148056227) (lf 864790092957876276) (lf 12148056227) (lf 12148056227)) (node (lf 57729259986953) (lf 1103466580228128776) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 74773770190856) (lf 1957999) (lf 1957999))) (node (node (lf 927837191354318982) (lf 7379400274593406222360) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318390243469) (lf 1008922871206674490) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 1130507970007253012) (lf 16040714443) (lf 16040714443)) (node (lf 2105595) (lf 8781316788803793485836) (lf 2105595) (lf 2105595))) (node (node (lf 1252017190694215686) (lf 9150539907251877609496) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 1098977826827436180) (lf 105561572851776) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711852233) (lf 1130494776941264932) (lf 16711852233) (lf 16711852233)) (node (lf 3277083) (lf 101165404733462) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 1008892086894460956) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 1035944469642133588) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 134705074077790) (lf 15504023779) (lf 15504023779)) (node (lf 1026904286984699928) (lf 828755800930730020) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 9739988966106397196292) (lf 112157300195339) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 8265123228703135580212) (lf 1368103) (lf 1368103)) (node (lf 58829174317131) (lf 1103489669972656136) (lf 58829174317131) (lf 58829174317131)) (node (lf 1080995317645164718) (lf 7453223270889304653832) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1319057) (lf 7527082313574408159256) (lf 1319057) (lf 1319057)) (node (lf 12819226791) (lf 125352782102586) (lf 12819226791) (lf 12819226791)) (node (lf 16174882961) (lf 16845832214) (lf 16174882961) (lf 16174882961)) (node (lf 69826907979838) (lf 828752500785184780) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 12416393353) (lf 1026904286380720152) (lf 12416393353) (lf 12416393353)) (node (lf 2039993) (lf 8412724213885960978504) (lf 2039993) (lf 2039993)) (node (lf 9224371956933029675210) (lf 1130534359360454692) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309867) (lf 130854232637462) (lf 3309867) (lf 3309867))) (node (node (lf 53328528777241) (lf 864785690750566444) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412128323) (lf 9150612001129799385178) (lf 46734412128323) (lf 46734412128323)) (node (lf 9003074083391570215076) (lf 1103492972534120516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1080949679992307723) (lf 7305793449980110340134) (lf 1080949679992307723) (lf 1080949679992307723))))) (node (node (node (node (lf 548899) (lf 1116991671687872519) (lf 891820490707484740) (lf 548899)) (node (lf 8265006124671624773776) (lf 981879283881033772) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377247941) (lf 9150666047623862812768) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071983720075411622) (lf 138003608305758) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 95117487743109) (lf 119855223881739) (lf 95117487743109) (lf 95117487743109)) (node (lf 101166882275492) (lf 1080962874132480052) (lf 101166882275492) (lf 101166882275492)) (node (lf 5167988748) (lf 1130494775330652172) (lf 5167988748) (lf 5167988748)) (node (lf 64877763379250) (lf 101164197412872) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 46732801155093) (lf 1116976278525132824) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751766673) (lf 8265096213702441074752) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 1103489671180615706) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 101165002047508) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 810733703289798684) (lf 1286173) (lf 1286173)) (node (lf 69823216705567) (lf 8265123241897275113548) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451407) (lf 1130507971483648042) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162443) (lf 7453340374375221149722) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483101701) (lf 136347495383051) (lf 999907975907491910) (lf 2483101701)) (node (lf 15235080355) (lf 900818886352912436) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106405347334) (lf 1080990362862747750) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 58830516477995) (lf 6124985639985762959368) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647199) (lf 1080990361923141643) (lf 647199) (lf 647199)) (node (lf 11678343330) (lf 981894675969933370) (lf 11678343330) (lf 11678343330)) (node (lf 5302214727) (lf 1130534357749841932) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 5903624713299868942348) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108525670533) (lf 900803495471939608) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466531) (lf 9150593972437638709312) (lf 1466531) (lf 1466531)) (node (lf 1745097) (lf 1130507970812559392) (lf 1745097) (lf 1745097)) (node (lf 3178773) (lf 882806691967041556) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 8412670146501176623132) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691323553) (lf 9150566961834990714964) (lf 106115691323553) (lf 106115691323553)) (node (lf 17248821471) (lf 1103503966308384816) (lf 17248821471) (lf 17248821471)) (node (lf 3187075) (lf 999900283084193824) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 1008916276754251848) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436579) (lf 8855337974269622157364) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512069) (lf 1103472077786349576) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574823) (lf 6272613635771236352008) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288473613) (lf 8486204919017992585240) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 119853881704506) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893214409) (lf 1130525562193559572) (lf 13893214409) (lf 13893214409)) (node (lf 2105581) (lf 76972793446412) (lf 2105581) (lf 2105581))) (node (node (lf 13745439023113) (lf 8855419023669752184856) (lf 13745439023113) (lf 13745439023113)) (node (lf 104465954128038) (lf 9150503904843137646664) (lf 104465954128038) (lf 104465954128038)) (node (lf 16711950489) (lf 1130500274499485732) (lf 16711950489) (lf 16711950489)) (node (lf 3244321) (lf 882793492458504214) (lf 3244321) (lf 3244321))) (node (node (lf 6375858207) (lf 8855473069064303984668) (lf 6375858207) (lf 6375858207)) (node (lf 6644392003) (lf 1080980466318524500) (lf 6644392003) (lf 6644392003)) (node (lf 15504007331) (lf 134706147819630) (lf 15504007331) (lf 15504007331)) (node (lf 1116976279532273688) (lf 101166076461092) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 9740205143287027277830) (lf 1026937272333533268) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1368227) (lf 9150566944242804670516) (lf 1368227) (lf 1368227)) (node (lf 58829979607107) (lf 1103492968507588616) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584202856) (lf 7305658325498614562824) (lf 7584202856) (lf 7584202856))) (node (node (lf 1812111379) (lf 8412526029114077249560) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605713) (lf 126452293746746) (lf 35737416605713) (lf 35737416605713)) (node (lf 1080977173958426768) (lf 134703462531094) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 17249018049) (lf 828755799320117260) (lf 17249018049) (lf 17249018049))) (node (node (lf 50029725442067) (lf 1080947480969691160) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416622745) (lf 8486529204579442917448) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956382669815962) (lf 138001058676774) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260721) (lf 1071964470836232214) (lf 3260721) (lf 3260721))) (node (node (lf 53330676293649) (lf 1116987273641410604) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042054213) (lf 9150621008329054142554) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 134703328591940) (lf 61029942616103) (lf 61029942616103)) (node (lf 900814488306286599) (lf 792726999885283370) (lf 900814488306286599) (lf 900814488306286599))))) (node (node (node (node (lf 1335429) (lf 98964502642699) (lf 108864000032838) (lf 1335429)) (node (lf 2617548835) (lf 1008900882987483180) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 9150621013826612281444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642343) (lf 5460866824533992112136) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112710479093893) (lf 123152416636939) (lf 112710479093893) (lf 112710479093893)) (node (lf 101166882259080) (lf 1116991672091082804) (lf 101166882259080) (lf 101166882259080)) (node (lf 14832738507) (lf 1130500272888872972) (lf 14832738507) (lf 14832738507)) (node (lf 2007219) (lf 8191237149027105013768) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840616371656237060) (lf 7822284261949826400280) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16174817457) (lf 9150539929242110165056) (lf 16174817457) (lf 16174817457)) (node (lf 46734747664404) (lf 1130514567479771162) (lf 46734747664404) (lf 46734747664404)) (node (lf 3293449) (lf 828750302298767380) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 7379562406379015110684) (lf 18143888187405) (lf 18143888187405)) (node (lf 1432213954964701214) (lf 1008918475173527628) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 15101321375) (lf 1130525563669954602) (lf 15101321375) (lf 15101321375)) (node (lf 3277151) (lf 738678306798600224) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630618117) (lf 954868679756480523) (lf 4630618117) (lf 4630618117)) (node (lf 29140078338083) (lf 7379562419573154644020) (lf 29140078338083) (lf 29140078338083)) (node (lf 15503794375) (lf 136347898544234) (lf 15503794375) (lf 15503794375)) (node (lf 58830449360938) (lf 7453151213295266594824) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1433745) (lf 126452897923174) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 1080973869248479290) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1103472078591655956) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 6493920523659648335884) (lf 2039929) (lf 2039929))) (node (node (lf 7822122132367603810436) (lf 8486421091800106762264) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557179412) (lf 9150611986836148224064) (lf 3557179412) (lf 3557179412)) (node (lf 2040033) (lf 1130512368859136032) (lf 2040033) (lf 2040033)) (node (lf 3211543) (lf 882786897804951572) (lf 3211543) (lf 3211543))) (node (node (lf 990878240020267148) (lf 954848891365916700) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197695649) (lf 8855446078252865290324) (lf 141300197695649) (lf 141300197695649)) (node (lf 2105569) (lf 1130534360165761072) (lf 2105569) (lf 2105569)) (node (lf 116557292929035) (lf 855771897110446112) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 188423) (lf 1117002666804314119) (lf 188423) (lf 188423)) (node (lf 12148056197) (lf 9150503893848021368884) (lf 12148056197) (lf 12148056197)) (node (lf 13490512009) (lf 1103475376321282056) (lf 13490512009) (lf 13490512009)) (node (lf 13503521126143666995278) (lf 7231844327605877866504) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 9731940489) (lf 6641602569237720039448) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693858444) (lf 1026943867054456890) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16175079631) (lf 137999044263958) (lf 16175079631) (lf 16175079631)) (node (lf 1941725) (lf 7453178237092054122508) (lf 1941725) (lf 1941725))) (node (node (lf 101715631349909) (lf 8486511163792654336024) (lf 101715631349909) (lf 101715631349909)) (node (lf 12752142502) (lf 8855392028460266979400) (lf 12752142502) (lf 12752142502)) (node (lf 52232909840411) (lf 1103489671851704356) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 101166075904022) (lf 3211559) (lf 3211559))) (node (node (lf 12819095707) (lf 85770363551772) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 1080980467258097748) (lf 15235326147) (lf 15235326147)) (node (lf 57181383442500) (lf 1130512370872401982) (lf 57181383442500) (lf 57181383442500)) (node (lf 85765799510027) (lf 828759099599880230) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 7379382255801213173892) (lf 116555346771979) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1892519) (lf 1008905279691817012) (lf 1892519) (lf 1892519)) (node (lf 99740291233317385788735498) (lf 137997836943368) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194349) (lf 7305676339897124077576) (lf 16175194349) (lf 16175194349))) (node (node (lf 3422773267) (lf 9150395792063801491480) (lf 3422773267) (lf 3422773267)) (node (lf 1369129474381414416) (lf 1117024657037197370) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1728595) (lf 138003608223766) (lf 1728595) (lf 1728595)) (node (lf 1157561459784024256) (lf 891813890684928012) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 85231410240267290920763402) (lf 1116976278928293912) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622809) (lf 1026930674659786824) (lf 16711622809) (lf 16711622809)) (node (lf 14832853149) (lf 1103490771497566246) (lf 14832853149) (lf 14832853149)) (node (lf 3277119) (lf 130849266532374) (lf 3277119) (lf 3277119))) (node (node (lf 106113677910169) (lf 864785693569187884) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115941660810297348) (lf 119855224012890) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029808136231) (lf 1130514570432561222) (lf 61029808136231) (lf 61029808136231)) (node (lf 1116987274648551468) (lf 1071957877793341482) (lf 1116987274648551468) (lf 1116987274648551468)))))) (node (node (node (node (node (lf 548869) (lf 918833285130780683) (lf 101166881767472) (lf 548869)) (node (lf 123708011454621) (lf 900814491930394668) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311491) (lf 8855464099248444571744) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526599) (lf 1103512763877933126) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155085) (lf 1026940568519524363) (lf 1155085) (lf 1155085)) (node (lf 11879637129) (lf 8855464075059188760628) (lf 11879637129) (lf 11879637129)) (node (lf 113263389532354) (lf 134699569823756) (lf 113263389532354) (lf 113263389532354)) (node (lf 1153054011731837104) (lf 7305703361494888349704) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12013756563) (lf 954846689523875864) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 8486403099391829803072) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698586323) (lf 1130491477735243802) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 7305793435686459179020) (lf 3227907) (lf 3227907))) (node (node (lf 120407194837147) (lf 9150359765465805717532) (lf 120407194837147) (lf 120407194837147)) (node (lf 34088820293658) (lf 1080973869248757832) (lf 34088820293658) (lf 34088820293658)) (node (lf 14832803997) (lf 137999850209318) (lf 14832803997) (lf 14832803997)) (node (lf 3342661) (lf 828753601236353050) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 119852807700491) (lf 7453376426261984362564) (lf 1335443)) (node (lf 6644129827) (lf 1035922480751755308) (lf 6644129827) (lf 6644129827)) (node (lf 8412670172896167501956) (lf 9150666049822886068324) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500738633) (lf 828739306377019400) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 918828891648401540) (lf 1035953265466703883) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 10994736873683535806474) (lf 1008911876090232890) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15906480325) (lf 1103490769752735756) (lf 15906480325) (lf 15906480325)) (node (lf 1859763) (lf 891787499989942280) (lf 1859763) (lf 1859763))) (node (node (lf 117110136283283) (lf 9150449835259330035736) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 981890278997311552) (lf 3959857203) (lf 3959857203)) (node (lf 14832803989) (lf 1130493677161185312) (lf 14832803989) (lf 14832803989)) (node (lf 3260685) (lf 720657311219318804) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397525) (lf 9150449837458353291292) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356162593) (lf 8855473095452583051340) (lf 35738356162593) (lf 35738356162593)) (node (lf 794718) (lf 138001058758704) (lf 794718) (lf 794718)) (node (lf 3342697) (lf 747685506053357600) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10000343173) (lf 105560230330379) (lf 10000343173) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 864790091615698996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 1130484879457419272) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 101164196741128) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433759) (lf 6346382606463792283672) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 1117004865827602490) (lf 97318390292645) (lf 97318390292645)) (node (lf 1958095) (lf 1130500273425743892) (lf 1958095) (lf 1958095)) (node (lf 17249018041) (lf 7453151215494289850380) (lf 17249018041) (lf 17249018041))) (node (node (lf 10256524826167014998022) (lf 8412670144302153367576) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1098979476296319140) (lf 1035933475868033088) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101239497) (lf 137999447556128) (lf 15101239497) (lf 15101239497)) (node (lf 3162395) (lf 999880488116797460) (lf 3162395) (lf 3162395))) (node (node (lf 4228128799) (lf 8486511165991677591580) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231053472) (lf 8855464092651374805076) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7181475939) (lf 138001998348358) (lf 7181475939) (lf 7181475939)) (node (lf 900803497418096664) (lf 891800694129475616) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 1630343) (lf 981896874993221643) (lf 1630343) (lf 1630343)) (node (lf 125905692565637) (lf 8855392017465150701620) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646729) (lf 138001058430984) (lf 1646729) (lf 1646729)) (node (lf 131957436235950) (lf 828752500516749320) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 11879456905) (lf 9150359763266782461976) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 1035953265466703930) (lf 11745452199) (lf 11745452199)) (node (lf 15101173905) (lf 138000118136854) (lf 15101173905) (lf 15101173905)) (node (lf 69826438225983) (lf 7453205258689818394636) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715631349897) (lf 1026904285038542872) (lf 101715631349897) (lf 101715631349897)) (node (lf 1581241) (lf 981894677043822664) (lf 1581241) (lf 1581241)) (node (lf 50033282596890) (lf 1130525563267301412) (lf 50033282596890) (lf 50033282596890)) (node (lf 3162411) (lf 107764488110102) (lf 3162411) (lf 3162411))) (node (node (lf 53328528793629) (lf 8264952087519248678956) (lf 53328528793629) (lf 53328528793629)) (node (lf 8338874188302428700867) (lf 1008926171754922074) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820260036) (lf 1130534361105285182) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1026906486007955484) (lf 999900283486847014) (lf 1026906486007955484) (lf 1026906486007955484))))) (node (node (node (node (lf 548875) (lf 1008905281637974068) (lf 909831590682116158) (lf 548875)) (node (lf 7084274890716363292816) (lf 9150539918246993887276) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 125908377215173) (lf 1035951068054077536) (lf 125908377215173) (lf 125908377215173)) (node (lf 130857387704486) (lf 138002266128458) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 81000833945388945089052676) (lf 119853881704459) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416491657) (lf 8855473082258443518004) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 1130491476795719692) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 891813890416492552) (lf 811091) (lf 811091))) (node (node (lf 46732801122323) (lf 1035911484024504344) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460909) (lf 7822338327135587500096) (lf 12953460909) (lf 12953460909)) (node (lf 1728707) (lf 1130500273828397082) (lf 1728707) (lf 1728707)) (node (lf 3293443) (lf 8781541968785162420236) (lf 3293443) (lf 3293443))) (node (node (lf 119857371906203) (lf 8486313007608072929308) (lf 119857371906203) (lf 119857371906203)) (node (lf 35738356244511) (lf 1080973870188331080) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825498701915) (lf 1130500274902138922) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260743) (lf 891813891624452122) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 131948912001035) (lf 999906876395864132) (lf 1089541)) (node (lf 15235063971) (lf 9150666019036560490540) (lf 15235063971) (lf 15235063971)) (node (lf 12027628456416746422278) (lf 1117019159479009382) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13282196222757368004680) (lf 8190984947447971807240) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 253969) (lf 125352782102535) (lf 253969) (lf 253969)) (node (lf 95669055742114) (lf 1116998268757737530) (lf 95669055742114) (lf 95669055742114)) (node (lf 121509793800333) (lf 1130525561656688652) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007269) (lf 1071931485487693832) (lf 2007269) (lf 2007269))) (node (node (lf 117108257235077) (lf 8265042148516679974936) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482931) (lf 8412724209487914467392) (lf 1482931) (lf 1482931)) (node (lf 1827015) (lf 1130500274231050272) (lf 1827015) (lf 1827015)) (node (lf 3260687) (lf 7453250299084138692628) (lf 3260687) (lf 3260687))) (node (node (lf 88521223348365) (lf 9150503880653881835548) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 9150666036628746534988) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321437) (lf 1103490772168654896) (lf 15101321437) (lf 15101321437)) (node (lf 3342703) (lf 792721502327144480) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074117765) (lf 105561572507659) (lf 11074117765) (lf 11074117765)) (node (lf 15369281699) (lf 8043681235024925491252) (lf 15369281699) (lf 15369281699)) (node (lf 57729259970569) (lf 1130488177992351752) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856929895) (lf 5903651732698609958920) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187857) (lf 7822122132363240767512) (lf 1187857) (lf 1187857)) (node (lf 130304007577765) (lf 1117009263874179130) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972615) (lf 1103489670777962516) (lf 14966972615) (lf 14966972615)) (node (lf 2056429) (lf 720652908340887564) (lf 2056429) (lf 2056429))) (node (node (lf 1252017190627065862) (lf 954846692342661144) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1098979476296204436) (lf 9150666030031676768320) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14295834777) (lf 1103475378200330276) (lf 14295834777) (lf 14295834777)) (node (lf 3293467) (lf 747685501624123414) (lf 3293467) (lf 3293467))) (node (node (lf 6375596059) (lf 8855464061865049227292) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 8855473099850629562452) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 138003608961118) (lf 15369789635) (lf 15369789635)) (node (lf 1035911486239457304) (lf 765702103586127908) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 79791760533807327459983364) (lf 1080976068271767563) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 161630826807302) (lf 8412697181293080428596) (lf 161630826807302) (lf 161630826807302)) (node (lf 50032947060803) (lf 1130511267736879112) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407076245678) (lf 738665112659066888) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1450129) (lf 7822230218754297856024) (lf 1450129) (lf 1450129)) (node (lf 16040452263) (lf 126450951569466) (lf 16040452263) (lf 16040452263)) (node (lf 16175079569) (lf 138001460477974) (lf 16175079569) (lf 16175079569)) (node (lf 69826371108926) (lf 738667311682322444) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 828750302635262088) (lf 8855473066865280729112) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622809) (lf 8486511190180933402696) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 1130496976098770982) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178801) (lf 891820483057057814) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293661) (lf 900814488306401324) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042021443) (lf 1026940570264436826) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099008066820014244) (lf 1130514570298343492) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 85770362912779) (lf 882796793409601574) (lf 85770362912779) (lf 85770362912779))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991672695062580) (lf 107764488405060) (lf 77978150488493595035746308)) (node (lf 8265006124671624741008) (lf 9150566939844758159404) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117111747289221) (lf 1117015861346893920) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454243941) (lf 1130534363252768862) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 95118293082253) (lf 1026943869403299936) (lf 95118293082253) (lf 95118293082253)) (node (lf 96768164659336) (lf 1116991671688314932) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336164282380) (lf 1103475376589717516) (lf 42336164282380) (lf 42336164282380)) (node (lf 2056437) (lf 1071957875511640072) (lf 2056437) (lf 2056437))) (node (node (lf 46732801187861) (lf 83571339903000) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 8412670166292385923136) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 1130511268944838682) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 891794094777614356) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 900805692213379100) (lf 18143888236565) (lf 18143888236565)) (node (lf 1432179870104240158) (lf 9150566957436944203852) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 12913288357382577569822) (lf 1130511270018580522) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195211) (lf 7305793443383040573466) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630585349) (lf 9060728890) (lf 1071965570348154950) (lf 4630585349)) (node (lf 12013887651) (lf 1008905279020417076) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 1117019159881777254) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 60480320979018) (lf 828743704423596040) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 9961593097067841011718) (lf 1117019160485757030) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1417261) (lf 1008916274136809530) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 137998641578004) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 6051198665889813790732) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136348821) (lf 8855337958876459368472) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466515) (lf 1008911878103760960) (lf 1466515) (lf 1466515)) (node (lf 2040021) (lf 1103489671583268896) (lf 2040021) (lf 2040021)) (node (lf 3195157) (lf 101165002719252) (lf 3195157) (lf 3195157))) (node (node (lf 720662262378037388) (lf 8486457122796149047324) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197744801) (lf 8412724220483030745172) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321377) (lf 1130525564072607792) (lf 15101321377) (lf 15101321377)) (node (lf 3219847) (lf 101165808025632) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 1026930675263766600) (lf 13221798021) (lf 13221798021)) (node (lf 12148121765) (lf 9150485879449511854132) (lf 12148121765) (lf 12148121765)) (node (lf 13490512069) (lf 1130493675550572552) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574799) (lf 6493974564656153624584) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2214731785) (lf 8855139800492854706200) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693907620) (lf 1080983764853276730) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101190349) (lf 134700107366420) (lf 15101190349) (lf 15101190349)) (node (lf 2105565) (lf 6272586616372495335436) (lf 2105565) (lf 2105565))) (node (node (lf 18143619768329) (lf 9150566928849641881624) (lf 18143619768329) (lf 18143619768329)) (node (lf 12752191666) (lf 918844283602698312) (lf 12752191666) (lf 12752191666)) (node (lf 1117015867118911640) (lf 134702523777060) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3277089) (lf 891800691847462934) (lf 3277089) (lf 3277089))) (node (node (lf 10805829787) (lf 9150620974244193681436) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 1117009263874359380) (lf 13356277955) (lf 13356277955)) (node (lf 1035953273856082082) (lf 138004682702958) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 83571944439832) (lf 1071957877390688292) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 10268778629) (lf 1026937269984591883) (lf 10268778629) (lf 10268778629)) (node (lf 15503515811) (lf 981883683269722164) (lf 15503515811) (lf 15503515811)) (node (lf 99739700883462732043010058) (lf 1130514566271811592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129789796400) (lf 7453232278088559411208) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 3422724115) (lf 8486313005409049673752) (lf 3422724115) (lf 3422724115)) (node (lf 62126769446957) (lf 131948912394298) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069697327248) (lf 138001997414422) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 17248952545) (lf 765688909446594572) (lf 17248952545) (lf 17248952545))) (node (node (lf 50031738724379) (lf 1116976278525526040) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 1026930673317609544) (lf 16711622837) (lf 16711622837)) (node (lf 15101305051) (lf 1130507971215212582) (lf 15101305051) (lf 15101305051)) (node (lf 3309873) (lf 999907975236206614) (lf 3309873) (lf 3309873))) (node (node (lf 87045020344130017658339344) (lf 7379562415175108132908) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042086981) (lf 1035947769519194202) (lf 55531042086981) (lf 55531042086981)) (node (lf 65427989127239) (lf 138001863475268) (lf 65427989127239) (lf 65427989127239)) (node (lf 1008900880973791243) (lf 909828291207708714) (lf 1008900880973791243) (lf 1008900880973791243))))) (node (node (node (node (lf 1597573) (lf 105557411708939) (lf 1071965575314260038) (lf 1597573)) (node (lf 2885984291) (lf 9150611975841031946284) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 1035953267077333092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243913) (lf 630578716099051528) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112711552835717) (lf 1080987063388209163) (lf 112711552835717) (lf 112711552835717)) (node (lf 1400875) (lf 900825483422728250) (lf 1400875) (lf 1400875)) (node (lf 15906480331) (lf 134702523580428) (lf 15906480331) (lf 15906480331)) (node (lf 2056419) (lf 882780300735184904) (lf 2056419) (lf 2056419))) (node (node (lf 86321931657363) (lf 8043645190834743672856) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174686353) (lf 954868682575216704) (lf 16174686353) (lf 16174686353)) (node (lf 5704810516) (lf 1130525562596212762) (lf 5704810516) (lf 5704810516)) (node (lf 3326217) (lf 7010483405318030360596) (lf 3326217) (lf 3326217))) (node (node (lf 17594132414484) (lf 8043645193033766928412) (lf 17594132414484) (lf 17594132414484)) (node (lf 12953575599) (lf 8486529206778466173004) (lf 12953575599) (lf 12953575599)) (node (lf 14967070927) (lf 134701583761450) (lf 14967070927) (lf 14967070927)) (node (lf 3318163) (lf 6494001599448057430048) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 981890277923356683) (lf 2483200005) (lf 2483200005)) (node (lf 55528357404707) (lf 7822284277342989189172) (lf 55528357404707) (lf 55528357404707)) (node (lf 13893165251) (lf 1117024657439916144) (lf 13893165251) (lf 13893165251)) (node (lf 16175177957) (lf 8191020976244990836744) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695889) (lf 126452293746699) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 1117002666804314170) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1130493676355878932) (lf 7449862223) (lf 7449862223)) (node (lf 8121139304) (lf 828743704692031500) (lf 8121139304) (lf 8121139304))) (node (node (lf 7822230220957885309074) (lf 8855355973274968883224) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 29140413874196) (lf 1026926276613275712) (lf 29140413874196) (lf 29140413874196)) (node (lf 1843353) (lf 1130514567882424352) (lf 1843353) (lf 1843353)) (node (lf 3227927) (lf 7453376399873705295892) (lf 3227927) (lf 3227927))) (node (node (lf 990879889489035404) (lf 8265123215508996046876) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 141300197630113) (lf 9150593983432754987092) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843361) (lf 134702926594110) (lf 1843361) (lf 1843361)) (node (lf 126452897726475) (lf 7305793446681575456800) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 319495) (lf 1117002667811340360) (lf 319495) (lf 319495)) (node (lf 15369412773) (lf 8043735278220454035508) (lf 15369412773) (lf 15369412773)) (node (lf 13490512009) (lf 1130496974085505032) (lf 13490512009) (lf 13490512009)) (node (lf 13503584177088541540430) (lf 7305631303900850290696) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10805715085) (lf 774702702684110872) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 1035951066443415610) (lf 11879702699) (lf 11879702699)) (node (lf 15101173961) (lf 137999446966294) (lf 15101173961) (lf 15101173961)) (node (lf 1153058959936815324) (lf 8781343810401557757964) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 10805780629) (lf 8855446045267516456984) (lf 10805780629) (lf 10805780629)) (node (lf 12953526453) (lf 9150539933640156676168) (lf 12953526453) (lf 12953526453)) (node (lf 50033349713947) (lf 1103490771363348516) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227943) (lf 101166210138134) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 9150666010240467468316) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 1117009264277127252) (lf 13624729795) (lf 13624729795)) (node (lf 57181383442468) (lf 1130514569895690302) (lf 57181383442468) (lf 57181383442468)) (node (lf 864776894657298443) (lf 855785095410728998) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 106507) (lf 1080980466318344203) (lf 106507) (lf 106507)) (node (lf 11879637157) (lf 8855446060660679245876) (lf 11879637157) (lf 11879637157)) (node (lf 120410416455883) (lf 1103512759717183496) (lf 120410416455883) (lf 120410416455883)) (node (lf 17248952559) (lf 7453250292487068925960) (lf 17248952559) (lf 17248952559))) (node (node (lf 5570256915) (lf 810731504266543128) (lf 5570256915) (lf 5570256915)) (node (lf 1369155862660481040) (lf 131949851967546) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 6107603027) (lf 16442523670) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 909828289194442764) (lf 3162371) (lf 3162371))) (node (node (lf 85232590831888008332066826) (lf 6641602571436743295004) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115755) (lf 1035937872572366920) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305045) (lf 1130512369261789222) (lf 15101305045) (lf 15101305045)) (node (lf 3309887) (lf 7305631313796454940698) (lf 3309887) (lf 3309887))) (node (node (lf 123708011454623) (lf 9150449846254446313516) (lf 123708011454623) (lf 123708011454623)) (node (lf 112713432342723) (lf 9150666044325327929434) (lf 112713432342723) (lf 112713432342723)) (node (lf 4353927054535982596166) (lf 1103503967784779846) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 94566456066055) (lf 1071950177185366058) (lf 94566456066055) (lf 94566456066055)))))))
set_option maxRecDepth 524288 in
private def p38737 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10b48868dbd05c60b246d180832222445c1d183af04de1d7c3d990dd0e5a033425980b6a22f10b486c82c91b46020c02f81e11c2e42c405b872d222b1c243af90c2a22344346de90f71a96035c64086a305220d62886d0a91ada362c10e842d0d9e0bcc16b82e9056a009c8728d250102443487180db1a961e646eb510d85d20ad40118315096642c406681e11c2d438e02f90d1a1a202da86dc7090ebe09ba854d0d9085a0b2c1668da31b7a020c85481c103c2076470b8d051a9642c402e80db016e1cb4384875f2142430c6c550cba1961d6a854d0db02a243648718d4b220e34948868c8100b64444380873b1a0a42a4889c1cb028d444686d815121b210b41668dbd221a320406c805b21c6352c15b86a30e2a1dbc03682fd00660e9466d83a302ba443e1768358a1b7436421682cd1b7a443464080d900b6438c6a582cb1b460c5486d83a3041e0bb40d78d8b19b6430c019875b0e021c5403681551a09436e87190daa20f06a487850e3a1c6443464050e3a20e0bb46c590d9085a0b346de82cb1b4608848718d04a21b0a3c6eb510b85fa41dc13751098f6a1d6a883c1e521b210b416686cd0746440e1b383c8a1b332d4216910121ee352c069807f0d9e440c16d90d903c2077470b8d051a4a44240ab9106a213017485890c521dd4366216910105c64362883c28d1901436686c83a2a20b1edc3a45103996a10b488090f71a96034c86282e300fe0adc36582c7056a35b4013802b007643946928199011a1c84380874722060e8c06481e1091a385c6828e1101f615740bf5103885a4364880c6cf21fb0b6416e82e921f90c5621686cf017602f41d1831501c60b6487fc2dd21fb08ac15a50fb8f6a1e2287cc7b70e5543de0ec82e3076a0e8a216c42d1bad43d63a881f8a1a3434439850f3874603341d284b303ee02dc85b8750a1e31b2c0c750dd8d4601941ac442da182368c86e87991a9610b46de83511a0a362c02e822105160a441378d6d19021d6c01a80d702ae4386380871500d91e660ec83b1074510b68608da30f320ae46b682bb196a013c86e86cb1a9643141478c81085a065405180bb031e0d446928d051b1603ec11090e0885b016c06d90c5010610b40f081dd1c2e341469290b102ae43be07d90ed816e43ae39690e98e12439e39f8148885b020c1d18351074a34146c58157044210b2872c1dd214910b606d90c500be07dc3a887550e021c24394875b0e3202dc138807500da17c421680371c1241646fd50dd817a43046d1879905c636f415c8d6d057632d402780a305da362c1108d05051e32048718d4b035206bc86e50e380be09bc3ad87010e2a036486290e102ae000c03650e180be055c0a3826f21bf1d043d58760a1bb349407d81cb00be336c1478c8102aa00cc06c90d5828e01b4869c73b21971ed438a50bf8f6e1cda3ccc79921aa42fc86090d31b451e6636590bf0d4202ec0f081dd03b2385c6828d2501f61e6486550db9a960ec46eb50d3a1a6341286cc3af1bad435e2508488a1a7434c854c0f101f642a286ac3671bad434e02e83a305da053c6c587430442434613790cf8e221d8a866c5c70c6d432e70890c9974214c2863c763016e1c4439850c185d20ac285fd0bf2182349285fd0c51a96070405980af0d96063c0d381950352336c65a8039011a1c8c3828771218a352c0e080af217e0e8c1d283b505fa36f2862c1c51a09430e110826ea17f070436580cb217e385c2d18d05038a16cc6a550c18396341285fc1d31a0942f617e90bb816e42e63b790b78f6a1ca23cccd251a9642d485880810da21b2c2ae898302fe06ec0dc874d009a029c386848f0f3211dc1e784a91bf542d60ca81970332336c65a90b3809a028a858c6cb097612dc857ce0917423842856c3c9074542ae35a86eaa153429469250a78d721baa852c6cb0325428e35a86c0a1430d446eb509f8d3e183a84ec2f10cde03241d1509b8d9e1b341cf831d21331a1c84bc4c70cdd08d631486be846708cc11a86aaa1071624841509586360f22849c1ed0b51424635b86210d7d423e0bb819ea11b1acc1978348a1171ab437886c8a11308b4016432183e60eaa186c321061a0332843c0270052175a842c2eb055d420e10280990375420634f8699209141fe17482ac89f70b9c15744f189e202fc27d507d803600a420f507b8686040c09d45c187be17025d0c4c907be12325cfcb9f1742185c3118ba897432ebc30c8ba6973f2e8c5d0861d173d41e617f90778eb641d63da876e8ef31ed43bc5073817e0324108415b80c603940ad807ca0e31e3c837c7ab0e8108be062802c845b08b411786aaa0db132c246506b82d6155a834c06301da05a4233807ca0cf134c06650658b1e16aa827c0e500c605a482750638ab2415482e421982be155a109c2190176084a830c5b720bf131427c45c1899212122dac5c10b761b7a2d7c5b50b5e1b7a82ecc770aba31e282dc6b304be17ba826c3d920994166261905780ce11541eb844484d3130c134505583b616dc26285a2a0a7018c261845d0889414603180e9209f118c03e504d89361304242426988ba13e212ac26904aa00b2825c6a10d3641262c486dea08f11c42b0504588e218ea821c5810dbd410613e8358a07f11c42b3450b8a12142c016503d8d861a3419d503b85ee19ea81cc2f70581) (ReplayFast.packedGroup 6 0x2b41c68d4d1a560ec436786cd0d3e1a1c3078d870ce60eac5a14d4da142285405691991ade18cc672805d0972021436786cd01b607143438d870ce642ec15c8d4d051e0dac62d815712e94666672805d0972021417482b1056a0adc01390e51a16072c8cb8d2b01b642ec3398d86a32f1a8c3cc8358a32b36042fe8dfca3271edc39150bba1760bfa8c8c0d50e1a32528c7c5fd0bea38128c6c6cb1a1634742fe8ba11a35462e02780a2a313073c8c3c0b70e5a1c243af8272a30b020c02f8221198e0a9c3ae87b70ed1460e3078bf0a303011422e807ca2ff081c1e4517d80be331a8abd157185945ee6c08c77198e036483c5179838606648bbc0b7011e45d639487b50e4145ce07184a922e30144053516f81aa0afc17f516d808a028a578caf50ca22bba4eac6cb17e62bc40bb89d4a2d700c4388807104e21c5400a87010f1210c2511ca21144e1944511470d89821c328b4c4b9097a37f2389c793016e1c4c39947118eb61d8c38087110e2a1e4489551678e12459639680b6a2c702dc394872d0e021c2438a878d225744ac038515b8f661e3289fc7630f3e1e42891c2711b5b086c15a4cc7844209c2386c6cb21ad02b689180cf015e44fc50a8d7100be33a4056915b1b1e08846d68c6301ae34bc8838d0f04de03ec3b0870d0e82051c0a881551b4e331c1d89161835e083a6d6ca15214244fc056915b2246033c6d380451ae2363c367869f0d2e0a3c3078dbb1aaa17a416b85f51b5a029a8abc2a315e136b625484a11b5a36cc2ed8633183102b66749123019e02b489f90a1229a28546b8869f018e03240ee81d91a1e34bc07d80d718c6457c147860f1b7617d48ab515f8d460d628abc04500be1b3c6aa821d04e21d743b187050e221c0c3c8915700560f2c15a801705ae010c05384a91b59455e365848d20a636cc6d8915387a210da891d0a1229a28546b8805f2246031c0e081dd1a1e020405b872d0e121d7c6dd85f504e2086c11082b51b1d448e89f8a151ae242848ab912322a545761b38358a2b70ba415882cb074645661b38294a2af02040418d0f1b1e42941749155804e0ad28a9d14d00be02dc39687090ebe017c13790c30436363c8a7c2e90569448e8a7912322a3441c697514f838a33a28a3c5f51b7544fe50a8d71220243046c78221193a42848a6805f04de1d7c384872d227e01fc0e081d9016e034c697513f9ae244048608d8f0442017c137875f0e121cb464e807f229a1a8c89f80b7019e034c697835906d60d9c8a3514d8d9612e425e914b9b662e846d8514981da451e2df8216a28b415469751438b66168a8a0c5fd086944fe0e086a306b233a41b58367038a074c1d18d2f1b6e02f4888c5b3042d285685082ed142a444489f81c107460d9c6d386cd07920e940e080af010601943658ca105760bf43b787710e021c143b3872320aa03b489780cd21e2069c2608195011a001401c82a70c66334a518ca23146228a289fd0a12222285488090c105da01948a081d90f320e8c6d38ca1074a44fc25980ed019928c632c8a30a2830bb4366835107920e8c0f08da70106328415d80d51b9e33b425f805d016e1ca4380876f05fe19cc6e9513f81060aec06a8008a27b2e847005111942a44048609110a2771b2c25f90551b3944e607880fb21ca343289bc06d0006051a180c301016d44d63198dcaa267023417e91298e4644763db8770a1d713040664a15942a0a0450a82ed218a428488e81c103c207740ec828319da369c89290eaa22f1ecc39f4b4396a22d2432c8b42a1d7319c02e80d91a66344488b815701f643aa88ec2ed215a2854862806521421b341d180cd074a0f24883911d056e44a2180c731060244c63888776a2531b2c8949055225f44b468f81d319b944b60e581cf19f944a68948da6a257001c2185129a24a12cc00484c301b21b3c36686cb050609f46278c730d0e31f426090630ce617cc5f940098d960bf485e876f00120174030870119ce33dc3b38ba1054e449e3198cf8a24b02040418d0ca23b08a402786cf0d461a8434f8697014e447c1a4810904d608bc20385e6942b0bb486280650d9e1b3435186a105ae09d450a83a3074a0d4485683c9019a441c88f8109223a33b46d38d110396020425986a10d3e017485e80d918ce011426084c3014e08bc25483e6a247343c0e58ce8a24334340e58ce6a23b369c88e8d58a23f06bc859511d8572364a88dc7b50e75285617690c5214207040f081dd03b244440418a151aaa33846848d271ace036c25f90ef02ae35641448c56997f06540cb80a3009a32fa50ad0a105da4314888808303b207840e08a151a5e33a46db84bf2232446c63150ef80ba43ba88dc2891b4d446602e803501ae055c85bc06d016e42dc38a4a15a1420bb48629111043e07640ee81e10382032436782d705720d4450a511799da373c02e84bf016d28563658ced00ba285486b8dcaa2230d446c9510d8ce636823a6c7ab0e99285604186cb097218cc50a82a70ed21c1439580b701b6341c2ae8d42a15b1b3405d80df2159431611882b4a143428418a50a988aa1082216c21f010612a42508dfb1c22010c1e78016862b42a46b68d8b043a017c21682b70d9e0c5405781c1218a352c87b8dbd05ae0ba41d1910b874a442a86cd07705f90c568548d6d1b16087402f90d9062a)) (q (ReplayFast.packedGroup 6 0x2a348ddc655214102b60ee86cd015a3274178910723731ea41e4509b83ba1a8c17982f505e21ea41d1909b06b1447e06f911ea36f055c0aa8cbb220e32128dacd0d0c66347282ed05d189d46ce3659054a35f03ec38050e3a1c646848af51ad819e469a8d5c69f2353184433751a7898e03328d0c2f305ea0bc48ce909b84fa426c333513980ba367489c81d3029d467613e909ca1c7430417990e305ea0bc43cc87a9019207040ee81e10cde19ac892867104fa1b2c34f8ce51a56360c308805d01b62e8485d84b71b011c1625d84b70e09460608090e4a16702ec8594cb9a30232e46428197191532e60ce81991971460665d8d070336323a871c36b2342018c8ce919b05e21e6413690c10d3e1ea487180bb0192035406d866f191e460430851a1a33a466c178879921822754871519f86d20e8a871c2f104da017c34f87a901920784337866b0ce2077430891250852438c85d916b096e3672871c2f100be088487184b30cde19ac2f8867120f2331a8ced19b05e207043d4519b85e60bd28cccd3f038a33e28cad1a919ba070c66f51919a5a0714673518f8f6a1d9a616cc2d233632628bdc6cb1742353467b803102ae01b28b5c6cb1b362e846cc516185d20ad410d90e2a2af00c404751218f661d7a6c3c155028d35ae06c80d5188530b615f82bb1aa12e9e3aa87198f661c62578c6cb18ee2e846394a2380be4662384c15703ed1c166c08ba11afd1c0602e91ac85eb285485086cb0d3e02b417a87011b0233948c88ba100ba18546bf84bd22be30b46b780830e0a34ac3cc80cb091a00a48728d0b039603ec8d64705810612f402e86cf0d9a07143438d870ce617cc8ab90ba8e032854351835900be1c1417a90a1015a285436786cd0d3e0dac380828f0d0e183c3848cf918ee383c33985f512de055c69f879905d2366c8ab917a8e130a3c3658ba1231e1c24511870d220128c6193833a8e131b2c5d0918f185a1c24518867315e20a8c6d04a3186d6017c61a88b512de455c32d8c5f1b32339c6d091af02aa11346968cc322d607643cc83b1193202f48b047018e0a0bd40568a1521421b3c366869f0d0e183c3808d631ad630b433985f505ae35448ab8a228e031a7c34b86cf0bd20a5c1b58ba70e0230b416b8a310ce6193c6d082b9144528c651882b9057e366464c8da10bfa03740228c1b014e176c2518d96985b1b2c17482b50056123406487a986ce0e8a380c21d00be1b3c8ca8e0f0f5209c451186730eb60b5c38082e90ede465c17f80db1a7d2e9e03186cb1742383c3d486730bea28c460d91010bb603740228def08b201f23d4c2b7057243046cd470981b203543868c428e0b42840568a150e0a46846724705942a02b417a90a10d961a7c3d48ba10c2a1c1436786cd0d0e2e9a382ca150d3e1b2c85080ad05ea4674384805d0f522e8430a80830442430c3ae87050ed20a9c36786cd0d0e2d0c8cf82f71c0a17f461647a98d9e1b3434f8d810d0e183c8cf8e0e8e1342848d587091b36360417482b5232e0e8c10d8d3f038207840ee80db1c16347425f808121c51c2602e90a10d961a7c5d08615234e032c174848d1ade366401484bd0bfa43945a088b304e644843af87090e5a1ea405b82fb0cb9469e3658ba10d42469c1d151ab8d9633e467382e9056a0e8c01580c90919467650a919ca34f0784298519d86ce457a6a6c6cb174212242508ca8974f1b2c6c08d87174219cc6bf85f31859275606d80d918a50bd60568a15214235348ce89d50c662e9c06d82f5076246aa17acba71a9a275411090a10c66017c04280ad0d9e1b34861875d0e0a1da415382f505f21a1c5a44ba7a142275431991a7233a353425c8085015a28545d381c1038a072c8d982bb23560ec436786cd0d3e1a1c3078b4305ee30b42fa8cb3220e348a5a1cb41168619545a651b38442017c15391b18ed21c143ae90c2a3571b3c366869f0d0e183c8cf8d46974f088487149d5a34e46746a6805f214212e404280ad13aa43048d58ba71a5a071405b872d0e121d7c8d78c5f051e36846a885f5043a09c28d7c05f038a02dc39687090ebe1ca4380871502ae01b40028da10bea09c25d3d0a1015a021425c8d4d233a469c4ea91ab174e430489c805f142a1b3c366869f03b21e641d880bd06d6083c8d79107034e326466182bf1aa20a3c343860f1b42317c33985f502aa25ba8d7c085224246b605b872d0e121cfc0a751aba182033c06d80d901aa34b462f8c9903b20ec40318167008a01f405384df042d2e9e86091ab038a44845d38d2ca357017c88690ba974f43040ee90a50202330c878819500be441c64c8039011a1c8439187010e0a1d6c3b8827305fe193c32a8a2c93ab469c8ce8d4d00be428425c8085015a1b3c15b910113aa0b5c1478da118be19cc06c90bb0382071489091071a59275688091a71a9a428425c8085015a285436786cd0d961a7c17482b5232e009c10d90e52352438c06d8d070d0e183c6a386730bea2fcc4ea8c2d08e202845d351a9838a072c68351a79a9a428425c8085015a28548d38ce705d20ad48cb80270436337c87280db19ba070c87151a78c6646828d2c7692347447417f51a18d9e1b3434f86870c1e34048cfc6730bea30b28ceca1522bd466e15c8c9282b7011c0ad4d4d942a35346ba5199806601b26a6d0a1142a) (q (ReplayFast.packedGroup 6 0x51c0fb80f123f943868708728a40347bc64451ff8d9612dc25d8cf9174233da8fec195032147ee0be91df222e1d2a87cc017016e43e4381476d8f3e1db28fbd1f71a490b1e11582c6a3f3032c27c51f78702368a8fac48d1b651d3e0e680810e9d47ce11582d8a3e30b7c6b747938f021e4a8f7c2c905611d3e1cb817d0efe1e7c3a75175a2ea02da39bc0d701a234ac39b8c94a3db03cc67251eb9b1e0e046d442c7858e0aca8e4c155239147a65d381f6a3cf0e040be51e380b603448f151e582aa332a8f1c08d00de478638c8724a3bf03ec0a351dd83ba476e17183a2a3b3020c15251d78cc21a7c8e851d5a14a04040df51d383ae06fa8e8c4c30c19473e1c883a8a39b016c06b81c5239707dc0a391170ea946de365818f0da2429408081bf010e46dc65b91c982b2337a8c5c0e1059a462a8ddd0f71a1d468611882e7056945ee2258d16a15b1db400b90998f3e1c3a51cc6810cd525d621e853091cb13fc28d47678e6202da18ac327067902b636580ad062a23944ba8a391b5233bc02e87671a6a036c0e290ad018e03240ef8de12132365415a802b091a377c04284b7217619c43359075a0ea379a84cc0db010642646f3866b0cde19c42f890bb230a12ec6bb860b1bb9426625f9098a15b28e467787671a6a071402e8da90da21b2c0c9818f004e00840148101037e45ec6ca90ad2342379c84c84b30972468e2468ddea133020c06d9098a3431a848d084d309a214c28d0c0e3019942b66d48d950106036c36580cb091a377c85682ef1aee461411085f1054e19943b48671234542b66d48d950106036c8568de6a2f733bc0e280db00ba1b2c19682b50142032c17584891bce377c04290ad8972426685d90758ce637923b3ca3919de01746d486cb03ae064c0c79107004e00a408081951946333403f80d50072023439187210f6e1ed4395876720ea0ad406582eb091a379c6ef84b9016e41540e98de0a0eb328c03f8d95054e088410f8d771ab60a046e04d09856a365251cc6a30d9e0d741ab8279218a0a041b382d713e528b63b3907505f925d64ba88e50d4628a613c835c93fb0c9c1c549f393e628b41c889fc92eb239418a80ad145225d46854a299a261b348628a2913e628b41c88a2113f928a636782d7050234424bac26d12e928861b383c292eb23944b3c6a306b9239618a80ad151a0bd48e48d0f2342342c02f88e50746427406481d90be219ac68382730ce2036c83c48e5862a02b48e48d0f2342438c88082f5151a1b341d288e521ba42b41e481d9234d2396685805f151a1b2c3d48799019207040f08d072356347c06d8ba11a3a021425b90bc862b02b43518d55151a28e418a81dd0f520e8c1ac830f063a09f451486672376288218ac0ad1472355454686970d9a239418783af063a43045148d0d062a09f43648d231442187451543159a1646142f886550cce0c52472c0ad1aaa43dc68386970d461a7c3678cdd1a120d641b5828b05220db46278d230bd2055c4b388e512ee0c4c31189749a132a341d181e11a3e33740e090f71a0e09fc143919d218a342462790a1224a12fc88c4a399aaa2a3434b86a30d3e1b3c5168313061e30ec1d181dd14720d6413f827d1a4617a46188617184928e634b869f0d9e0a2c1b68d230bd230f43118c24815b1a8c0568afb14724264546917b03ba1ea41d18359063a09f457b8aef0cce46ea8bdd099147202b468890f71a0e0dac14891cb1221426651c8d558d460d5c3518ae9850a0d7251cc0ad0d2e1a8c34f86cf22f62a5484c835d06c20a0451c8d550bd2090c5745099952a42641b38aaaa1331a8c36686cf05ee2bdc1ae827d04f242628d8d1b1055545ee15b90c1151a47246868d1106d61e648bd89111a0e472e66e8157189d472654681dd21361ea46d351c79b820a041428d5b057236a28e2cd4d1bbd470e6ef84b91bcd470611582b2865b0acc1588027018e4292056c32d01592d0608081928d83113c01b8070865b0e3435186c107220cb454a8b3985020d7254ac6a306ad0cb63518357065a1b0239bc1d7220d0cb634b86a30d3e1b3c1ae836706da09f45a585e916821ad41968b388d831a5c351869f0d9e0d5c1ae836d050209f461e85e918621adc612832d8c321b02056c6970d460e1c1c4832d064e02b454c836106920d1c39b918106ad1cde3518d13152a0d648ce827f14291cd688f83c8815b1cdc39a80ad189e34448bdc291051e343c15c8d088e6b0adc6898c6b19de45ec65180dd22da46f40d48ccd1a6a054c67780dd22da06a469a81c5237a333402e81470e761d043da87ab0e6a1d848e090c3007e35dc1418d5aa2f70af415d8d5b051a36a239bc6cb22f6344c67791c31a6a075c0c991070202328c66680d102aa1cda8e1ccef01ae055c39bd1bf00b60adc03687150e2e1ed43db875b0e6e430c6bb91c119460af415d8d5b04fe36a28e0c6cb237a333408c8195031e064405d801b014546f636591bca37f1b2c0188033194633348dec101035606428bdc05b01062a340568a95074603240e081e103b2337468f8d0701ae055c0a3873b0e821ed43d587150e5e02dc25d84b722f6347254ac3671a2102b654686d10d9607748c0818f21361ea41d180ad010e06fc87b8da6951b0bc417182f4815b460434b86a3015a0c7418483af06920d6413e8a950cce) (ReplayFast.packedGroup 6 0x2d0e914839b0192031c3358a150d9a07941e389851686468413691250382016c36586cf169a2d246928da323ee48945528aab05b242f4239870d1c212d26136839b234244940e0805b16912d36136839b234244940e0805b1bce2d2685e86530cae2d325a1c0c9018e19ac83a82f70192031c335839b234209b45a48aab23ee09f45a14b4985ee0324063866b073646845a48ab10ca2368c15c920c96930324063866b04da0e6c8d091f7054644324c2c6cd03ca0e6c06480c7245219ac50a83c7234209b4365898516a22ca45568b49054634340bd817719ce47160ab91cc96a346841d391c71b2926161cd91a10192031c914866b142a1b340f283c704da070402d86d10d9e2d441d391c51a26021c0cc81bb05b226125a8d12506022d445568b490cb647dc6f351c581920e9c6f39231097212f48e2523184da0e6c8d091250382016c85d52298d9a1b3c9148686a45f055c8ef5169a2d2382425a8e10a45b1ca405b522b8e1a377a914c39b0192031c13e866ea44b0e9c1c089eca17342e405b52238192031c51c521981b21a046974741818e086c1108740a17342e418152178d9612dc25d8ddf24232e846ee520186260ac289ed13d1c1544ae8958df2a3ff15746d94d018dce15742cb47898d9636546cd86e70aba2fda370c63315aa2ff423e838307a71b841e943d58c662b521cdd217073609b40e080c700b633746728cfd010248448ff83d519ce1e246828d01218e0364068920119d11e261cd826d19ba485c67e80c9018e33948ff92110102070402d8788a18f431c13843d58736485c67e91ff19ca48441368cdd0102070406480c700b60f5468287898cde19ac2f882710ec61e7c39880b701b21a0467443d58736339490b8cfd23fe09b466e80810382031c02d86cb0f1233e42ae863317fa2b5437086e7070633bc8cb8cdf01ae02dc39587b70f2e11f41e9c3d307aa1a523c4d21104da337404081c10192016c3658ba10912123467b848f0052007c1e583d90bfa33cc01b844b08621e243c5878d0f6a1edc3d987830e061cb41fd8017016e145c07a80d701a232dc66f8c8919da05740d7813ca42f07844b34d018bea3402908c0c70436088415a8ce6a40f1b2c25c84bd240d1d0615a8d2c87370e6c13680c7242e1d0468991971a0d34260ed81e11a691d0690b92110e82342407d81c100b648641374741a4220e6c06391970e8148663b1879f0e86053a90bc6a3071a0d726d6c2b705491d0607d81c100b6053c3a087ab0ec236b2909cd1f03b6341a908c39b018e1a8c695919706b947f602d91fca40b1c643b951fb81f602048fd51cb832a472a684c0c704360884684515783ca09b40f1844722ae376c225852f1bb9455e1368d1301f602040ab80d70382032405d805b02921cec3da87210ea248140fc85a509e6123c25491571945481605d819703323334651804d21d312a4052407580b601d2393d0e90e950e6e0ab80d704da070402d87271a1602048ef87410f561cbc1cd80b6a3fb00d4036439b8d461c141cd51c982ae47228f6cda3058e35b28e4c0d721a91cde3378dbc8e4f055c06b81c121a90e6e6c181e106b909b60e080c9018e1b2c0ee81df03ae09b41cd91c90e6e35dc6c18d2b242e48646b7832d056a0adc013802b032212340ca8d81010a47b41d38d71240a47bc3d58c950e4e02328f6c157242e1cdc0fb91cd0eae47b43d58cc10e4e46f40468c94a393075c0ef81dd0192031c36586cd0d9e46848fe920b239212dc25f84bb216245ac337866b0c16381469e8ddd1bfa1a042448d4d0e1a126c1e382d91b6213846f583a70576113c4fb520b8d961a840418085219343246cd51c9a3420e6c0eb81c100b6472469680d702ae02dc396920b0f66000c873520b8736075c8d08d2d02ae035c87051c98736075c0e0805b0d96484490591c902ae34cc9128cbb0062040405b81910e5206543da8721011a0aec909520ba4220e6c0e0805b2416000c876521183ae01a406b89d501a24844697520b83ae01a4911920b0382489e02d90b6a447070402d9223242242da870c05b21c1489664791bd197548460b880ad03ae032406380d7191e1c349088d3ea447070402d80d1216d47f68d0839b03ae077c0ee81c100b637846a18d9d01ae020c91180b70e521cb43da87b30ea21cfc8fe83a71b9e0a146db5223a342077c6ce80830736075c6a181570192031c36592211c162e842468e0100520f6425e81911be6385c0ca803708961c343358caf0d02478c15d8db6a443032406384b50972380470b921f8c1619ba90ece17243718cc705521984da485c382839b03ae34ac0ab87370382016c04190b6a42f00c40198c95237a330290ac05b006e113c03747058d961c12909c2851a5d48463198a391a95483e1d383029aa346846c982811aa148366b682811bad44ae22584308737077c67e91ff03ba33bc1368ce52342339c0eb8cdf01ae070402d8083016e1cbc3d5877d0e5a1ecc3c687290f6a1c548958d050dce0e6c1d38ced050a33a2895c0c9018e016c337860b0be233dc680844d2255482e06b89d51a5d36b606390c304de36b469650d580b644dc3cf876304de004400290d4a26f016c38e8743226d482625f90b084db0774351826d06b9481e69f8ba11a7948163a081c12407016c0ab814ca3fb070402d86cb02ae)))) (q (q (ReplayFast.packedGroup 6 0x1e0c8bc8381038209b41cd91a1224a354402d80b70e561edc3a480c10abe00b4078817d032a43a43cb8769235e382c65783d12369157e616878322f209b41cd91a1224a35440e0805b016e1cac3db87690e9210a434f86a1003e0f2c1f390c9070241d48d7855f03b633f470580fb0c66060c112c22515f5157e1c0826d0736468489281c100b602dc39587b70ed21b2c650855f19f132861c0826d0736468489281c100b602dc39587b70f2e1da43a480fb02fa06548748ca1191e34fc8dac6330552022c23c4ca180120e6c0e0805b02ae32828d7c38100120e6c0e0805b1c2e076c6a58d0502ae32848fd819521d1468e2c58530a2f30e6c8d0826d22c702b48da8d24a27718cc23e50e9817643a2864c78304da0e6c8d091251aa2070402d8c2d016e1cbc3d5879d0e5a1ecc39f8da31a1a265e6cd90c9132d44ae1cd91a1132f34b41368d0d0382016c4cb50c98382076c6808d9c8f073544136839b234244940e080c900b61b2c244848d09361c3424787831b2e42c665c80b68f070f2c00f80290f0641d62c58dbb88523376350853099731ca43da871500b632e23c1c26d073646848928d510382016c05b87290f6a1c543c181db1be632e601b844b00e11e0e136839b234244946a881c100b602dc39487b50f061c5439086d10376337469c8c8f006e112c1fd808f00de145c65c8151027933766a8826d07364684892805b1b7633cc6448cdd006e45e26ddc26d073646848928d510382016c05b87290f6a1c5400481571942345c01b844b00dd32861c091fb03320a146504d51985a10a41cd91a104da070402d84bd097645a46928da32142385c3868de703b632d41c08d4b1a0a06646a3c15723f530b69118008932f48bc6734985891a366a39bc3511b9d089e1a88cec80130e6c13681c10192031c02d80091a1e089c6d481d903c228546978ce91b6e19bc90f815701f617c46dd8db1089a12ec0a490710869089e1cd91a10012363c1368d0f0192031c36886cb0702089c8a68dbd0cd6487c6dd8db1089a12ec25a8db71b66076c244870d1a5e13840dd8c9d0332265a113c39b234200246c7826d1a1e0e0489281c10192031c02d86cb016e1cac3db8769044e36c45d08db3243e36f42afc63315f62b54112c2ab0dc6157c11244758702004c00a818308ea0aaa113c26d0736468489280090382016c05b872d0f661e3406486cb1b761134113843107960f448fa42278192031c2f885f30e6d0026136839b234244940e080c9018e016c3658985001219bc33585f10c1619c41138d4703b630b405b872d0f661e346a88d6722a6383c21b83cb0919359e2268b489aa309b41cd91a1224a070402d80b70e561edc3a480c91a3638046cc8cf7070203ec0c190bb0aba0aec6a68dfc985b1b3c1cd91a104da03243658c2d1a3638046cc8e05096e0e046fe84891a9a1c3482684e105760b646f5844f13dd30b6367839b234209b406486cb097612d49098d9d1c2a382c1c0844d09121c342708caf05b230b26a3c2270192031c004866b0d9e0e6c337860b0be2261413691a1224a07043658d071a5a351c69e8381089a2d2425a8d3f09121c3427082d9191e30b615d89ee9693016c8b1422780120e6c06480c70cde182c2f8898504da468489281c100b634245a48d471a7a089c6a14b49930a3424004839b0192031c337860b0be209b48d091250382016c0ec8de51bba3784113c44d09761c4c21a4009930a09b41cd91a1224a28545a482270736468450a898504da44940e0805b0d9a42c45a680b700121cb46838d2d078e1ecc1c08ab115561e34319912a969b12e483a400983b626141cd91a1044e42c413691250382016c05b87290f6a1dbc00486e71b3a373c1408b4d1acd0026136839b234244940e0805b016e1cbc3d5877d044e0e640048ce707023372004c26d0736468489281c100b602dc39787ab0efa089c1cc87290f6a1dbc38a898521621b3c0048d931aa20a0401a82d705fa01b46168155223e330a004c26d0736468489281c1070202b41518008a16309b41cd91a1224a070402d8d4b1b46076c70b90b1016e1ca43da876f241a2d3615c82fc844f0e6c8d08a15130a09b489281c10192016c3658b4d044e34946a591f703b6341470b80fb216202dc395872d0f6e1ecc3a4878d030615747088ba1091a38241e583d9085e112c6fd422780b609b41cd8985142a46845a69125038203243658227219218cc83a80b70e5a1ecc3c6912b227634745d0848d1a3645ee1e583d922f610ba895d0750192016c36586e70cb244ac0ed8d3f1742123469e83cb07b210c42258d38a257032402d86cb1c162e842468e0107960f6489550758d96481c25f9074a2770e04136839b234244940e0805b221b02dc39787ab0efa0e72864d12503821b2c3508d2d1a1a44ec0ed80b71b3a1cbc3d5879d1a024322113d125038202b41138d2d22762bde8d78ce6844f0704365838115f61b8c373822715ee1da43db872b016e481c83ac4bd03b644f25a8cba11c152bde36686cf05520bdc3438af6844f1b2c56a84b90abe02dc39587b70ed20aac112c227044a1a525a6d1a1224a2d266848d131bc233bc07d81c1242e1c025a1c39b2342365413691250192016c3658035043e005c15383cb0c66468a4c2c39b0192031c914866b142a26145a183a720e9) (q (ReplayFast.packedGroup 6 0x3ec0c18381070637846ef863322760f4c5fe442d9a0a10b46f347339b2a45ac6ce8d011b451c9e67b8d991bba10b607d83810305078e154826d0736468489281c100b61b2c0f181e1185a10b43938ba1196e1ccc3a487b70e5602dc67991c307022b6c56a8b4d0cb6352a399c17f030203ec1c08cee885b30b40f181e1055205cc136839b234244940e080c900b61b2c676873319262e8467991c301f60e0456d8ad50306196c3a58d4b19c21ecc0cc846d0e0e32d4561842d2419324e69e916903323532399c19519da30b41cd817303c60784154800904da468489281c10176016c36580b70e521cac3da87b70e2a1d243b487970e66324c5d08d0901f6060c1c08d351bbe455c0ab913b000e01ba684ccef19f211d489d4c939bba0e046494ced985a32de1cd8173234232dc89541e3985a0e6c00481731aa209b40f18351214209b41cd91a1224a070402d80b70e561edc3cb82a90d9634246a38ba119da004c07d913b19f133b6699826d0736468489281c100b602dc39687b30e7e33b26a3c1731b8d34261cd91a11b251df6373921a8e67352c6f390b507020adc0c18011054911ae39980b6855305cc004826d0736468489281c100b61b2c15481d903b62d0c2af8d51016e1cac39787b70f561da43be8c2d08d62e846448381044a43247054225870218cc1124cbf99fa157467c4c899c2e1574670446b850a371a154c1730736070406480c70d96356c0f082a9191232fc3938ba1243e470c1c08cf3169a11aa679cd05097233e25a6c05b1a8d1c9e0f0817304da0e6c8d091250382016c69e8cf7169a03ec0ab8726997f46846cc921f196d32261548d5b03c205cc136839b234244940e080c9018e016c36580b70e561edc3a48769169a2e8490f90af191205f400880fb0556449c6824c899ab642bc39687b30e7e07840e0817b070233cc69a4b4d99ee36646ee80fb23cd0aa66448c2d055211ae5a68d4a85530e6c8d08173196e05d40bb8195001209b489281c1019202ec02d819703320aa425c8d4d19f2334c655918b2166358c15b821f054a1dac3d9873f132d0aa60cc817502ee338485a8cb508e611ac15b82cd158a0aa46b6842d0ed61ecc3834cb7a2d612e46d14c899ab636ec0bb819502e60024136839b234244940e080bb00b61b2c05b872b0e5a1edc3d987490ed21e5c39f912b19262e846448d4b1a1234fc23a863308f20aa4247808b056e02a46474c8982ea05dc0ca800904da0e6c8d091250382065c0cc8997196e32248c58cbe9927065469e819703323344654918b2166324c6b0512b84da0e6c8d091250382016c05b90af8e5a1ecc39f912a9b7706540b9800904da0e6c8d0912503820324063921f1a7a33dc0cc8ca9231644646b04d5b82e60024136839b234244940e0805b1aa202dc39687b30e7e356c67e922f1a85356e1cd91a102e609b40048d51224a0704365855d1b762e8469f8d5b19f136ee0b9826d0736468489281c11a7a33dc6adc15721dd354606480c70d9628e49048e0124422d42670c6cb215d2d0e3658ddd1bc22e842ae8dde8abf45ac2ae8d9c82e709b41cd91a1224a070402d8d5102e6338405b41738abe30b41cd91a10d9642c40b98b4315aa36ec0f08d951bce356c65cc6331bbd2d0e85881730abe070402d8b43197207846848d4719dd32e66a8826d0736468489281c100b602dc8588cb8968742c40ba8b4282e705cc6a8826d0736468489281c100b646bc05b855f04da0e6c8d0912503821cac3db874902fe03ec1138ceea35f3544136839b234244940e0805b02f602dc2af81c10e5a1ecc39f8cb903c23424679c99719dd32e639687b30e7e0e6c13681c100b6078c1a88d33245e03243658cfd0aba33e42468cb907b233ca6adc26d073646848928d510382016c2af80b701921b2c2468cb907b2376a0b9c4290d4205cc5a181db0a612d0e5a1839b06a2354413691a1224a070402d80b70e5a1ecc39f8d3319db265c6764b43832a157c6a88c2d001209b41cd91a1224a070402d8de71a6a065c0cc80b7199a328c395918b21661edc6ad82b70e061da45a150e98dce165a864c6e7073942c60ed8dba9b5b02dc39487b50e2a01c2670cc2d04da03243659179091a32e41ec8d1699ab123c2444cbf99ce322467090b31927087c6d6499780b6055c0a4478387b212322afc26d073646848928d510382016c61680b70e5e1eac3ce872d0f661cfc3c191790abe265c6d1455f985a1e0c8bc826d073646848928d510382016c05b872b0f6e1da41c08c93054a0adc2af4c9384da0e6c8d091251aa2070402d80b70e521ed438a8009000a32fc22680708abf157c616878322f20e041cd80091926113465fc2851ba5324e136839b234244946a881c100b602dc39587b70e921ca43da8715001202ec13f8071000600c401a817d1a4e32fc6494ca180b642c22afcc2d0f0645e41c0826d073646848928d510382016c05b872b0f6e1e5c3b487490176076c2af90751be633f470b8e0b079e03ec319817d055211e40ca82b7091e022c0548cae8abf076c616878322f20e04136839b234244946a881c100b602dc39587b70e92157c02a805120ea33f466a8caf01f6066c0be455f83b630b43c19179070209b41cd91a1224a35440e0805b016e1cac3db87690abe086c15590752439157e0ed9075185a) (ReplayFast.packedGroup 6 0x366c1c081cf1b02088402d839d21b61dea216c179241202040e7839900b6157416f8db301b246846c08e11230e17d4707439982f215747089209039e0204004805b0732366c562842d1bbe20dc05b872d0f661cfc3af86c0906f035c06c8ab51a7d10b66cd83810dce20dc06680ef08592b160bc855d1c220e646cd9209039e020402d84c315fe02dc06b80d91a7e36cc87b8ddf07021b9c56284c31bfa475c70785f315e92bfe0bc855d0732366c0e7805b0e5a1ecc39f875f15f6377c360c4730d82360257dc7310f3e1eb4708920907021b9c2618dfd1c222b14338865f0be6383a562cafb0d3e2bfc327860d15e90e662ae839901b203446d991ef19552aee5468dde8d83285487b8cbf245e34fa239c05b21850e660bc855d2412073c040805b23420ad46c0821b21a105e6040800900b61b2c0bc839908e62e84266826d091a38046ce83d91be600dc225870d195e03440f182e505de36dc6c182bb04420a9403887190ed5078e26686cb091a00940f1866a88e70e640bc808100b6382c55d82e505de0bc41758db71b0637846ce80d9044207345628e010d8211cc8d846c180b602dc86387290be21ed482c87151be61b0470a4ac5896a431c2fc8e149577131c1cc8e0b02f20204004866b0d0236dc0bd8e151b3a44b406c866f0be2016c4c28e01243e360c1108cc7218e1d7c23987b30ed60aaa4c2c0d9096a359a3cdc30320ee430a3bbc3af1b9d0e6604081cf0eee0b9417782f107322d0c6d48d770b2a37921ccc77705d60bbc17280cb0aba073c0bc80810d9626145d084890e1a126c24683cb0f362d341cc84e509c22aec5628deb089e3812562c44d089637da1ccc05b0cca17c45628d7f073236c2562c05b0976459c5624b4d81b2034464e4ac580b61e343af84310896331c6bd479b8aba073c040805b055245ac6cb80d1006212ec3cd498585d60bbc17280cb00b6366c6d98d8101b208841cc86631c1e16546fe90591bde00dc22780710e2a1ed43ad826e8b2b036425d85f91acd0e6611086650be209c4863875f0b2a1ecc57f876b0ef60a9417b83988f37112c6d647778aba073c040800900b62614263866b0cde19c434085f102f61e6c6ef8d9b1b660e8c06c83a506061dcc3bb87b30f3e1d7c3988cc7016e360425d921f1bf91e6e365879a95772b042c78ab6956b43dc6d949858aba002436584c70cd6165c3cdc48d004a078a2cbc009098e19ac340817b085a03340328067235505ee15a802302f510b66d98d9b071a1b3436780ed01c634fc1e3839b99560b641c1c2bb2449078e365855f091105ee36782b1056a0334115839a82f305dc0bd817903c6030c178842d1bc1078e67e800903c637841d183a5238a350c3cc8dce83c70e042168d9d00460ad20bcc17702f2020402d81e30b2e0b9417882eb0706365490b8da901a200c415d91750119165e26380090d9619ac2cb8489091a13a4393c0250199165e263866f0be219ac34081e30aba05ec0bb81790102002465f8ddf1b66383c1d180d9074a471469f9197243e37f425d8d6683c71574365838103c6008c01280c3018a0ad44c2442d80121b3c1c08d9d05d60ac415a822b098e10b22afc4e90199078e2ae80090d9e0e040f1855f05d60ac415a822b04da37f4261842d8cd60334340839b81c60b72136c2eb056a00ac36584cd0919078e1c0855d02ee05e4040805b0d9610a425d84c702e6366c154848901a200c4247917682e7131c34f91a105d646a2035c2eb0569002606380c904da002406c80d100d6343c645870d147245e2035c00901a203641cd80c9018e1b2c0b981d903b61c9c6a681e30e66165c0358de11c16385c1c083d480d7165c0f1800901a203243938d4d02e60764365879b15aa2b6c03586e7197101ae3cd81c104da0e6c8d0912503c605cc0ec8597018e032400480d90e4e1ccc216874b0f661cfc68280fb1c12016c365814908b601ac55a479b82e6076406380c90736002406c87270e66165c1c08de701a235346ef8633194637740f180bb0d96116c2df8b6709e612a46ed844f1bc9165e06380c90736002406c87270e6646846d1817303b236540ed8d9d0dce339c07d8d9903c602c40e0805b0d96165c22d879b16d61ecc03590e68e6719ac90f86811b61078e393817303b6031c064839b0012036406881e3191207645a18d4d0e66382c3738cab1bfa46842af83810176116c2df8ac109e612a46f7844f1c1d1cce393817303b6031c064839b0012036406881e3191246842af81d916860e042ae86331c0200240ed80d1195e032405d845b0b7e2aec27984a91be6113c70a41e383c619aa393d0b102e50f4e3868cae87073784651855d24550aa66ce8c990aba1c346cd41e38d0232746db870d23fd05ce00480d7073605cc1a88d3282e7002406b80d1191e1c3469f839b234234b40b98d4b0c661b2c69a81e307020f3c56a8d3908de12a456241e38012035c0688c8f0e1a34fc1cd91a11a5a05cc6a5863301b234bc13691251a6a0e0466f80fb03c609fc69341e380b600d410f90ad055505ce00480d70192031c90c866a80130e6c13680c9018e1b2c0b980091a362e8490f9178801305cc004826d0736468489281c10192031c02d82a903c607640ed8d51016e1cac39787b70f561d243b487970f3a1c9c90f86cb0e4e2e84399842d1a12))) (q (ReplayFast.packedGroup 6 0x130c6ee4afb8d960e043738ada8e63131c2618e0887a7130c6cc40fd8632468400480fd0e6228e483a882b07a51cc607e831923421cc483a84c507a5284e05b8d5b0e551cc621486a1142503f618c82e101fa019407fc0090bf503f6040805b01fa02dc07f84c51bc103fe39587b70f2e131c18c91a1098a0aa207ec31905c246840ba80810012016c26380b70e561edc3cb80fd1b2a1dec3938b511bbd03f6040805b016e1cac3db874902ea1b2c398838115aa2b6c65081830dce1b946fd80ff01fa413457d86350d290f563658e011b3a385c5d0838107aa382a154c1750102385c6ce82a916a2382a676ccf7245e34f25a8c3d122750f4e1e98d9c9427134c29847318e5e1eac3ce817521d21cc2449c1cd039e378218cc0090d460c643bec2e307461b861d783588bf703bc066447580120b8c1d183af21ee34ca18cc17500121b2c18c80ef08ea12cc51c91c30bf6484223ac3190102016c23a8de11972070c05b872d0f6633bc39f8cec88eb0c6407781750102002402d86cb039e11d451c877b016e1cac3db87970bf637740338ba11bbe033416f86e11b2917ee3bd8d770d961a7c21485fd0c2a22245f88ad317ee033432882df17e6365418382a3142511d618c8d770102016c26084c3098e377c6ee877b07a217f405b872d0f661e34218844d1bc90c660ba800906322b1425986cb08ea482470b84bd09722d446a34475896628e218cc77702ea00243658d3514720c646c18d8b0dce03bc56d8893019a0e048f84319839a020402d8d35147202dc39787ab0f3a05d4365831908522e8423a85fb07022b543be8ada8bf7019c00485fb19c336740778d508bf707340ba90e888eb0734040805b016e1cac3db87970ed21d240ba873119c203bc1c0822108ea11dc0c082a5091e022c0ca82b7015232d218cc17500121b2c34f86151a8e17ec2fe888917e22b4c5fb83810dce19446ce831917e517ee39587b70e9207340ba80810d96385c398838115b6060c56986e501fe03f42fd869494730b9451c4d35898e34d42618d009a6b0734040805b016e1cbc3d5879d02ea1a7c21486151a6a0734040805b016e1cb43d9875f019605d43658d7b0bfa2b4c5fb83810dce448c6ce4d7b839a020402d80b70e561edc3a481750d96385c39884c115f60e046b1cad515b6060c31a86e501fe03f434a4d618f16356e3db87969aa30b7c0664d478d961a7c7008e090c2a1b9c5fb8adb17fa224c32783811802366418cc2df063134e602d80b70e521ed438a8071000a431a18cc2b10632033269acd8321d2362a693c0510149340606581750d961a7c7008e090c2a1b9c56d8bfd17ee0e043278d992402300264acd6f08de3252679cca308de3652676c0fb132d33563bd82f100120e8c36586cd20aa46e265fc0b70e521cb43da87b30e2a1e340378007085d32e63658cae996f10a48d54cafa0aa34d264ec1712329324e1718726991f1b2c2464c8ba1ba0332644c06505c20332616c6cb22892d9e36590551a5a11bc6474b499b4611bc65a4b4385de078a57fc2ef243d2bbe1d38aaa958b1b2c00484b30449267636584cb091a0f6400485a3091211a41c681710da21b348b58d97097a112c6d1870d03c6415426f8c9903760b9469683c70332363c1d3899c90571b2c112417582ea1dde00486cb0e6f131411247318e5a1ecc3af8da32342362c02d91ed043a09ba0bcc429096a05e21ccc2eb02f50aae365800909a608962d885a282f305cc6cd41758d9605e41cc81751742380411282ab0552378489683d39c2e1cc425e808100b608842fe90c685530aac04081cd05510aae06883d28553385c3658ba11c0212f402d80b70e521ed439082a91b6e1c342608abb195d0aa63658ba10556385c70084bd00b602dc39687b30f1a2b1470b8e01097a016c8a08d82844b05e41cc8e170d9605d45d08e01097a02046ce91a11b0617f415482251bc2073439b42a9873236740ba80d905520b7c6db473785561b2c5d08b491c010aae3658ba11c02112c8268df282eb05e41cc8e170102002434f8e0b02ea033c06b80d901a2350c6db8caf21ee37842378d9d0c660e0441582ab05c203342618e010c1a38542f98aee855703646db80d1195e11bc6ce8e171b060884155876b0f661d7c39b85f51c291cde02d8cc688df0b7c8f741758732382c0ba846f1bc11cc639b8d8288df05e41cc82f500120b8c3bb83a2844b0204004805b23420ba48608d83056a0e8c15b821b074a09bc3b1875b0f3e1ed4398876f016e0bf40e18db721ee350a0bac1790732385c25c808100b6073405b872b0f6e1da40ba91a1044a36720bac1790732385c25c8081039a016c05b872b0f6e1da46c181751b3a18cc1c08221055505d61cc8d8302f2385c25c8081039a016c05b81751b6e11bc3398e1488df02dc39687b30ebe42ec15b82b3043609ba0bac72b0f6e1c0c39487b50e420e64040805b05be47bc15882b5195e0adc10d8031085a02342378175002d2aee15d8aba958b002417087269577335421647278d961304077872709192ad62fc8e1a87331b2c1cc8ba119b91dee8508de68553002406780d105520ad401190ea8d831304246442d806202421ccc55d07322aec2ae842d1b360e640bc8e112412073c040805b07021b9c36082e11b66036488646c182f2157470886e7085a) (q (ReplayFast.packedGroup 6 0x1ecc38a873f0ebe1c9c2398ce51b0e3302393c6cb0012064c0808cc319ce1c9c6b74737898e355407e86cb1a1e3474042896705de19bc2f88d23130a071c07f90551a0d1c9e0aa8a228e0b1b046ef41818da21b2c0c045fb81fa458a23ac0830e010f5667391c51a590f4e041815521d90e666c38cda863307446828cf9055718cc67342258bf2348a0c0d0f10326008408081810199078e019815500d9060607080eb037d05ee87d871482f3131c51c417381fa00243658d1d1b3645540c940ff83a2075467e40fd801203f406780d701b203fc0b98d2f05ea05d617884c70f32322a0b9c0ff01fa035c23a40ff81fa036406b817502e605e40bd8c2d01fe36da0bdc179001205d40b986cb0d3e05ec03282e10e4e06043bd85fb1bbe130c65086331bca18342f98bf0830300240ba80fd02f60b843938179019e1b2c1c08ad5191213140c08afb24350606004817501fa05cc067817b0d96322426186970d3e1b34367827f050a17a470d860d0d922b44569861915b105ee0bc800902ea03f40688173019e1b2c34f817b19461dec3868ddf0c662ff44468181098603341858bf90caa460a0c0cd770ef61b2c34f86151bba17f45f8417b82f20a7c0ba80fd02e6035c365838115aa06042148ba102f62bec31983d520aa34fa0bdc6cb001203f4067817502f20e04412817301b20a7c0bd80cd061619e456b41818d9605d40bc838102e62b6c56a869f0c2a2b4c32c8d8b156a38220bdc6cb15b62b5434f84c307a618545698659156a362a0bcc17501fa03640b980d70d9605e46168da91b7a363c6db91a10dce35c40bd914717ed05ee07e80d902f205cc6c791a1213d05e6004817501fa03440b980d70d3e2d245b38cf302f201948d082e11b3a1c9c2fd84c307a6368430685f30f1105e607e80d1192a035c5b38173169200240ba80cf0d961a7c0bc817b1a8e019c67086e717fa03341858c010c9e1cda0bdc6cb0d3e10a42fe861511122fdc3738ce082f305d40b986cb0d3e130c30a8d010bfa2fdc0bc86e7089a38520bcc6cb17e22fdc5b2865109b60c620b9c009098e28e407e80d902f636a41c081750d96033c41280cd05de259a07ec0fd02f20bd40bc8173096603f4004864d05e20e8c337866b074a19c40c081e304fa0e3466a822505561c146c142ab80b61e6a112cdb3096e36da0c0c2f10c9a0e34004818103c6366c25b8cd51b3905e60b980fd02ea1b2c3668179044a4824155839907022b5456d865b1c2e41541e38d4b0b2f0e9c552439982e608949048ac51bc108960bc8173096600244b3806515fe0bbc0f182251bba12d46ef4225896619ac00481e302ea1b2c1c0859715aa11b406684e9158505e60b984b302f2482411284bd09722b14365913c844b002436582251c2d0aae8a68dbc82f305cc07e8009030236540bc916b096e0aac6ce4179897605e44ce8d9c830312cc1cc417b8732363a0b9c0fd03020bd40c082f1098e19bc13e818105e203f4004817302f6131c335867107460e94326838d0102016c66a8d83039e42e20bdc17302f600240c0873185e20e8c1d2805b21861d6c3da876f060619c4154c4c70cd505ee004818105e203f402d84c703c605ec6d082a9243e20ac6cc844d0e610aa600480fd03020bc4263817b0cde17c4326838d010205c402d8d6f19aa44bc8c3418182e605d4040805b0d960aa44b391a1016e1cac3db87490ed21e5c3bb879d157606043bd8ddd1742377c319913b08f6004c00a848f02fe0a9c0ca82b70576328c152c0e3015106061e982a901020e040c18181002203d407d8195054a0adc15d82b91a9a34244494abb8f3a1ddc154808100b605cc05b872b0f6e1e5c39487b50e4205d43658af70ef62d446ef870d09822aec6514af78f3a1ddc154808100b605cc05b872d0f661e3439587b70ed21d240ba86cb07022b5456d81830302004c00880f5032a0a9415b82bb0572224c32c84369127336c65a8d6d00a61cca3cec967055246840408af68eef0aa4040805b02e6259c05b872b0f6e1da43a482ef0eee1e74263866f15fe17c46ee8d671bc91e76177806502ea020400483810306004415282bb098e078c33780cd0b2e17c40718cb315fe2614654477785de4684263866f15fe17c46cc8d671b411cce07180a2855307340e18cb9112505ce07e817305520bd20bdc2e902f50aa60b9838d01fa020402d864d098e0bc433785f105521ccc6b88cd5231236da154c2f1098e19bc34f84290c220d446d3417381fa020402d8da9039a05cc05b872f0f561e741548db11b5236f40e681750a5e43a46db47378c1e2fda154c0fd1b520734040805b02e602dc39587b70f2e05d400486cb0eee46846c780ff0e6e0aa23bbc777193905ce07e84c71b5207340ba80810012016c36580b70e561edc3a481731b6233b41cc852f1b1e47ac6b18db682e703f46d481cd02ea0204214817323d6060c07d8ce899db1b2c8a54c9d88521a7c30a86cb1b5235c46de8db70dce17f45fb47319b36339c1e891390e8a1e4c21743198d9630045fc865917e503fe6d48afb1b7903f6004831900ca0b8407e84b30bf503f607e8c9d21ee46cc44940fd86320b8403280fd0e6243dc07f808100b602dc39687b30e7e130c676473181fa0c6417091a100ca05d400485fb07a7131426383d30e62328457d83d49943) (ReplayFast.packedGroup 6 0x54c0a345fb83be07da2adc00918cd0e6e89a8dd68733017402f8ce4870700244b38383189e0a24688438392ce00241cc838312ce468436586cf1aaa0e6c2ad828905060b5c6e5905507021b2c6d38dcf0aba27c415c8d588ab70e6c1c08d550706259c8d080090ab617ec1408c668bf7002463186cb0d9e315c16b86e08ab70024831439b92ce46840048c5f0512364a1c1c38312ce00241cccc6b051237021c1c6cd1aaa0f1c4b391a100121b3c1c18c771b6634fc6cd839b074e0e0402280dd15622aac2ad83991c2219443438aac873301148d080650d9e0bbc269866b07320a0c16b43838d9a35541e389670d460e0c1448356873303a405384e100fa03a4368916d02c606e21c1d1a100121b2c62f8c6318a60e641c183810bf60e9c17784d30e4e2aac552866b18e611c45508c7d09c212a454f844918dd1c9e2688afe8e0b012c82846e585d619ba370c2b913e109c602f82708d431b3c87f82b08bf700246408c5f18a618cc1c08aee87071b3c16c800918be0e0c63145978d721ba21bfc06306fd156e3658aa51562002463b80631c16163c1bf8aa68737366c6d986cf073511ce022906887070024629838318850f5639780b6873300243658c5f18c6314c82e83810b2d0dfe29f853b00f90c6602f9186844f03bc112c4c3019907de07781e3898a03320c0d175012105ce372837f0ab5052626880cc81ff0c2406640fd86160332004c00901fe05cc0a482ed07460e9407e81e321ee465411284cb0301078e07e814901fe002411340fd81fe078c84d814901fe03f450a800903c60bb403290f107461b341a883c9040a0334269817319d2074c6db40fd83c603fc0a4800905da0e8c1d291a121ee060407e822509a642820f1c0ff063205260f181f7029203fc1cc82f481fb05cc07e80ad232218cc8cc439981fe00240a4838d0c9a0bc41d19197074a3354112c6cb0012064c07890f1032a05cc11291c503a6350a112ccdf039233f20fbc14902e602bc07f80fd0012016c6858d0f03ee430417482b5056e0e8c10d910a83ef03f40b980af01fe00242fd87311a1905ce07f800902e608940fb8227968628520fbc17303ee089423980ff063208920fbc0ff001207dc6498726844b05cc0f1c14901fe089417a417381fe03f405680090d96078c8d082ed07460e940b9883703ee43c40c98727032a03c487b817907aa18cc850417381fe078c00482ed06a20e8c032805b0d961b341cc90f10326460407884730792081406684b3044e02dc041808502e5089e07f835100b61cb43d9873f044e47940a34227844e03fa239c6cb0012064c07890f1032a03fc8c082ed07460e948d0806500b643dc0c091b707aa02fc259808321e602dc65d803321c10e6607f81e306330d4407e8d1083c703fc35181e303ee1c9c155c6e123b907de06c80d701fe03f48dd8d0683c7052407f82f503ee12cc36581e30012064c01090f101fe46041788737019907de07f81e3151a1b2c004819301e2009c878819501fe016c1d19197056a0e948db83d5010602dc394872d0f6a1ecc3a8873f03ee051c66f41e3829203fc1c680fd1a3a342c0f184b70972335468f41e381fa347404280ff00b602dc8b0872d222a34320a4c0ff00121a8c3be40ff81fa002436580ff1a26064c014870501fa03fc6778d130d9600240c98101199a05546aa8727237e02b404281491aee46846ca86330ef6078c91381d3038a32bc6f041e3896612d457f8ddc829303fc677814903a6071465c8de08293355407f80fd19de344c36580090326040466681550e4e288c38a87b50e7603c402d814881ff355400481e3055646845a180ff0d962e8407e80090d420e6418c8d1a87331b2c5d080090d420c6407e805b1a1e449469280d9097a02dc39687b30f1a13048bd8c8e8557078c15580ff81fe132c3a442ab9aaa1b2c0f18ba108d203f400482ab19da346c6bf80d9032604043af42ab9aaa078c3658ba100121a841558319832600a424684cb0a610aae112846901fa016c6928d0f1a16463425e80d90982323c1ec8d17089634e4388800d04e108963658ba101fa002402d84cd04da323c01483d9214a345c6878d1b1a16343401b844b01b201c438a87b50eb6089466341e381fa02b4239896723420c642398967234217ec3658009032604046aa87270732016c0f18dfd19f2334c6cd803302aa020c87080b7241214bc70541e388e6259c8d085fb0d9600240c981011aaa1c9c02d808503c602dc8b484b7097214bc70b41e381fa02b48d082ab00b61ca43da87150eee18cc0f18cc28eef1ca43da871500b6078c66d439988e6355407e80ad12ce46842fd872706320e621e9c3a703ed0e662fd86cb0012064c08080f1085245a407e80ad00b60f4c04280b70e5a1ecc39f82ab0eee18cc1cc477780b6361c66142ab855634121e9c05b1b3633e41e98cd288e703f400486cb098e11cc4b3806505de2bfc68d90f10326033408087368ebf33dc3af8cd08e6f1b443bb455b8ab61a52239c4c700121b44365873721e2064c010810108e60bbc066877781da038c0df4473898e1cdc3a48d550e4e1b2c0048193020232dc17584731b0233e4669875f82aa43523a4c0090d9607440e380ff2286337a393c00901ae03648a88b4c88e712d404286cb0012064c08080f100b602dc394872d0f6a))))) (q (q (q (ReplayFast.packedGroup 6 0x35c609a852a945b17445164d6f837e07942d64d6d8a0e15b26b5c50d0add0b0e17b82c29acf045c0d14d6384be0d1a6aac38d0755353611582ae9a97021403f84949a8f02140418d3c9a870c3c1e14d3f810201fc0f781a0914f0214041863f114e22cc69ec5c70c7934e627f85669a6b017c3c8915b219e459400682709a67021425c87a49a5f037c0664d2d8af615ca691c3d1089a347e2188d1782f601c2689c1db01da078a688c05d0f5e41c40a74d0fa2361c82684c19d0119341601b80d9089e01c2680c583037d33f60bd806e99f301140524cf7898e19a2679c59f0a1a15b2677c649096128e6355822d147133b61d381c70e7533960e88146992714342bb85990ad92bfe15c821f15fd16d6672911f035e013416882cd0426324c35885b499d316f436f46078c0e1aaa673c5d70d5533961dc80eb223e06bc02682d1059a029464985850d623342670c5870dbd336e1f183e10d55335686582708e531ca486f826e99a72ac420f4cd1877e1b7a666c4c308892d9e0ec8b6696870b445a14cc789fe1582637cc6f04e1330e1978346998347840474cb9a23643d265bc681064532d634286830dbd32ce2e285e0995f0344018806c9953032c2794ca38b6e0852650c5850dbd07361c081cd02f9327617181e103ed3256320904898e707846394c93827a0514081834699170f342174c8180ae107a63ec1f9011e464c3a94c799562108a621c4d3188531de2fa86730cb931ce178906698df44fc21a47398e721c92635d0df04e52e9e5d381f898cf0c9c1c24c63828e41bc3854c5f898613ca62dc7150e6d315e07181b5095602921d9c3b30dbd314e1eb841e989f00ac2104c4b8bea19cc83c827088671d943c98432988f1e9487a4c4385e219b2616c02704d52fc6091824d00592d9e0d7815d041d2d46116826a969b13445a4c3d708892d0e25680a6964f0bc40a44affa34a0a9a57dc2f107452bde20686452102179a578c0fb03862bbe55d872495b71c640364ad587ae108a568c0db02ae03ec562c06d15871c5488d87aa9577445c0a3474781060ae410f8746956b434c0364ab187ba0f6c3554aad80da434c4b34aab81aa00ec15f8996954f03b42794aa181da2a562df84f2947309ac516c5cf0059288e27f8a0187e214624f9c76120de053a4f8c15712cd27b62fc8273227e10c24cec0fb029d18d602f8634932f01fc899418180fe06024c2c05f218d1ede04289848e23018438847b5838a44623d9c58b24151ec60428b5082eb07640ba47af896e454a3d6c07f23c51b860e286e0844f019c11347ab838a265a3d3c1c5239110b603f842c80e3016c038406d80b601b2039c05b00e501be02d806e82fb02040be426f80be09ba048c07f0121024e03f8092854f020c153417f810205fa0c1c081030510ce030843288630184218408d80fe023223cc08508f110be030842e886f018421b443580c210d2139c05f04e5053e02e814e829701740a5414d80ba05320a3c05d028d11de042847688f7021423d408f80fe023a23ec08508f91c1e3d987068f471ecc3d147398f661ce235dc7b50d75172e3da85ca8f4b1ed491646ff8f6a1bfa3cac7b50f291e063c087ae8f431e043d347878f021e1a3cfc79f0f591e163cf87a48eaf1eac3ab47038f6e1c0a3acc7b70f091c3e3db87588d771ec435d45cb8f42172a00bc70f002d1c2e38580168e0f1c1c00b47038e06005a37fc6ff002d1cee06b805b0e750e5e1c081cd072d259e07d805d22251ea654687a89127014c83d426981d209a2446c0ed20c117a635785e886971acc1a5434d8d660d322b7c6cb0add15c636585708ae71b2c2b9456d8d9615b2222c067088901f6031807c8bcf1abc2f345ef8d5e17ba2f5c6af0bd517b635785ec8a571ac429543498d660d221a7c6b3069d0d1e35983468d931ab436445758d9615d20bcc46902f122260048af0906f012c827482b80123202412c00918f11e760048c768f3700246394797801231ba3c6c00918c51e260048c5e8eff002462d477d8012315a3bbc00918a51da60048c4a8ec70024623475f8012310a3adc009189d1d260048c7c8e8f28b4153473f8c8a1b7a39dd1e900d91cde06c8a228e63192416b472f81b60e9c17e472da23a1da2395c05f21851ca60e6805f23bd1c9e2df84f88e47076c2d9821088df168c286857285571e7c3bf4179816e1a8c15586a302f20d62163c65517e105e61488179016e0b8c1d783a303c20bcc1c680090d9641741d48b2682f31c8c05b82e3075e0e8c0f090f7232a02140bc82c708de430415b82910012313c629905d18ae310c07d803b0332034c046817f0e421ed43a341798522002462f863302f23202391c0090522312a31ad0c30546436205bc0b715290e0e03f80d5057e00ec04640b78706355405b800918ee0a244b340b78d4602dc144835c82e7005c84c8762816f002435186cd18d602dc1e3817323420d7205bc08503ae43c40d38195220e00243658c63189635ac6218c4700ba074401c8635011a1c8c3db872b016e12dc82a8c788c6b002415b82bb065a317a0b9c0850012318c4ea8c4b18a601740e883a702e6311c07981530c6a077c63c84b721d918d60048c4b00ba472c87841738012317c63186cb0d9e46f40808c4305b2429415d89f313f6077c50089ed0c6a05cc63c46e181e6) (q (ReplayFast.packedGroup 6 0x229445b484583e6211290fc64d00ce01942f986130f9e07cc6e08844a43b470c8cc921c9d5f3abc2248ea0a43b1ac490447db8faa424436287cf0c4e1f6a90dc5cd0bd1486629386de914b188431388a4a42f008400c8141027a484e3599048a1a30164868520b9a661c52903d20700ca111c8e19191018a02e48f281650aae1ac429392130896482c7f784f9233248343d38fc2a42746442ab86b100ca019c8e180c501723fc47bc84f9233248343d38fc6a423071486a520780ce111c8c8844f089a48448f281651ede055c8c192069aff085c2528d7ea423470c8c880c50172019c8f281651bd23efc2ab84f92332149c906cd7f23c5482e8f28f729e27016478981c5216d477e1e884b5018a03042f885a30ab2477c21b52098cfe1b7a903c7d50c4e1f328f1c0c10172478a902c02500321ac43578423199d480601890b6a3ff111c8c880670aae14a48fdd1fb089e112c80e51fba02a113480b51f7a386019c80d80c50182168c06280b909e613e403380651b8a018c2bd8f7f996a0a6a39cc19d0e713b6e76d8f7f03363b9276dc19d032e3b6a8fac0671e8547c60338f5702aa3c8a8f7c03301e62b126e3c5050b0a371a8f6c6b50dd147ae36287d4a3d308744c251e7804a0064320863f084147960b285290aad478e0b58216a3bf358423b51cd818a00948df51cb87a211da877c1cb21dd472627f8518a38f1aa429851c3818a030403186cb0b4620923fec7fd102e090c4564e219c42388c0cd8e4e9c4306740cb8e208e73023c39c811aa37f19042434d1f802a001468f51bb8c7e179a8d4c063235146e638a90fb085d46de32386dea36b045428f51b3a40a0bfa8d8c6b90caa1ba28d4cf15235238dc03191af82a6391a8d4cf1500c6396278ad1a902ae056478a51a99e3a05547a949f393e609c28d2d0490fd1466606280b909f21904279519586ee05028c8c36d231b030c060806506b643c41d14f1380ce01940ab81591e263c5c2fc8f188fb7460c3e647c98fb61f228c4c57d0dbd461e0329185865e0d628c1c06700ca45ee2e68610a2f308c418982aea1a7434c0a647118e2209c28bbc21d04e145d602280dd00f945b62688444830715740c1499d839626728b5c05d03a61d9a8b4c0df0352028a8b3c50f07ca1aaa531c1ab028926d60e8814e8cbb15ec23f8cf285f302143198221130a09c48c2876505f21e0432e498d83ca0eaa4a3c1130a351f8e3f1880911a604544da48098222045c4a347e391ea26340898a628f931f043e481170f851f6e40487db022a1f8a404c113022220228b1c08b0349458635b86bea2af141435551558df61b7a8a9c3f522a3171c2ee514d86c642328a5c50d0ada22d4298514787e6189c2ee5145a256450e3478636a14342848a0c2f10ccd44f61bd90f0a2771b7489cc1bb0372013405351358b9a179a6edc5e90bce015c6ed513381161262896c651219944ae2c78560a24f193c2e48636a247192405082d8a23b100c209802ca2330bcc33b5115a0323a5c225901ea22739c47f0844b1fc544367ed8fe50c663faa885c43d0c21335666a80708b57162c2d5510780f60a7287fcffb1e020aec80350f5857e3bd2879c6a50a6143c637a86c8a1d3082c1e450e787ee1772870c63f0dbd437636e82d8a1b7171c2ef50d988e218da865c4ff022a146a864c0311a4712d469150c78b9a1aaa861c5c921730a8c31c50b58d661b7a858c58f0ac542be2868572a15b08041e2509f85e619e284dc659214d4266151838488fb12d41e884371ac211f283dc0ef09ed41e602f821d0dfd41de25c83d10bfa10da83ac487091a15ec6b55067810a12dc3d2506383aa4592830c0d501b6388a82ec1dd031541460758deea09f03ac0ed80cc9c2f012403e4e158c4e188c5c04b798c3a188430c8b7890d319545c648578b8e1782428c85710a20fd4434485787ee0fc442b4e1185ee0ea267eccfd085d383e15c91d89c17157423b4e0980a60502702d1e10119380617480cc9bfb03cc07d8eb29bf712b4053864309ed37de08381929bdf07640664abb80ba43b20bec0f30336072c55d874b02f9368610f82bd23b13656072816900f922fe2e986aa8e5b0bf439691d8854f087c15c82a6917312f42f98430916b13246f748b38d121ba2453c5330a76107a44dc0e1014d222e2c480a1037d21ee2e285de8fd70c3c1e447d18dea1b7a0a2c101031504fe0a2801b027d155632886ea834301fc44587eb010206840d18d951172155444d81ed1165155644587eb1b2a22e42a4855510f6044c3e8488b914e222c6ca88b91b4214f444d48b38a8a1f42453c57d0d9622fc04280831166229c6d988b4914f365445c86ad0de2229c36f4df381c613da6f7c3df088937ae37886de9bcf01fc0418de584860b12213c6910bc1107620e801f084d3786312867a9bbf038c0534ddd80a2128c6edc3d9083d375e283852a9b9f0e441c44dcb80fe020c1614dc7882a14aa6e0c6f9063a1a1a6dec6f70dbd36ee35285e90bce015c1ed841e9b6f10542f64db38ca218ea6d8c6fb040e0f126d4c3250679369e11b82390d55368e2e8802c9b4322fc04080850acb163c2b24d998102021469c4d978d260e2a6cac8bf1b1f1ad43614d8b8df20c741e44d8785d20e8a6c1c57b1b031abc39f4d7f8df21b7a6bdc51b0d161b0a6bbc1f30b59) (ReplayFast.packedGroup 6 0x3a962de8ea49cd7019c031879b088e16f47358e2b1d4b3a9436f4e6b80c6019c2de879b0392111c069803d0dbe030c0338063004639ac34186430cfa473474382af1d523a8c73e84bf0bea0be2735c0c5018602e4033806300b2008c27a848f0c92127c1578ea31cfa12dc0c082bb057a3a1c1458e6a9e8714cc7a14ea58daa031405c84ad1d4a13d27a1c7af0a4616e47e080631fde38e47ec84ad1e8638727f7c7b90f5e225c2c58021003205940a083451fde17e41bb8f3f0bd64884805c06700ca18427f7c7af0a46018c74f81650042006409e81e50b723f040608fd9095a127c0dd8c9303253f6622380c5017213d431f88509f83225c66e85231e8a33a2428c44710a133762c5806719b93d16031802100321acc3588c4502ca05027a1c0d300fe225c3d785230f72072478984bb1c7a4342789c0631d5b39242248e4c8f73148c3d7806700ca018c73a8e73089239e2291cf13089e1ee475685230b7a16e400480671c061b7a291c4471d5a3c4c22787b90f5e225c03391fb00ce3d0c06280b909e600242c581650a461b1c29b92168a47059403385570a4614c25d3cba700d93ab6789844f0f723ab47a291f49d5b1ebc7564f459e2600dc22787b9112e111c0338021003205947bc81d323323cec2d28fc701ae055c036871b0eae07e40ca853302793cf615f80909e7716fc8cc4f1380ce1ebc3dc90151e763dbc6f48009088e031405c8f1309e613e48cc8f3d02ae05747df4f3d80ce40ac0b28de90f9a1f543638f31a432485a789c0670f5e1ee480a8f3b02ca3dbc01080190b7e3efc0ab8f130f9a1f542a491948f9b188431486270f9e1f4c3e68f178c7e44d2789c7af0f72019c81547b9889a112c3d78f7308961ebc2268f130b7e1ee40ab8fc29e271ee40a8844d089600243d784471d5a3cf478981571ee53c4e7e080c5017213e48cc8fc302bb05749064ead80ce47ea3dcc7af00ce47ec3d7844b089a1ee40b28f3c8f73225c3d7844b089a3dcc0e984bb1e261ee4033806500b23fbc8ef900b0d02184c75690309e27113406280b9088e13e429e91ea8f5f1ebc719c447004a006406280b9114e13ca3d7c44723fe1ebc0b28529004200640a08345004a108c7ec88970b16406a3d7c4471b02018c3b187af0b023cc23d7c8971e2e47fc22387af089a38ca71ec0110e0138d61dd86de9c671ebc03187630976360406280b91e3240a4252849b095213e40e98f451d9602141e8803101a238cc21b8f13241a3c9a719c0d1010a016438947af80c61d8c24784bb1b02031406080b900ca01640108e352052129424d84a909f238f41e88e410bf21ebc3c58d5b08ee15642ae8e33031a48340df51a3843a09ba80dc5e91e7f019c8794f17888e3c5c2dc806700c61e6c6c08f31a05233a278bc44700ce018c3cd91ff112e031405c84f30936406c78b8f3f03a612dc798852100ce468a798c06300ce1e6c06280b909e6406c2548ec500fe12948148d810dbe019c78b80631c76031405c84f900b21b1c34285571e6205448ef501b82ca4794363901aa3ff111c6c080c501720194031855b23fe40a490292079efe13e2902c0630ab633a28ffc447004a006429284a5083d479e0f785ac82bb030405c81b102ba08428efc0d90f4a2aec38a800300d9470e06280c3004a323c3ccc799016d42461108984a06b090c1a05029818a02e425391e709e93dc62c0841e9d5b17f43e74ea58032377c71fc6430dbd21d603188750f19360601280190d621abc2114897912e38fc223806700c6009400c8d810b6216f44128e931d4a059475684491ee23a7280dc529242e3f662948fb49f83008400c86b30d62050243ac0c500ca018c0128c8f10cb05e43ce485190a221941f988749b03225c6c0844b089e019c2d890349b03225c71f85a70b6236027dac0250032108c322841e9b0300242238025003236042de8fc11f6a3dc629484231ee2107a7dac16502be3ed27e0c5bf1f813dc632292169b033dc403380210032035c6c0902920363ddc2948165038a050409e8345032a42447ec4d81888e11342dc85bd0a6640bc00480250032108c6c0841ea1232e9c8fe4f718012111c0128021003205447b885290846107c09e86af0c8a16f48244f718b6216fc7b881571f81225e2d391911142225c8488898912f470c2d38e3f23be464422380c50172019c03280630c26225c8fb81650aae149c90e84f8a3ef3a542248e8c912f2284223806323ca225c74a51df888e019c0128019240e47ec29491830845470e71f91c32322111c2ab816523ed470e8ef85a72322228471f8067240a470c31091fb240e22628e1d2051c7e149c35885a70a7247fc22380c5017213e43e591c3088e019c7bc81571f8e466490652058b4e4644450806700c6225c75351dfa32238fc22391e523ed3cb6346833c9c7f38fc2d38f2c9e8f16147a0c5050a553cb60338f411e8616c48c888a1112f188444b4e3f80c61d8c2d38447018a02e40328e3f089611349028f3d1e5a3d1c2d884f909e64664247849b094a3d148ef88990bfa48247a44e3fa322018c0328e351c7e169c911853f114239042fc88978c4e22648c18896a44716c491152258f1e456c83791650016051a911c447018a02e4279848f00c6155c2c28dc70a0a14ac24d8e3d00c6019471a80671c7639048ef85f92443))) (q (ReplayFast.packedGroup 6 0x2b0c1f5844d08962a540b58fc2958705740a88ac29a3307140798d19222e1d540fc819d1e112ad606b80090f5e2ad468ccc5b205d1ebe6c087ae8857087403f80d123fa1c548849079085609c2561c0f3158533d606d8aba952b05740858a9523520544031855b07d6111c68c8e4719d6112c67a8f669a33057454a81551cd6018c54a815d02aa111c2ad8151021646a46328cf5818a030405c8f3b0b7e13cc6bf84f8952b018c54a83eb23ee018c54a806518ca156c22380c5017238cc2528cf5240d2b1601c80f3158933d6719848f02ba018c54a84470ab631943d78e270072391c07985bf1cb22b160e28aef11311ebe81480c5017212a427984f50dee1ebc36f4a9587d6111c06280b900ce113456280d101ae47ec7808fb709522a52562c15d006601b41f5844d02ba00cc22380c5018602e4033806500b2008c38b919323f63fa47b58ac50b7e03cc279848f093612a48108f0107a2024466e82b7055e3fea674c0f3028d2b16031815d021605bc3edd1910fb5225e2de85b90dbd0fae0338897158a47ec44b815d00ce2b147b4815507d600cc22380c5018202e401085bf09e6123c2548efd01a201b438b9193011e06540cd818b1f1d316e0e98146958b0fac44b806700c61e6c2238ac510892bc62c38f4095b70bdc1d64ac5888e019c6c08d188957113c6f443eb912e057403384ab1f622b147d683eb15b6019c69d80630f36111c06280b91c5613ca56dc06715e23f1a1f5c0671eae03cc0328fa5021647c4019844700b2009400c8ee500fe034462d8adb0e4a023c247828b1f3647f410e87170e0642fc1f5811b1f7e145c20f4adb80ce3b94068810b23e22b6a62dc067032a3b6c01080c103152b160ae80670956225c0608021158a065462d818b1db5316e0ae88970956019c56281951eae03cc08591f100ca3e9439b87152236339438e913101b202e400c80a3056e0eac17e4af1889e12a47df4ac580ce3d5c079810b23e201947d287370e2e42fc8c980d90066111c08d8517158a3efc2278fc6958b019c0128019083e123c254808f1dc92b0e06b803315891f9e0798ac2895712ac0e2806703923ddc44b815d0b62019c0ac80d70066111c06280b909e6123c7bc844f1ede01b425487171da6464c44c44ab912e05740ac80d70066111c06280c10172019c0108ce909e6466427c848f1c7212ac3f38c5b0b1215ec252818d15e2113c67a872511323c3267ac15901ae2b6e0198ada95e3019c7838f6f1f2e2bc444c4c5b891e056406b803300ce018c3cd80590dbe32d433f8c5b089e01b438a8717232622647878f07093634cc7854c5b82b200cc786900d1132478439b47e78216111c03386af0db6360467a8de9194e06fc079819d0e720fd43f344ab818a02e422384f9233213cc03384a9094212ac62d8d199bd2113c7014c5b82b2035c019806700c61e6c02c86df196a19fc68c8c5b089e409c905806c98b7056406b806700b240cc8068d3318b538e606280b9088e13cc44b806702ba019471c8ef309523fb42278ff09c73019c0328f6101e6031405c84f3091e00cc44c8725222e1eaa68cd02d089e40da674c89702ba056406b80331a3233a2715c5b91d49346656d875499d3169444b815d02b2035c0fc80c1032a0084033815d112e346476d818d0aee06742238ce920523c1c2278f0c99d3019c65380630f3633a268cc197032a030405c8021003202942c084a11a32324c0c64d1980ce018c3cd84471a323a9244bc06700c61e6c0ae844718e23a3c72580f3112e397c0a981c5028e445c3aa8e390b7238ec0698e2a9c7716e42d2806300ce392c0e2815318e21e6c0fc819d1c573a947154e3980c6019c725815d1d1e225c72f81c501e6054c0a3874322621cf4223806300ce397c06280b909e613e43388e391c7600e40208e2b09523a6271dc48f2326018c0338e4b01e6019473a8059113238ac2548e99094238ec7518e7d079e337271dc0b90032028c15b806700c60b2474380db05fd22660ce88989c73123c8c9806300ce392c72f80f300ca39d408580c300b2008c0ca888b18fa38ac25484a11d323a8c02083cf19ba0abc73e4cdd810608843814c7d80722266069808e912f019c0318c710f36111c422c0c5017221142df91e3077a13cc8cc9048908b05ac06080b90f7316fc10847af804a00642bf8f708d0b067463e45238d4a14aa0aec447018a02e40338063112e1ebc29187b909e613e48cc8f431e8a337471d806300ce1e6c0ae8e5f1d4e05940328e750d0a226433f8ea90bea211244cc06300ce1e6c0b28f30908b019c03286130d0e22643e786f910891a16033806302ca1e6c3428f3099bb3d142239199018a02e427c806700ca018c25d8cdd1fde38e47398e491d3e05940ae81d30bf239748188e850d02184c757921f113140c62fc80db205734d421b901b801e00544c24fef888e337425d8f45018a02e4279919909f2019403183cd08923904726816502ba074c7318e791fde19fc7984fef80ce019403186131d5e01642fe88990f9e1efc21b915b03e245927e0cf470aad3d0e29187af1cd7019c0318e6a8f73148c3d7806700c61ee47a185bf1cbd3d0e0318f430b7e39727a1c063089216fc73147b98a461ebc03380630f7239ae8fb8e8e8f731ee429187af112e019c0318f450b723d0c74c8e6b1d4d) (q (ReplayFast.packedGroup 6 0x134c17580cc900f17f430a81a08ff3201c6a5808501061fe431f8645102321b44378db310e11fe63fc886b0c8222ac4548085010636cc45847f99bce1fe432488108ff3351c3fc48119a8e21b2403cd4b100e19144098d4710212de636a8b7586da1b22000ccbf0002003c67e4aef8d4e1842573c33b0d261462562c15721a92b0e06c8710956b1aa41ac472f85721cba54ac4cd05d619a2388cd1f0e212296269887983c2168a428c05302852116311861d15cd1ff681090250c663fea3f4c3f710ad1f6e4b4893f07ee252a3e6c6250c3e18a460e47c181c20b3419147bd8f5e2e143278b8a8f5f19543288b7e8f172f441fb8ba88e73185c312862317051cde5bd8b7916e911de01884768d8f437c0a6468588ce45d2333c0dd19f11996283856e89f7077c0a244a58baa00b2118c23109f511de0688e0500d90fae6d382b486eb132c2b485a2855b160c37b8e3e82e71994065866682bb17f4138405980c601643b48a9507d6111c0ae8173189221147214173888e112c1ba844d00c61da44228f5a82bb05cc02c83eb02ba042c22381e5055a112c226837508ee1a141be84a500c61da406280b900ce01948cc84f90dbe19fc76a8f631efa184c0ce85fd0fd112962528f728d0b111c225844d00c61da43d78f7288ef111c06280b909e50ab60b98447018a02e4279815d00b2018c1568e1f033a07940b983eb0216111c06280b906fa466427c8477094a3ab223bc06300ca3914624876900ce1b7c33f8e4d0c2617e43f4437d8b1206fa156c05907d6018c3b484470f5e3ab20b9c05907d60574156817286eb360467842ad889a16c42df82ad1eb607247bd42ad889a16fc7ad844d0896111c1568f7300c61da43d78ed4855b056406b80330b4a06745d3417380c601643b483eb1892225c22390291e250166156800900b22a542238173108a16fc35886ad0aad05ce02c815d02e6042c22380c501720dd41be442b8b0a14aa1bac15d055a05541f5844d089600cc0b980f3088e16942d88fc301ae2ad468c42ad82e601640ae8a9507d6111c03182ad02a610ac23b85bf18a20dd2341c1a901490dd61ba84491cb911de0858447018a02e41bed1910aae1414295858509e50ab60b9805902ba111c156837d2322155a1bec10b018202e403180210032141429585870b0a15e410887c1031a029471042ad80b20ab429e87d4855b01640b987cd0d8905ce2238d8100b22a541f5815d018a02e40328063055a05cc0aa842b06ea0df429b84770d06394c2fc88b7114a105429984f28d07111c6c0884488ef111c03380650c261a0c81484768d07031405c85bd0cfe13e223bc155088e0df4292842b1b021b7a1bec42b1b02009400c8423083e3ed423b918306f911de36385bd0aad10ae03191c30eed0df6032806306ea0df42fc88451ca50df643c811323490dd603188451cc50ab60ae815302e701643ed409180721a1202cc3eb02ba2a540488173055a0df434184471b020fa40b581511a76123c2528375007203cc032806300b2394c73b80d3113212d41e887390e421e548e4847680b300e40438063158a395c7309061096a0f4402c81cb03a2393c72d842b0f1610dc2fc8e62885700848c9808f032a417202cc05900fe03cc876437d8d0605ac0a880f3088e018c3d78e2d1c46021425a837d0f7e38921bec4471a7612946c08375996a1cda156c44702e6126c69d417381222a540b5815102ba03cc1f58447018a02e40318173055a10ac0e2837d09e6123c25083751c5206745778c7c86eb111c06280b909e6128424781c501e6018c020844906ea464c44c8e308f771a6c298437d82a205ac1be842b004a031464780f30b4a16c42a587bb00821ef442886af1fb2225a3dec1c500c6123c25087bd016212ec3428e2e8f7b018c3de8ac51c491ef60e280f300c6036c34287bd1c5d1eee0e280631d0a3a7406d84bb15750ab61f5809106fa05cc54a816b02a2057407980c300ca018c02c80230f76398473b8e9b1d1207141e6804101b60dd48c9870319ba087473f8e6d055a0adc1658d091c591efe0e28cf48f770fac54a809106fa05cc0b5815102ba03cc3dd47bd83a633d23ddc4b500c61eec3df81c50f7a036c74547bf80c6398a3dec4b515751eee0328063089239cc72e8e850bf2071406d83188d07030c060919f016d0df60628063004a02141be8c8f0f390df61be808500c61a0c2508e9b08923aaa341c447018a02e403184f30f76152c71587bd07e231b21bec07f00c638a42248e3086eb1cf40a3417381222a541f5815d00c61cdc3408eaf00ca019c309868306fa018c079806500b20c4c14583750bde1ff473c8e9f1cde17f41e68041043a1efc0b991768ffb018c22488a50ffa39a239bc447018a02e429f84f88857018c72e84491cc5024654a816b07d6111c004844b089a2b0c04887af1f85024656183eb089a2a540b580651f4e2b0c1f5815d00662a540798091089a05ac0a88eeb08560a2c7ce409195862a540b583eb02ba34cc04880d101b23b82048c4471a76123c0b5815101e6031405c8de90e6e1c5488d8c5b012235fc77486710b6213e269dc0c50172009400c84f30a96107a048c7370e2e464c0198d3b012137a62268fae9aff113439b871d22620bfc7758d3b856e03cc39b871522363394226802305763ef483f8fa89a67) (ReplayFast.packedGroup 6 0x10e4308529f86f2362a94ec58f12ad1c863ca8720a5370a7c93c5299a1b619dc15c9278a52f150452852959f5a2f8a04ec09d06f94a4e2c586eca52305c40dc4c2d80a630b28ccc589233122ce4598638a51f11c424b525f8de2497a946c43d1d3d25562a28954a517045468f5289871a3842943c23b068d4a1608a8340a5071504581528185ee48da93fc3e90bc149f632892789d4b3a940dc4f2d9e5a1bb293dc6250ce949e62e38638a4ef0074013814089c71354271414980ce052293ac243067549ce0f98d54a4e30fd48e4526f87ee4542936c1b9037601340a0526b819213ca934c50f04a9499e0f988e2a4cb03b410b80c909ed22f635b88bca4c7143c355526183e616a292fc3770d91497691780510379496e88e85e6a4b30a04308525785ee19da92ac6dd0371494e2388f7aa4a3195433b524f822a0cf2926cbbd1782492e17b86510cf1492636a83c8a48f143435552458996121a921ca751b1e29da920c3e9239109de13b8610a47f0dac1ac523d86d20d5a91dc63f243548e631f85eea2171734885523783e60eb291aca5b14a2288c5365233822a24e2918c58b0b4d48be0dc81bd01be029a916c4ff207d48ae3288674a453012c14b50c78d5e431a911c2610bdd488620385eca43f2f7c5eb909b17a148765f284ff177d1f1e02c87c6a433021c24c52178b92193c31c40c58172031427b520f837206f406f82168d831b04258520d85be0aba905c3d9090d48262388492a40f11c4684520584fa17343074e878c8a3a1a8ffc691067547ee32886370d121baa8fbc58f0b4d47d60458e6e9fb30bdc7ec51f1847617aa8f5c5cd0bd547a617b8678a39b14dc61e4b87857e0d02245c3d909152dde5c386230c522dda5c3cc210c4e2e1a8e1c415234b19142f3519f8b1e1bb28ccc6411bd5465e2e885e6a32b090c89251838baa1aaa892c33f224a17828bcc5d1049e17a28abcf2d0d853df631f8f7ca2a71b0c35b8c0ea29b174412985e8a28b363c59f512b9b1e2a0a892c3e9021614aa876c53912d5434606d91e8a157015c029852a9d5b3ab45eb507f8c7e39e283cc37b063a0a52831cb1f20c3363c58e505d9b1e2f027d2c2f31f4941461f985dc884f109c19d503787ee1462819c4e5201940c602b84228b2f19642cb502f822a35ea816c24321b540a606f80a2a04f044c47f500d898212227f8c7850f213fbe1fb8d1c9b4717bc2f484191b453fb618e83c29fb307bc1d64fbd818e083a7dac2431c413eb63788b749cff39fc19f4fa987ea147a7d2c1e5075903f618f80fc9f3b07bc0f588f29f371af47cd4a4d949a363c5254f9b9516363c5444f9788d21252718ce310bc13e3e35b86c2892f0fdc69e8497057a1fa27bece7910dd3dee2e486590c6d3de66c789d29eef13340664f73809e02927b8c9bd1b1e26ea7b7cd8f163d3d9e18982d69ec709f43084f61803e02927a2c3131e193cc608b8f309e870fdc2494f4187ca175a79ec23b06752a6654c8a969e77021c16e4d1d9a3a1472798c3f70a3d3c4e08b8d7a9e1f0f7c26484869e1b096c16b485580b22152785c4c109f13c260f781eb12b53c1e0f685ac915700b409d88aa924324844d04efd8c4e1b12779c6230c4a2e226b8c585082e35c2775c36706b53ba602c885e9077016441d485b80b2216a772c02700520ad4065848c9d17031c0648e8a9dc30ba476dc1dd07453b5608583149da705c44fe4eaf8052007c0a04ead9b1e2f62271c4e301993aae35686f30dbd3aa6287802c9d4f0bcc1d64ea582160cf2751c31305b93a7e13e86129d3b0fa428c4e9b81da06ea74cc117062939e61f28e78847308e411585e89d170ad4015848c9d130e343754e87881a44d254ccd8f15313a1632a90aa9cff1a4c28d4e7d81da13e273cc3d90bcd39de266866a9ceb459c2464e73881a37a2737c1ef034939b62e286170bb9379e27f851c97ab0c3c6f34bcd97aa19545e64b818ca219645c04e6b8ca219645e74e69822e045446d4e5b8a221aaa727c4ff2255392e28885309c9330442c78bfa9bd71ab46f547d18d5a1f42722c0c7042d390e3278bd29c7f0e445754e3b861e0b723d7c7af170d38e608b851a9c671a4419e4e318d1e1462717c9df022e2f6a716c655214d38ae11d83409c53045c19e4e258c9a1a1a710c1170681387e1b4835a9c2b07bc6fdc391075537a612d85ee9bcf096c16e492183da24823f0c0590fc1360608b851e9aff18948a948c983e6232269dc45b0a6134ce0f78b4e9a4b0e341e34d1f8a363476349833c9a370bac3354bf184ba2fc24cbc0d5132d024606980909a33017c8314d1183a63442686c03b1e79337602f8cdc9a170b9c8bc4d098ca245120c1c1cf030533f6358915699f3038c6fd4cf58c32385265fc2e320a12d9e06f8b6698fb036c90747b1896a1ec20bac0ed02e91eb601887ac86eb077c1ba4899807222625a1c61710f5201e0718b428dc30174370442d81a210b2136c0810d96021468e8ba11a36020c68691a11a1609b4692869f100d21d636581910052063c064848d03ba02da3cdc02301860ad401080c1214a449403187690eb603ec033879b004a1b2c062848d0f3a12d443a8065039602dc8cb8c5793aa1c02094c12922992e9e0268c5696ff1224243850711570f6429548a9803e21be260848690d7020404189fc9027)))) (q (q (ReplayFast.packedGroup 6 0x18fc8bc8a350bce1a9435385cf1bb618fc51a85e70b9e1a9c352917904721664016811f021218fc2f381850b9e3c5c26c8ccd19e5376e016811f03120422679c5a321e528d631f8239146a17942038da3023e1a9c3528109047228d4353817506d60d641ab82791db528e63548356946b08e42cc863f22f2101c016811f02ea1abc288836b25e60d5c72d8109151a3b6a2ccc63f0832488a0bac5890c7e1abc37c8dc121021b7c2f384a909361e6c0ba80b6847318fc357859904b60c4c7a285e905ba1a7c04b8dbd0471037606e80a69453173c20485e690b715f467948218bde17a42e7841e8f330e4451a45998c7e1abc2cc885b0b0e4bd44108f1714521bdc34386610cc613bc98e907f0a9601f46de879b0f32156a514c8211e2e166429486af0c7e216c2c3935125ea4c12410ca290c7e45e4357863f0b32161c42d8ddb10424cb436692f50a164c3c2f785e70a561a9c0928a3890430164410530f90b61664357863f0b0e376c97a8529260b14e46ef9343037d4bd631f922f8836488a6edc6f91b824d4410384dd26360f1a42dc63f1bb6216c514c5330b31216e2cc85291451208641d885b10c620849828858a3a70d6c13f85e9232f1a9c1ab4a2988360c7c18e85870a72029c91781bf03ae085a2ccc63f0b323c5c2f386a723a6465c37b868709ba19bc98d8a28a32f18fc2cc92231e2e474c6ef86af0bde179c34f92f5265a1b5c9ab863f0b323c5c8e9932d0d5e36ec8cb92230bde179c2e7869f25ea1a9c1b592cb261e047c016530f86d64b2c36b922f147206141ac835704f20e8a97ac6f91b7a4cb28e9c63f0b32376e2f386a70bde09fc145835898a7441438b45998c7e41f48e986f71bb61a1c26e8c530cde4c6c13c859900aa4ba40a04599a3a616fc6ed91d30dee18fc26e868718a619bc8b980c720fa16640db52e986d60d6a680c2071a013df60b28163053516660c985991ef9376e8e9863f0d5e4ba42f2828d04fe376c4328dbca5d3474c31f86af0bd21a7c6de51d3a0fa0fa49a791d325ea02ec05f9173154e4d540df81bb0476042c0c98f7d0b164c3c2d392e8a5eb18fc8e9934f1b7645c497a9354a6af4d0c9a253558c7e314c99686cd0d5e4d442f486a719a6012c02a829d037e0dac9a151d3a69e0c7c8b891d298a718fc90d85cd04fa18441308c52a3a70c2c18e863f1b76474c130827f0516107c1eb853106b64d4e0f083a2a3a70c2c18f831d0c7e1abc2f4869f0d4e334c00c804b00aa474c1b5835725ba05ba8e9d1d325be06fa8e9c0cd23a606f2987cd8f0a3e4c3a9a8c6f925ee02ec10280e323a933ce96a857319e6077c066534f8c7e36ec36b86d1269e4bdc99680b924361734863827d0c2209841eb92f2a5eb098497892f4a69f0c7c978863f1b76317c298534d81d20a6a9a5cd8703b207740dd53498d4e0d62722c0bd1c894d1e0eb8192a68b06fc0dd81011c114d0e96f8aa6a68301540a0533fa62600b299ec2b5195302f4654533b8a1e0f9a183c2db05ba0c1c15a51af854627f2871c5991ad53c5678a8e59235e38da3afc78d21c61d7a99cca930c42296299bc29f02e20e2299ac4090a1214aa87ac2b918cd3fce31f85e89f9b3fcc87a8fcc9efb18fc6dd8f7d25a94cc63659330a6670e441c35331a5e6491a964c18925914cbe16f82b0a3ab1b7c8ea81baa0ff41fc243526b817649aa996d2f725f61a1a995d2fb25ed4ca602b85e6a1c7430487182bb0f114c9e15182c0a64b07740c9479b8f3606ec0df90e50202460402a80b726470f6401653218df20c5c16b914f078d4c7e54b89eaa1cb00ac01386cb032643940649317991e02da934c6af262e1abc72d9268a63b13946ef474f87021d3a98dc2f10cdd133e2678444a63306140845303a60628ca98bc32f0d554c4e2be9312a62b144408453138a2a062498992450ae54c4e2be92d50ade121c0c4822ea623061c2b752f7a5ee1a1a987cacf146229a2986d2f30d554c2e019806ea6132c741c88acea60f02f405d83a2a60b0e4484d4a9794760a8c54b5303987a0a8c58053018bd21a9c1a352ff824600b297ec331066600b2979c33525e54b2e03280c325954bee05e80bf0cdd4be628692d4a5ef131c27952f5883e0f5c29852f3866e00b2978c4c509e54bbe37b8dbd25b71a1c84ed09d016d477e37486ef0d722bcc1c88b4480bf017c8ef520fa5b6483a11cc23919520ad2976c3910dd92e765ce847117cd4bae28883370d554ba628f8bc09b7b160c6de52e7914a0d72972c6ef214e2fd42c78c0c8003018400052e387220e12970c103020a1aaa96fc0bf0192085a96ec1d907454b6e0ed81b8a5b3162467752d78dae06e296ac57d0ad94b4e1b78354a5a304040dd52cf872238b2966c6b7168d4b2e06083a306b54b2628a856ea58f167429852c58b06455224fc49f0dbd4b0e2e39146951f18643118a8ea5830a6c70b8294a57f186c61952bd86e2362a95bc3f7256d4aee517824315354ae63129298a56f0fd45aa52b58c2e193c94c52b389ce135c06652b18b9218e23a7c0f50e9d4abe37c830d07914a7e100929ea55b110430652ab8d5612962e984a484ef175413b52a980f60a62953c62716e54a96202852aa5470d9c7f6c6f91fd949fe121927e8b5707cc2d5527f86820cec085869124fe14aa950c24d04ba00b221cc27d0ba6) (q (ReplayFast.packedGroup 6 0x434e01a90d300d9518e75f82811d6d5186a228eb6828f004c00a814721be09c2a2fc78f0f2241bc867814728bb0044138545b832a062aa2cc1c70f49466604191648b6732140728169106e16cc3918af708ce417c8cc8fc0a8af071475854558bf23b2aa29c3b91d7d514675e944f85223afaa26c2b905fd3fc62f98ec3283a112445c8ff10c59512e0eb8eb4a8930d4475f509181064242a23c16d1d7d482e24d920a8993132403385f51c023aec110917d1896442415c87151d6e3c3c24d8ec31a0a3874a22c28f1d7d510e1408ebea7c717f41e684bd086d4b961669172a277025c0df4e3f8c8244ea525c347211a014c09e49e58dd61ad497249818a0a4f8a4bfce3f167914b629686aa8e13035c384494f963a269c08b8a4a91c339a44a748dda5e60d5a463c8c711ba260408a897e91bb044408989e4918f2384463811711b94c462be9310a8830f3445c478b8f163072a1fce191c0617f46c2540380ae10926c4c0510d5e1ac46c4414380aa050a6c4c3d9280535f66be85f50bf2381a6becd890be635f29fbc5bf0aad409e02893f6936f004c21745bb8b762a9a4c7c8d5136e04544c74e699cd2409c4ca543d820e062aa1dc0e9261d50e60f98dfaa86f00ac21150d98b924362a1ac1ef211d50ce13e829aa86316240dd542f84764ed2a16cd7b02165092a15c08b05460b0aa14c57d215d509e0458117034950961b0908ca84704448ab4bd58c8e2f52a10c3130d0d412632490489ac70d841978d6282f700c40bd93aea83f0ae475e541d9d6e176c761541b8a52108aa0cc27d0c22505e35383548aeb14342ba4da38c8a368aa0ac27d0626190c14a829706d645d416e54138c8637aa291c585082a148c6db447f88fe166c2b6541185b60384052432b8ba2094c6db410d8656043419e51e1a3c210b2a05d40b14d1503e0728e16a81b2a3c542861d150d502e1fb8a5c99133224307540981e6052a111c21d04460ceaa03c4a101c6130427a540582f601caa01c4a3084950062548d26a7ff074467453fd9396045c5df53fb99d233fa9fcc04b15a94fde35786b115a94fd635786ad0d624fba9f9c61d12d14fc647e824312d526ee4dd811513254fbe5e48bdb0c2e2f429f6c6991ec54fae35786b127d618743118bc2a7d71abc3588bc70c322f3a9f4c30b04f20a6a9f3c971022a2a429f2c6630d0d4f8e298853522d94f861b88feca7bf0dec6a153dd8a5e184a9edc2f326b533863588ce0a7b30a8c81c53d7a5c200b227dc4fb0ad9313e00e8c4ea7ab03648fe53d3809a02aa9e8c25b279f191c2f44f5981ca08426edcddb0059166626985988397072c0e181cf1eb14f36194833ca797016c06c83d4a7930e9c55553c78d621b2c2bc86de81bb011406e53c5809e377a9e1d31707b202da9e0c6510c714c76323931ca77f134c9d553bd8c8a17ba9ddc4a1009a377a9dcc101020a15ba9dbc5870a554ed61b08cc2a7670bac82753b184ee4e2401653af81a201c29d6c36707814eae178866a8eeb1d5c3ba53a985760bf29d3c6df094e32d407784f4a74b0f4425a8430a74700c4037520b8982482a9d0c08b11cd4e7e0c58d35803634d280dc08301023b5a396c21f05721cb23a3cebd1d6e1d1c75d4d358052108259bc1531d7d00ee0cc803b011d271e32385e69347271c46a81f31345273602381409353039410b49638bea45dc3b287a10c5924a669a901b0861236e46d8b37125207b44d448db91b627340f5896291b707cc0f788daa73b0f64922539b8c7e37029ccc6d505ad4e5e8ba8292a72b190c16b46578cae16443745393a7124bcc1ac53918b9a3d8e21e8f62a71f1984307538d86ee097c1a3938b8d4e1b2436a85e8a713174c2208610a70f04dc84653858d4a15bc2b983e524894e0e365857d1bd54e062658484a6ff0c749bec36726f709f414a5379853e319a0fec1fd07420f029bbc25f26e54bee18e86f924761a1c2f784c70cde4bec1778295052e0de4025846300f94dd61b4820107810d7e1af908ca6e70d7c661535b8b8e4d6c2ef5371862e1be41e3536f80ae4c8a6f9c4a11be54db60d986dea6d70f3c021870a9b5b016c6d6536983a633a29b3c2e701994d9625a83d1085d4d8e07a81c302fd0ede1db86de9c3f074c0a74d0f9132343c3704af788ce03a42d892f09143038c26084a1014a007c24246658af21992439c0d900e1031657b80c490ab019470f480f864e0e1a3e5d3610f9614d442a47cb90e6203c8c888a110aa150c81787caa6c30d848c3535f82aa054c731535d80ca4d229add27904760a7c16b53598c861be418b8686a6af029416e52d981424b629aac6471bd136de3228db69a1b03546864b6787622d9a871c57721c54b262be92c8a29b191c8a6522580ba489289fd13f04e54d463b0871b00da001413850ef810243ba9a7c4e5090d2e1e5c383aca65b015483e813ca63b096c90d530f808e01f2982c27b0c1d4c062f391792239420602a841ea09f03b48d34a3582220cf24a3c4ff128d1666172904e8473031c064866a818718fc061825f06c24c02061c23909ca030a0bac3910dd5030e11c85990b1218fc8bc8175146a105451485ef0bce1a94353852b024a00b406080c307462ce251aca350aad2ce659c8356a0ff12dc2ae91ca9bb74bcc72d4a35946a33ce77480591b1e218a51ac2390b32) (ReplayFast.packedGroup 6 0x3c47588e1f0e8a1e4c6358eb903a60a146378ebd085e31dc007870098df0a24765844d1c3931ae6378ebd04f63b147008ecd0bfa31ac75880f105be3aec6fe8e1e98d7258c6354e0198de3af475881d301e20b9459387011a23009c0418ac4992b17f48154c6f98ee31ae75881d304f63b14a2a902a92c709ec7628eb101e2008412380cf019a13142608ec91a223b1a304c17109730cdc98a445f8c563ae222bd06f0e3601ca13dc4c31d6200a400d824708ae11142f8845f1c3a16cc4b180e91d6a01f40e2827b02a2053475c445f98de3af401484570a22111475880f1048e3214641852f1d92074c0a7906f08be05440ab8ebf1d6a03b42df914909f213cc10883bd1929117e63b85f11d62321464193511d72182430581071d9a3acc25f90ee88af12e4837871b08be38746378ebd08ae31ac76144b99d6238040e984b89c033ac4078814e98df3ac4078802918de0b8417182df1d723b0475d845b088a17c44da8dfda1be45f2637c247044d1e863d08eb898d734147654b278042091c8d64ac5856a3aea4c2c5f31d95182630486aa92c7008407482249253089c76246c79d720874762815d0ec21d948378793097a17f40a88437002624a43638ec89253054462d8eb08f3f0b948d340078eca44243c987150862001c03946c7a8a23b2c2978ec50d8e3b342f984bd098a2bdc2d98eb528ae0bcc06d879f08923b0c24d8ec71d620f4491284368d8f018c26280e9048e03342d98eb528ae14bc76282ef05d63ae475d85f90d8e45f23cfcecb1d8a3b342f98ebd00c603a412380cd0f3e4d9c141827b1d760b5475b82b914051e7e7658ec51d9a17cc25e85b31d6a3af406d8eb928ae24a2394d0cf22f913262978ec48867007c03e430386fe13e2123c2471d7a1324a278e1c848f3b2c2648e1d06063ae4123844708ba118c7628ec30bf20f3421990b6848f132470e9447048d1b1e3638eb0848f02ec1818eb91d96132470e80c70e0a01f470b941d003a007c0178eb7043a1ca4138875d0e1e091c15b82b9055e3aea394c5f10bf2414c76244c99d960c0c75c896301ae3ad40eb81d91d623acc76084c9164e1ca43a1906f000a433c38d8e0118d513261818eb90f3e258c06b8eb5130a3b1406c8ebd019202ec2648ecd08b616fc4f6c68109f126162fc844d13da005463749638f3e0c0c75c81c112c63b142fc844d1251258e1818eb9158a3b243cf81c1226e3b1c0428963130a3b0468c91211d6238f4137498583b237f475a4963a26e3b1c04283031d722b14764879f0382258c90a806d1d86001482c85f11309258e04283031d721c5438c911b1a32258c760513788b60c0c75c80c7190a320c45a85f1114e3b0c01b844f00e21c54884917d1d762e8428683ea914f126c787479f819202ec0588ac51d9212ec25b8ec51d8e0f7c3cf8447089e3b0c24d926b269e13d23cfc0b1158a3b2425d8ec50f3e1c5425b8ec707be01c4017803708b63b0c24d88a724d52b161818eb903822b1285bc3031d7217e4139479fa2120c0c75c879f1c0317c4139479f81620c0c75c81c10f3e3b24562c1db1d622b1475a479f896e3fc4763430383820c0c3cf8eb50b66075c0ed8e1d1d663b2426480811d9a3afc14282811d963af475b80d9006a38046d684bb096e3b14763860b1fe3116c45a4e01889e11347618ec50c1641623cfc79f060637f60ab8eb098ef036c06c8eb50b663872181d443060531ae039844f089a3b0c82c8ec486073adc1818c6a964f075c75889671d650c0e3158e1d006a036403687152236258c7658eb1155a0c0ca258eb292c707640ee8eb512c63ac2264c4c91d9527ce2bf852a8993132475c85f51d62055c75a81d703b637f476482730ec241bc70f44c99d6213240ec8eb513e6055c3cfc62b1c3913263158e1d0992020475981d71d6a055c59344c99c3a3b040e084c902ae3afc75a82850502076c75e8ecb1d6e3b2406c8673006a12fc373916b1b5a1e7c226844f0cbe3b1476185f120b1132670e8b271d6a075c0ed8eb31d9212fc63b80351d6e09fc26480d91d7931de0ed8ec9097e01740e090b701b231ae3d08ebc964f0c0c76549f38c56078476484bf03ba3acc70e80d721dd0c0e3d0830292c727c4759430392c63b3470e80d71d82070406480c71d7a0e9c89b9131060619c433549639c3a035c76087a11d7a19cc63e877328861c648fe8eb68f430a1475f44c9810207043d092268443019c0668e0105da0b8c75d8eb91d7a08844f9827101b21d943c08c770c66132476347a1806a518a3c8cec3079a3fc22d9c5b30c570a2475f45b39d96039475c862b02d220dc2d98ec508be2c9c6ca8e171d76007c0178eb7283a08843d045b39d623ae476585f9106e3b0c22483cd0b663b2425d84310f22433c3c7906f04e2004470f47a1a2da17c48be875d0e1e3afc1238291283d18ae41b8ecd18d63b0c7658eb90bea03940b494691d6e50744b19177088e11243b28ec50f42130c2df862b09e61af47e05469809241a2635cecb0ce651424b1ceb7283a258a0a6cc6b02995176223844f088a0f5c7614b2789a2039403182eb019a075c7588eb3133a1d0c86791a328c127ce2fc85f51d8a2c9c766400d83a2017400691650e024484a2e400d801600344f9546784e2437c4ce5465897a12fc76284b98a5e3b2217cc4b905f1))) (q (ReplayFast.packedGroup 6 0x3adc0768eb502ae434a000c00b1d725124000400b9d62000c0588e1d0016055c006400b9d62000c007800b038a0032005c00b1d7a3ac4058805f1c39003e7588003019e02c470e80b321a9002e7588003019e02c470e80eb24223ad2000cec1000600040778ebc8003003c0408eb300163ac400180b11c3a000412380ed1d6a0e9ca2d91c4801f3ac40e88003019e02c470e805b0f4a45943a891171d62074400180b11c3a000412380ed01de3ad475e89f1074e3acca2d8708801b03b475a4003801e000c762806700e6051c75c80b11c3a31dc02d82470986003476580cd05d63aec041802522ca424438c85f11a0a41647614025801a000c76280670986091c06682f100490036765800d1d8e021476680031d8a130c0078073028e3ae40588e1d18ee091c2fa82210632009676081d11d6100360018ec51fe217c40a380731d9a0094760800f1d7231dc0068eb0804b000c76284c3001e02c470e824704423b2a007ceb10966000c76280670162387412394651d9a009476484b71d8e116c87588b5001e198c3938eb4804b1324001c025016a000a012c0b11c3a01cc63b81471d7251541748eca800701cc0a38eb90162387463b8eb11d7e00942f8814d1d9a3b2c22682e909763b2413d85b700063b0463983b123c5000e1398761221241bc38a89b5000621ca0a6c073028e3ae463b814c804b01cc0a38eb918ee0094766814d897a3252012ceb100e6051c75c80b11c3a091c76584c70bf211340d08ac30f6e16547638ec904f616dc0128ebb22fa442438a8d051d86118424d84f2804b4ecc54a802510b2138492241498106016c01a82b9043e01c438a871d231e44c415391d9289a0bf41c786530f49051e0a382e71d760bbc766807318ee02c470e8ecb0ce6510c75b8aff289a18cc3b98ec70e32482c6828ec2828f019412390eb1d8e05240a38ec4829301941238224828f0194123814703c63b220a3c0651d9601cc0588e1d048e03342638ecd0be61edc0e98eb080e73af476587a100e6091c2fa85f91d9a3b14172814880e702c470e814700ca019c0398eb91d8a113475f828b1d6e087401a8cd4828f051c76680b1048e0e5c1dc8eb90c2607dc6a880cd1d760534171808322fa3b04890852f28ca346476443b984fa0e5e3d081471d9a02c470e824703ee35440668ebb029a45f48848715072e3b1425e82e8872f02c470e945d01623874038803720ae3b0a0fbc0b11c3a091c06584b303ee24a4174c44d0e2107de0588e1d227e0e5a0a3c247055502c6a289445028e3b3403180e9048e02c426180cd1d6e117c765867318ee16cc75a85f5043a09c4625912105721dcc75d8c7d05d23b020a3c06301d2091c05884c3019a31dc17985b31d6a0bbc17582f11d723aec76083a7288a3adc3a386350e5902c607485b31d6a018c1238ec50162051c76684c7019a0bbc17582f11d723aec760917d22421dcc3979460828f3b147658673288a3adc3c8870508c618ac36340b181d23b2c03182470bf217cc75c8ecd05de469a039c3b91d6231dc75e824700d205341138ec5089a02c405780731d9207dc0328eb90bf2051ca2f843080e70ee47588c771d7a091c034814d044e3b1422680b100e60e5c21a80650bf23ae2039c44d0f1e1e4c837871f18b6000c03943b981ae3ad463b8ebd048e0544a299148829b387406b8eb518ee3af41238eb11d7e0ee40a681512291053663b8ebd05c23ae41728ecd0bea02bc0a64397848e033c63b8ebd0f3e3b3411380cd1d8a13041cb83d11d8d0e5e22688b885db072483342ab81de1e7a13dceb51c3a055c05880b504f6019486a8eb884f7091c13d82e503ed09ee75a8e1d1d7a1e9c75c827b1d8216c475a83a71c3a003c05a84b3048e321464185a305da1434759920304661d0c155839715890bb61ba8ec7096a132213dceb51c3a1e9ca248eb8801f0bbc3d38eb8800300a413d8ec50c123acc00084b3097612d47648ec70ad21232000c6091d663ac40788021048e003c76482ed00023b3468884d3019a03b42fd80e91d6a3af470e81570f7d000613d8ec500023ae42fe800f1d920bb44b18eb1004240ac0e28d131d690bb60008eb904f63b1475882ed08fa11d476685fd001a3b041748ebb22fa1d943c9907727c63b1c8268ec288fb000475c827b1d8a3ac407880af18ee3af417282df029e3b3475d87430bfa1ca223aceb101e20bc41758ec11d76074423a42ed801e3b243048eb31d6203c42b48ec7010a0bb423e8ecd05e23b040e8870088fb0bb43048eb3001e3b242b48ec70ab2000475c827b1d8a3ac42fe800d08fa3b0431982e91d750bb60078ec91d6203c40578c771d7a0b9416f814f1d9a3aec39e8d5b164d000600082e71d76020c1708ebd18ee3ac402e82ed1d8207448b2911701e2261475a8abb0f562cdc1448e1c964f1824759827b1d8a15642b487b11d8d261600082e11d7a31dc75882ed1d8207441738ebb010602f40078ec90c123acc0788abb02a21c8c0c490548003003c76489631d6200841238d13098a3ad406681c501d238740ab800f1d921824759827b1d8a3ac40788abb000202142258ec71d8615a482649638042091c06781e2801f31ac75c800f05da3ac40e980f112c61c0404191a11d75258e13d8ec5164e3b344c28962801f003c3048eb3020e0d5a007c27b1d8a) (q (ReplayFast.packedGroup 6 0x29a275fc94d11b2045c47e4ebd8212129275dc6a70c1d3ae61f8851f0b5a067424c4eb7864e493a75acf2726be3d6a4afc6a7066e496a492c95f124a07bc46b4d33982a34cc4ef4eb3847628c2758c1971bf53aa612d92389d470e444074e738d3a1a8c35483ea825f062c2b94121824204bc01640898b0e022271fc1c5240538f606a93a89c3f020c9e5403b81a600ea03ac0d900e938760ed91109c1718fc97d4c83804e320a700c4b52395304e22d8c12936303bc4d84dfd8c9239ca2ddc6f90b7537ce2d2847c801b03bc0064def8b0a4a923afd1010ebd11fe2bb847e9bcb4fac9fa4dc181a24e8a6b6c3172729354601893ae9a3713046f944cd899a346a68cc19726c5345e032936683fb0da40fe4d118af235b2235c1af08d51b1e23386c699eb01fc80d4cd58d3e05cc30884d10d962e849d580b69987038ca004cb78c864c82115c22b267932568f691de90b7143442d4c85866e0d62183c643060d320e00d931298ef03646914c6f8d96491a635c6471e89312e19a918287c30f5c1f0852a9827130c5504c0188aa317a341c0df0d052ff60299088894701441ec84a308410bae1758d4c97ef116c2e090e318bd2fbe2249440973b04d409284a495330f5c85448f991f22a6253ec64d2409299e179867a948f187c56148f994ce29f45ce88f9148d2eae3218ce0974b0c6c10283c8932326449ac4b9da27a2a625ccc6af21c12dae115806a96af1be49e3456389fe23942b18b3782164a42593c3671b612bfe2e68db6959307ac6fd4ac584fa3baa561c6550ce92a3635791b694ef190c8aa4a678a7a2a62532c17121c523e62a285ad03e623e252fc3e9226528e620a8f16943b191c1878f0c848f1be41234a1980ae50dc13549f1822e067a43dc24310f527b64f68c330cb230e24f6c6510caa30ba4eecc37187e193c61e49d39f723db40ab8e96936b01fc02d80d1240126c626389ec932b16849884991898e3fb46c580ed01611e7e294879e931f0154a0d40eb81d6085a4c2c0550a5241f40a04979864e0cfa4b1cfa11ebe055c738436586ca330a4a4c27f0d0d24a62e290e691ef0cbc93448bba3fe177a457c65925611c0603087009153505c30747ff88ca10723e6c6250c462e42269c4d326351ede0e281f88f4b1a9c19b8335223a46ea3d0c4350bae421c00e813a8f071bc4a10440d881a4ef20c8c4cb0f05062e0c5819103be15b23cfc0551d5e108a3c8c08705763f323c0c01d004e04f23b2c0bd1f791d4602a8c788e8f0d147044739931e1ce4089811711ed1ce64a4811114c91cde1b490ac8e5b036c1d383810e591c4e22587128e5312dc705472780a6013c0de47139a2e4d92388c27506b11c2615192168cbf041475445bb8c864f1a27dc4fb215d11ae06f8199809a0292044c5790b0a02240cc846b0b7611c429b8c028b77161404487090a4e15e42bf85370a7214d432f871120e616ea388d00d182e25f40f68f25022213c495e8a9c8cbf305c8f38b5288d714dc5d841e786ca42320ccd1cd01131c242bf8089182614e4783897881131c2429285850dba02240f3853516ae1b1431381991749079e2bc847103ce15fc2bc85851e0e2e72044c709011211ac29a8539127511ae29a94230a4e509452c408981121614292846b1dfa2e92235c5850af22e6436e81990d7e1a2c2b381771591066631085e70b9a2eaa044c579033202242d681ed03cf14e44ac41998afe124c24a83f30116302c50e857f263a454a044c4470af214942c2857f0dae1b748f387110c52188404486270b861a3c2f38199167e30a460f85391b820c744b6866125ee40340f685bb01c63b9a044c7110c4218a48a3849500fe022c04485ad03ce169c31b858d0cbe1e0423587ff11764c744574711892a066434586be833316b40cc903e8e132774384853513591c26384853713c11c262c289b10e124b0c4e947098a4a1b742f7823b04be265429b903d13c1000e00187cd0e12189c3108c1a8e131f3461385d90f9a4afa380d441097a1c4a363c1632875194e3218e3e8c6b190437b90428c57190c12c8ea28c134c048bc8a2d223a488a215c41708550d8e9b9805306bd04b61978363025a0d2a2fdc32f06c60d5a2d9c32f06c24a1c2ef45958ba64ab2264c32f06c60d6223ec6b70d6a1a345f38bf7099229dc2ca8bfd08fa3cf491d447d8d6a29dc5f786b50b66189c23e45b38d6a1adc5fb902d143213ac86d823b2829165635a8c010d6e2fdc13e86c50d6a1adc5fb86230c522fbc8858b6a89931ad435b8bf7091b0d84197904088fb14ec5b5447584ae4ed222fc64905b910d6014801f02750ee6089811513150e5e1cb8113022a26421cbc9b90222299a1c7c38f1366044452f438f822604544c4431980ca0bbc7bb42fd8982435a012c0251df63bbc15c8ef685d31b541e142a7947214c213dc1df0325091e18b83c2844b190c32484f484430c9c12191af054637940cd833e83ef193c30f867483c72a341d141a187d211a496c414d87d208ec42b4147805a142c20293b681671b5c36a8733096102c61788dee80e7036c8b2405f833a4f22012c0251fea0af47e94025857e0aec7e7400f8dae06fa006c2e5196d002e25088a91bbd000e39b8cf50e722e32000c00100163ae475880030162387407687a71d69002e05a8eb10006033c0588e1d2886) (ReplayFast.packedGroup 6 0x363c576433f867e3e6c18a81110a9f363c4b6433f86ce09f403d833f28660a6447c82f3061e08ec99389e8867f0c9c13e807b28660a64187830904760cfc08b90ad282e0e342a78c67141a0a8c5e250ad8c1e184421d866aa1230e84066412d84ba04b2844cd8f0f9941de5b68629180d4156954895a90ab21549b9504f8c3a402e6c78c1e978f363c61449cf939e2f1c7898a869f9f3e3c60d4fbd8a1e33ca106c20d21293ea67148b5e841713fc0bb90b080b3082c02c4f678c863d9a7d2c0a128613d6e151927c9c770c3c9cb8e3a9eaf1bec8744f4f8ca203123e6cb7d0f9a2e3a79fcda705653c9e1bc89909e4714146794109821210ac0164f1b817a0bbc03e82969dd314e4109420f817e03241074023804606f2760cd5506b93afe4458fa520cd3a1614c8e8505293af614c829500963a16073807c8283050455f4df3826e5092168d17505a20a5a07fc31b01fd006600c8fce90270064409455f8032157a6edc0191f79144e00c85129baf006475e4da38032376a5fec01917f934be00c8ebe8243006409049bd803226f24a1c0191285344e00c8ec092bf00644af4b9d80322e724c8c019132103f600c80fc8f4b00643d2465f8032197a252c019094933ce00c92aa997f00649c94c9d803243aa639c01926dd0aae00c82aa8163006405841478032051a46ec01911b9311600c930c945b006451640ff803203fa5f8c019276125e600c93b291ef0064827459980321662304c0190c11230e00c933e90b7006442d48bd80324c8a45bc019266122b600c88f69157006497e488180324aca431c01925e5138e00c84e290bf0064957485580324a82419c0191b45206e00c88aa902f006465f47e1803234ba3ebc0191a251f5600c8bf08f9f006463947cb80323272186c0190619095600c8254819b0064066402d803200b2285c0190a151f260b8829f13f91f1e6f986c28f87176c28c4783861e419a0a0cab90c462af2098c64901420b6a062d3db0ced0306321878281730e341c3406787ee39b2032cb5f256e2dea031c1ef125d01661bc83c080474d1c0df4021803204cc97f401980b200641bd918d003301641b39361003204c40608021028233cc05c87d700b20c3c18e806500c6008c14c826b00ce46a41df82070189030629a8cf280cf4d7403340b980b202e41b89186817300640108131027601643e187d51dd20d9c06080b9235214ec10847c38f9604c43e385350f9604c43e487c28f971f2c6c7881a8f971f2c29a94230fc11f2e09887c98f92455a033c05900ca3bac1c687d7063a04c403386110f9d08d61e683fa826308d402c837900ca018c14c813104be205c11d87cb021625e441947cb80b20de403187cb02dd04c611a87d700b20c3c1bc806500c60a6400c8023115a09ac098854310bd04c602c837900c61f2c0b7810b02623ea444047cb80b2079410585ad0f950f1610583c4846b150c45b805900ce019442a935d20aa0e34308858b046a1f5c18e8058846b08d435a88bc846b1bb4431823511851f5e03280630fae0a6a45bc37900b121663208ca08faf0d9c02c47d38df645fa3e7c7d50fa61f5c74287ce9077055c0a98c448b5715e46eb405980b241dc42c85ab1f1e1f3a02cc0590a7620ec6bb87ca90b3016429a90770b56016445b90910faa20ec06080b900ce01940318f1b1e463c9c10b885902aa397c72985f926bd3c9e29d8058916f150445b4f1b80b2150478d805920ee20ec3ea8f2383e63c8a78dc0591e363c8e29d87ca9e37030483b80b90b4a085c9658065004200647918f3f1e353c8e83b80c10172169410b92cb00ce008400c8f271e7e3c8a793c0c120ee02e42d282172596008400c85f91e4e3cfe1b0814090b3019c0328f4f1eae17e47ad40598b56016442c919100b23e3c42f45aba15a4224856907710761504805853b0faa3cfc2d587caa15b20ec83b805900ce0194309864d20163cfc2c591ed10c61f5c29d92610f9542a62348c92a1230db49655089a3223ba283bc36b2595419e050845e815f02bc0375057839207e282ac06700ca2ad4298484d8dee190c85a483b90762132425c64f0ce920ee41d85411b1e212a829cb710c4a3052104c20907910dce1b9902d826242322afc4d90abd40ae8d082d69de72bf43128abe96ef2ddc6118ef31871406e5f6858f18113fd604580009fe30ae47764fd38c8a486a76ec07f010a3b727e7c50b0a5535861fb84988f6335843d84ddba4c6376a7dec6cb0d56144e28a85129f73080c2c181b88a27144c0164ebd8d4a3af27c1c1c50396074c7c14c539a32314c7664f7780e2354401980009e8b08c486083549e7b03648d98d049e4b02ec06484f899431ac46504f0d80c6011c9eb4efb848628c20dbc11f036d3bde5178a331c5a2892777c39711ae045c47d4ee7986e30fc30b8c2a9d9b00cc06b815900d93b2e2258eca93db03bc27c49dd93da2772765cc8b006e50124dec647137a453488e4c8f83be132c8528029191d3b260b885730cca132c5bf4ec78a8a23ca0c7c1df031d3b16686912922dd3b0e22285309cd3096c189923919860b72535c673075126f676185e691c339a447089bd022229aa761ca2d04ce17ba760d14d24b5250e97989429d7f092c12c802c9287443c46e438f871e250c08b88f091fb23f46c788fe93773afc4dd81130222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26e2186c07901121af4061830d0c7e13941a588ac8f831f0405b430d8b9a0c34422863f09ca13bc6dd8833019a110496347a5824a4eda03cc0790a6a1e924ecc07b06d60a7245bc02128491e96044807909c218fc30488b70f4a00a4641846124722ce426d845b10f2392a45bc079011218fc5768aa913b21e9445b85ef07d2363c361868b0d6e14645e948b79672363c1c688db116d2bb62a1807895530d9c3e1c7c31fd9276603c9391011122de36183ab2599217e1b4845987420d6a186c6632609085622c828322f501e604486bd018601e4186885f1b1e085445b8f8f17090d2e8bc8361065e097c82d85e90696173c093908092bb268c0f581ef12b9217e1b3939b24d6131c553885e916f18844ec91e7181d22b66c79339115a18845b08f13135922b65e98f1313b120ce31f91bb190217a23eac1dd15f5157e7b982d8890b09542e788ac88ff17bc2038832861b0c3403c86bd0112030c31f8557145210546e393bd0bce33340298893145a392c23f8b39071a363c46d83ab042911fe59c84d327350c3604480790c7e11fc203841910c645e491f836b005a09e41ab851120b20c3223fc079011218fc9de85e70d4a1a9c2e7923f167209e4666830d8a6207842af4215968e18845864209817e032410a40798d7a02241048f172476015c2e6863f0d5e211418680790aae28a428288b7090a311436693c3260e4bdc03e827d10c90c3678b841500f2155a104cf172476015c2e6863f0d5e2114104847f0aae28a42828c4527860e8418687d501d2038c3af447f8a7248ec1b48f1700ae32fc2e688450c7e1abc20f8dbb088214c4935847f0b460d4c63742098b9a211478b923b00ae1054203855710c60da41ab894307420822547d08725c12a2e18982ad0c861b2c81992ee950f0cbc5258a85a10e4baa044cf8f150a02248054a85950a14d454386190112363c4b98bd3205e50b45494a878a862a1604486190c4e29266c78b8493d315dc36f49cf8a0a14c2332c665099622a24cac1fb0afa061c89c496d8a1a265223fc4f3154e11fa104c6f9061a0824066495b8b564e7c33248a98a0e15e427d48458cc247423eac6f9061a4f9406647c387420e7c0fe46ab8d621b2c28386aa8f8321943af474182ee40fa0fec4db0f81049e09c8126828300840df4089828209f49c4808906ce0c7414a943300921f32044c1fd091a02246c7896c811302240fe8d8f0f85181e36e86d70d0d02260a0808900f207f46c788450a6640bc45440899b1e07f44ad814100f221140f9827d01123aec76040899b1e05040fe807904fa0224303835d12b649cc422460784fa14bc57740898be209f49c481410cc2198c0fe895b00f221140f98741205e22a404486068e831f5498b81d91db6337c6958d070e82519a303c5050d62181c29849b997fa14aa044c1fd12b6050403c8845205e22a428281f304fa4e2435186a7066e0cd443180890d623a9c2ce852b17fa3c3414b459d80ae48a20fec14104fa10f494681fd15de198c4dc859d019a13b40a0459d8b3a168497349b99ec61a944ba47c189da033203cc27d06d648fc65f835b00f23aec03b866305324b74029816e83fb198421d861280f30d9c18e943326fa012413e8c850f8207f403c84a5073e4e3c066496d94b2189c545495ba54e302a454cb610c4e2f2a422c96d0c4e24ea404c4691a211f0e5868627167d1f061b5827d06b5153e0f080cc8873363c61a41418872050435e80030c32188c2a78535179d153e31186190a8625bc817942d151d10e635e81410c4e10e429d90888873153c0a086270d7a42241b384388a9f1af40a086272112153c0a086230a8614d43e087c3177a26e4783894a8f87188c7778d7a8f830d8421c454f8a9e050431387c08a9f09f42a781410c4610f4577923f0f8629fc5248d7711f51f0e0a0862304fa10f4577923f0a6a1f0c4a58bbd1aee2c6a3e1c1410d861a2c3e1903c8fab078c98b414182822f1a3e6c86306b105060a086290f831af4844459b8a76000a0a0c53b0281049e093802c88ff0c6c1e042e385c60b94454433f8b3615b423f848310dd050619f8141180e41dc30e8c0504fa153c53c8f630a6a1a9c5db923f205e256a2a7d425276a09f49c487d482832f1c19f8141065e1acc30e9425276a042c3ea81370a9e2f0c287851b09fe169c5f4858b0d9615f48b3856c8a9f09f49c441418c3a402c0a083670c521af4844843984fa3d8c9469417098e4eaa0a0c61d0d7a05040018845150a10e44b28315022a202221cc6bd0a86000a0dbc1250031050631481b706d605046c78a8b12da4a2c29a8bca836f18a40db81410a9e10e20a0c6bd02821f345829439126110e621e9418836f09f41ad8629067e1af4844827d087201eca198299260e0b8c87b91dd06461f040db8d2e901314d45e1454f871a4514190854e867f3de419f904f1f9d0cfe13e833f1012301c59d81ef13d2273c54394230a7225a24f4c32f06c235541aa4809867e1af4314880920ee05043e68e151609202613e880915ba27a453c8a0d865e0d841ac49e9864e0cf44f4811106d6256a4f4c32714620cf411d811120a9202619f880906c227a2404c33f141a27a41b5880923ce2912404c3150a6a2022506d1e7155127a613e8f63251a505c11c8afa867f2f1c35e862921120d9c13e9185067e) (ReplayFast.packedGroup 6 0x48c44d839f045e0e3489e834304be1acc03380791dce215432f85d322ce27744f2856d0b161bba2e9c9dd2141019e0519373049a097439a812311360e7c117825707420e3409b913d04be019a241c38d0146019e27185d30906277477b885b00cd174e35f868d0d6a1adc5138af5213230c2117c43d1ec609f430985d3045e19aa44dc37126e60d0c1ab485ba532425239ac6b326e6097c1b883430e6a0d6413e8a4b04fe0d5c141825710b6447c3af8a8490b7292c35983c90ffb1b3454247358a6a028a325c1af0961019e0338bac890b193c6aa437386e628ca241cbaf184e30cc4948bda86e727845c0916317610d8e1fb8bda869b25b4241885a868f3a54167cfb702ae3daa033cbd7185e019c6114263898e41ea128c6a912e9028e051937306be0a0c264943a81471acc1b880a326e60d8c12882070b061bec3e98db107420e7c13186cf23aa220444d42639b620e7c1d087d306be048c9b986b3258a121483b82cf0c9509460518371270e04a489e855682f31ebc804901f1d2e4064811811381b21c4a059c34d04a2098c60540a386e205e4351834704ae0dc40bc86a3068e097c1b880b30df605e4351834706921cd47ce811302f20dc4059853d01461b2c5d0869f061239dc3a4860d000505e69bb8371065e02cc0bc83591eae1acc13e8533150d05e61b8832f26e609fc1ac40b386e2156c05940a38d460d241a380530d9a095c051831d0ebe4f82089c0b70f3a1d7c13f817881670dc4878847506be24bc05986f9257a216410c40b3891a0cbc1b1835f26e624bc1b886b31ac609340898a851496132413f8c791b463d0405982190791044e2468d6300064dcc126832f06c624bc1b8837319fa3d042eb840501660acc7bc83c905e6044c0b987fc8227044c851867b1875425660e909b185542260b99088925f24bc27850898f5e4092497c31d0df20dc41e4892f02be0d7a497c6f906e20f248398aa6925b24b449d858f125d421e0e28768a0ef160c65a505b87ea2faa78cc529265930060778c009d6b3ad40ac81571e3114b629686109f7b396c7de802ca0ab00a4211504f8962026427c50338b0e162420e4e4da6be3932241c48301991ef64bd862512d51cd68c587348f5f1ef43d7502f8b0a12c2815d02b0bea17e480f502b9fc617cc7f5500380aa108a771c0d101ae3b8a800d0032002112c741500b817a031c108464b912e220432549ed898627b27e7c0bd07d52dde019803100011ef63de8b769f3b1d7c1e1420d8df60832051d11f212a028a198c529080a0cc27cdc41509e132863228ca087cf1a9c1f34b8f8c3e25925c0c97d182e07b44f04b7797022e3a4c7c2a3141d044e7cd853326ee25dc4ed8bd702262e246118b7707ea3cdc80b8055131e00a409e4f9b9822276c78389769ef341cc73e4f2387ea3c6e28c868f0bb91ebe3d78b8a8f4b1b2c2be8a8c865728b44318cfc809f10543d240198a4610542c28645266a1b04027801906561cca59dc64316753c4e833813105bf0b7c1f54b3b862609f459d82dc9d633a8c75883149e1b148c20a832b04ce0062784ca2d138d3bbe20a85aa9dbb211412a847e86630cc41a4484d8d9615dc4264b2f83d62482547c135024a28b2533ca6720cd2726547813c872f3bbc1cb894a8fc350ec2258e948ecb1d943f048c99f3a23224d2c415277920ce6db88330a4524864d281f31391234e4698f0912422cba198c6a906610b8e17082e28deb1bd49ef4e1d81da3872641c02919051e6e368879a908b173c4224def81023b72284c5091bdd3b060af81b10a4e04fa525c32f14953a9e1f884928e2700dc389479185e61e4227dc50d09f5271606d9458934302149b548d39342234c0f989c4919323244c5466585ba0b6c18282b4828b22a424380c9028a1992212c0550849256e064895a852b4cbc14a4191816e2e840c8853086630cc4093842b115539a603c86c49bd3161c0dc4d7b80d20a624cac0bb132930d661486191869226e166889a9aab194460f4d2b881e4d52689c09b0c55341e815829699bf00741259356997f190c2af8d6c8f4b1a943d28a2c990345c40df4c0f869a09741268c0a869f162c97c434d868e0d3c09988aa804300841a64c0b804222ac1a44c0786f2441a47bd26b11ed0d2e20a834a96af19045ab4c058c8610546f44be98c8639a25e9c55f05ad2f3e326939a9797037c16c4bc78b1620225e2c17707152f0e3248ca0968f17348e14b3f8d623c8a59dd175052d2bb60718f728d5714142bc856d0ae61aac2d0943c952704fc000412f8aee04ba252c4a50c1d198633084430c2525ce141828f06b1211620391a48c430a741a8829688ff191423f407980f214d4310443982e246ba1a5c5870c8a371c9de812506950226289856c80f3022403c884512e610e430e8d631b1e2a4a524c367061e1f4a4dcc64722a925ce0448079108a10e430e89b91b1e25cc8178bd2887301e404488451f1e10e24dcc5430c43022403c88450c4218743148a488c43363c5c786211869211635785cd04fa48147b1917b2712335422192eb108a2aa44dc866a95530984127802c93730b948f5859d1e3522b690d917904c200b2422c27d22f6110c902836b27560d6a419c5cf0ba2049a35ec6471a250c3605e80cb09ed01e603c853b061a14cc03c434b94521abc2f386a50d3e)) (q (ReplayFast.packedGroup 6 0x25740dd424b849609640db8d2e93973a541d08f00939303a403e495f81fe0f1a32fc30f0cbd25760809340929325e49ac48c784720aaa461c315166e203a0bbc1770ac922de12182c0915709fc30748a984fa175a44dc543118d20ce18e8c068ffb0de418791068fc309f4954478b8d5a498a0f1c1e3019209f498d8a15050e0d442ad41098a120422168c2d305a11e060338b508e031124380477b862e32fa3a8c3a512b90e3e0ca838e8d7f0cd44af414981b205220a2c1bf02024c92097c57f0a0e151c0a2812f0b35039e91d937b04fa481414c80e7064519ce6428a2c811322f4044466f88c6341a32fc36904020f222fdc6a5151e4eda2e9c6fb144116ce32c90c2878b1bec1b483c48813106c204832a8b3705142d544d9a3424f3c8a6914f282d13260288820891b0c3c17a447581ce0b720a2c43502890e868f08cae86ef077c06640218d4e173c2e8802086c31bdc35f4349812e3a6a198cab104b9097e4ab8471128109761168ce684af1a9c6eb424d82160066777801882f330244e881ef1679019e2468066827b0fd47184139a43a40da093c6251e4502ee01180bb24b90416028866480cf049c1bb908b0272041423a8067271a0d94a128589181e04a4197850f003e14dc3598541024604f45ba85d30daa1b3413f916719b612c40d58d2d02e605e40b9810b222a1aa43af90010a36147c33984ff20b504f63a886cd0d9104e60938545276a04e41268127271a1acc12e813d0ffa2dd2126c537024d04e60f38127820a049c09c8129049a095c270855684af1394082424d824e4ed4126823b1ac611d40828e6900ce097c45b833109024be42c589dd1702095c64a822e866327745c08257045e27943c0425f80ce39a49da823b08ea358c5c0833104af095c1d0825e8663358c2cd425f95d6287c9ec8c22827337cc093c06708ea0d84197825f024e358c9da8349027213242fd865f04f242cc1d14139865e0d841a4825d020a190403386b3139246143668357233a2522093c25f284a4ed409c8a0d04fe09e412681050c820cbc1b084750d66049c19884d90e6640bc337916705ea0d5a12fc06708ea39a4359817313ba16cca1293b50476097c12e8b810f02226c7208003045e150c1c8877b139116ce23a8361065e3d1473489dd02e6041429a878b0006386c7ff8cfd131e170c2d9478b84be20ca3c0caf315d62d0c57e475fa03a1f8480b44fb8c8a1a9c45584190bd90dce1798f3a82671c1414b4105820a150429e812d9f5a13c2091c28318de01f2082c361020a4ed4126823b284a04cc0858d631be604a41978e6900ce1acc096878b09da048c1b984fb11860d3413c835889f72f74605448b85e230c21b9d309243d04b60328ddb186a155a082c1050d960d8419786b306e642346b18a8509160d6413a82790259122e19786b30f022a1c27d4373820a1b2c19786b311525092097c48b1a6a04ba082c75f0a860d84a1283730ebe019c8c28279276a097409e810518651d7e1b084751ac650949e98c3b13960d8423a942527a6358c1b9832f0d6646141b28a4b050609fc542875f06ad272e7348d6306e60194a178dda86e714d429b8361205a019c23a8e69211a042c6b18c0b0a662f6469d8373139639ac2e28e230c36390a735caf313ae423c5fa4e2397122d549298b6880cb21540324ddb9bb6302a3c5c89b0f16388a726c97f1855174e14d85d323b60d52721d051173626bc5639435172d39061d0825686c70d8c5d74e238bc21a3c2e2851d17a11e2e3c58b4318722ebc3f48bda931f263c61148a9828a459c4544ddb8bc2215c2e28c2e9a7734ec4934d558002388c0aa8ece9a77239c4a088d923ea25825c0cb4f167a2e045a24c79989e2ac42eb4bd993fe269c5898bd922c51b06360804d0e6531be9838354950f1acc3688a869877197c9da4c3598de3d04649465f849a019c35985fb099209e413f828325ba1d7c0b78a85025b0cbc03386b3025a17ec9a98da30cbe00b41f1853089f731bc7a084fa98670cbc1ab93531a7527961c889e498633b6c9a9856e8bbf177c4694c1f8caa495a05dc0510175272e0f981eb13951f0e3e18bd903e6272a605cc2317463074615925317d92f76472851f07ee2e5a5ecc9270f86269a5e6cb8916aa11c45b44b8196964ad44ff4b7f92ee25ec328897c8e6b1cd446c4af59d6a39347204a2789de385a4c7caeb0546287a104c2091cf9256e78584b08917122c9ce895b16fd02ee01180a70176064a494cbd7131e2b3a354c9291cd62f321f3c6a907cd27a630b80c492eb1b2c8c4466d817a02fc336432385ca0c8a497c01f0056376c244492997ba390c5ec492397b619445ef485ba8220b5a42ac85510b62f2244dcaeb184e2cf461592cf1839216e1f883f5174521561f983f5172508be1178ee68f8707b40f58b348f7b185c4bd473592c207bc49346b58d6a1ef235fc6cb13d11ad6314862712d1018e03189188c3b422c2ab45d3818e02ec191448392ba248a1d0d0db168630ba1b8c6171449095e61c90db184d019e0338543014508be61a861d0c46307a033c0670a76028a033c06706bd048e61e8bb117be1fa461540678146019c1b887c280cf028c9b9824d04ba1cd4091889b073e08bc12b83a1071a04dc89e825f00ce15f424180791dce27744f2406781464dcc126825d0e6a) (q (ReplayFast.packedGroup 6 0x49ac79290791f811ca65098f2a8d0b258c7d08729035e3cac3428e71142705547af47b98b7e3e82394c9631f42054407787b90d0a39c402d8cc31fc2258c7d081511aea07040eb81db1f0e3f9c7af808102aa3cac2da846b1fba123c25080d91fca0f3c25b8a130e511a160a8868498df14cc09f496392c639c47af81530d8e3caa232c46500963a1414692c092c7079403489629877019c09f45218a423f920bdc3cd02f610ba61bc19d19721b82617cfe1183b113c7f44bf59ce23f8c5ecc44d1fd103be077934c97a314bc7f34945838a3d7a010c0211fe5233e4a281ef119d2dae66c8cd70dbd06862e381a09397185c92b445986ce116239fc6af0e7d249687e83c2924305cc81248c78f9206f23c5ce8701851d464638673a0ce2dac891447f908a2aa423f44199cd6096c4d28dfd0f1610645ba8556895f248449244838ea2120a20cc64704b64ef43578e6b0dbe12bc16d829f17a215ec3c58c1d08324f445ab8be9091e0adc339854517b119ce0a8807906d619cc14389ca97b3019c12d89a5263a4ef41f493d10b862d5c05c89dd17ea2f6461d4c1d861e2f42606c3911d352fd66378c1497b3485c5ec4bdd82aa0e825eccc0711f12f4636f84af05b92ea6843877696af0284323825b229a19925a2ce8b21490dce0f783ad06e639ba579c469092502e605c8af2952311c48fd4a258b06275e4eb83aa931b28c411d83a918ce0bcc14f93948e6f3b544c6888a817330dc5ec8a3101722d141c88c6704762d5c179829f0572289439b82d50262021c16b8ba90c8e30745488d6117a12d5e05c91cf16892a4605c8b4507221cdc2c38dfb13af07944614971a39e0bcc75990668fd71a2c8cf473793ae02e47588b4486bf32bc06140b98e6e02e451286d715e625c41af812915220c9c100833d021606e40b891af185d02e639b86d715e625c41af812915220c9c100830f1d4a4dd40b880b88e6f0d7c4b88737071a0da410083c9061e28944b8835f15e604a45488327213230ba1afcbd906be0c54579440b86ce1faa1afcc3717ba30341af91f717e90d7e085835f27ce2f442d583e908162ea490c8bdd02160d7c9f38bd1181a25c42c38d6e8817042c1af93e717a216ac1f48b57082a102c60e800322a230ba5eec10b06be4f9c2998bd092e3019c5488af3064e275c19e8bdd022225c2719c1731ff925c629c89709b6338cc31c4bd980ce2a425c6c06711f104ae028870508c612a46619173023e04ac20e8a2d27a11c862b493808cdb12dc04280d307a914861e784910e521c840474431898a153a0aec529268100563368a88800f14842114005897a17f4003815d002a0014a0284308f970de418d831d0f9636c42a1905e97072f644f54b5d9fae402415f8f02957b47047f94a55a53a25f249bc9371cd22e3249bca550a8a24da52aca55157a0c9c29b924f16b929560338a5490d321a45c14e5f822207b4847437b86f626425b6c6a122451e665c88b0b07222afa133c7991479094e133825300592cce5bb806e95d31a9c574919681bf037c7b94b3197062e4432c8b88965f018404284b522c927365b681f31609268e0df81bb020227323a8c15113461d440f68b30924324840f68b2f1665041602b81049c87390c224844f1cbd3a6e32891fb0dde15747514d6d8fd208ec9ac8d6d0c9a4a6a735c69f27a127a632789e89c373b4c8574cb3848632ca691c6fb0f171abc70d45af91ce0a8c48a42d3a78a0b4c2d74343a5c2382412a83430f1518be226862e936f00cc691449fa23643ec25d89b718b5127624e849e9c873efc2268e5c986b06fc61a81bc9c83006c82a4e23a5be39f270dc645208537ce8ba89cd02b64b426edc4350f99375e36b800f037a075c4d44295a3820a526b1d3f111cd34ee36b83c88e9f40447fd8f370e9e3e4a699c2270c2934b67f184bb1fcd23861cb88e10caa1ce2673cd8723b60b6265fc27f05b1143e3748c248997143c99d85310996168a657c40f0bf6179a522ca450c8e19925e5c863005a368c43a84b8876b0ed45104a458c8e174412985ec94432f2c5e9471184b61034323931d1442199404f8a2d244200b2149c25b081a191c1878caf1c7632141498711148932be8d08a1c98df30fc5ff8d3320c930ee28f863917ad30d60eb80ea98670a7c90b4a4580ee2912618cc3111cd0166375838d213e0162618c941027e26ec0548ff511b1309661e9303256230da522c845005911662e6920504fa18442688a4508b203fa522c27d0b9a4814642861109a24dec55483d70bce4eac1744a21803600a42888a2111b923d652281f311e92e3e5c78930981f1b2436a9135243609f48bd8c8507ae2aa239fc5890e7d101e203841910c5302e32a8c24980f276c08b8bd697bb2f4408b89d697b3283c08b89869703090c9424b518ca249ea0d0d151034218da4adc95b09e10dc61b88a2e966f48cc52b4b0f84fa019c42f8e09139a0a62153c1db054d2ad621a85089563286c47381ed130d2a3e1ac835b156a122c75d485f866e4102336ca9b0c2e2a4221dc07b04fa50cc42f831d061203fc21d82a91d3d0c8e3368322950f369c42d47338e6640ba525c05304d50f9e22083e68e230cd43884a2192860e8c9a980c91d8528568a791a106a928361fa83f3161d279616b91a10525027621190030139257605085891116) (ReplayFast.packedGroup 6 0x13dc7f48bef1fd61a044a281a71fba32740cc803c832f05ec2d285b103f207247f3417f898205ec07783d908c21c842798fe70b4a415a095c0211d9a3caa07acfe303ca0084795817b1f0e03d40cb81c3025639c401980d7039e1d543a98719220a01bc0bf819b2225073e0f28fe3025639c406b80211e5600cc7c381c3032e13040bd80ef03f21694279844700de1c5488d89671ebd04ae7c384c1004203bc2338af709e63f9c2dc812b1de201140dc80a4836b0084795848f0942226477841a782f60b941788fdd03323f7a0cdc5592099066606d83d2828716943dc807f097601840108f2b02f60724069819d188d04ae0108f2b00fe12ec03085a502f6073c0cd85bf1f42034c6234063a6d23d7a01ec1dd1fbd0086010803d0a7e14cc61d403d82563f8401e8ef1035e3e840d58f87038600840ca85a502f61b1c73880d700c504ae01e8ef1035e3e840d58f87038601340ca802101de12a40d38143025639c20a1c5a502f635cc6ba80d703f21d543ab871902863f2c9ea8fdd100e225a0a1d173095235cc6ba92e505960b4c7ee8fdb1a5a387a01ec1991f42050c73880d1007a3f8402a80210b0606542d2817b01de35cc6ba852908c216c42de88971fce129c0e481a7083a07e47f185d917321d5427a8fe900f21e8c263902b0c5d069e22a84c30a7a2a6406184f4833316fc0104143807a3f840778262807b00f40688210807b00847af86c7032a16940bd8e710b7e3e8401e87b680c707e401ec4650ea90086010817b088e018c0ca8199091e06d42508ef102863f8401e81a704231b1c73841a79b82034466041999fd206d426080ef09ee06647788063032a050c7f08021088e05ec22d8fe3079a1b1c7388dc10f5a1c5415b90fb11723fac3408fdd057e0aec7e591c11fb506663388063036a13040a18fe1004235cc6ba804d174e4eec0d781ab19f20adc7d086df196a3e1c0e18fe90cfe3f740408feb01b63cf4380842c80c706d4077806309420662031c021034e018c738807b1875018e01084471de205ec6e087152236084408080628423069c6bd806710a106d67f281431fc200840bd86c708b639c47f184b51d95050e230802080c708447af40218286069c0318fa102be00847f080ef043239c401b8d731aea06d47f183dd0e2a43ec6459365096634b47f284f3036212721eec17b1aea0fea0dac4c30c3a13e20a1c0ef04320f72031c0ef043239c40108fe1183a05ec0da847b0146018c2a2814280c7018c466447b836a050c0d38545027d08660b1930e836b07940a180ef1aea1b1c73880d708f63e1c10c81b5099e1c543ca851720be13c427c8d1b1fce130c7f28fe3091e41fa28bc6531bd5133e0108fe10d8e39c40bd841e843300847f086c71ce200dc0ca817b043111ee0108fe10d8e39c401b819502f606ac10ccef10432023c39284658e32107e90a8fe8843303bc247849124d632a464e8fe4828700847f081a702f6155c10c81631f4239c47af80d7006e050c0d3855702c60f767388021185d0d0e6968c8a828701bc081c715223638fa010cc85034e03bc1318103083a00842a284f10186050a010c1a701de098c081908107ba10746428d731aea3c649a0855706860084278426382c61192081c1031fc605ec73884a909363bc47f2811f97b2098a081c055034e35cc6ba8ad507ae107c24785211f0e047c0a1802702063d7c23d85cd1cb511ee1eb817b116a11142678b4d1fca032c2598fe712ce157439e8d5b08f60ad4886414380ce050a08fc1a700aa2b546b98d750a2e047c2f292e0823f03bc08f930f0531145e0d380550a2e2b52290c1a700aa2b54080851787ae107c32288ad1999091e12393f312d5091e30c87bc834f05ec07781a70a52091c29a8c5f25e23f9c68886c7222614e4496442d9fc611747384247834e03bc260853509e508d615f83a08423259c7c341a7834e123c28b817b1aea1b1c2948e711fc200dc29c8211048e3f8c88982350f0e1c7c1fdcdc100de3bc406c85b51fb9091e22d84c310b239f2108cfe10d8e39c41088fa0834f123c0d3815f048d098e1e884b5237237020d3c48f034e091e7d085170d8e14a47388fe10423307406b803702f601bc38a871722361d641fd80130f563d7a0d3c5350b0a14a40d341b19c3a1be444641a7a8761b546b98d75034e3dfc73e41a78982192c839417b8d0a3bc45098e7112c63e840a880ef034e1c8c0d8844708b611847f18d2d02f63f820d8ca131ce2258c7d080ef02a216fc0d382111ebe055479581d90426402c3428ef11ae635d49358f250146123c32082471d8233447ee81b1085a343415d8fcb1a9a3f6a0d8c9631f4203bc0a885bf034e08446b982131aea284c7388f5f02aa3cac0518ec11e4a49ac3208cd11fba04fc2948fe10e4a1c646828fe8834f06544b18fa10b7e1a147788a131ce200c406881511ae635d439481a703623e1c3e88fe11efe1484223845b1aa23fa414d8fe30e2a1c5c1e690fb232622e40478feb091e098a290c6851de2284c738803101a203bc82f84f91fce130429047d180ce16fc23085290f3e261410c861d0c8a1f44711472994261ca47384a138d0a258c7d0815101de1c1423386c70b7e41a470b801b142632bc578caf10aad32be2df908b20be13e479284f1098216240de92f90325284e2df82110426)))) (q (q (ReplayFast.packedGroup 6 0x31ec131ce03089637d212fc0d11c0a3dda12ac8e713d60454507422580f24fba10cc1a90ec908467e38fc30896398a047c8fd0a6e23f489e853d011d073e32888f8839b18cc47c41c58e0a385c2f741b593d6283c5c18d1c833314f429d80c30a6614fc7348067033204fc4dd87630dee16e45cc41a784be25da0d0c06714ad066e99485e8833314ec272863f0d5e06640cd85e924721a7c353804b0a96334a0cdc63f051e0a0c357915f112d066629d8a270e0a48e20cbc8f90cb22a720c7c0530275024e52e8a9d012629d20c6d2390e0a0a720bec941274223620bdc9f514660e444ff41438f9e1a1a095c5391569047e32881a081eb0ccc12a84fa81df26ec54940afa2ea268a053c6af137102961c68b268127494c47c408f91d223cc2d681f3011e150447e408f83e623bc2ab88eb0b4e023c478858f11fd023e46481f3011e23b42d3858b074a024c47a88f91afe3eb447d4093a59211fa047c3f114023a9c2d391c909fa11a42c592d511e101be2c480a1118e04c2022c02b003e09aa00ad40d002900f6037803d008a282c7d68bbd011e2dd498e8bc10daa2edc7a78bba811f00f47d68bbd06da01bc5dc8bc10caa2482037cbc1011e2c5403783911599023e89e803c80df019c530803d00de0db41d486eb05e61a3435c833b177208ec9bd406f807a0114505864d018229ac5de4045808a00f2031c1d91eb10116022913d162901165dd803d1f5a493201ed05d177d00ce05e82e519110086010845b008900860378e71007a3f8460e808f1fce0084795806f1ce200cc0bd845700c5023e2978044807b01bc7388045007a3f940778d731aea3d7c0478ef101a214bc7f384b70255023e2548051014901be022806f1f42008422e85bf02d220dc609819b04d1011605780a700423cac7af80f3007a3f947f183d1096a01840378fa1010a03d49b2811f0e7a356c8c98e0108f215640228fe70aba3e1c0a1819503523bc401c808f01aa024c3818fdd056e086c150920d1fb5050e0378fa103ae111c0c6801b1b2901167f1803d1fca0f4425a8f5f014e03d421b811f0e7a356c7008559232644142f880af00de3e8407781db0286204c7ed8199032e134c7ef8045031e3e1a022c5f100de3e840108f2b02f60e040be8ef1008a40a44c88172833301bc7d081db01de204c7ed80211e5603cc0ca81a71f0e07340cc8fdf040e22920d3c19500de3e840108f2b035216647788fdd00720354047419980de3e840ed80ef10263f6c0108f2b01e6073457d8fde82873f8c01e8fe507a212d47af80f5028610da0cbc06f1f42076c0778ca2823f00f47f28fe31ebe03d41e884b5086e008479580f302f603bc62d93ff1fce3f7c3e7814281eb0084795817b0f1e41bca0440af9ebe3f8c01e8fe500423cac0bd8e7100662fd40579364814f00847958f5f007a3f947f184b502f6029c7f084911de203d473891130082322c057c78f0f2641bc38f80af19d103d603784731f41029e7f1806f1f4203d477880a7007a3f940bd811e81eb123c0378fa11ae635d466181b3106e11842df8f7f09e1029e41b8e7080df029c0e4803d1fca0084795817b01ea3f840208197088e119c22d8e711fc6035c0378719165d065e07a8fe1014e00f47f280211e56065c778849111321c9488b8062832f065c0cc8fe2832f00f47f280f51fc20f3c0108f2b0082029c25b81c9010a05ec07784c300c63d7c837805d01e60f5438587bf01ae3f747388197008a0c2c18140a58986069c62f84f51b7a02920d3c4ad044a377a0ccc0f51fc200f47f280a7096e0084795817b1ebe3fa407984490331065e10d828d1f96087c7ed82c9055d03d60108f2b1ebe1b84837871b01ea3b3473840f588c200f47f280ef00961c1407a8ef1198612a429c837f0a8a1ffc0bfc0c309e102d663e89c50edd029e0538fe70a5e3f8c05a8fe108923fa205acfe7098a02d42d880ef09e6029c01e8fe50a5e3f8c2548ef101ea2f6473840a79fce14bc7f1803d1fca00840538f2a816b14bc7f1803d1fca00847958447014f4d940cb8f5e807b00f40bf8bd0807b02d47d080a7007905fe05a8fa1039205fc77880211e561304069817b01de116c0318f5f0e7a30dc8c985a5036a13ca0bfc4a102fd065e83886e082ff02d47d080ef1ae6130401e83df08b61704a03819718bd02d60108f2b02fe3f8402080ef1ae635d405a8ef1098212842df8c13154213dc7f1844708ce3fa40e28feb034e2fba0e2c4a1098219fc33e936d1ec2121a0d3ce7102f6501205ac17f004202d40b484c10b7e119c73e8aa103373d1c30e40b5810e05fc7f0817b1ce2034405a852f1fce018c837871b083d02d6738817f1fc20084795817b1fc6444c599871521f6446c64580b519d23d7a0cccc5b0e8a1e4c6454197a37e0d82031c0211e5605ec031417f88c2229c260849b007a2a847d04143a0563fa2095c07f00423cac0bd80f303a62aea07acf5f038a0084795805d01a605ec07786e1186e1cf483785a52326226424784911fc2118c978866d1fcd029e0da8725222e008479586e11ebd00f67f184c101de35cc6ba803d1ce2119c57b84f509e63f9c0a18ef1008a029c1568666807b03d47f180211e5601a406b812b0e2a1c6c87d8757007a06540ce8ef11142330c2b48fe122260d0a01ec4c102f603bc0bf8fe1032e) (q (ReplayFast.packedGroup 6 0x14422f454b811e0c5407a44a7894e13c2290c6170c3624da28bc2d523420a5a27dc0670871134e18a82c8899f3dd475081571f89132628385ab094615ca123ca050c36287a112c24700ce005408a82250a6a000a123c24712de259424ec6230171121e7aa8e5d02aa3c8223dc8cf123911e651882c888770da421d434380ce28f2107cba317da308c9298c2a8207055c081806c83af087c707417783ae06a410740f581ea243423981771f5a244a0bbc4730a8214dc14c8127120d03d623d847908e6173407a8913227a4f44480903b11bd03d607a8905093a0b2448b847912220d0c033817681eb11ec2e6847308f22d1c32291a5120e486c1f4823b01ea121c48986f121160a3c3a4851924261a4c19d808e890f03d45ab848711bd03d623d8473168e241c24e82c908f21ab446580f521e2479c48040f58c8a486c2e691a507d221141478d810e92023c76e80f51cb511ee48784c908f6244a264c91708e615045238298893b14f4239448788f211cc81d913d120111e62398479121a244423d8913086e150448781f7053111e6239847b1226189423c447b9f5a11ce73489148687363c48a863f06864e0c48443439b1e24542388e4f08e505de6c7834302ee245448689050b8e414423cc541053105de6c7817712823eb424341779b1e11e40bb8fad11b105de23c8fad0686363c4b585c70bba439c1f4894d0b36255c0d3817688f30d0c9158d8f12d225ec2e385dd20a21f6c2a68298868711e411d808f1b1e0d0c23d922b12f6235c04783271c5214dc4a54487a45624fa23dc08f08f208ec91d83431b1e11ec4a0893d0cb2429c1c8913d123511ee11d923b08f623542e486b90cb217fc2cb8ff30852162c879447b84760c9c31f85ef07d212642d6819d06790d0e46589052456244c31f923b1fe6243c2f785c30d72196486c83e9121236041a1890688f3023c6c78a31122a232c71084738a6e241a14cc29912690d961d48a3105e608ec9bc82d684cb09941b244658b1e1bba14cc465227a24ec033808f08ca11cc11d836d08f21a2c35c89330a7a2dd413e8537053224ac58791751c72375c46644799276246423c89370ca21bac1c8890288f33eb4232447380ce023c518890288cb39a449c42199cd632820c7c345031d0846721821083af075c10c43db8d962d12003c3db000d0a9e0ec82a688af0dac3f0433f8aee0cfa21cce69153510b60ee8df682470124091441f888e1d7a1b9c1151fdd0d2e11d8372840701641ea40e78dae4cac3034059883e24dc02c8b75227a1b540739355226a17bc3d7823b14620d2a073c41f0a6e039c5ba86d522f244f41b683e904064e2c90d8a150f5e05cc7eb8ffd085a19940288711104110b649b834b085a0a8c15c91cf16110d2e54f91e913dd080e11d8a3115ce2aca073d13d16ea1b541b6853d083e24dc5b98b0d181e2e1407385511aee24ea073cac1064e45e45b08b8b242e38a419e8a31054626b4085823b140e3afc2f784c90cc901660738e69083e2afc12689ab0a66160c55f832717220ce45af833d00b2042c59b8647040606e4502843917110166193893706720cf45188b370476486c05c88690d724b3c02c8b0a849b0c9c2998fa881cf107c7348abf064e039c4d58e29067a2d7c12684f081cf107c49b8e6917122e4455f832716e2039c1a58b55240e0cf45b4810b0d96320c20485aa81cf24dc5c4832717222174430833916be28c419e8b37021e045411d803f06d6115c22c931d01cd115e32880b902e61ae42e492171c5a3db434a821f072a1404631442d93ee4b3c501441f9f5a107c11d8a311582363c55f441f9f5a030c7058e6917222afc4d58eb116150fee68e83e923e20d021eac3fb160a0f5489e8b7a87f70fec55c8b7d07220e941d58d8f139a2dec2a2893087f70f5429e8b7a87ab363c5be43d386ce350a060d14d018201ac63543b9a2562a041bfd13d11f20ee453f8a830ca210b453c83d314b649ec528837f0c46150454043d387a60ee453f845714f60fec98e8a790c462a04312929687a72a0c1dc8a7f11f2194433b83b914fe19441fd864908ae29ec179931d26b629e21dcc3d307aa29441fd8643083e0ee45ab938314f229b429b927100790ee629b841f007a290c4c583fb0c86151404788c9042604fc1dc8cbb1bd615ec4a38a6c883f0f545288a5b083e14dc01e83f10a3e0ee4763441f87f6190c9c1841f246a0f56541854107a9115e22b807915023eb453f861f252d115e2328457109623e2232d1611501115e7d68a7e87f739a4540854111f20fec53f842d14f22a0c32889e725722942216ce69150210b421bc36d181d10b67348a8107f629fc47c8a7b0c9e0db42a0817314a2187c812441f8a6e00f21fdce691f5a2a021eec63f06bd0f566c78a8087a739a4540437fa4f6294429a926f00790d0e374858b101218da199cb4f182a479c4ef430395e2084a169c5bf1c450b267348ae50a820b241698ae500ce40f451b42d380ce28dc16482d3007a1514942890a85930b2455b823b06662b8c18186290c3e2b9456f8b7924350cce11d82c924762b7c7d68f8f15c90c0e11d8ae306062b7c1648e6924362de4572430390962b82172c5851e190b4e29b8e6915c90b2656e82c915ca3bf455b42c9956e2b747d68ae30c4a14dc791803c855b3abc4378c928543) (ReplayFast.packedGroup 6 0x16d41d585ad166902268a7835c803f007c0d88f470c92141435880890a12027c0238cfd0bae369c25482da811306c4282801f0856027c29b80eb0465007e02381b10a66027c28286b10316190c16693b70a561b4467e8089003e32a41f5885a859b062c32181b1013e14dc0238c4f059a08cc08280ea859b1ac463c8cfc8467141436786d10e9214ac0258474836306c43248643031506c60d8801d009a19920d8c09f008e141435882cd19fa06c4168823311510b460d88047059a33f423a809f05a20c142eb8b3b0a6627b414b430585a2011c1668cfd0362175466642d1808e0d741668cfd269206c4299809f0a6e141435889cf0a4e078436f83b30dfa0c146d382d0860b2cec2eb41b1808e0b3467e86b100560f8c4e785270dbe06c49a4835d076607848a782d1a3b64e620d8c6b1059a011c67e83e3139e459c294853300ce10d496c82d103620b6a181c0d70e250b3623a85290a661df43cb876900860174166802b079619948de826d0eb6267407d873d0e06087410f877f23421e22166c55b0d961414166830320da02dc0f087a88607156c36585050a6226045d080b723360d44432878c859b1da42ad86cb0be20b342988ba1016e0d448c0877f0eb60874a3342cd8d961a7c297906d016e0d44452861484f714143588cfd19e62e7401d41b185ba342c27840eb8606000a04fc0471cd633f469585d10a66027c6e380eb229e31ac27840eb808e191c7358cfd1a5614e412d9355083611d45748d06813f34ac299864704b6027c29b91e50bdd027e6958647245e191c12d85330a7211d404f8313134a13c204fc25b0539025626983b8812700ec09d40898bae097400e8a86808f1a9c04489c70a6e14d429c827b021614cc04a8337066a0cbc19280470b0e04d4016809f018e09e49c48093229614bc0758ca88127064c7d281b100f2024a04fc095008e161c13d8135066a0cdc016809f059a14cc7399123060a025c16c864309e10c1e001841e860b011c2c3809f012a0224299827b026a0cd419b802d069a0b3473991230d4e13cc064843f09950b36145827f059a0c1418881bb069a10b41ad409f84f6011c09a809f0607190c18984751a0d027e02386b10d461414789818a808f09ec19780890a660cdc19a813b1126027c02680471cd2166c18385170bca0bcc18783331bc206f213dc0890a660cd428293b70a723d1c29586dd04562bb410b84f0845719948ba8d07062613c20d8c6c5012702e419e809281d714e40448095066e0cd419786a70a0a027c7a3802d02764cec7d2848104f502260d88335066e00b420085390d461024197879f066e03ac29981b1066a00b42008405117a1a9c11585790d560224168c09725e108ae0d88335066e00b41eb80950a0a09ec6f48cc301d506f659e8c091aee43b2075c533036214a4075850910c503ae29285350a7214dc04a8529037e0cd407581bd03f6085e189822a83f714d427841bd8476025419783250daa102c73485b50b5a17a2075c0eb0cc906c619a853300ae1044028810501d70c1c253409583620cd4075809f0a6e14e429a85330c860414315804d012a026c181900b1ce61dea0d8c33501d6027c29a818a813f1414324809f0856014c332418b8a6613c2075c53301d505de0019088825739a44ee40eb81d604ac0bb86430a721a8c5e1926482ef04ac35180eb19c23ba2095c6a301d62f0c1b3812b19c214e48058e73076a350a095c367066a0cdc016832f0d46141436e85390256206c0c5813b20e60f84153846f238d04ae18783350dba14e4102853501d607ec1b38337005a1a9c1e18353073e0d340669347087e132c29482d1037903ae29988630dae1b5419786a30d6214e40758cd102ee04ac8058e73144105de35186d70daa1ac407583b719a21be429b83a50362065429a81770a124cd41ad91a105b21a0c56280030e9d05de35886d70daa1a8c0758cd10a6a1be428281af05b20fac0658e7c81d714e40d886d5042605dc10b81af01d6031c0ec8e73197e0d6a10bc6d70a72084c0d886d50a0a14241f08607054e1a0c075c21701d602f42cc41778dae0cd429c82130daa1a8c28286b102ed06c636b86d5066e0cd435185050d620ef401685390362084c0bbc6651e2611ac0bb83e10c0d06c61de86d70daa1a8c28286b10a72084c0d883df0a120f8429886070516076c34182d91f9e085a1efc529077a14e410981af0a6a1b5496c828b045708ac16c41b18a7214d428283df036214c2303d20f0a6109ee19b827b0a6111d68ba847500f917a619d83b8828f14144458147263245222f2cb690532295c55f8b711cbe26aa00dc03b0052006c01386af0bca2f2a2e0ca31011d16e646d8d8f0b6b1f0c39a403b807614a461d415f86ce217a090c6b5053100ee01380290242150c83e8e410b6a00ec0a8810106d63d747c2815f02c63e6473380d7155a00c46618eec8b6b0cdc00d80270b560dac91f82830ab500ee1b58027005204840a8810101e2150c0af816320fa123c2da8e471cb239440a5873d232600ec6618e268b6b123c08080f1006a330c771806d0e2a1c5c88d919302963d4c7a6803b1da116ae35784070bca368a2ccce7305b1165e5188ace84ef104c20188630d5e10f42e682771f7915a60fd83c68aa3332466586de8a9b02f48fc445f853e2f12211c41d0846))) (q (ReplayFast.packedGroup 6 0x1fc0418def1dae13349a58edf1db208ac37386e30466085e3288217109108ce41692ed108d08ae0428083116234f44604217918a0e4441741b18d9615f4a0981b082ef020404181771b32209c4fe880c82ef020404181771045072e44a8d391105051e0a386432706085c0e588a2842f051c3219383039608aa0a3c0a1042e051c11980a1010a020c1238db31139091e0428d4b10ce342443642338102021444f88c50aca22420a3c1470afa346c857422d914608ae42080810106373c16442179a9621c2107c0810106373a0e5c0810106072c41f88951b9e209a0e5c081010a020c2b285671b2e20e20a3c1470de2072a0fec01f0079072e05081b19a9602140418810828f06b435681b1028e1b7a0c9ce8b1dca064a0d8c08500fe020c365826d039632640d88caa839709b487286cb014206f48a782b5016e032c24441bd84da02140418d9b0f66323c6ce41b19dca0f6a0d7c87504d906461b387d2831f44f4089418d8ff24f1a0bbc9fd1015051e03387f88227019c40c886b106903ee358855680930e7c848404582a203ec0898049132201149bf40498e0a3c5a022c04904fa01143e6411381f60c74a1940fb863a03ec9f48fed02a2044c14e899121161be40a3939b0d0e011492480ed086233344e793f6828f03ec9f4909682273fb46c581d927d207f207dc4672116054407580fb281e362a07dc15122ea2644073908b063a0e940c680fb00f2091c7e6898f0c362afc1518b8881f705448038f011ff643fc71e877123263f547348a1f1a1a0e0c4f58a05091e065408883f31e6e3c6480b40eb9cd202e2073c2310529037e1018a5680c726bc58981ef17350146050895a808f47cc16e401f8a6a14e400f809f0a6e011c28286b100a2018c06f80eb04ba0cc466d93b706ce039c37c8baa81d71b341b3840b281e156a06fc06300a2007c04f8537008e141435880fb02260a2c07583310d9e1b3406f879b0006128c96d40eb81f6007c29b809f00a2018c14581470d9e1b3436580df00f2000c05c86870ce603aa0a3c0630d62161c023801f0496336c0a384c5139d051e35880630b0e011c00f824b22ce4b6429984f10c8613cc04b8216822703ec028801f013e14dc02385050d62044c19886cf0d9a037c14580030d0e482c84e411381f6018c2c38539003e011c28286b10a664edc72292df035e092c145811322ce0f945b6892e82274b6455340fb80c6014429c801f013e011c28286b1011233f411683311e8214cc96c934300c6007c04f85050b0e1ac40238539011208b4028833119fa3d0496c93b70a6609741f185370d8e044c03c80030172190c075896d270a298c10b40eb841e186c5aa8b9116d2494c5c440e7860e05da031c0510a72007c04f8537008e1414358806301d633f4116825d06623d041f1853301f6019c3d08ab50a56039c091c0e91c2d039e109811300060c4c07341139f6e3a5480e90210606405a07dc0630a721ac42828047013e007c028853701d60cc42998cfd04ba0f8c1168f410b862a140c7852b0a120a3c109823b0516039c2ef8fc91cc63f0c7e381131f5d039e36e80e7000503ae299821301120a3c3bb80df00f216d2044c1230ab5018e0288539014614cc04486cd06ce102c1e980630ab5022629c801f013e011c28286b119fa0cc43d0808881bf374c14787488113007c282852b1e8e1b7436b80de80a3007c12c827d0a0a011c3588051003e08b429b80890b0a19245e180eb190a25cc1ae83b301f6051c13d85330322198437e41918d62011c1ae86490b0a32141d985390a66084c00f850505162f0c11685370dfa16e48a7810101e217c415b81912772122c9ee41918ce239d443c867f0322072c7c18f4a832306447328e531cc2395417c8e56832306447d18fa71e7a3e7a0c8c2730ec244848378773029e3d4406c82fe828f011c0288cfd0d62141404480eb04fa0d743248585190a0ecc295825703ba19242548ce681f714e40238125028d03ae0288047167d022628280470d62014445f801f013e1084044852b17fa011c299827d0a7214dc092815f06ba0e3473480ea8113161c00f8aed003e141402386b100a209f411680fb0516022486e40fb808e014413e8c85167d037e2058367061e037c4924051803e14e428286d12156014407d80290322156c140801f0a7201449c480fa83230a0c5f840fb8a0a06c40c8853301f50646365869f017e385c2ad861106a206420d8c6d10d3e1414299852b01f602fc98792590ab503ee365931710f2273a028c6d10d96007c0238505085211042218ba1262e0144299852b10f246041368973225e1da4444855b104a1d6c1a884b701f61f044328b6718ae1e32028c505003e1b44855809f08424c5c3658ba1008e25cc2ad835109521f0200fc5390a6a14140d8801f00a206f429586dd04fa0d9c71d41bd80a2007c13e83671d79014600f809f0a6e011c0d885330a0a1ac411586cf0dba19243218cfd117e14ac2e1842107d2014413e859d186a39a411985b50b5a414c0de422b803e1ac428281b1059a14ac3688c4b1e8e14cc11542cd8a4a0b3416e91751a0d0b3604f86b1059a45d425182d10dbe156c4328351016d0b4600f809f00a2011c28286b10d9a22fc2548420859b141400f85330d620b6c16f82db0d3e46844d8860e846739a42ee81bc81d7) (q (ReplayFast.packedGroup 6 0x1a3c2e480b91d3a47aa05fcd3d12d500ae033818d036200ac09781a70346239c0be8533137604fc61880ef017a02fc05580e1091200747998f29055e0ae479741a3803e00ac03381939376023c18a8472825f00ac0d88187124e019c3658577032625ec0cc812f1ac616ec53b84eb137604fc20e8065199d04be0c9897b033225ac033802b036225044bb87e9025e25320c9c97d0aee1b2c4bb8187124e1bec32881a3151a064c4b541a394ca00ac0d8817d11ce250446c8067011e359c0d1894d0216141c52f89f2805706c40c389270df6160c103802b035e1e9464188e7132a072c283833f00ce023c4738977030e249c07a83272132079e1c6895e8397019c047897724da05c48d780f4835f00ac0cc897b036206344bb81a7035e449c8f580b8835f06c40d381af128100ae299802b021625ac0d88941129a0fdc0e581b100ce0ab401541cb9bce255a015c977030e249c1038583036225040dc8171039644ec00f894d005648b44ab402b830e249c10381b1031a1434649833f10de14ec27a802b196d072e0c389270b06081c0dc817112ee019c04788e7235e11ca0d8c18d030e249c033808f041e1e0c47381b1037a25aa0d8c187124e063410786fb0d5e1cfc32289750d3e255c6db85ed248225320c6c23b0359061e033808f074a072c0f381fd031a061c4be897108e506360d8897b031a13944a0418d92ee079c4b581cb031a255c238801f1e8625320fec1fd041f019c2a580670a6626ea0fec1cb003e0e94033808f03ce23642da83ad030e123c4b081b1129a26ec7108ec51cdd079e0e581b112f606640f38941180a37f42ab41e7831a255c0d8897b033225840e5864312ee11c40f3835f129a295466341e7839606c45f4897a839725dc4738067011e03d41939099072225f20decefb01e906c64bb80670362072c0de88e71ac60bdc9938472839706c44b5867112ee06340d38b7f219906f6033808f037a042c07a8a3104763afc00f89ba837b019c2a541b180ce06c40de854b16ae042c17289ba837b06c44bb818d034e449c0c741b192ee063447382f701ea16bc99381b1034e485c31d8a7d017106c632289770476486c20680b90532193c30f9256835f0fa424941ad81ea019c2e041ab821601ba0c6c18d12f906a68668bc70dd1064e85490cc831f4c7405c418d88e6019c047818d1d6223620c6c391031a15e403389d7011d0636033808f031a15f44eb418d929a019c04783271c5223620c3c94112d625dc19c8187129a3cc41fb87e911b2347411d8d630216124c6b081a7010e15f44b68c35037e26a428b418792d625dc4a083390b8e007c6b185e107e614d449c4177810e35820aec3bd0281044e52e8993011627aa042cbc3027e02849a240838d3e1d2466a80790c1e277441540818202057203fc00b0a32140c28090f8801739a4033800b010214dc089400b80fe021400581771a7e1fda03fc07f01060b0c0898177042e34fc00541778a7a044a0a3cfb507a9002e005818f0fbe02143ec81131f5a372c3f640818016063c040807f0fbe20146b3883c810b051c040808502ee061c0a3818d03fa3664442418d8226051c04080850106064c6d9818d033222442a48d3910fd064e0408085111e34e400f887c831b02040428d47110e34e42a48876830f051c0058081010a064c3f785650fc9051e0a381a90356051c089818f109e061c3798d3f1145061e0a3818f109e06ac19c8081030e228c0f7818d13e2220a0c3c3390226002c0d787f9030d06ae00581470fdd06a6033881c830f15dc7554147831e02040418147105a373c4234147828e061c089818f035206b40d58d3f24be20120d6c081010620bc6e788488357020404181ab1b9e210442688048357200c42682c883530214041886b035234f441441a9828e21ac417818f103e061c0cc8d3f0591051e0a38187032734fc0c7811301020214041881f108e34f44fe884304ca20120a3c085010636cc0a341878016063c04080830fba373c3ef4147822614f444e400b8226063c29e836d028e002c040808500fe3bfc7c881ab03ce064a0a3c00b028e0db4040808500fe020c77f8f911fee3b848078391030d051e0058147010a01fc04182c9035a0e340d8836d1dfe3fdc0d482311f660d541d38237241a40120d8c081010a0db47c841ad8102021404181b11f163e547c88d8703b20dbc0d68f808363021404181b11dc20db47fb41b1810a01fc782900f03520dbc7dd81ad83e603d2005c14700ce064c00587f310d61fc20c9c81f10d62012005c22d035a051c0c9823100160dd40408fad041e20bc17b83a9246e0e343e2836f25a63e3411b920c835b051c427880100fe020c7d682c31189064e00583750395002e0c9800b036206b40d581bd03ce1fe46f58d1a8363064c0d84187835620e40f381868327002c0a386ad065a064c2b58f3e8017051c00582b10566032c0159074842f3eb444f400b828e002c67a41cb810602041b68f88836301fc041836d1de905de00f81ca828f051c29b806702ed061e435881c828f019c0d88b57045606c40a386490d9615f4a098b570466061c673808500fe1d4412582471e0a085c78842478d9615f4a0981b116ae051c119856b0902091a125c081010620b44fe88f8848f1b2c2be941316ae08cc0c486ad1a5e3c4a119c57d0102) (ReplayFast.packedGroup 6 0x645af81470bb2096200cc245140a028c52b8abf04ca028c52b8abf048a281403789ab00322d540458273179a1252139cb890146295c55f8327048a28142bc8507067a46bc0858ec880333b5400c42598146037a122c0a314ae01bc4d58abf1d320962037cabf016a24dc0518a5700de28141228b8904df0c9c19e91af1462042c0b8823b0e1202e490d91eb0dba191492e424584ca2812037c0a314ae0c9c05a8245067a28c4085823b00de13c2136d31d143a30cc05c42458146295c55f82070df62e24052840b1409029619380a5213102d605a8a0500ce091452b40b580ce295c55f80b504cb3bec1ea40b580ce02d212ec5d90672037a122cb89157e190c518823b0626505416b80b91662091212cc01f16bd095e603833c84a70ee463382c8849728c457c420595d6090c51d40d39f9a034c7f88ef881330814841809916820df20a2c145037509268188422820b15f49a2402d8b9e45343238253005a04142f7424797a6337c0354233a0c6085e1248247163208cc58d8067263a2dd41b6827d162e1bcc58f8021007a1504581862504662c6c51f8247154628c42d385ad0cf6164c2c88216849327e41248b1700ce28fc1218a31154509268318247086e2c62123c2331636091c32a8b1e848f3dbc58e82330be22c6c1b689210c3e4a0a122c29f256108f635c86550c2e17145a191a30c0108de759923a84672c7c7d69060845b160473580a6845709dc89a40898d4602246ac421980ce29a411d8596816b176406f400b801602d210bc00b21a101ce0058072841f002c91341fd801636b20fbc00b0e05079e0058766802f002c00b41cb80161c1a0d8c00b217506be0058300835b002c3da41a7801642f20b7cf1502de02fa0d1c6c90daa486a0cec9fb24ce28420c9c5450531063600f8bb4823b1b741b2411b8a6a2ed208cce29176903e607c8e69023103e607c8959227a14f45968d7717cd04662a28c0281f339a460140f781ee0af415f8d8c81ef353c15d8d5281a73f343c882bd1fa100e634082a880271d1c1a28c2c802305640ce803908ee3b3438b9193217e226400880d3096e3a9c0c982bd0025034e0e489b480273b3438b919303920674069871b0eae07e444c847700721cec00890bf0e2a1de402d8591096e16347538c53023a27f40d3839d07510046005818d039206740698ecd0e361d5c0fc87172326226438e87850e1e42fc38a847700721cec38c811b02320474009801101f203dc28c903723d2124412481ad07520aec31d922709761644884826f034506b60e4873b23d244243bc805b19da0b048cc84bb0b220e74151872b0347068c0d686c30c6218120d6c6890d6e18c430141a38c5a172c36286bb0d29046e0e4819d01a63b3438d875703f21c5c8c98899217e1d6438a877908ee00e439d871900b6069c1d481a302360af48cc8a310b220e7208dc8b7058208f408d41a385da124a08dc11b0026043c1fe411b8016068c08d41a78016034c0ce8039057e064c19d82ed021e0ca424981a387da1bfa0c9c11b023a03dc19d418f9cd202fa0c6c1c9097e26d20c3c1f3007905f6262837682ef33340748432829b14cc27d8bdb029a045429f80be829b14ec051843915fa081c2c186fb0a662f6c4728bff25f225b46b584c102e2079c40740e193be276c32889e0817f00ac09780e103f602fa097c0e1128200ac4b08977025e25ac2e3897d029a255c0d38a550c7a411c3458565233e0e04239414d825e25ac05f8187124e019c04785790a0e16ec93f88e6825f02fc1ee801f11b2239c070894112ee04bc2e480b914be3c5a097c0e112ee18fc0c389270df202fc9e381a7179e18da070c0bf12ee061c493897d01c21be4097896b147202e42e48659043216bc31c412f80ce023c05f8187124e038407a83270c821be42c289770b8e04bc8259195224a239c11d831720cd04be4bb8067011e02fc0c3892701c203d419388d90442239c51885bb062e08ec4ab845f0e6103864bd8b7f0cea04bc07080be825f2dfc4bd80bf12ee061c4938415025e2d5c2fd8db70b5e47045a383671c6504be4bb80bf00ce023c00c810b0a6a0a641a081f704762bfc05c40e18a6a048205fc067032603844bb85af01ea019c04780bf08d225344fe8171025e162485789570aba05340f28562829b019c047802b12ee038407a85af12c227f405f846902e204bc2c490af12ae15742d4412f80ce023c4bb80e101ea16bc4fe8171017e11a4a1481a681c3061c49380bf01c22d5c0d3857d143a0a7c0a640e181c2019c0508589017e11a4677895d03ca00ac2d6896081c303844bd896b056e061c05f894d12ee019c0478941034e0fdc2be812f029b11cc05f846900ce386c047412f8b8e065431985e1093209144cb867881c325ac0c38927062e02fc234894d12ee35b44a085890142419c0a68cee817f04bc14f80e112ee05dc4bd817d17d202fa0bec0e102ee25ec097829f129a25dc05f8187124e0c5c32186f90f4a2d5c4ab8941144624e44de802700d61a1a0bbc12f053e03844bb8d3d242e063c4b5412f830e249c070894d025e08ec0be896b061e1cc416a8177128105f60c38927143a0382097c0e1025e061c50e8926825f061c49380e112d60c3c4bb894d00ce023c3f489410682448c4dd40e192ee16bc4bb8067129a06340d68d630c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x44c470c8e0d0e5e2a546cf405f83b231b40218c5480af4164002800d18f636e46b48de31c06036401a8033111a1f5c2db8447061a01c424784a90e2e32c48c98d0c806731ec01a800d1b721b6c35786d30d621b646a281c7006612d47068d8907b2126c658842500be2daa019cc7b001a36e406c80b5041d004e1d381a6800b01d400282810d32015c11486110d5a39a405c81731afa50fa002c075000a004c03c86990d3a1ab4140861106ba02e48a08d7c8027116c01940058066116c019844700ea1b6c36986d918f637d47018037079a004c5b5800519fd004e0068db901b21abc35886b305020594009813f1b0a1d1c15b819510e603c438b8cdd2326367c04682cb196100167018085000a0a046c2400582aa00346dc80d926161c5424f8e13223603cc0028ce51c32310c6f140858d324962019c019034201d4111803318f60a046c280370d5a1ac467f80850aae16fc3d38d44810b00346dc80d90db61b4c36c81511efa05ac0368b6b0fce3512019c4c300ea0dac00c80750db61abc34b86d30d5a1ac435986b50aae16fc0198747002604fc0428101069213d2111c07500321abc35686b118da37d4111837919e21ad42ab81570b7e34da111c0190d5e1ab46fa8003050217c467882230d6a0b4c0ab8d36844700346d58d7901b205447be816b26a2333c69b906f0dc101d61118c651b86015c1138dd10452371403a85f10be63754122c4c705de19a203acdc300ae08a46e2844d001a369406c86db0d5e1b4c35886d90d660914a0183d91b9226dc9d285510f263abc38f815100e909160068da501b2370c24d820321923722114c6af0d62115456a4227801a0a6a111c223001a36946328dd51ba234142278715003243ec5f7845b1b89088e006829b0446131c1778227045209143344229a80e14ec68d42278452088c1f4800d0db61abc36986b10db21acc113824d04d60bac525802f1b4a319464f8d910aa2079c15d801904be065444d424d801a1b6426682d8848b17c46e8800d1b4a31946e28dc9006e31da113c3e90db61b6425886af0d5a09f46e88c9f1b9212445cf4223801a1abc356829b0c16374422d80028407370c2548c9e83cf01a40ac826283b300dc01a8d5c836f031c8b981a1854205660ac84ab18e10566224844d18d9031e6588ca7089a310205acc7b1a8a055c67f403996022bf43288af8806700cc22780b48067121c6368159199d003601980c7001a1a6413e80390c1d00ce00686990342032c01941a1801a09f434c82ab1a650036734800d03421ab40b989dd1c31068635686af001a000c2a18de50d661abc3568015044a347a0c9c543017d037e06f86590c9e30a2097cc19090a306a06fcc0b1841003600680df05221a741ac400d81be1a743568193063a39a405c812f0342361463d800d019233fc1ae8157102e3512006c30b0626089c70185fd001a38620d0c31d0326037c3568e69017204bc18581a118b206dc113869d01920d74671881702ae34a20dbc313001a35f20d0c6ad1cd202e42fa85f901be0c7418f83130d3a0d740db81a1001a31fa0dbce070f9e1eea0d0c31d062606840068d028343037c34e81930d5a39a4097835d0616055c0d08d4903b2089a0d0c31d062600320c9c0df0d3a48fa06fc287050a037c2a1801918ca3744227844d1b8641646e240df850a0a1c18e8c6505c21ab46e88079025e1a741ab8ceb02ae4b7469840b5989220ec62840598afa1924050848107fe12c200cc0df00b214dc00c405980ce006405a81a107aa064c0db885306fe2d8c01e805900320db413e802104464724472827107f20fbc08781f70eb906de03381b714b2079c5b041b7816a00641018b590b1e44f40db82328407079c05a8067149e080c12241cd8722163c2b0919f08ca1a340e68384848b019c00c913d1479080e2c781b7a4c206dc14c41938032080c0c9423d87220d92101c059170a02d45b28b6f003241940f9913d160d068603380590342294c5ad81e7836e4a2c14c41b78a8a00620d0c437003102d600c836d003244f400c81a100b206dc05a8b5a836f09f400c8b750dae2a3a0d0c01900ce29641dc913d00ce28f400c8267075607cc0c9405980b206dc0d086b90be200641bd86f50f5e3a220dbc1e7036e24dc0d082030a422b0a0f3c5f1036e1ebc03381a10d72099c37541a180ce29641018b8b00b2068400c8fad13d224da05ad28b0325016600c80b51f5a01640f385f102e61ebc00c8fad126e17641d2806706da080c52c928900ce099c80941e7816a1764033820313c502d61ea8019016a079c1268a0683cf0f5412787f500b200647d689370a42091432a86771c5a0bec11e8393219e079a127c3d5016a093400c40b580b2019c52c89e3036e24dc2908c1e80b302d400c89f700b20f540338a3d049b21ec7d6852080b301641a142458b8a195435c85ff097646c20dbcfad003106865bc801881bf14f400c40b5a27a0062037c3911185006673481a1016a24dc06f801904ba2e441ea8b89179a44b200cc06f135615f403789ab00322c2c55f879913ad037e55f80df1721051e2c48db7082a098412781b71551037e03789ab0672006458583910e6e2814518824301bd01be55f832700322c2c05a89371c522d7c0378b711fb2007c502406f849a2afa00cc0a314ae01bc4d58245140a) (q (ReplayFast.packedGroup 6 0x1ab435886d90d6603940b3828f02b601f48ba801d00960b740128255210a02d2012c6d9001a0b7436d86af0da61ab45b58cbd198a333c00085db057e287a008c0050d621acc0b0813e801700142338dd10032001436d86af0da61ac436c800b1b8a11246e186c7106e1ffc2a88d3119d6123c68782028017002c35680fb001a369400286db0da61b6426880111b861b1c297816901d209a42a88dcd1a6233ac27986710082036c0e4805d01e61b84247873d0e86445c8c991311132327c2508dc918fa0f3c25b8dbf03ee466410d914f1b21004600286af0d624fe2005c00508ce1abc36c86db000a03a4263800b09ea123c2d286990da61ab46e880030022370c101804b0e0a08a40a8861105de03343638075038215440488d3080231ab400586af1ba2000c00280e9003200342248dc50c1614fc960400b8d5e1ab435884eb09ca00646e8841d1b8601e442a4005804a002c0088005001a1b4c36c84ed0285009634e835d00b6002c2238011000a131427684eb004a31c402f81df02fa0dd468b85a305de31d462e855918fe1ec49b2405f80160014276800d0da61b64030805f06321a1a02fc025189a0034630800500221a7436986d903c2076c6348c5106ae09d4140868700d6017c62a406180b60094638800d18c2001400584eb0022131422386db0d2e31d423784b507a207040ed842f18a2456c06d8b2e80bf1cb462e4025800a002c2768011098a003434e86d30db209e43438025019a2ce400881db03be0014006800b09c213ac2c585a108c2017c03080791b7233fc6908ad11a8901862d386af0d5a1ac401e8c0902722e6a012c2f10a9d002e012805b0032023401286b10d5e1b6420e805b18e201840068c610022001433886d30d0e126c2748c750f9e12d4634800b18ca02146284025804a016e2978010804b009400c86af0d6210740f340258032079c2478011001a1abc35686b10d6600946d785b10952155c653815107420adc15f8a191abd009600284e50d5a1ac436c8019089a155c0a88011000a003436984e9093612a40128687018e33fc70687cf006212d46f181d1041d004607686b10d5e004406a869b0d5a001420e84e50a620f5c81884a915aa00740068249010a479415980b500ca2ddc2ab8151004a123c068805b039201b41d08715190e000488d8ce880b70e84646401181aa03b40688065000a004402d86b10d5e1ab400c84e51cd2215202dc0ed0032019400280d501a2004422780851a8a035407686ad0d62155c0b2801900ca00140688011089e1b6c36986d916d603440e480ed0d5a1ac42ab815101aa006403280050022113c766871522364fea008c085001a1ab43588dab1a6e036400884e50aae05440b28cf123de333a008c0851a6e1ab4358869b00b614c42ab8c5f02ca038c66780111949016e07b805b096e3c3c6f6405b810a34dc07b8cf102ae1374277800d1b56006402d86710db61abc356869b020237e46fa800b1bb20bc406681dd0ade34545fb8ded0aba314c6678165017e189c4a94101801a1b4c36c8e2481ef079c00c40d181da03540328cfb1c2600346da80190d5e1ac4226844f1bfe37c4042902707ae10746a08cad2062123c0ab80d081db116c3dd40d58f76116c00c806501aa113c6e840d58f76116c032800d0db61abc36986b10db233ac6d28dc3204e0f5c20e9031193e400c2478d570aa20afc5ee40d1846a3592032c0050d5e1ab435887bb08b60344272841d18da39a403240d188b61ab4358855706d63192046c15918f501c67348b4e8027185c24e40058026001400686af0d5a01c40468002817b1abc356827d000502d600680f71936324415c8c9680e3116c3dd845b00e2004c002800d0db2162c05a80bd05ce0b5c06840bd8b1602f4068c6ad0d32183403c89dd0172143c2fb8e06817b003436c90c505ad02d603882ef016901c60028070816b150c2d8858b04721ab400986af0d66138c03c93ed017e00546f28b9f0b4e46d41fb8c088027004c002800d0c41021635686b10109004e0098005001a023613e8296810b16fc835407581da22342df84f909861eea02bc6ad0d62155c2d887ba8067248c5eb401380ae004c6f18e1300ea137c63d80051ad216fc6a28033116a383467f84b7035900ce6a28c7b000a35a401a803280eb0014369801318f635a401a8de3001a36e42df83c71a8a0e9c04280339c0600cc03a40858d6208cc357905908b637d400c83f1141a2c42009c057000a004c278830d088e33dc0424013800a003436c801305ba038c254808d003213e426182a0811b015c0b98005088e02160068c7b1b7235a46f18e131c32036401a81d5097e07f2012c00d01b2034464d4013811a001400980bd09f2111c01282e700e3003414b402582e60014038401380ae05cc0468005001a0ac404280cf01da038c63d8db91bc638647098d45004a016c0ea84bf002502362478057000a003425984c309aa00640db8c7b1b7235a46f18e130062035415f805b03aa0602042c173000a13e42238071801a31ec6dc8d691bc6367c0a48e1880af1314002800d00ae017c6fa8c7b1b7235a406c808501da22342db84f7088e123c0388717232634346588d1b1c1a116c3898e02810b31ec0028d691bc6015c02f8d450a5e01d60e3800d1b72036470181e700e207f438e84bd096a) (ReplayFast.packedGroup 6 0x7940f9896b02522a2418a83650286042c92a41519bf62baa0a4c3a51c99050e59e8a8902e23a8c57541398a0e169c2c58d1108d2124c1f493b7026f042c09b8315151104ce5e4806725162a22090ca89023b0c54575411b8c8603da08cc067151103467348bda810b19242c08084800f167414b800701a104065188315047606aa002c5a70cea19ec25f80048007000c29640fb80062f2a07cc00306c103de001897481db000c72d40e580062a2a06cc003258903560018f3e81a3000c3c040c78006368a060c0030c6902f60018cf28177000c62240b580064e9a057c0032091027600183b68133000c9754091800636f2046c0031c690216001915480fb000c36f4079953a0c9c580407591f22a2498f8d3c80df3a047d581571ec901ae57e82c9155e4a044fa40618af6002a02fd1cf00970ae49714041800642ac3c040058b4e16b400281c9034d0036819841d1a6a14a405d400b801644f402f80190082002c1b6908b16520034592861f00ce29042a28537123e085c08a8f3728760b4c1a3400d8082002c006843716450036020800b001a3eb4594400d8082002c006853d1641003602f80190b4a19c42ec806700822904005800d06da151413e891f0a6e4e2427882d3042e2c3c04e83f5022a3cd2020c00b1f5a019c030804b008229bc539800b06da10dc53881730c9e409402f805a80c301045c6404b80ce012a028c1bb266e0b62025c041001603e47d68a73039e01040058fad14e6017c93d80188083012c0208051001601845c08243146214dc565405b8c3e0062028c00b00a201ac94a806100a2016c006801f008201ac01e8115236a0d042ed83f70476299c5ca406b9aee018202dc051074a016a030c06111c606f4020406587222632030c0f900c207946fd80f480c3003407a8391023a01ba020c00b0a7a0184020800b1f5a01946bb895480cb002c5f18a1101822f82030c04100c201940068b570ce2017c2784065874a012c02dc19d0b5a2842025c54500150106025804100b601860058545001614dc4a9928b1765016e02d801900bf1504005405b85ee03e4005805b0c3e0ea41c8843715a5016e17b80f9056e002c1d2836d200e10dc19190250ca20b1a020c04b17d603e4005843717e601042d98bf880a314f4005404b9f5a002a008c58900a23c9404c400b9cd200445f6805b00c2176c11d804b00be2ffc321831305ba021c0058499172d017e02f80f924562fea02fc05b00be00445f6806714ea006411d804b0bb6004c22b80bf236a0632030c04b00162e5c0088bed00c20fdc0c64061802201845f6405f80be00445f68bff0c4a002c5cb83f300c345445fd405f80162e5c0088bed07e608ec02586430626486416e405b97f600445f6804b00162e5c3f4818c8097019c53a800b172e00445f68a1704860cec34885e107e60fdc08d8018804b090c213401197f6004412d8647001a002c0128bff06be344c75483130cde2082012c011263a02e456c826d16564b3c07c4011801a019c53a8a1715b200445ff826f17f5004631f8a17001a2b6401280b90b9a3c5c91d8abd01862fec15182150f1208aa005c00d01f2002c5ff8ad900222fb45ab878b17f6285c2d980b88023000c0058bff0c8200342c4804b0df21b7c0088a1701420c5c88083d280972b6407c8b2b072200340088a170e6e012a008c01115b1002e006800b17da2d5c3228bfb142e2b6402f805b2435017e38480b880b708ec02f400b81f2002c50b805b15b1002e0338a75001a0184098823b0015018607c829f24fa2fea02fc067146229d202dcf5b17f5012e0338a74801b003429f804a805704f400c400d801a39a4025853d0055015e1fa8018801b017c00f805700c200345f6805b00ca044481a8a16801b016c03281111c56003402b8061009606645ff805b165607ac032811100be019c0a8806b172e0694043808b142e191c5fd82db067a03e414f8691278101ae2bf8ab5082a191429186c10b7a1062032c06700ae29d4030c7c70095017e02b80672486054402d8067071e015c7348d1f1769016e02b804b0b4a270c23e86c280af14f4025c0571f5a012a02bc00d00be39a456c8067248639a44e18eb101f1012e02d804b15ae003459489c103de37ec07c404b8096003402b805f9cd22caa02bc00d00ce012c552899f14820c9c71485370465012e02d80670096479c4c4404b80b6479c02f89c3133203e402589b32516015a025c391003e012c4c1405f9b1e03e202dc05f00b6254202fc067077226fc088809480b715147348be480af1514468404b801a38444cf400da27a39a400640419f5a2b5a006c00d00ce29d44e18ad9064e007c08c400d801a02e4012ca1715b203e42d98bfa8023019c77d8a74801b00345ff8a1715b2019c53a80111df62fb2008c23715b1003650b867100ce29d40068bed17f6116405c870915b10036121800b94622b62002c1f10b59000e00580050d32000c006846700ae0a243078176801b0044001c005004a01ec005800d0db21b4c34386af0d321ab46e88003017a183a012c00b001a1b643698687000a1b6c35786ad1ba233ac23386c700ea04842a881531a61002e0058467000900460b680048017002c1b580411cd2002c002800d0db61ab435886b3051e45d405789bb00220a240998024808339a40058005001a))) (q (ReplayFast.packedGroup 6 0x341a0a2c64309da4d6418b84e1048d04760c4800a80970f745f44047808e007c02540bf822214e40c7404b9d5a012c03388f90406347a025c11d008f05840a2804702f202fc1c883a900ce012c47c411d971a02fc0238179028a0e444c6811c84634c7407542299cd24ff2019ce6900650036734800c80d739a403540799cd201e203ace6900e900e67348038843339a410c42059cd20812113ce6904dd088e734826c822739a4089414d9cd205320b7ce6902dd038673480e080c739a403141979cd2065a077ce6901dd06d673481b482f739a40bd421b9cd2309210bce69263d08567348370841f39a4558420b9cd24aea101ce69180d07f67348e2e83e739a4a0541f19cd20d8a0f3ce691251077e7348ef283b739a44dd41d99cd2253a0eace69261107467348a96839f39a440a41c99cd21fea0e3ce69155d07067348b34837b39a45c941b79cd228220d7ce6914b906b67348b12835739a45d741a19cd22e6a0cece69135d064e73489de831b39a44c341819cd228ea0bece6914d105e67348b4a82db39a4507416b9cd228ba0b3ce691435059673489fe82c339a4515415d9cd228ca0adce69182905667348b5282af39a461f41559cd22ec20a9ce69160105467348c16829339a45ef41459cd22be20a1ce69158d050673489f4827b39a457e41399cd22b3a099ce69106104be7348a9c825339a44d341279cd2266a07bce6913c1031e73489ea817f39a461e40b99cd2264a023ce69008e304429d80c6808f39a4023800b017e276c57c80b9187a007c1058bd6818f39a457c80a311f20c9c05f80c704ad02fe7348047017230f452481291821011e73480c7008e019c09788f8808f39a457c80b9017e03dc02380a281ef02e408088f8817f39a405c80c70afa2f5c57c8bad017e080403388f901ee021c24c8d6107d24d5400640f79daa06fa05fce69018e2f5c57c80bf1d6e2e32063c01f017339a403388f9145602e40068243049502e673480c7033230e461e80f7071a38b405c40f7818e2c9c09340b988b202e2063ce69024e019c47c80c70df2030c1ee863f17ae03dc00590cb0325031e7348127187a30e422c8367017238b48d88a47071a162c7248019018e4b241748608824f39a403388f9024e04be603831515f1049e29c8e6913b62be403388f9064e049a094ce490b4d049e51a80be8243186c00c411d9cd22be461c8e11075628ac0f283650dba230a08cc127003103fe7348a2f1456194451940df9cd20c74019806701aa277406f85cd07f639a418e89dd0c9a173403380d5061e0c6c0858117022a038405f82011156486c8f586dd0c8a320206fce6900ce0c3c18e80d50066003468f8115017e037c2a1801881bf39a409392bb027903567348a9d039e10e2063ceeb01aa0d9c13a827f050e156c06f85eb0806104c43180c681bf39a4187823100ce0d9c18e80d5272205cc4ee8ffd263e1a9c91e8535017e4a2c49440d586ce0c74278864523a5032e29984150c8a22d421f904e81674b2400540af81be04ba046c09908fd01663288471228640fa023c57d0022192405080af01660164046804702b900166bb8004816315d400540a58626276204bc56d0015008e1f8801880230044367830f05ae46848ac40118d9a197c3668011051a0a3c1e483c3174a123426380b08023156c3658097016e0c3c01182fd0d9a0c3c2b483c7016e1b2c3678a49008e0b643508ee5019631cc24489490021008e365900d0da21b2c29a80a122463b943a38022812f1b4436582b7074a0ec40a283af05022ea404b80a10f1a0e648cd89d50f9e20940528671201a06bc25b879c814b0e641d293ab0966069a006c00d01aa04a405240d593a2046406a8bc9022e047206ac533001b30240948b3d18560354006901b0b4d035608c80d5024202fa06acaeb02320c9c06a8c2b2036169c60440d581aa274429c80fe8253046457583a5185604cc09481791bf504a60998aeb074a30ac0a1812882670e947268aeb144a30ac75889d082432744088811c82372e1c73740ff9c522f2206ac57d001a2cf40338a8915d639344eb40518722275a006c0670d9615f409c800d01aa014461540d58c821be403e405180a204e44c78c2301aa0da41008aeb15120c9c50f8c270ca242641c683c10f960c249978ff91ffa39dc1a7400d80a230240068aea80a303fc033805081ff15f436580a1015e192408d80a30166016407f83bb008e050208dc11b0402222c085812081ff2bac36580af077a0efc891829f01fe05c405989fd151102ce0518059016503fe36580af077e448c14f80a10c92011c833857d185603fc61387270a2615cc2348db3184501465448ba30236143457582010afa0c3c1bc83c124920e34407805102e2021c7cb8572823702fc544801f1792045408e40ff8df2046a06acaeb017e30240998507143e15f43658a89064e003429a8d71184642641c683670cba010406a814912da03fa0a4c0d30782447c8b484c882730e94052cb3d1492029209bc6a31e8a364a052cb3d00ce287c5448c23014a2baa094cb3d143e25fc1d480671512012e87a8a30801b2e8c615804b12d604cc09b85050a6a4edc09c800c8097287c0948a89064e28c40a48b3d1c9a012c1d4414982522a241b583150216169494f820109e201ec0b7414395d6052460483a502a2) (q (ReplayFast.packedGroup 6 0x4c9c01c40558df6081c18e9102808306bc088819c803704bc08880f6800f14dc2998006800300041a08112800f001c23084f10a0a0934006822300ce10e42c2801f040605aa00ac00d0b8e178484c8204800f0104661853500ce0054282827d2416018c00d8415080a218c00f923f0e0a01543e0915d017a001c25c830b1db60d7200dc27d2712108491d801b1551018e13e84170b3a02fc0494041802a010420b827d00c6167405fc5331801024e30986810b39010600a827d0a0a03042c38535002a018c2618a99003e14e424d84e509521c143e08041052e26c407e860f1d7612942ea8b9d030a0422031c0150c26131c331867f0cfa46ac670404b90ae011a00ac53701d614cc1f480670096093400a800d19660852025c06700c614dc09780eb07d2012c06080930019012e031853701d60fa4025800d00ce02fa025c0f707d2105402581552266057205fc12f0127007c659815c80c714dc2998063017e067c20a824d0096067c65483e904aa024c128816484ab067c65481ad04a3425c9cd4093818603ac35c913302521be49cd831d0c9a024c69286ea817f018c29b83e908c6103c00f80eb001a17140098067017e082c2f040bf80ce00342e280bf149a059412185e0817f00342e2831d0bc208ec1b3829c80c7118403383a50a6e14cc0cf8415049a030c0258251033a06bc0db80bf00c5094629b819f0a66093420d863f22f2142c07586b9008e482c929865902f21ba4127c58b012d09362078f9a842b007c10a424b862a04f20cfc0eb02420032077c049071a07ac5268059017203bc08981a50a660f140ed40ef8b0214fc29980b902fa076c28d88e5033e13f40b8800a809307ac526824b01de139c26b853f009214cc0ed813f0b7e3c7a077c05901dd05d606a81748497016412580ef822606bc06380b922660a9429981af02fa03bc2a98022849707ac52681e509ce139426b804904960bcc9d6424b8872035433c41eb80b2031c0f584391c22092409741eb825e07ac1d58249872206020f5c05903de06640068249022606bc05c81eb011e154c0c48498849307bc1248439049602e40f5853f011d092e02c8adb018d092627281ef83de0602123c105012d07be05c83b903de37ec097401988a2006211bc453003108c62258018845b113400c422b88920062111c6250031002e2b7800a843315c400541f58ae6002a0f1c481001507362cf800a8363168400541a98a2a002a0d3c57d001505e62bc800a82ef15dc00541058a1a002a07cd13d0445024e65488f680ab015404940e59f5a0862067cfad0185031622e8176808b019c02240c19f5a0f72053ca4901c9028e2a1818e8123479c05c4059814e10e40c080590c86011c0cb80eb0122002c07c812f014e10e400880590cb629341c882b7039e0ee46fd83a903ea07a40d84091825e029c21c8011149a0e4404883b90fd60732048c0590c9a029c21c80110c86007c0be84ff0146024406080b90e8206ba051c69f0b2a183c8eb81e3262d016605384390022293402c800d025e028c0058181008e0e4437590cd0d1a1bbc2ae93328147011c05384390022293402c800d025e06041c890cd0dd611a405140a780b200340978671020a011c06a80a701d6004c35c8e6d018a06a40f940a7825e19c406a8059001a011c8668469020a060406780a70cf1033e2aa80a38dde1a342c580a3070d029e1798047025e0164006867101aa49e40828179030206bc866846d053e0adc0e78395072208ac0d38a4d0daa4e6406780a70abd08ae1c6839107a629320bcc179003219c406a8059001a011c866846924f20a7c082857b04fa19e4179850d087a4a34398856d15de4efc59c40c58c9203120bcc12f00b200345a88046820b011c0978059020a0ee4005800d0ca2433423881af0c923d3c312853b0031041600591f7025d029e52483b9091e0164006801f03e6169c2c58af325f1027e6ee8f0880b301643658181025e027c0cc8577014e08b421c409f82f206bc04f817d00b21b2c0c08647025e0adc0e783b9020a02e475c8019046210e470a8a4d045603ac35c86551c5a195c33c8395034e033c5ea8d2726a908c60088e151499041604f805902f206bc1dc810502fa0ee491892f90a8611a47538018820b169c2d6858b03ca4be42348493092a0fa404381051489016600f800b030204bc0be84ff00b200440cc8a4d039a0ee202cc179035e002c02c8180845b2934967823080b310e4097804701aa2a4402c8381208905e60978179045a29345ab853f0172063c564818082f305e421c8047046e088c526423782f204bc1dc91f7001639ac1d286fd1b0505e65ab80b9025e00440cc8a4d077238540c04175842e011c11b8181008e04bc0ba8a4d042e11640bc417582ea0e443469098846f035495880ea846b0d9c94f8045031d08461c692a302f5046e193815d1d460e1c0b2838d2545018e0d781a1033a06b4031811a840749fc00641c581d207120d9c18d03de05920c4c3f3003105e693c800c82c3084400c4145835e090c0db40a382e215d203ec33b025d004600880a31e4e063c1b38044802313849ac8145062e1be432184db26364dc400886e514410046008807d0ad206cc4bc90dc828b0c5c37c864313224d6427684db0cc603340a280110ad21f3c21e82510a62119c35280030502) (ReplayFast.packedGroup 6 0x342758056815705040b2816702ba06cc6fd4027820a173401380bb080e078c1f3409d946204dc1a0409584520252049ce990325022e33a86790bb62aac24c407583b20c52035cc3301d5013e32386a503521af46dd404d8be617e474b824500410106353860f09a22bba01dc1f5248a002a013c105218d008e0338058803f08ec1218fd30019007601191328037024c0a440078b160862002c29f0211000629b8539000a001c20a840f031e000406a8459025602d2003c007031e000400280670a0a00741b380d5004e00ec295813b1126376c0af82831672156c00d812b13a6007c04e403b8002063c06a8533000a00ec9c880be8077161427840278002063c06a80050bde007e29980050c8a07ea00ec00106ce14d40028587019e14cc003801b240a04ac80c84f1009e27240a380cb016e3a5a00dc45902e5001e29a801f000e011c29980050836007400082b30036014c026818b0b0a191457f84b112b60d9c07584690636034c7bd815c8037001c29980051b8e13c2003d2f500090006002801f000214cc29c8007026a16e497a8074800f001400085331b8e14d497a84f08003001429a803b0a66371c0bf80050a6a14e401d85331b8e084c2dc800709e218fc3bb800114520caa003c5390a6a2722000c005007614e429982130a6a009c01480fb0002178c0e2818f000e2bd2000c539000a019c013803b005203ec2e680eb1b8e007c02384b9020e02ac29985b90426141429586dd0bde063c11d89730002121c6aa8041003612447bd403b80d604940458539007614cc002810b0a6a019c278818f247208ec1a080fc811701ac092803b000a14e40c78535003e19143998b4708d2011c299802901d63334725858b1ef603dc849815080d7001429a853900ce04ec061810b0a66007c29c818f00ce01ac07e400580ce14dc002800d0a72063c00f857f0172022c7838166811702e42c38539031e161404581af008240d205cc587003e161405c818d033a090c0a6408b811603bc24c414d81de109a07ec16f077101ae18a806a80eb16b407e8166800b007c28285330a6e14e40c7814d000a05e410180b9025e07b484990650b16025c2348074800b053429b8533000a05e600683b91df60b22002c537000a00340a685050a72063c11a927f02df04bc0c094391499056e08e84b8829b14dc00f814d000a14cc0b38539031e0844190823502c9053629b801f0a66059c29c820f0b5903be29a8188800b03bc299801f001a14d429c8223031e05340e4800502cd0536033801f015a141410140ef803e0034282816b01de007c0b5858702f216140c981ab01161254238804681df019c07741459df60032084c10901d5012602c80c7025e06640a2800d0092160c0c0804703a24a3c24b838908d2021200ac0c70dda1a3400a8046828b0e341248a4d063a174a09bc127022e04e2088c583028a04442d382c88223069c2c38067029a056c09b81a70b0605140a681110722169c0e0415b829a161c0a281a7027208cc0a48391022105362c48583034205142d341118dda1a2c088414580ce160c0d381450b1e1b7416481c107220ee412983a906ca28c415c8166828b069c2c3858902aa05240338137825e432c0c785430292008c8e44111a08e011a084c04702564ac207ec1c115b6056a077d27f0871039e94f818e81bb019c52640cd8a86015a064c105001606c40e680cc817f44f4095836702e6409403380bf00b2032450e825b09b1032600682250026092a05fc18f025605cc03380e71ffa14d405ec2172516079a05ac36701d6019c0b9902509e2016c02a80bc810b05c410c406f8a7a02d4042806f00ce02fc06440d586ce0112064c6fb00920e341e381e501dd02fe29e80b500ce02a40c7805506ce011405f812b02e631bc79c40bf80ce01541a083150282116410240b580de0642054c53d0df60f4c1c6806700b2004402a8315067a054c01c868d0dd502161b3806f010a16dc1e0408580de14f40c78045015202d404293bf05e902d629e818f008a162c05a40a9841a02a205ac38d00ce015405a80ad82ea031a054c06f0fa614f40c78045015a02fc3e7806700b202a408980d51e0502fe29e806f015a0e342c58055016b0c547968152815b1f4c03380550df6350c1e081e5015a0c540a0814322c6049a056c0b902260692041c23b00ce34741f491eb001a0fdc0a2406f815a14cc29e806f031e0c3c18e806700aa1164060804702ea003418a824302721fa40a1406f815a0c3c18e853d031e015437d8581017e03240ff85330a76037414282910106348c05a823901be003430785d5241a133c037805703cd037618e818f0472037c4e986c71e71036602b800c80c7035407f824300c502fe1848880815b14f4033818f015a02fc187831d05e6015409580c102ea0c5433c813c818305b40638eb7028102fe075831d00ce01542a3805b017b092c21c40ad8a6602b205bc231203d02b618e853d025605cc07580ad016e03ac18e8055062a04f48d88152816f162c18e82f300ce14f402a8677029a04fc7a440ad863a0bcc29e8067025e494421c40558a7a0152049c12f022e03da02ac0550a66019c29f81da80ab042c6808a490b06081c02a81b901260364256853d01ba0d9c0b7409382e202b438680b703ba0e7c3d4813705520e6a031c04701fe)))) (q (q (ReplayFast.packedGroup 6 0x4c00384fb03fa092a003c013000e019c05a40078016004c00a801f000e004c03381ea800f011c00380250ca2005a012ce9902a5005e08b8341004a0e440998e291b0204349e68db10d22010c31b83cf1342005c3a6876d1b421a346b381830dd10096375868d1c51001e02380f7024e03840ce83911d4630348fd86ef02e201842348006802b005400fc1490272019c11980131ee23ac40be4015808e004c00a8651003e04cc0938067030238a409b8e211b0204341948db100860fb40e586790ed6075a00fc013002a007c0948e9901b9007e0238651072215548fd8a910dde1a34234858b266605c40584015808e056407b81532856057474c80228027002c00a801f002605240aa815302b200940ae804705ee19e4033812f00c6089c006402582a6019c0978eb71462063c11d802b05e6011c012800d0c8e4c7403582d68057054c033812f062a042c518823b1d6e063c0ac8111075a07940df81b9013605c4023922d023a00940068a2d279d00962ec926f045e115c111401380ce011c015801f0222004c0d780510285004e01c802d001a0054328802507ee1fa433a823b0446004c22b818f236a01640604039805604440be813903aa275a016c0150056009400f8111005a06bc0a181b7181a3a8c0b88647009e00ec73c81f4805b1944088802d072247ec3758a910dde11a4346858b010a4cca016c14104b600b2015c025003e00540b281ad038e019c5268a310476011c328802b005b191c32893cf0bde486c01683e9192a4824055402b949a28c40ca808b00190096012801f035a005408881c7008e194415190450c7218ec459869108d2162c042838a804b011c9258014803f019c012801f0202016200fc04700ce009400a800b00560a8c0ba8039007e056400f9038807f09f4005803f0b86171c006920519aa023201fc025002a194485c4039808e1c24075402b808e002c07f8015004a05740b28067018e30340bd8111020a47ec234824f0ddd00960338139038e002c00a8111030200940a08039005600fc006820524ae01e40ef853b059100fe32285cd243621140cd8aa910c609f49028cd501d900ae01c81c702a603ac4e590a7001a0e3492b864501d6016c35f8b39081900960a9801516ae003401280eb002619545a1823b2232419a012cb57001a060409c815300160054088802500f20b24023811f09be077a012c0a10302071c088823b02624d2c75f810b1b5209f41ae401b805605f200ac00b02ae002c27d800b00e20444028813c8017019c03a80bb0016006c02c80c7025e06041dc839103de05f40e78dfb239e50e406d81e9031e150c061800d002a147c7188591007e08fc03f401b801602ec03a8067004a012402f8095062a06d400d8e15019d017e05d8049004a01d41938a3100ca052402f816c80cb46d40c785431462030c0068241062a043c01f83272392146493a850102ba072408d81cb1bf61d2c68c4049804a01d402481390282347408591c90a32056c3499275001a18fc30480c2809301d405f8138804b002c03a8067004a012405f8111236a0b240c7809100f1012603380bb00ea00948da818f064e0124032807d012308ec05294150186067c78d800c809302dc05d4025809202ea005c0bb00ce002c0be802502da012605c8138804b002c033817d0332003403a8024801702ec03a8067001604bc0c08391009213940d7404980b204bc0cc80490b160052005c199001a01d4048800b1b020c5451880f70216045411d8243031e05747dc87c91ecd002e05d80910b4a01d43388391019246d475181710016045c06780a6801714746f384fd0d1605dc949800a8193066400685a50ce2065418a8a31022a090c053cdfb239e3a8c06d81c305fe1dd40fc409180ea032405380910281029e0cc800d008e171c2f091b50476063c0538553282902460cc8090819301d405fcd81024d02ee0e38067149a08cc03a91b5031e02ec0068a310476090c0b280a5282a067c78d40bb80ce293403a8233236a063c6c081290a86030a055c58b01650246012800c80eb019c0488a4d038e01d404880ab02ca08cc05d80bf035902ae0488067149a0fa40e380ab146102d6526823302523a640e3409187d2019c048813902fa02e405a816c817301940a440b58272051431f80e50bdd024604880b50172019c09781810a86063ca1c84eb077102e602b80c3001902d604880b50c8602ec05c80bf87d20fdc754800c81772d5c27080d88173055411e8142816b019c04880b5017202fc05d819908f102ee006847901762e040c740bf9462050205cc067012202d41f4823b2472003402b82430a76059a05ac3e92516063c05a8141146208ec91c80cd001902d608883e900f202ae11d82432472003203cd28b031e0cec192868d00f20dac1ab8359071a4c1c13c919f1db60322048c0b50172032c1f480bf00ce024405580d300ae003491c823b1cfe045c06740d380ce02fc048928b0145033e07b8127013a0c9c02f40cb8172066400683f700ae019c05d81db1a3e13840d740bf80ce0ee411484d2817706642a980d88173019c0a48f7102fa3ac409c40b580ce016405a814902723ac47b840b580ce016432180b5016e04dc093834b068102de0338059062a019c02c8643016d02d603380590c8602d418a80b7847a006a05ac2c90332) (q (ReplayFast.packedGroup 5 0x3c72005c12d0009001e119818708f500160008067000e001433880ad0046001e003800b002605040028139008e0c3c07c800d02a6004493e823b053e0b5439880871ac2050a005c00b0023004c09c80111c42049a005c01300160b2409c8011024e00540a19427003a07b4051401580260ce4102823b056e1034322921b002d002e00380a90672001c02a8013000a19c419e8341064a054c0a0820500de116491e838d0015004e1938013067a004400380550451004e00883390026076c18a401380360014009816d0ce20054003401b802600140088671000e3a640c680159462090c2a1801b0019004e0038379002600542a1800d000a19c408c8223006619d200ac293000d004e2d280050ce2004a008c0070022292400a82c902a6007c5ea809b23ee169c0d381050b16025c05989bd013d007e00880150272054c0038a4905920c3c006801f028600940c78379040234ec2d3858b1e86163c2348246804b003400a8139003e0dcc0a1401f8022005409c8007061e419c11d801f250a063a00fc30f0c9202841bc820121fa0f0200ac01102023acc00f8011000e00541878195004a0de4100807b24922792012c00d000a19c400383a5031e3adc5188033011606f200fc011000a19c40038a4909e10056003800501f2011a008c011000a19c400380150037116400bc0050ce203ac095821b00b62b0a00ac339000a19c40088015047610340238017031e030405e8227021204e408a8082802f005411d8005000e0de403d829d05e6037c33c40158a86006a008c011002a005c00dc18f250a28c409c4017800a00345a180eb0876001a00ac005001a088c45d4011801a090c0a0800502da3adc0c78543023100160038367002a0014008823b013900160038005008a039a008c067000e00140088217002a470400f801702fa031c11d801b001a0b1431f8f170b9a030c0898d9303360fa48e48026802f005c00fc0eb000a019c0038011008e085c0cb92b0802f019c002801504764e4400684e103e6012a00ac005000e01140c78e0b002a00140038011253e019c006817d02da3dc409c8221008d00560028007008a063c4198e0b001a015c78d937f033d001627d813d01a2024c09e8005002a040427d4015802a003409e80670872082c5184015800a055c09e8b5700ce10e43228a310476486c0758015008d004e2a184f0800b06ac0688047000a00343f4801300ce082a009c0670356011c0688005001a1fa411d81f1000e10e48da80a9031e1ff42784005808e001c0098a1d263a0012009c157002a004c075401582d622bc151813c80271164003400b81d604ac85340078016) (ReplayFast.packedGroup 4 0x9c006805b1e6e2384490401380360f8c66640118012130c0088e67003614bc004802d00ce2d2400e8445079600447468e471d2638dc021805d03a603cc0a7873d03ee087410f8021234239ea008c02d0189002600a8009003633340008067005a3abc01484c3085201a44f6804709e2153427c8f15091e33dc071808f01ea11fc0088a310476006401180548013016401f8031006e00d40178009005a006c000806709e2004c2548b771dda49dc2d5879e802701a400d801280b3006c02c822d00be00cc167405f80360164019822d007e13c4030806d0e2a446c02f8f6a80c301a477180d70952058202fc069005a006c0008067281238fc0a581611e3a03c49a040599ed200cc7d880d7020500ce01682a7006501567818b5d0741009e01380670e72014478e400d80ce0004016800c8027405c80a822d1d19001e009800680a3004c241404f80260222002c1a30009012e00987d48093004c104404780260b4a022c0131bad00fe84580048077004c469403996ea0012019c013229100b62a280048057004c1d140278026084a012c6c90009008e05780570d51007e29e8004803b11140008eae80371504002401786da0012006c013072e003200acfad0009004e89e8004802300444b4812112dd00461118b8e801b019c10984af027e))) (q (ReplayFast.packedGroup 3 0xfc0064003804a173400286d50d9a179c1418003080e002a007c27d00ee32142524009803600b400781230012004471b803f005a006c009852f116a391c7498e9100ba03cc0e9814f096e445c4f680471d0601cc72c40138012004471b803f003600cc2788e59091e004c74684a91c4e343c72340138012006c747822b1d290046016801b001e08ec027800100ce3abc70480530132144446e8943002614c40f0802a801f00fc004802d0036019c00880151d1e009474a86d7045600cc278804d1d1a396402884a9001e02040dd4015805a006c8ba800100ce009436b80151be6011200ac03f005a006c0008067027e) (q (ReplayFast.packedGroup 2 0xb8c8208ebb008219aa000c009000600040b18169007209f482092d725d2012c75d40018002006c8ba8025161e0112001c01b001200fc00186c701d2012427c84c700020014003800f0075001e0338f1d005a1f8a002c009007e03a427c8001000a131c0348223001600f42d6800f000d002e02b8236800b) (ReplayFast.packedGroup 0 0xb801f0002002401f827d2866)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38737 : (runProg 6 (evenMask 217) (s38737,get4 s38737 0) p38737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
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
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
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
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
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
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h54 h58 h61 h64 h69 h75 h84 h91 h93 h94 h104 h107 h108 h116 h117 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38737 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4251 u127 127),(R Z7689 u28 28),(R u1 Z4 1)⟩,⟨Z796,(R Z5246 u127 127),Z796,Z796⟩,⟨Z1740,(R Z5836 u127 127),Z1740,Z1740⟩,⟨(R Z2635 u179 179),Z6644,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4582,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),Z5401,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,Z6028,Z1902,Z1902⟩,⟨(R u104 Z2914 104),Z6828,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4813 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1206 u23 23),(R (R Z5586 u93 93) u127 127),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u57 Z2091 57),(R (R Z6228 u75 75) u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3318,(R (R Z6999 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z623,Z4927,Z623,Z623⟩,⟨Z1461,Z5699,Z1461,Z1461⟩,⟨(R u126 Z2388 126),Z6428,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3613,Z7301,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4374 u93 93),(R (R Z7757 u28 28) u116 116),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z5303 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,(R Z5857 u117 117),Z1761,Z1761⟩,⟨Z2674,Z6715,Z2674,Z2674⟩⟩,⟨⟨Z293,Z4666,Z293,Z293⟩,⟨Z1030,(R Z5510 u93 93),Z1030,Z1030⟩,⟨(R u104 Z1954 104),(R Z6064 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2959 121),Z6862,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z470,Z4832,Z470,Z470⟩,⟨Z1228,Z5625,Z1228,Z1228⟩,⟨(R u108 Z2164 108),(R Z6286 u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3372,Z7074,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4985,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1585 91),Z5740,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u107 Z2440 107),(R Z6488 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3765,(R Z7413 u28 28),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4443,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z873,Z5344,Z873,Z873⟩,⟨(R u107 Z1805 107),Z5954,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2812 126),(R Z6746 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4719 u117 117) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5531 u93 93) u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6120,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6892,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z490,Z4857,Z490,Z490⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5643 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6338,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3427,Z7155,Z3427,Z3427⟩⟩,⟨⟨Z705,Z5033,Z705,Z705⟩,⟨(R Z1653 u94 94),(R Z5773 u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u104 Z2500 104),(R Z6536 u28 28),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3974,Z7465,Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4507,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z906 84),Z5375,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5986,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2857,Z6787,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z363 71),Z4774,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R (R Z5568 u93 93) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2068 104),(R Z6180 u75 75),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3228,Z6935,Z3228,Z3228⟩⟩,⟨⟨Z586,Z4887,Z586,Z586⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z5671 u127 127),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6376,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3503,(R Z7220 u75 75),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z751 71),(R Z5056 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),Z5817,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6592,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4074,(R Z7589 u28 28),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4274,(R Z7696 u28 28),(R u1 Z10 1)⟩,⟨Z801,Z5266,Z801,Z801⟩,⟨Z1746,Z5841,Z1746,Z1746⟩,⟨Z2655,Z6652,Z2655,Z2655⟩⟩,⟨⟨Z262,Z4630,Z262,Z262⟩,⟨(R u84 Z1004 84),Z5406,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6036 u75 75),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u57 Z2939 57),Z6833,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4818 u93 93),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u84 Z1213 84),(R Z5594 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2117 121),Z6240,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3322,(R Z7014 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z632,Z4944,Z632,Z632⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5703 u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2394 126),Z6446,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3642,(R Z7333 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4399 u93 93),Z7800,(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R Z5307 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5861 u127 127),Z1765,Z1765⟩,⟨Z2683,Z6723,Z2683,Z2683⟩⟩,⟨⟨(R Z297 u69 69),(R Z4679 u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1047 u23 23),(R Z5515 u93 93),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u104 Z1963 104),Z6076,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2963 121),Z6868,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z478,(R Z4837 u127 127),Z478,Z478⟩,⟨(R u57 Z1244 57),Z5629,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2177 108),Z6298,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3382,Z7089,Z3382,Z3382⟩⟩,⟨⟨Z680,(R Z4990 u127 127),Z680,Z680⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5745,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z6500,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3821,(R Z7432 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4459,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z888 u20 20),Z5349,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1821,(R Z5962 u75 75),Z1821,Z1821⟩,⟨(R u126 Z2818 126),(R Z6756 u75 75),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4735,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,(R (R Z5541 u93 93) u127 127),Z1105,Z1105⟩,⟨(R u71 Z2016 71),(R Z6130 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3119 u116 116) u123 123),Z6898,(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨(R Z515 u43 43),Z4863,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1337 u94 94),(R Z5647 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 Z2280 108),Z6346,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3443,(R Z7172 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z714 7),Z5039,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1658 u94 94),Z5777,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2518 57),(R Z6546 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4010,(R Z7477 u116 116),Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z141,Z4530,Z141,Z141⟩,⟨Z910,Z5380,Z910,Z910⟩,⟨Z1871,Z5994,Z1871,Z1871⟩,⟨(R Z2874 u117 117),Z6798,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4786,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1169 71),(R (R Z5573 u93 93) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2072 104),(R Z6192 u75 75),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z6943,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u108 Z590 108),Z4891,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u91 Z1426 91),Z5685,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2336,(R Z6394 u116 116),Z2336,Z2336⟩,⟨Z3519,(R (R Z7250 u28 28) u75 75),Z3519,Z3519⟩⟩,⟨⟨Z768,Z5202,Z768,Z768⟩,⟨Z1712,Z5823,Z1712,Z1712⟩,⟨(R Z2608 u116 116),Z6602,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4102,(R (R Z7595 u28 28) u116 116),Z4102,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4291,(R (R Z7739 u28 28) u116 116),(R u1 Z15 1)⟩,⟨Z806,Z5285,Z806,Z806⟩,⟨Z1753,(R Z5848 u117 117),Z1753,Z1753⟩,⟨(R (R Z2663 u116 116) u123 123),Z6672,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨Z270,Z4639,Z270,Z270⟩,⟨(R u84 Z1013 84),Z5410,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1931,Z6046,Z1931,Z1931⟩,⟨(R u57 Z2946 57),(R Z6842 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z452,(R (R Z4822 u93 93) u117 117),Z452,Z452⟩,⟨(R u84 Z1220 84),Z5602,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6256 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3326,Z7026,Z3326,Z3326⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z4949,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1557,(R Z5707 u127 127),Z1557,Z1557⟩,⟨Z2409,(R Z6454 u28 28),Z2409,Z2409⟩,⟨Z3649,(R Z7356 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4413 u93 93),(R Z7817 u116 116),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R Z5311 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R (R Z5865 u117 117) u127 127),Z1788,Z1788⟩,⟨(R Z2692 u20 20),(R Z6729 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4691 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z5520 u93 93) u127 127),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨Z1975,(R Z6094 u116 116),Z1975,Z1975⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6884 u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z482,Z4843,Z482,Z482⟩,⟨(R u121 Z1270 121),Z5633,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),(R Z6310 u28 28),(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨Z3388,Z7121,Z3388,Z3388⟩⟩,⟨⟨Z691,(R Z5011 u127 127),Z691,Z691⟩,⟨Z1638,(R Z5752 u127 127),Z1638,Z1638⟩,⟨(R u108 (R u104 Z2485 104) 108),Z6508,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3850,(R Z7446 u28 28),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4470,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z895,Z5356,Z895,Z895⟩,⟨(R (R (R Z1839 u40 40) u44 44) u164 164),Z5970,(R (R (R Z1839 u40 40) u44 44) u164 164),(R (R (R Z1839 u40 40) u44 44) u164 164)⟩,⟨Z2827,(R Z6769 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z335 7),Z4743,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1118,(R Z5560 u93 93),Z1118,Z1118⟩,⟨(R u71 Z2022 71),Z6144,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3198 126),(R (R Z6907 u28 28) u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z546,Z4876,Z546,Z546⟩,⟨(R u91 Z1372 91),(R Z5651 u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u108 Z2284 108),Z6356,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3469,(R Z7191 u75 75),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z722 7),Z5045,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z5781,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4031,(R Z7512 u28 28),Z4031,Z4031⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4551 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z940 u20 20) u23 23),Z5392,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1879,Z6002,Z1879,Z1879⟩,⟨Z2878,(R Z6808 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z387,Z4791,Z387,Z387⟩,⟨(R u71 Z1175 71),(R Z5578 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2077 104),(R Z6202 u75 75),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u126 Z3301 126),(R Z6961 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z599,Z4896,Z599,Z599⟩,⟨(R u84 Z1431 84),Z5691,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2345,Z6408,Z2345,Z2345⟩,⟨Z3546,(R Z7269 u75 75),Z3546,Z3546⟩⟩,⟨⟨Z776,(R Z5227 u93 93),Z776,Z776⟩,⟨Z1723,(R Z5828 u117 117),Z1723,Z1723⟩,⟨Z2613,Z6618,Z2613,Z2613⟩,⟨Z4191,(R Z7616 u116 116),Z4191,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4307,(R Z7747 u28 28),(R u65 Z19 65)⟩,⟨Z810,(R Z5291 u127 127),Z810,Z810⟩,⟨Z1757,(R Z5853 u117 117),Z1757,Z1757⟩,⟨Z2668,(R Z6710 u116 116),Z2668,Z2668⟩⟩,⟨⟨Z288,Z4654,Z288,Z288⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5414 u117 117) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6056,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2951 121),Z6856,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z461,Z4826,Z461,Z461⟩,⟨Z1224,Z5612,Z1224,Z1224⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6266,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3353,(R (R Z7051 u75 75) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z654,(R Z4971 u93 93),Z654,Z654⟩,⟨(R Z1577 u23 23),(R Z5731 u127 127),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u107 Z2428 107),Z6468,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3666,(R Z7401 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4419 u93 93) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R (R Z5336 u93 93) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,(R Z5869 u117 117),Z1794,Z1794⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6740,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z319 71),Z4703,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,(R Z5526 u93 93),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z6108,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),Z6888,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z486,Z4847,Z486,Z486⟩,⟨Z1288,(R Z5639 u117 117),Z1288,Z1288⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6320,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3415,(R Z7136 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z701 u94 94),Z5018,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1649,Z5769,Z1649,Z1649⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6526 u116 116),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3895,(R Z7452 u28 28),Z3895,Z3895⟩⟩⟩,⟨⟨⟨Z88,Z4494,Z88,Z88⟩,⟨(R u84 Z902 84),(R Z5362 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1848,Z5978,Z1848,Z1848⟩,⟨Z2836,(R Z6783 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z340 7),Z4749,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1126 u94 94),(R Z5564 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2059 104),(R Z6164 u116 116),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u126 Z3204 126),Z6923,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z557,(R Z4882 u127 127),Z557,Z557⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z5664,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨Z2295,(R Z6364 u28 28),Z2295,Z2295⟩,⟨Z3489,(R Z7199 u75 75),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z739 71),(R Z5050 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R (R Z5785 u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6570,Z2560,Z2560⟩,⟨Z4055,Z7549,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4570,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5397,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1894,Z6020,Z1894,Z1894⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z6816 u116 116),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4795 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1198,(R (R Z5582 u93 93) u117 117),Z1198,Z1198⟩,⟨(R u104 Z2081 104),(R Z6212 u75 75),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u126 Z3305 126),(R Z6982 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z615,(R (R Z4900 u117 117) u127 127),Z615,Z615⟩,⟨(R u84 Z1437 84),Z5695,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2380 126),Z6418,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3606,(R (R Z7276 u75 75) u116 116),Z3606,Z3606⟩⟩,⟨⟨Z780,Z5237,Z780,Z780⟩,⟨Z1732,(R Z5832 u117 117),Z1732,Z1732⟩,⟨Z2623,Z6626,Z2623,Z2623⟩,⟨(R Z4239 u117 117),(R Z7649 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4259 u93 93),(R Z7690 u28 28),(R u1 Z5 1)⟩,⟨Z797,Z5253,Z797,Z797⟩,⟨Z1741,(R Z5837 u127 127),Z1741,Z1741⟩,⟨(R Z2636 u179 179),(R Z6646 u116 116),(R Z2636 u179 179),(R Z2636 u179 179)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4587 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),(R Z5402 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1908,Z6030,Z1908,Z1908⟩,⟨(R u104 Z2920 104),(R Z6829 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4814 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1207 u20 20) u23 23),Z5588,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u57 Z2093 57),(R Z6230 u75 75),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3319,(R Z7000 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z625,Z4929,Z625,Z625⟩,⟨Z1464,Z5700,Z1464,Z1464⟩,⟨(R u126 Z2390 126),Z6440,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3632,Z7304,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4383 u93 93),(R Z7758 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z825 1),Z5304,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1762,(R Z5858 u117 117),Z1762,Z1762⟩,⟨Z2677,Z6716,Z2677,Z2677⟩⟩,⟨⟨(R Z294 u69 69),(R Z4671 u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1032,(R Z5511 u93 93),Z1032,Z1032⟩,⟨Z1957,Z6068,Z1957,Z1957⟩,⟨(R u121 Z2960 121),Z6863,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z472,Z4833,Z472,Z472⟩,⟨Z1232,Z5626,Z1232,Z1232⟩,⟨(R u108 Z2166 108),(R Z6288 u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3373,Z7075,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4986,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5741,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),Z6492,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3795,Z7415,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4447,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z882,Z5345,Z882,Z882⟩,⟨(R u107 Z1808 107),Z5956,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2813 126),(R Z6749 u75 75),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4726 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5534 u93 93),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6124,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),Z6893,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z491,Z4860,Z491,Z491⟩,⟨Z1322,Z5644,Z1322,Z1322⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6340,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3428,(R Z7156 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z707 7),Z5034,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1654 u94 94),Z5774,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2507,(R Z6538 u28 28),Z2507,Z2507⟩,⟨Z3986,(R Z7466 u116 116),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4510 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z5376,Z907,Z907⟩,⟨(R u104 Z1857 104),Z5988,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2858,(R Z6791 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4776,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1163 71),(R Z5569 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2069 104),(R Z6182 u75 75),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3229,(R Z6936 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u108 Z587 108),(R Z4888 u127 127),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u91 Z1423 91),Z5680,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6380,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3505,(R (R Z7225 u75 75) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z754 u75 75),Z5196,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u65 Z1701 65),Z5820,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2592,(R Z6594 u116 116),Z2592,Z2592⟩,⟨Z4082,(R Z7590 u28 28),Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4275,(R Z7710 u116 116),(R u1 Z12 1)⟩,⟨Z803,Z5270,Z803,Z803⟩,⟨Z1749,(R Z5842 u127 127),Z1749,Z1749⟩,⟨Z2658,Z6664,Z2658,Z2658⟩⟩,⟨⟨Z267,Z4631,Z267,Z267⟩,⟨(R u84 Z1007 84),(R Z5407 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6040,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z2940 57),(R Z6837 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,(R Z4819 u93 93),Z440,Z440⟩,⟨(R u84 Z1215 84),Z5596,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2119 121),Z6244,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3323,Z7016,Z3323,Z3323⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z4945,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5704 u117 117) u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2401,Z6448,Z2401,Z2401⟩,⟨Z3644,Z7337,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4406 u93 93) u117 117),(R Z7801 u116 116),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z5308 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1768,(R Z5862 u127 127),Z1768,Z1768⟩,⟨(R Z2688 u20 20),Z6724,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R Z298 u69 69),Z4683,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1049 u23 23),(R (R Z5517 u93 93) u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u104 Z1965 104),Z6080,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z6872 u116 116),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨Z479,Z4839,Z479,Z479⟩,⟨(R u57 Z1245 57),Z5630,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2187,Z6300,Z2187,Z2187⟩,⟨Z3384,(R Z7097 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z683,Z5000,Z683,Z683⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5746 u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6502,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3823,Z7433,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4462,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z891 84),Z5350,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1822,(R Z5964 u75 75),Z1822,Z1822⟩,⟨(R Z2821 u117 117),(R Z6757 u75 75),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4737 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1108,(R Z5543 u93 93),Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R Z6132 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6899 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4865,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1338,(R Z5648 u117 117),Z1338,Z1338⟩,⟨(R u108 Z2281 108),Z6348,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3445,(R Z7173 u75 75),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),Z5040,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5778 u127 127),Z1659,Z1659⟩,⟨Z2530,(R Z6548 u28 28),Z2530,Z2530⟩,⟨Z4022,(R Z7491 u28 28),Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z159,Z4531,Z159,Z159⟩,⟨Z915,(R Z5381 u127 127),Z915,Z915⟩,⟨Z1873,Z5996,Z1873,Z1873⟩,⟨(R (R Z2875 u117 117) u127 127),Z6799,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4787,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R Z5575 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2073 104),(R (R Z6194 u28 28) u75 75),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z6944 u116 116),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u108 Z591 108),Z4892,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u91 (R u84 Z1428 84) 91),(R Z5686 u127 127),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨Z2339,(R Z6396 u116 116),Z2339,Z2339⟩,⟨Z3521,(R (R (R Z7255 u28 28) u75 75) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z770,Z5206,Z770,Z770⟩,⟨Z1713,Z5825,Z1713,Z1713⟩,⟨(R Z2610 u116 116),Z6604,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4103,(R Z7596 u28 28),Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4299 u117 117),(R Z7740 u28 28),(R u1 Z16 1)⟩,⟨Z807,Z5287,Z807,Z807⟩,⟨Z1754,(R (R Z5849 u117 117) u127 127),Z1754,Z1754⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z6702 u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨Z272,(R Z4646 u127 127),Z272,Z272⟩,⟨(R u84 Z1017 84),(R Z5411 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6048,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2947 57),(R Z6845 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z453,(R Z4823 u93 93),Z453,Z453⟩,⟨(R u84 Z1221 84),Z5606,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2126 121),Z6260,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3328,(R Z7040 u75 75),Z3328,Z3328⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4950,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1563,Z5715,Z1563,Z1563⟩,⟨Z2411,(R Z6456 u28 28),Z2411,Z2411⟩,⟨Z3651,(R (R Z7360 u28 28) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4414 u93 93),(R Z7821 u116 116),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),(R Z5312 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1789 u43 43),Z5866,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2735,Z6732,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z308 7),(R Z4695 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5522 u93 93),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z1977,(R Z6096 u116 116),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6885,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z483,Z4844,Z483,Z483⟩,⟨(R u121 Z1271 121),Z5635,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6312 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3390,Z7122,Z3390,Z3390⟩⟩,⟨⟨Z693,Z5013,Z693,Z693⟩,⟨Z1639,Z5762,Z1639,Z1639⟩,⟨(R u108 Z2487 108),Z6512,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3854,(R Z7447 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4485,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,Z5358,Z897,Z897⟩,⟨(R (R (R Z1844 u40 40) u44 44) u164 164),Z5972,(R (R (R Z1844 u40 40) u44 44) u164 164),(R (R (R Z1844 u40 40) u44 44) u164 164)⟩,⟨Z2828,Z6780,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z336 7),Z4745,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,(R Z5561 u93 93),Z1121,Z1121⟩,⟨(R u71 Z2023 71),Z6148,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3200 126),(R Z6910 u75 75),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z547,Z4877,Z547,Z547⟩,⟨(R u91 Z1378 91),(R Z5652 u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2286 108),Z6358,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3470,(R (R Z7192 u28 28) u75 75),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z723 7),(R Z5046 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1677 1),(R Z5782 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2547 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4038,(R Z7520 u116 116),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4562,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R (R Z942 u20 20) u23 23) u27 27),Z5394,(R (R (R Z942 u20 20) u23 23) u27 27),(R (R (R Z942 u20 20) u23 23) u27 27)⟩,⟨Z1885,Z6004,Z1885,Z1885⟩,⟨Z2885,Z6810,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z389 1),Z4792,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R Z5579 u93 93),Z1182,Z1182⟩,⟨(R u104 Z2078 104),(R Z6204 u75 75),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 Z3302 126),Z6964,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z605,(R Z4897 u127 127),Z605,Z605⟩,⟨Z1432,(R Z5692 u127 127),Z1432,Z1432⟩,⟨Z2346,(R Z6410 u28 28),Z2346,Z2346⟩,⟨Z3547,(R (R Z7270 u75 75) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z777,(R (R Z5231 u93 93) u117 117),Z777,Z777⟩,⟨Z1724,Z5829,Z1724,Z1724⟩,⟨Z2619,Z6620,Z2619,Z2619⟩,⟨(R Z4199 u93 93),(R Z7633 u28 28),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4310 u127 127),(R Z7751 u28 28),(R u65 Z21 65)⟩,⟨Z811,Z5296,Z811,Z811⟩,⟨Z1758,Z5854,Z1758,Z1758⟩,⟨Z2669,(R Z6712 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z290,Z4655,Z290,Z290⟩,⟨(R (R u84 Z1021 84) u116 116),Z5415,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z1951 104),Z6058,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2952 121),Z6857,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z462,Z4827,Z462,Z462⟩,⟨(R u84 Z1225 84),Z5614,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6268,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3355,Z7069,Z3355,Z3355⟩⟩,⟨⟨Z657,(R Z4977 u93 93),Z657,Z657⟩,⟨(R (R Z1578 u23 23) u27 27),Z5736,(R (R Z1578 u23 23) u27 27),(R (R Z1578 u23 23) u27 27)⟩,⟨Z2429,Z6472,Z2429,Z2429⟩,⟨Z3753,Z7404,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4422,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R Z5338 u93 93),Z864,Z864⟩,⟨Z1797,(R (R Z5870 u117 117) u127 127),Z1797,Z1797⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6741,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4705 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,(R (R Z5528 u93 93) u117 117),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6112,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3043 u27 27) u43 43),Z6889,(R (R Z3043 u27 27) u43 43),(R (R Z3043 u27 27) u43 43)⟩⟩,⟨⟨Z487,(R Z4848 u127 127),Z487,Z487⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5640,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6322,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3422,Z7145,Z3422,Z3422⟩⟩,⟨⟨(R Z702 u94 94),Z5019,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1650,(R Z5770 u117 117),Z1650,Z1650⟩,⟨(R u104 Z2495 104),(R Z6528 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3931,Z7455,Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4498 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),Z5366,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5980,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2839,Z6784,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z342 7),(R Z4750 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1127 u94 94),(R (R Z5565 u93 93) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z2062 104),Z6168,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u126 Z3205 126),Z6925,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z583,Z4883,Z583,Z583⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),Z5667,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨Z2306,Z6368,Z2306,Z2306⟩,⟨Z3498,(R (R Z7200 u75 75) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z740 71),(R Z5052 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),Z5786,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z6572,Z2576,Z2576⟩,⟨Z4058,(R Z7568 u28 28),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4571,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z950 84),Z5398,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1895,(R Z6022 u116 116),Z1895,Z1895⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z6819 u28 28),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z398 1),Z4796,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1202,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1202,Z1202⟩,⟨(R u104 Z2082 104),(R Z6222 u75 75),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u126 Z3306 126),(R Z6990 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z618,Z4901,Z618,Z618⟩,⟨(R u84 Z1438 84),Z5696,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2382 126),Z6420,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3609,(R (R Z7290 u75 75) u116 116),Z3609,Z3609⟩⟩,⟨⟨Z787,Z5239,Z787,Z787⟩,⟨Z1734,(R Z5833 u117 117),Z1734,Z1734⟩,⟨Z2629,Z6628,Z2629,Z2629⟩,⟨Z4245,(R (R Z7650 u28 28) u116 116),Z4245,Z4245⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4263,(R Z7691 u28 28),(R u1 Z6 1)⟩,⟨Z798,Z5256,Z798,Z798⟩,⟨Z1743,Z5838,Z1743,Z1743⟩,⟨(R Z2638 u179 179),(R Z6648 u116 116),(R Z2638 u179 179),(R Z2638 u179 179)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4623,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1001 84),Z5403,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1919 u69 69),Z6032,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u104 Z2924 104),Z6831,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4815 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1209 84),Z5592,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6232 u75 75),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3320,Z7003,Z3320,Z3320⟩⟩,⟨⟨Z626,Z4934,Z626,Z626⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5701 u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2391 126),(R Z6442 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3633,(R Z7310 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4390 u93 93),(R (R Z7768 u28 28) u116 116),(R u65 Z27 65)⟩,⟨(R u1 Z828 1),Z5305,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1763,(R (R Z5859 u117 117) u127 127),Z1763,Z1763⟩,⟨Z2678,Z6720,Z2678,Z2678⟩⟩,⟨⟨(R Z295 u69 69),Z4674,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1044 u23 23),(R Z5513 u93 93),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u104 Z1961 104),Z6070,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2961 121),Z6866,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z473,Z4835,Z473,Z473⟩,⟨Z1235,Z5627,Z1235,Z1235⟩,⟨(R u108 Z2173 108),Z6292,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3375,Z7076,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4988,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1606,(R Z5742 u127 127),Z1606,Z1606⟩,⟨Z2454,(R Z6494 u28 28),Z2454,Z2454⟩,⟨Z3799,Z7416,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4450,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z884,Z5346,Z884,Z884⟩,⟨Z1814,Z5958,Z1814,Z1814⟩,⟨(R u126 Z2815 126),(R Z6751 u75 75),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4727 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5538 u93 93) u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6126,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),Z6894,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z492,Z4861,Z492,Z492⟩,⟨Z1328,Z5645,Z1328,Z1328⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6342 u116 116),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3430,(R Z7161 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z710 7),Z5036,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1655 u94 94),(R Z5775 u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2509 57),(R Z6542 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z3995 u93 93),Z7467,(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4514,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z908,Z5377,Z908,Z908⟩,⟨(R u108 Z1859 108),(R Z5990 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6792,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4780 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R Z5570 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2070 104),(R Z6184 u75 75),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3230,Z6939,Z3230,Z3230⟩⟩,⟨⟨(R u108 Z588 108),Z4889,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u91 Z1424 91),Z5682,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6390,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3506,(R Z7237 u75 75),Z3506,Z3506⟩⟩,⟨⟨Z758,Z5198,Z758,Z758⟩,⟨(R u65 Z1704 65),Z5821,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,(R Z6596 u116 116),Z2596,Z2596⟩,⟨Z4091,(R Z7591 u28 28),Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4283,(R Z7716 u116 116),(R u1 Z13 1)⟩,⟨Z804,Z5271,Z804,Z804⟩,⟨Z1750,Z5845,Z1750,Z1750⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z6666 u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z268,(R Z4634 u117 117),Z268,Z268⟩,⟨(R u84 Z1008 84),(R Z5408 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6042,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u57 Z2941 57),(R Z6840 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z446,(R Z4820 u93 93),Z446,Z446⟩,⟨Z1217,(R Z5597 u127 127),Z1217,Z1217⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6248,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3324,(R Z7020 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R Z647 u69 69),Z4946,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1553,Z5705,Z1553,Z1553⟩,⟨Z2403,Z6450,Z2403,Z2403⟩,⟨Z3645,(R Z7343 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4407 u93 93) u117 117),Z7802,(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z845 65),(R (R Z5309 u117 117) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,(R Z5863 u117 117),Z1771,Z1771⟩,⟨(R Z2689 u20 20),Z6725,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z302 7),Z4686,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1070 u69 69) u93 93),(R Z5518 u93 93),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u104 Z1966 104),Z6090,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6881 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z480,Z4841,Z480,Z480⟩,⟨(R u57 Z1254 57),(R Z5631 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6304,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3385,(R Z7105 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z687,(R Z5001 u127 127),Z687,Z687⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5748 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176),Z6504,(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3824,Z7437,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4466 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z892 84),(R Z5351 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1828,Z5966,Z1828,Z1828⟩,⟨Z2825,(R (R Z6762 u75 75) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4739,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1114,(R Z5544 u93 93),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z6136,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3195 126),Z6900,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4866,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R Z1339 u94 94),(R (R Z5649 u117 117) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u108 Z2282 108),Z6352,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3446,(R (R Z7178 u28 28) u75 75),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),(R Z5041 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R Z5779 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),(R Z6558 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4026,(R Z7502 u28 28),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4539 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z917,Z5390,Z917,Z917⟩,⟨Z1874,Z5998,Z1874,Z1874⟩,⟨(R Z2876 u127 127),Z6800,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4788,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1172 71),(R (R Z5576 u93 93) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2075 104),(R (R Z6196 u28 28) u75 75),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z6949 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u108 Z592 108),(R Z4893 u127 127),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5687,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2342,Z6400,Z2342,Z2342⟩,⟨Z3524,(R (R Z7256 u28 28) u75 75),Z3524,Z3524⟩⟩,⟨⟨Z771,(R Z5222 u93 93),Z771,Z771⟩,⟨Z1717,Z5826,Z1717,Z1717⟩,⟨Z2611,Z6606,Z2611,Z2611⟩,⟨Z4111,Z7605,Z4111,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4305,(R Z7741 u28 28),(R u1 Z17 1)⟩,⟨Z808,(R Z5288 u117 117),Z808,Z808⟩,⟨Z1755,Z5850,Z1755,Z1755⟩,⟨(R Z2665 u123 123),(R Z6704 u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z285,(R Z4647 u127 127),Z285,Z285⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5412 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6052,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z6846 u28 28) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z456,(R Z4824 u93 93),Z456,Z456⟩,⟨Z1222,Z5610,Z1222,Z1222⟩,⟨(R u121 Z2128 121),Z6262,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,(R (R Z7043 u28 28) u75 75),Z3351,Z3351⟩⟩,⟨⟨Z652,(R Z4951 u127 127),Z652,Z652⟩,⟨Z1569,Z5725,Z1569,Z1569⟩,⟨Z2415,Z6460,Z2415,Z2415⟩,⟨Z3661,Z7364,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4415 u93 93),(R Z7830 u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R Z5328 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u43 43),(R Z5867 u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2738,Z6735,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z315 7),Z4699,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z5524 u93 93),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z6100,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),Z6886,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z484,(R Z4845 u117 117),Z484,Z484⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5636,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6316,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3412,(R Z7129 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z696,Z5015,Z696,Z696⟩,⟨Z1640,Z5766,Z1640,Z1640⟩,⟨(R u104 Z2488 104),Z6522,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3866,(R Z7450 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4486,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z899,Z5360,Z899,Z899⟩,⟨(R u104 Z1845 104),Z5974,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2830,Z6781,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z337 7),Z4746,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1123 u94 94),(R (R Z5562 u93 93) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2057 104),Z6160,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u126 Z3201 126),(R (R Z6915 u75 75) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z548,Z4880,Z548,Z548⟩,⟨(R (R u91 Z1389 91) u123 123),Z5661,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u108 Z2287 108),Z6360,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3471,(R Z7194 u75 75),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z725 7),Z5048,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1678 1),(R Z5783 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2548 121),(R Z6566 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4042,(R (R Z7529 u28 28) u116 116),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4566,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5395,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1888,Z6006,Z1888,Z1888⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z6811,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z392 1),Z4793,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1196,(R (R Z5580 u93 93) u127 127),Z1196,Z1196⟩,⟨(R u104 Z2079 104),(R Z6206 u75 75),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u126 Z3303 126),(R Z6972 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z606,(R Z4898 u117 117),Z606,Z606⟩,⟨(R u84 Z1434 84),Z5693,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2347,(R Z6412 u28 28),Z2347,Z2347⟩,⟨Z3548,(R Z7271 u75 75),Z3548,Z3548⟩⟩,⟨⟨Z778,(R Z5233 u93 93),Z778,Z778⟩,⟨Z1726,Z5830,Z1726,Z1726⟩,⟨Z2620,(R Z6622 u116 116),Z2620,Z2620⟩,⟨Z4205,(R Z7641 u116 116),Z4205,Z4205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4311 u127 127),(R (R Z7752 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R Z5297 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,Z5855,Z1759,Z1759⟩,⟨Z2671,Z6713,Z2671,Z2671⟩⟩,⟨⟨Z291,(R Z4659 u117 117),Z291,Z291⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5417 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z1952 104),Z6060,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2953 121),Z6860,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z466,Z4828,Z466,Z466⟩,⟨(R u84 Z1226 84),Z5615,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6272,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3357,(R Z7072 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z663,Z4979,Z663,Z663⟩,⟨(R (R Z1579 u23 23) u27 27),(R Z5737 u127 127),(R (R Z1579 u23 23) u27 27),(R (R Z1579 u23 23) u27 27)⟩,⟨(R u107 Z2434 107),Z6484,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3754,(R Z7409 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4431,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z869,Z5340,Z869,Z869⟩,⟨(R u107 Z1799 107),(R (R Z5871 u117 117) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6742,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4706 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,(R Z5529 u93 93),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6114,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z6890,Z3071,Z3071⟩⟩,⟨⟨Z488,Z4854,Z488,Z488⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5641,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6324,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3424,(R Z7150 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R Z703 u94 94),(R Z5020 u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1651,Z5771,Z1651,Z1651⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6532,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3935,(R Z7459 u116 116),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4505,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),Z5371,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1851 104),Z5982,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2848 u23 23),Z6785,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u71 Z361 71),Z4768,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u94 94),(R Z5566 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z2064 104),(R Z6172 u75 75),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u126 Z3207 126),Z6926,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z584,Z4884,Z584,Z584⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),Z5669,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z2310,Z6370,Z2310,Z2310⟩,⟨Z3500,(R (R Z7205 u28 28) u75 75),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5053 u117 117) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R Z5787 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6576,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R Z4067 u93 93),(R Z7578 u28 28),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨Z189,(R Z4575 u117 117),Z189,Z189⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5399 u117 117),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1897,(R Z6024 u116 116),Z1897,Z1897⟩,⟨(R u104 Z2907 104),Z6822,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u1 Z404 1),Z4797,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5584 u93 93),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2083,(R Z6224 u75 75),Z2083,Z2083⟩,⟨(R Z3315 u127 127),(R Z6994 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z620,(R Z4903 u127 127),Z620,Z620⟩,⟨(R u84 Z1440 84),(R Z5697 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2384 126),Z6422,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3610,(R (R Z7292 u75 75) u116 116),Z3610,Z3610⟩⟩,⟨⟨Z790,(R Z5243 u117 117),Z790,Z790⟩,⟨Z1736,(R (R Z5834 u117 117) u127 127),Z1736,Z1736⟩,⟨Z2632,Z6632,Z2632,Z2632⟩,⟨Z4246,(R Z7651 u28 28),Z4246,Z4246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4271,(R (R Z7695 u28 28) u116 116),(R u1 Z7 1)⟩,⟨Z800,(R Z5257 u127 127),Z800,Z800⟩,⟨Z1744,Z5840,Z1744,Z1744⟩,⟨Z2651,Z6650,Z2651,Z2651⟩⟩,⟨⟨Z247,Z4627,Z247,Z247⟩,⟨(R u84 Z1002 84),Z5405,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6034 u75 75),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R Z2926 u116 116),Z6832,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4816 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1212,Z5593,Z1212,Z1212⟩,⟨(R u121 Z2115 121),Z6236,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,Z7009,Z3321,Z3321⟩⟩,⟨⟨Z629,Z4935,Z629,Z629⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5702 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2393 126),(R Z6444 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3641,(R Z7322 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4391 u93 93),Z7797,(R u65 Z31 65)⟩,⟨(R u1 Z830 1),(R Z5306 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1764,Z5860,Z1764,Z1764⟩,⟨Z2680,(R Z6721 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R Z296 u69 69),Z4675,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1046 u23 23),(R Z5514 u93 93),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u104 Z1962 104),Z6074,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2962 121),(R Z6867 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z476,Z4836,Z476,Z476⟩,⟨(R u57 Z1242 57),(R Z5628 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2175 108),Z6296,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3376,(R Z7080 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z679,Z4989,Z679,Z679⟩,⟨Z1614,Z5744,Z1614,Z1614⟩,⟨(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176),(R Z6496 u28 28),(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3800,(R Z7421 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4455 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z887 u20 20),(R Z5348 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1818,Z5960,Z1818,Z1818⟩,⟨(R u126 Z2816 126),(R (R Z6754 u28 28) u75 75),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4734,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,(R Z5540 u93 93),Z1103,Z1103⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6128,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u108 Z3116 108),Z6895,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z514 u27 27),Z4862,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1336 u94 94),(R Z5646 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u108 Z2279 108),(R Z6344 u116 116),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3441,(R Z7170 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z713 7),Z5037,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1656 u94 94),Z5776,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u57 Z2512 57),(R Z6544 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4002,(R Z7472 u116 116),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4523,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,Z5379,Z909,Z909⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5992 u28 28),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6796 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4782,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R Z5572 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2071 104),(R Z6188 u75 75),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3231,Z6940,Z3231,Z3231⟩⟩,⟨⟨Z589,(R Z4890 u117 117),Z589,Z589⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5683 u117 117),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6392,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3517,(R (R Z7249 u28 28) u75 75),Z3517,Z3517⟩⟩,⟨⟨Z762,Z5201,Z762,Z762⟩,⟨Z1706,(R Z5822 u127 127),Z1706,Z1706⟩,⟨(R Z2607 u116 116),Z6600,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4098,(R Z7594 u28 28),Z4098,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4286,(R Z7735 u28 28),(R u1 Z14 1)⟩,⟨Z805,Z5275,Z805,Z805⟩,⟨Z1752,(R Z5846 u127 127),Z1752,Z1752⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6668 u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z269,(R Z4635 u117 117),Z269,Z269⟩,⟨(R u84 Z1010 84),Z5409,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1924,Z6044,Z1924,Z1924⟩,⟨(R u57 Z2945 57),(R Z6841 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z450,(R Z4821 u93 93),Z450,Z450⟩,⟨(R u84 Z1219 84),Z5598,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6252,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3325,Z7021,Z3325,Z3325⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z4947,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1556,(R Z5706 u127 127),Z1556,Z1556⟩,⟨Z2404,Z6452,Z2404,Z2404⟩,⟨Z3647,(R Z7355 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,(R Z4411 u93 93),(R Z7815 u116 116),Z35⟩,⟨(R u65 Z847 65),Z5310,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u43 43),(R Z5864 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2690 u20 20),Z6728,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4689 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5519 u93 93),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1968,Z6092,Z1968,Z1968⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6883 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z481,Z4842,Z481,Z481⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5632,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6308,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3386,Z7112,Z3386,Z3386⟩⟩,⟨⟨Z689,Z5010,Z689,Z689⟩,⟨Z1637,Z5750,Z1637,Z1637⟩,⟨(R u104 Z2482 104),Z6506,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3825,(R Z7442 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4467 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z894 84),Z5355,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1834,Z5968,Z1834,Z1834⟩,⟨Z2826,Z6764,Z2826,Z2826⟩⟩,⟨⟨Z334,Z4741,Z334,Z334⟩,⟨Z1115,(R Z5549 u93 93),Z1115,Z1115⟩,⟨(R u71 Z2021 71),Z6138,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3197 126),(R Z6902 u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z4867 u127 127),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R Z1340 u94 94),Z5650,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u108 Z2283 108),Z6354,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3447,(R Z7189 u75 75),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z720 7),Z5044,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),Z5780,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R Z6560 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4030,(R Z7510 u116 116),Z4030,Z4030⟩⟩⟩,⟨⟨⟨Z163,Z4543,Z163,Z163⟩,⟨(R (R (R Z938 u20 20) u23 23) u27 27),Z5391,(R (R (R Z938 u20 20) u23 23) u27 27),(R (R (R Z938 u20 20) u23 23) u27 27)⟩,⟨Z1876,Z6000,Z1876,Z1876⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6804 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4789,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1174 71),(R (R Z5577 u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2076 104),(R Z6200 u75 75),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z6957 u116 116),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z593 u75 75),Z4895,(R Z593 u75 75),(R Z593 u75 75)⟩,⟨(R u91 Z1430 91),Z5688,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2344,Z6404,Z2344,Z2344⟩,⟨Z3545,(R Z7265 u75 75),Z3545,Z3545⟩⟩,⟨⟨Z774,(R Z5223 u93 93),Z774,Z774⟩,⟨Z1720,(R Z5827 u127 127),Z1720,Z1720⟩,⟨(R Z2612 u116 116),Z6608,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R Z4119 u127 127),(R Z7610 u116 116),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4306,(R (R Z7746 u28 28) u116 116),(R u1 Z18 1)⟩,⟨Z809,Z5290,Z809,Z809⟩,⟨Z1756,(R Z5852 u127 127),Z1756,Z1756⟩,⟨Z2667,Z6708,Z2667,Z2667⟩⟩,⟨⟨Z287,Z4650,Z287,Z287⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5413 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6054,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2950 121),(R Z6847 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z459,(R (R Z4825 u93 93) u127 127),Z459,Z459⟩,⟨Z1223,Z5611,Z1223,Z1223⟩,⟨Z2136,Z6264,Z2136,Z2136⟩,⟨Z3352,(R Z7046 u75 75),Z3352,Z3352⟩⟩,⟨⟨Z653,(R Z4967 u93 93),Z653,Z653⟩,⟨(R (R Z1574 u23 23) u27 27),Z5730,(R (R Z1574 u23 23) u27 27),(R (R Z1574 u23 23) u27 27)⟩,⟨(R Z2427 u43 43),Z6464,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3663,Z7370,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4418 u93 93) u127 127),(R Z7832 u116 116),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R Z5333 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u43 43),(R Z5868 u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6738 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4702,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1076,(R Z5525 u93 93),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z6104 u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z6887,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z485,Z4846,Z485,Z485⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5637 u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6318,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3413,(R (R Z7135 u28 28) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R Z699 u94 94),Z5016,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1642,Z5768,Z1642,Z1642⟩,⟨(R u104 Z2489 104),Z6524,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3868,(R (R Z7451 u28 28) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4490,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),Z5361,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 Z1846 108),Z5976,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2833,Z6782,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z339 7),Z4748,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1124 u94 94),(R Z5563 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z2058 104),(R Z6162 u116 116),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 Z3202 126),Z6920,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z551,Z4881,Z551,Z551⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R Z5662 u127 127),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨(R u108 Z2294 108),(R Z6362 u28 28),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3472,(R Z7195 u75 75),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z733 71),Z5049,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),(R Z5784 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u117 117),(R Z6568 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R Z4046 u127 127),(R Z7530 u28 28),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4567,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z947 84),(R Z5396 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1893,Z6008,Z1893,Z1893⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6812,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z395 1),Z4794,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1197,(R (R Z5581 u93 93) u117 117),Z1197,Z1197⟩,⟨(R u104 Z2080 104),(R Z6208 u75 75),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u126 Z3304 126),(R Z6980 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z609,(R Z4899 u117 117),Z609,Z609⟩,⟨(R u84 Z1435 84),(R Z5694 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2377 126),Z6416,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3550,(R Z7275 u75 75),Z3550,Z3550⟩⟩,⟨⟨Z779,Z5235,Z779,Z779⟩,⟨Z1729,(R Z5831 u127 127),Z1729,Z1729⟩,⟨Z2621,(R Z6624 u116 116),Z2621,Z2621⟩,⟨Z4227,(R Z7646 u28 28),Z4227,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4371 u93 93),(R Z7753 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z5301,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,(R Z5856 u127 127),Z1760,Z1760⟩,⟨Z2672,(R Z6714 u75 75),Z2672,Z2672⟩⟩,⟨⟨Z292,Z4663,Z292,Z292⟩,⟨Z1023,(R Z5509 u93 93),Z1023,Z1023⟩,⟨(R u104 Z1953 104),(R Z6062 u28 28),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2958 121),(R Z6861 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z467,Z4830,Z467,Z467⟩,⟨(R u84 Z1227 84),(R Z5616 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z6284,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3359,Z7073,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4983,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1584 91),Z5738,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u107 Z2438 107),(R Z6486 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3756,Z7412,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4439,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z871,Z5342,Z871,Z871⟩,⟨(R u107 Z1802 107),(R Z5872 u127 127),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u126 Z2809 126),Z6745,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4707 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,(R Z5530 u93 93),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z6116,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R Z6891 u28 28),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z489,Z4856,Z489,Z489⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5642 u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6328,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3425,Z7152,Z3425,Z3425⟩⟩,⟨⟨(R Z704 u94 94),Z5029,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1652,Z5772,Z1652,Z1652⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6534 u28 28),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3955,Z7461,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4506,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z905 84),Z5374,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 Z1853 108),Z5984,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2850 u23 23),Z6786,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4770 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R Z5567 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2067 104),(R Z6176 u75 75),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6931,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u108 Z585 108),Z4886,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u91 Z1421 91),Z5670,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2313,Z6374,Z2313,Z2313⟩,⟨Z3501,(R (R Z7217 u28 28) u75 75),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),Z5054,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R Z5788 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6580,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4071,(R Z7588 u28 28),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4579,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),Z5400,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1899,Z6026,Z1899,Z1899⟩,⟨(R u104 Z2912 104),Z6823,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4798 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R Z5585 u93 93) u127 127),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u57 Z2089 57),(R (R Z6226 u75 75) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,(R Z6995 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z621,Z4921,Z621,Z621⟩,⟨Z1458,(R Z5698 u117 117),Z1458,Z1458⟩,⟨(R u126 Z2386 126),Z6424,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3611,Z7300,Z3611,Z3611⟩⟩,⟨⟨Z794,Z5245,Z794,Z794⟩,⟨Z1739,Z5835,Z1739,Z1739⟩,⟨(R Z2634 u179 179),Z6642,(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨(R Z4249 u127 127),(R Z7687 u116 116),(R Z4249 u127 127),(R Z4249 u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38737 ok38737)
