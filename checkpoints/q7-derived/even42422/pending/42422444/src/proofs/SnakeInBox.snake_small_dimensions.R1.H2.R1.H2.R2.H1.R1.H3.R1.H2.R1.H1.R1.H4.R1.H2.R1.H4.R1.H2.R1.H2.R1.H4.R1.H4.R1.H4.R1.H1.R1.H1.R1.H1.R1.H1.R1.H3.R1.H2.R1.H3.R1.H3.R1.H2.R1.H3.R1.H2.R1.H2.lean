import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s24996 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117018059967332359) (lf 90117) (lf 90117)) (node (lf 102816082665643) (lf 1008911876761583680) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839167571) (lf 7674593214670058078230) (lf 5839167571) (lf 5839167571)) (lf 3277079)) (node (node (lf 614411) (lf 954857684640038952) (lf 614411) (lf 614411)) (node (lf 417811) (lf 1117019159478976598) (lf 417811) (lf 417811)) (node (lf 12913288357932668928030) (lf 936849889374634032) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3227975)) (node (node (lf 10134659219) (lf 1144050653250650152) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956079) (lf 693629111553441800) (lf 69823350956079) (lf 69823350956079)) (lf 13355992209000575549482) (lf 3408255)) (node (node (lf 1302559) (lf 954863183674900534) (lf 1302559) (lf 1302559)) (node (lf 125358554259588) (lf 855760899175350284) (lf 125358554259588) (lf 125358554259588)) (lf 17114800375) (lf 1144014369366392843))) (node (node (node (lf 1204359) (lf 1026906483658653724) (lf 1204359) (lf 1204359)) (node (lf 130303739125901) (lf 1117009263874179144) (lf 130303739125901) (lf 130303739125901)) (node (lf 1098995421161226388) (lf 6272640667264605274138) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326241)) (node (node (lf 139275) (lf 864793387331960872) (lf 139275) (lf 139275)) (node (lf 105015777091751) (lf 1144039658134257764) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025212113) (lf 1071964475802632260) (lf 123710025212113) (lf 123710025212113)) (lf 3490133)) (node (node (lf 14295408773) (lf 1026915279751938092) (lf 14295408773) (lf 14295408773)) (node (lf 140200551833775) (lf 8781397851398063046664) (lf 140200551833775) (lf 140200551833775)) (lf 17114718415) (lf 1116978477548142603)) (node (node (lf 14966841503) (lf 9150620988537844842550) (lf 14966841503) (lf 14966841503)) (node (lf 4899528773) (lf 7674638245168773726220) (lf 4899528773) (lf 4899528773)) (lf 2007261) (lf 105562176667712))) (node (node (node (lf 106501) (lf 85767678918684) (lf 106501) (lf 106501)) (node (lf 4228243495) (lf 1144039658134208584) (lf 4228243495) (lf 4228243495)) (node (lf 8120885321) (lf 104465953177632) (lf 8120885321) (lf 8120885321)) (lf 3211569)) (node (node (lf 1433739) (lf 116553870278696) (lf 1433739) (lf 1433739)) (node (lf 136352328261814) (lf 134703328296992) (lf 136352328261814) (lf 136352328261814)) (lf 195719848542276) (lf 3424615)) (node (node (lf 12349259924) (lf 1008900881645305900) (lf 12349259924) (lf 12349259924)) (node (lf 106115557171377) (lf 8781532959386884407304) (lf 106115557171377) (lf 106115557171377)) (lf 1007715) (lf 126453166161960)) (node (node (lf 12013887651) (lf 9150539925943575281722) (lf 12013887651) (lf 12013887651)) (node (lf 182524299526212) (lf 7231817312605183361044) (lf 182524299526212) (lf 182524299526212)) (lf 140204243140798) (lf 125353654517832))) (node (node (node (lf 1122439) (lf 8486511165991677591580) (lf 1122439) (lf 1122439)) (node (lf 35737416572945) (lf 1026937270387376212) (lf 35737416572945) (lf 35737416572945)) (node (lf 14161633435) (lf 909828290939273254) (lf 14161633435) (lf 14161633435)) (lf 3391803)) (node (node (lf 5435957257) (lf 125351037157416) (lf 5435957257) (lf 5435957257)) (node (lf 855787295844221082) (lf 6124949611188743929864) (lf 855787295844221082) (lf 855787295844221082)) (lf 16040911015) (lf 3408249)) (node (node (lf 18143888236557) (lf 864791189785149494) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 7674512144379207122956) (lf 15235342531) (lf 15235342531)) (lf 1728691) (lf 1035922479140667399)) (node (node (lf 127005875298467) (lf 105558888218688) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448519) (lf 936849887495585812) (lf 14027448519) (lf 14027448519)) (lf 3260681) (lf 123154362794070)))) (node (node (node (node (lf 155659) (lf 126450951569419) (lf 155659) (lf 155659)) (node (lf 837765199746654346) (lf 9150611986836148224064) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14295916739) (lf 7305793441184017317910) (lf 14295916739) (lf 14295916739)) (lf 3195163)) (node (node (lf 1663115) (lf 94565113888808) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 1144050653250650198) (lf 12282388627) (lf 12282388627)) (node (lf 15101321375) (lf 7453367408067613327408) (lf 15101321375) (lf 15101321375)) (lf 3195211)) (node (node (lf 10403111059) (lf 8486322023603420708908) (lf 10403111059) (lf 10403111059)) (node (lf 106115691405495) (lf 747672307484590088) (lf 106115691405495) (lf 106115691405495)) (lf 1941733) (lf 9060024331)) (node (node (lf 6375612447) (lf 1026920777310191670) (lf 6375612447) (lf 6375612447)) (node (lf 56630687899719) (lf 6272640659568023879692) (lf 56630687899719) (lf 56630687899719)) (lf 17114783927) (lf 102263641784378))) (node (node (node (lf 1335435) (lf 8412490002516081475612) (lf 1335435) (lf 1335435)) (node (lf 1062946280693907596) (lf 126450683002952) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376054855) (lf 7010528444612839030810) (lf 6376054855) (lf 6376054855)) (lf 3227943)) (node (node (lf 385035) (lf 1026922976333217832) (lf 385035) (lf 385035)) (node (lf 135802102669479) (lf 1144050653250650218) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101313232) (lf 999913478834339920) (lf 15101313232) (lf 15101313232)) (lf 3277151)) (node (node (lf 10256632915856606773254) (lf 954857684774584364) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9371810785588751548574) (lf 7305703361494888349704) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1144045712428351662) (lf 102263909990440)) (node (node (lf 53328528777233) (lf 9372062982216054931510) (lf 53328528777233) (lf 53328528777233)) (node (lf 4899528713) (lf 7231979437793722482700) (lf 4899528713) (lf 4899528713)) (lf 1810621) (lf 105562176831552))) (node (node (node (lf 9463472261) (lf 954848888681562140) (lf 9463472261) (lf 9463472261)) (node (lf 11879702695) (lf 1144050653250650184) (lf 11879702695) (lf 11879702695)) (node (lf 8120967241) (lf 114361557975072) (lf 8120967241) (lf 8120967241)) (lf 3375413)) (node (node (lf 1695879) (lf 126450682888232) (lf 1695879) (lf 1695879)) (node (lf 11585104751532957909034) (lf 1103490772168654896) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 61029808365607) (lf 3457387)) (node (node (lf 10404098780955983101962) (lf 9150611975841031946284) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115624272048) (lf 8191291192222633558024) (lf 106115624272048) (lf 106115624272048)) (lf 811059) (lf 136347495235595)) (node (node (lf 368681) (lf 1144016568389910586) (lf 368681) (lf 368681)) (node (lf 1695823) (lf 765693303332274196) (lf 1695823) (lf 1695823)) (lf 3227907) (lf 9329000520))) (node (node (node (lf 1122313) (lf 8486529180390187106332) (lf 1122313) (lf 1122313)) (node (lf 11215908654132681310224) (lf 9371981933915436531796) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 120960373571738) (lf 7231979452087373643814) (lf 120960373571738) (lf 120960373571738)) (lf 3522875)) (node (node (lf 9731940489) (lf 1026943867054456872) (lf 9731940489) (lf 9731940489)) (node (lf 12953559227) (lf 8781280757807751200776) (lf 12953559227) (lf 12953559227)) (lf 131407143526599) (lf 3539321)) (node (node (lf 1279039888305635340) (lf 9150449851752004452406) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4899512387) (lf 7453160222693544607756) (lf 4899512387) (lf 4899512387)) (lf 2007253) (lf 1144008871808172043)) (node (node (lf 1035927981531652230) (lf 1116998268757803072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972619) (lf 7674737328758622568468) (lf 14966972619) (lf 14966972619)) (lf 3293453) (lf 136348502523990)))) (node (node (node (node (lf 548883) (lf 136347495776267) (lf 548883) (lf 548883)) (node (lf 3288703019) (lf 1116998268758081600) (lf 3288703019) (lf 3288703019)) (node (lf 1744981) (lf 7674755344256643710998) (lf 1744981) (lf 1744981)) (lf 3375389)) (node (node (lf 80999653353768227677749252) (lf 864791188308672552) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 20669939732) (lf 9371972933313251541088) (lf 20669939732) (lf 20669939732)) (node (lf 17114587295) (lf 882809992917844030) (lf 17114587295) (lf 17114587295)) (lf 3457357)) (node (node (lf 14161240211) (lf 8412553061706957799468) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117047) (lf 936823494652723208) (lf 140200686117047) (lf 140200686117047)) (lf 69826438324327) (lf 864776894657298443)) (node (node (lf 4228112407) (lf 1144014369366655030) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768226848774) (lf 8191102043237306908684) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 25233924214) (lf 1035930175722176523))) (node (node (node (lf 1597603) (lf 9371720694350722990108) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 1026943867054456904) (lf 1433647) (lf 1433647)) (node (lf 52232641470487) (lf 909828290133966874) (lf 52232641470487) (lf 52232641470487)) (lf 3162411)) (node (node (lf 647215) (lf 105557948629032) (lf 647215) (lf 647215)) (node (lf 7010591510958326464662) (lf 1103490769484300296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181475939) (lf 7674737351848366751806) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 12282159251) (lf 954857686116761644) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 891813890416492552) (lf 1581121) (lf 1581121)) (lf 16040730801) (lf 4832165899)) (node (node (lf 10625756967207516225552) (lf 8486367067296275890234) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5436416009) (lf 7305793435686459179020) (lf 5436416009) (lf 5436416009)) (lf 14093884496544902529118) (lf 1144019866924613643))) (node (node (node (lf 13221601413) (lf 954848890023739420) (lf 13221601413) (lf 13221601413)) (node (lf 12819226795) (lf 1117009263874195540) (lf 12819226795) (lf 12819226795)) (node (lf 14967087307) (lf 999907975236206624) (lf 14967087307) (lf 14967087307)) (lf 3506485)) (node (node (lf 7600842271574581133446) (lf 116554004594728) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105016045559979) (lf 1103490773510832196) (lf 105016045559979) (lf 105016045559979)) (lf 13208400242012121219142) (lf 3309935)) (node (node (lf 10671595675) (lf 1116987273641803820) (lf 10671595675) (lf 10671595675)) (node (lf 5570601027) (lf 6124985642184786214924) (lf 5570601027) (lf 5570601027)) (lf 2007267) (lf 819749699509993516)) (node (node (lf 827397) (lf 9150611983537613340730) (lf 827397) (lf 827397)) (node (lf 7449747535) (lf 891794094777696276) (lf 7449747535) (lf 7449747535)) (lf 3318163) (lf 139646433034251))) (node (node (node (lf 79791760605864921497911300) (lf 1035913683316555804) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 106114751766673) (lf 1026943867054456918) (lf 106114751766673) (lf 106114751766673)) (node (lf 1810589) (lf 8781541983078813581350) (lf 1810589) (lf 1810589)) (lf 3375425)) (node (node (lf 14026940553) (lf 1035953265466703912) (lf 14026940553) (lf 14026940553)) (node (lf 12953559197) (lf 7231790284410349322248) (lf 12953559197) (lf 12953559197)) (lf 1892581) (lf 3391869)) (node (node (lf 103914386186381) (lf 1035927976699035702) (lf 103914386186381) (lf 103914386186381)) (node (lf 6778691653) (lf 6272586616372495335436) (lf 6778691653) (lf 6778691653)) (lf 8121147479) (lf 100064618414134)) (node (node (lf 26940786663433) (lf 8486457142587358347328) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040845519) (lf 7010456384819777716246) (lf 16040845519) (lf 16040845519)) (lf 3260687) (lf 1035951066443415563)))) (node (node (node (node (lf 1138821) (lf 774704900767809564) (lf 1138821) (lf 1138821)) (node (lf 1351106279510458380) (lf 1008922871206674504) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121510330785989) (lf 882790193923620890) (lf 121510330785989) (lf 121510330785989)) (lf 3178785)) (node (node (lf 702640716170477700) (lf 1035927976698888232) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11437512784544503578646) (lf 9372063005305799114848) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338081) (lf 891820490707484740) (lf 6510338081) (lf 6510338081)) (lf 3244369)) (node (node (lf 5704491029) (lf 9150449846254446313516) (lf 5704491029) (lf 5704491029)) (node (lf 105015911309471) (lf 7010510420318724866056) (lf 105015911309471) (lf 105015911309471)) (lf 13503516619794991923246) (lf 1026906483658555403)) (node (node (lf 12819095707) (lf 8486529194683838267446) (lf 12819095707) (lf 12819095707)) (node (lf 126457193447558) (lf 7453250294686092181516) (lf 126457193447558) (lf 126457193447558)) (lf 1007723) (lf 1144016568389681163))) (node (node (node (lf 1409359877) (lf 8265006121918684200988) (lf 1409359877) (lf 1409359877)) (node (lf 7449485359) (lf 1144037459110920264) (lf 7449485359) (lf 7449485359)) (node (lf 5839167561) (lf 891803990382395424) (lf 5839167561) (lf 5839167561)) (lf 3309867)) (node (node (lf 1302673) (lf 1035933474257109032) (lf 1302673) (lf 1302673)) (node (lf 12953526455) (lf 1103486372243030036) (lf 12953526455) (lf 12953526455)) (lf 15504007363) (lf 3506533)) (node (node (lf 12416376969) (lf 1026915279752052780) (lf 12416376969) (lf 12416376969)) (node (lf 1441187619047604256) (lf 7305766411889671651336) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 130857723101360) (lf 125351036780551)) (node (node (lf 2886000675) (lf 1035930175722291258) (lf 2886000675) (lf 2886000675)) (node (lf 5436432453) (lf 7674521155976508391444) (lf 5436432453) (lf 5436432453)) (lf 140204310257855) (lf 123154362794056))) (node (node (node (lf 73735) (lf 1026906483659030556) (lf 73735) (lf 73735)) (node (lf 16040583343) (lf 1008922871877861460) (lf 16040583343) (lf 16040583343)) (node (lf 14832722075) (lf 7305703377987562766374) (lf 14832722075) (lf 14832722075)) (lf 3424567)) (node (node (lf 3288473613) (lf 116555346772008) (lf 3288473613) (lf 3288473613)) (node (lf 105015911276699) (lf 1103512763743715396) (lf 105015911276699) (lf 105015911276699)) (lf 15504007367) (lf 3391859)) (node (node (lf 12550627475) (lf 837769592020877366) (lf 12550627475) (lf 12550627475)) (node (lf 14161584323) (lf 7010429357724455305228) (lf 14161584323) (lf 14161584323)) (lf 2023635) (lf 94567060275244)) (node (node (lf 88858040197222780681601030) (lf 1116994970223198266) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989319) (lf 7674593213570546450452) (lf 6375989319) (lf 6375989319)) (lf 3383707) (lf 116557561544788))) (node (node (node (lf 1138699) (lf 9372062967922403770396) (lf 1138699) (lf 1138699)) (node (lf 864788446912544912) (lf 1035953265466703958) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1826911) (lf 8191210146121038413866) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 1543675923) (lf 1117019159478976552) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244527) (lf 6493929528659879837704) (lf 35738356244527) (lf 35738356244527)) (lf 16644882660) (lf 3506557)) (node (node (lf 990895282651873428) (lf 954863182332723254) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 116561454579844) (lf 7305604284502109274124) (lf 116561454579844) (lf 116561454579844)) (lf 8523800631) (lf 1008906381149601846)) (node (node (lf 90067113590792198824411146) (lf 1026926274868330560) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101206735) (lf 936831191234117654) (lf 15101206735) (lf 15101206735)) (lf 3227925) (lf 1117015860944044043))))) (node (node (node (node (node (lf 155653) (lf 1117018059967332363) (lf 155653) (lf 155653)) (node (lf 102815948431523) (lf 9150593972437638709312) (lf 102815948431523) (lf 102815948431523)) (node (lf 5704933443) (lf 7305703369191469744150) (lf 5704933443) (lf 5704933443)) (lf 3293463)) (node (node (lf 1155211) (lf 94563771711528) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 1144040757645852758) (lf 3959873587) (lf 3959873587)) (node (lf 12913288357382309134366) (lf 7231979457584931782704) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3260743)) (node (node (lf 10403094675) (lf 819749695013699628) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956063) (lf 6272586614173472079880) (lf 69823350956063) (lf 69823350956063)) (lf 13355992209000575352874) (lf 3441023)) (node (node (lf 2214846491) (lf 9150539923744552026166) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 882782497342226444) (lf 1630279) (lf 1630279)) (lf 16712130791) (lf 864793387331960843))) (node (node (node (lf 1335431) (lf 1116978477548240924) (lf 1335431) (lf 1335431)) (node (lf 103915728511117) (lf 1144030862041055304) (lf 103915728511117) (lf 103915728511117)) (node (lf 9003002017000365523092) (lf 828753601236353050) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195173)) (node (node (lf 253969) (lf 102259413696552) (lf 253969) (lf 253969)) (node (lf 105015777091735) (lf 9372063007504822370404) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709958095056) (lf 936857586492899398) (lf 123709958095056) (lf 123709958095056)) (lf 3178841)) (node (node (lf 117108525670533) (lf 1035922479140896812) (lf 117108525670533) (lf 117108525670533)) (node (lf 140200551833759) (lf 6494019600652427411464) (lf 140200551833759) (lf 140200551833759)) (lf 17114718383) (lf 94560953106443)) (node (node (lf 35736342749213) (lf 9371981917422762115126) (lf 35736342749213) (lf 35736342749213)) (node (lf 40136939708425) (lf 882806691430170636) (lf 40136939708425) (lf 40136939708425)) (lf 2007229) (lf 105558888153099))) (node (node (node (lf 4630618117) (lf 1026906483658915868) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 1117019159478976584) (lf 7449468967) (lf 7449468967)) (node (lf 6510256201) (lf 107764488110112) (lf 6510256201) (lf 6510256201)) (lf 3244337)) (node (node (lf 1695883) (lf 5771952168) (lf 1695883) (lf 1695883)) (node (lf 1531963) (lf 134702523793446) (lf 1531963) (lf 1531963)) (lf 15369789637) (lf 3457383)) (node (node (lf 12349259912) (lf 9150593961442522431532) (lf 12349259912) (lf 12349259912)) (node (lf 869299194305118384) (lf 7674737322161552801800) (lf 869299194305118384) (lf 869299194305118384)) (lf 1007699) (lf 7113867275)) (node (node (lf 15235113123) (lf 9371900854828492554298) (lf 15235113123) (lf 15235113123)) (node (lf 182524299526156) (lf 7305604288900155785236) (lf 182524299526156) (lf 182524299526156)) (lf 140203706269886) (lf 126452897726536))) (node (node (node (lf 1237127) (lf 1008892085552283676) (lf 1237127) (lf 1237127)) (node (lf 91880723694654925561987088) (lf 9150611997831264501844) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122060556353738) (lf 936849888703545382) (lf 122060556353738) (lf 122060556353738)) (lf 3440955)) (node (node (lf 3288604689) (lf 126450683002920) (lf 3288604689) (lf 3288604689)) (node (lf 855787295844155546) (lf 6493884492663606050824) (lf 855787295844155546) (lf 855787295844155546)) (lf 16577781959) (lf 3424633)) (node (node (lf 15944730714125) (lf 8265006136212335362102) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 8191020978444014092300) (lf 14161633475) (lf 14161633475)) (lf 1108019663920054450) (lf 1035922479140667403)) (node (node (lf 819750800901554310) (lf 1008911876090298432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966989007) (lf 7305793440084505690132) (lf 14966989007) (lf 14966989007)) (lf 3293449) (lf 123151745466379)))) (node (node (node (node (lf 286731) (lf 1117019159478976523) (lf 286731) (lf 286731)) (node (lf 837764100167843978) (lf 9371972915721065496640) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916691) (lf 7453367393773962166294) (lf 14295916691) (lf 14295916691)) (lf 3244315)) (node (node (lf 1155085) (lf 1116987273641295912) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 8486529217773582450784) (lf 12550824099) (lf 12550824099)) (node (lf 140202833862863) (lf 7674728336952530599984) (lf 140202833862863) (lf 140202833862863)) (lf 3260747)) (node (node (lf 12013723795) (lf 819749697295401004) (lf 12013723795) (lf 12013723795)) (node (lf 106115691405487) (lf 101164196823048) (lf 106115691405487) (lf 106115691405487)) (lf 1941677) (lf 126452897726475)) (node (node (lf 2080595991) (lf 1035927976699150390) (lf 2080595991) (lf 2080595991)) (node (lf 56630687948871) (lf 828753600296828940) (lf 56630687948871) (lf 56630687948871)) (lf 16577781943) (lf 102260353220619))) (node (node (node (lf 1597579) (lf 8486276978811053899804) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486540) (lf 7114244168) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376054807) (lf 7453250302382673575962) (lf 6376054807) (lf 6376054807)) (lf 3260711)) (node (node (lf 385031) (lf 102261695397928) (lf 385031) (lf 385031)) (node (lf 135802102669463) (lf 134700107522068) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101296848) (lf 7305793463174249873470) (lf 15101296848) (lf 15101296848)) (lf 3318163)) (node (node (lf 10256777031044682629126) (lf 8265096202707324796972) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9371810785588751483038) (lf 8781442887394336833544) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16040960177) (lf 105557411561483)) (node (node (lf 53330676293661) (lf 7822284280641524072506) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436416069) (lf 7305766414088694906892) (lf 5436416069) (lf 5436416069)) (lf 134156258083004) (lf 105560230330379))) (node (node (node (lf 10000343173) (lf 8265096193911231774748) (lf 10000343173) (lf 10000343173)) (node (lf 12819243183) (lf 1008922871206690900) (lf 12819243183) (lf 12819243183)) (node (lf 1549291054145634376) (lf 936853181466918944) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3391797)) (node (node (lf 1433759) (lf 7114129448) (lf 1433759) (lf 1433759)) (node (lf 11585104751532957909018) (lf 134703329247300) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 56631493189671) (lf 3506539)) (node (node (lf 10404224882845128286218) (lf 9371972904725949218860) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 106115490054320) (lf 5534689831825006821388) (lf 106115490054320) (lf 106115490054320)) (lf 679987) (lf 136348770959400)) (node (node (lf 6778363945) (lf 8412724206189379584058) (lf 6778363945) (lf 6778363945)) (node (lf 5436465227) (lf 101165002129428) (lf 5436465227) (lf 5436465227)) (lf 3260675) (lf 136348502523976))) (node (node (node (lf 40134926016521) (lf 1026906484061798428) (lf 40134926016521) (lf 40134926016521)) (node (lf 106114751783085) (lf 1117009263874359380) (lf 106114751783085) (lf 106114751783085)) (node (lf 122059885199514) (lf 7305793449980110340134) (lf 122059885199514) (lf 122059885199514)) (lf 3244351)) (node (node (lf 11879456909) (lf 123152416636968) (lf 11879456909) (lf 11879456909)) (node (lf 12685107373) (lf 5682263782215928414216) (lf 12685107373) (lf 12685107373)) (lf 135805726941383) (lf 3187075)) (node (node (lf 1279038238836817932) (lf 100061330079798) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5704851525) (lf 7674521151578461880332) (lf 5704851525) (lf 5704851525)) (lf 2023543) (lf 837769590141796363)) (node (node (lf 8486322024707295297670) (lf 954868679890862144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 7674755343157132083220) (lf 16040714443) (lf 16040714443)) (lf 3162383) (lf 136347495612427)))) (node (node (node (node (lf 548899) (lf 139646433312779) (lf 548899) (lf 548899)) (node (lf 26941055131661) (lf 1144019866924957760) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933397) (lf 747682203089240090) (lf 5704933397) (lf 5704933397)) (lf 3440925)) (node (node (lf 95117487743109) (lf 100060390408232) (lf 95117487743109) (lf 95117487743109)) (node (lf 1499191) (lf 9150621011627589025888) (lf 1499191) (lf 1499191)) (node (lf 1144037465621381278) (lf 891817192172601406) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3490125)) (node (node (lf 7748434236364146507923) (lf 9150422824656682041388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117039) (lf 1071931485487104008) (lf 140200686117039) (lf 140200686117039)) (lf 69826438324271) (lf 85770967367708)) (node (node (lf 6375596055) (lf 8412724203990356328502) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 828755799320117260) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16712130745) (lf 1035930178205564986))) (node (node (node (lf 7158066364012550996100) (lf 8412535038512355262492) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719403) (lf 1035951066443415624) (lf 3288719403) (lf 3288719403)) (node (lf 65427317907527) (lf 7453340374375221149722) (lf 65427317907527) (lf 65427317907527)) (lf 3195179)) (node (node (lf 81605370723245044590002182) (lf 954868679756480552) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651925158) (lf 1103463281961631756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181492323) (lf 7674737355146901635140) (lf 7181492323) (lf 7181492323)) (lf 3391845)) (node (node (lf 12282224791) (lf 9150539918246993887276) (lf 12282224791) (lf 12282224791)) (node (lf 35738356162593) (lf 936849886690279432) (lf 35738356162593) (lf 35738356162593)) (lf 1941713) (lf 9060401192)) (node (node (lf 1335331) (lf 9150449853951027707962) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 8191246158425383026700) (lf 1663051) (lf 1663051)) (lf 14093884496544902529086) (lf 116553870278663))) (node (node (node (lf 13221666949) (lf 9150539909450900865052) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 1144030862041071700) (lf 16040452267) (lf 16040452267)) (node (lf 14967087259) (lf 828755801064947750) (lf 14967087259) (lf 14967087259)) (lf 3522869)) (node (node (lf 1187857) (lf 1008922871206674472) (lf 1187857) (lf 1187857)) (node (lf 105016045559963) (lf 1103492972534120516) (lf 105016045559963) (lf 105016045559963)) (lf 13208400242012121219110) (lf 3342703)) (node (node (lf 10537361555) (lf 1144008871808679980) (lf 10537361555) (lf 10537361555)) (node (lf 5033746499) (lf 6272559594774731063308) (lf 5033746499) (lf 5033746499)) (lf 2007251) (lf 837764092583575563)) (node (node (lf 10773348923201055637508) (lf 9371972912422530613306) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 5302214727) (lf 936830091722489876) (lf 5302214727) (lf 5302214727)) (lf 3350935) (lf 116557292945492))) (node (node (node (lf 9740205152083120300038) (lf 9150620974244193681436) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12953460909) (lf 123152416637014) (lf 12953460909) (lf 12953460909)) (node (lf 15101305045) (lf 7453277332776530870314) (lf 15101305045) (lf 15101305045)) (lf 3408193)) (node (node (lf 14027202705) (lf 125351439925288) (lf 14027202705) (lf 14027202705)) (node (lf 12684992669) (lf 7305577260705321746440) (lf 12684992669) (lf 12684992669)) (lf 16711999717) (lf 3416479)) (node (node (lf 121506572230797) (lf 100062672257078) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182403) (lf 6493947545257412608012) (lf 125908377182403) (lf 125908377182403)) (lf 8121147447) (lf 954863182198259723)) (node (node (lf 3288670217) (lf 9150539929242110165056) (lf 3288670217) (lf 3288670217)) (node (lf 1712209) (lf 747680004065984534) (lf 1712209) (lf 1712209)) (lf 3293455) (lf 123152416636939)))) (node (node (node (node (lf 1204357) (lf 85766739132444) (lf 1204357) (lf 1204357)) (node (lf 103915728511147) (lf 1026937269984591944) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510330671253) (lf 891797393312579610) (lf 121510330671253) (lf 121510330671253)) (lf 3211553)) (node (node (lf 774698310208405636) (lf 100062672109608) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015777091763) (lf 9150621013826612281444) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332689952801) (lf 909834889216999492) (lf 53332689952801) (lf 53332689952801)) (lf 3293521)) (node (node (lf 10182981046450943836164) (lf 954857684640268332) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 140200551866551) (lf 7231871349203642138632) (lf 140200551866551) (lf 140200551866551)) (lf 13503584176538449985582) (lf 1035913683047514123)) (node (node (lf 14966579355) (lf 1026920777712959542) (lf 14966579355) (lf 14966579355)) (node (lf 126457663250566) (lf 8191120057635816423436) (lf 126457663250566) (lf 126457663250566)) (lf 1007675) (lf 105562176553024))) (node (node (node (lf 73733) (lf 8412580074508629049372) (lf 73733) (lf 73733)) (node (lf 3154468903) (lf 1035953265466703944) (lf 3154468903) (lf 3154468903)) (node (lf 8120885333) (lf 936839987327189024) (lf 8120885333) (lf 8120885333)) (lf 3326251)) (node (node (lf 1433745) (lf 105560230330408) (lf 1433745) (lf 1433745)) (node (lf 136902151184567) (lf 1103490770289606676) (lf 136902151184567) (lf 136902151184567)) (lf 15504007331) (lf 3539301)) (node (node (lf 12416360585) (lf 94565114232876) (lf 12416360585) (lf 12416360585)) (node (lf 175926222913568) (lf 7305793433487435923464) (lf 175926222913568) (lf 175926222913568)) (lf 1007735) (lf 125351036780555)) (node (node (lf 11476983971) (lf 102261695512634) (lf 11476983971) (lf 11476983971)) (node (lf 5436432397) (lf 6125012668180596998164) (lf 5436432397) (lf 5436432397)) (lf 140203773386943) (lf 123151745351691))) (node (node (node (lf 188423) (lf 85769021210652) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 9150593983432754987092) (lf 1450033) (lf 1450033)) (node (lf 14967005387) (lf 855785095410728998) (lf 14967005387) (lf 14967005387)) (lf 3473719)) (node (node (lf 5435957261) (lf 1117009263874179112) (lf 5435957261) (lf 5435957261)) (node (lf 105015911211163) (lf 5460866824533992112136) (lf 105015911211163) (lf 105015911211163)) (lf 15504007335) (lf 3424627)) (node (node (lf 6862900449933387776138) (lf 8412553067204515938358) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235326147) (lf 7231790286609372577804) (lf 15235326147) (lf 15235326147)) (lf 2023603) (lf 94563771711499)) (node (node (lf 88859811084653856798556166) (lf 1144016568390074426) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731143) (lf 7305703368091958116372) (lf 7449731143) (lf 7449731143)) (lf 3178761) (lf 1117009264881107028))) (node (node (node (lf 106507) (lf 819749693805658152) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 125351439925334) (lf 1466419) (lf 1466419)) (node (lf 69825498701911) (lf 855785096081817648) (lf 69825498701911) (lf 69825498701911)) (lf 3547567)) (node (node (lf 1812111379) (lf 1144040757645852712) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956091) (lf 7231799291609604079624) (lf 69823350956091) (lf 69823350956091)) (lf 61030076604459) (lf 3539325)) (node (node (lf 990895282651873420) (lf 8265096208204882935862) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125357547602052) (lf 7674539165976971395084) (lf 125357547602052) (lf 125357547602052)) (lf 7986798679) (lf 1008906378532012043)) (node (node (lf 90068884478223274941366282) (lf 1116998268757917760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206673) (lf 999881586956828694) (lf 15101206673) (lf 15101206673)) (lf 3162391) (lf 1144037459110920203))))) (node (node (node (node (node (lf 286725) (lf 1117018061242564708) (lf 286725) (lf 286725)) (node (lf 6862972516324592599178) (lf 8486529200181396406336) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5704933395) (lf 936849887629803542) (lf 5704933395) (lf 5704933395)) (lf 3326231)) (node (node (lf 1269899) (lf 1008900880973791272) (lf 1269899) (lf 1269899)) (node (lf 12550856883) (lf 136347495776342) (lf 12550856883) (lf 12550856883)) (node (lf 15101321423) (lf 7305766433879904206896) (lf 15101321423) (lf 15101321423)) (lf 3293511)) (node (node (lf 12013707411) (lf 8264961094718503436332) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705591) (lf 6493947543058389352456) (lf 69823216705591) (lf 69823216705591)) (lf 13355992207350703931434) (lf 3473791)) (node (node (lf 2214846487) (lf 9371900852629469298742) (lf 2214846487) (lf 2214846487)) (node (lf 43435608825923) (lf 891789696731185164) (lf 43435608825923) (lf 43435608825923)) (lf 16712130743) (lf 102263641669690))) (node (node (node (lf 1597575) (lf 1144000075715117084) (lf 1597575) (lf 1597575)) (node (lf 846773498580123788) (lf 123151745466440) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1098999269653250196) (lf 6494019610548032061466) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3162407)) (node (node (lf 647185) (lf 102260353220648) (lf 647185) (lf 647185)) (node (lf 135802505339063) (lf 1117019159479009382) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101313244) (lf 999907981276201030) (lf 15101313244) (lf 15101313244)) (lf 3227993)) (node (node (lf 954848892909928580) (lf 94565114118188) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7084410014100092207262) (lf 828759097586614280) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 140203773452495) (lf 100059182333963)) (node (node (lf 53330676293663) (lf 1116992771199942710) (lf 53330676293663) (lf 53330676293663)) (node (lf 5436416071) (lf 909828289194442764) (lf 5436416071) (lf 5436416071)) (lf 1941725) (lf 1008911876090232843))) (node (node (node (lf 172037) (lf 85769021095964) (lf 172037) (lf 172037)) (node (lf 7449600047) (lf 136347495776328) (lf 7449600047) (lf 7449600047)) (node (lf 8120967253) (lf 108863999754272) (lf 8120967253) (lf 8120967253)) (lf 3260721)) (node (node (lf 1302663) (lf 123151745351720) (lf 1302663) (lf 1302663)) (node (lf 34638576050203) (lf 1103489671985922086) (lf 34638576050203) (lf 34638576050203)) (lf 1099008066820260036) (lf 3359083)) (node (node (lf 12349243528) (lf 8486529189186280128556) (lf 12349243528) (lf 12349243528)) (node (lf 106115624304824) (lf 8191246156226359771144) (lf 106115624304824) (lf 106115624304824)) (lf 1007667) (lf 9329000488)) (node (node (lf 1017911383730471075) (lf 1026922976333447226) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 182523896823820) (lf 7674539170375017906196) (lf 182523896823820) (lf 182523896823820)) (lf 3187075) (lf 126450682888203))) (node (node (node (lf 1368199) (lf 9150593952646429409308) (lf 1368199) (lf 1368199)) (node (lf 11215841098488869093392) (lf 9371972926716181774420) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122060556353690) (lf 999900283486847014) (lf 122060556353690) (lf 122060556353690)) (lf 3473723)) (node (node (lf 5436088337) (lf 136347495612456) (lf 5436088337) (lf 5436088337)) (node (lf 846779546229620890) (lf 7231754255613330292744) (lf 846779546229620890) (lf 846779546229620890)) (lf 16577781927) (lf 3449251)) (node (node (lf 18143888187405) (lf 8412580088802280210486) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 8781316788803793485836) (lf 15235375299) (lf 15235375299)) (lf 2040053) (lf 1116987273641295883)) (node (node (lf 1035923583015338118) (lf 1026926274868215872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040730831) (lf 7453367392674450538516) (lf 16040730831) (lf 16040730831)) (lf 3326217) (lf 126452897726550)))) (node (node (node (node (lf 548875) (lf 1117019160754192486) (lf 548875) (lf 548875)) (node (lf 837765199679471754) (lf 9150620994035402981440) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728707) (lf 7674728322658879438870) (lf 1728707) (lf 1728707)) (lf 3277083)) (node (node (lf 1946263557) (lf 1144008871808172072) (lf 1946263557) (lf 1946263557)) (node (lf 12550824083) (lf 1026943867457142880) (lf 12550824083) (lf 12550824083)) (node (lf 140202833862815) (lf 7674737344151785357360) (lf 140202833862815) (lf 140202833862815)) (lf 3342667)) (node (node (lf 14161207443) (lf 9150404810258172526636) (lf 14161207443) (lf 14161207443)) (node (lf 106115691405471) (lf 882780298318970888) (lf 106115691405471) (lf 106115691405471)) (lf 15906676909) (lf 85771235426332)) (node (node (lf 4228112411) (lf 100062672371766) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 7010510422517748121612) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1144050661371723958) (lf 1026922976333217803))) (node (node (node (lf 1335443) (lf 774704904928591900) (lf 1335443) (lf 1335443)) (node (lf 1062952877763674252) (lf 136347495612488) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839052823) (lf 7674611231267590848538) (lf 5839052823) (lf 5839052823)) (lf 3309863)) (node (node (lf 385055) (lf 1116994970222805032) (lf 385055) (lf 385055)) (node (lf 105015642841239) (lf 1103478674856214536) (lf 105015642841239) (lf 105015642841239)) (node (lf 1859683) (lf 7674728344649111994430) (lf 1859683) (lf 1859683)) (lf 3342687)) (node (node (lf 10256777044239291965446) (lf 8412670155297269645356) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9371810785588483047582) (lf 855785093397463048) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1958097) (lf 4832165895)) (node (node (lf 10625612834976808796176) (lf 864793388808405050) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535120437257) (lf 7453340366678639755276) (lf 44535120437257) (lf 44535120437257)) (lf 2089087) (lf 1116998269764829248))) (node (node (node (lf 13221568645) (lf 8412670146501176623132) (lf 13221568645) (lf 13221568645)) (node (lf 16040468655) (lf 1026937269984608340) (lf 16040468655) (lf 16040468655)) (node (lf 1549304248956272712) (lf 891820483057057824) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 3424565)) (node (node (lf 1695903) (lf 136347495497768) (lf 1695903) (lf 1695903)) (node (lf 11585104751532957843482) (lf 134703463465030) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 61029808136231) (lf 3539307)) (node (node (lf 10404224882845061103626) (lf 1035922479409578028) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1597507) (lf 5682263784414951669772) (lf 1597507) (lf 1597507)) (lf 13651140118577370775602) (lf 139646432772107)) (node (node (lf 827433) (lf 9150593969139103825978) (lf 827433) (lf 827433)) (node (lf 5436465223) (lf 855765297221861396) (lf 5436465223) (lf 5436465223)) (lf 3285391) (lf 136348770959432))) (node (node (node (lf 9740061023700435124228) (lf 9150611967044938924060) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879702701) (lf 1144030862041235540) (lf 11879702701) (lf 11879702701)) (node (lf 1843421) (lf 7674728331454972461094) (lf 1843421) (lf 1843421)) (lf 3309887)) (node (node (lf 14026940557) (lf 1117015860944044072) (lf 14026940557) (lf 14026940557)) (node (lf 12685107357) (lf 666607513789169672) (lf 12685107357) (lf 12685107357)) (lf 131407143297191) (lf 3219847)) (node (node (lf 1279039888305586188) (lf 1008906378532159542) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 6778593349) (lf 8781325796003048243212) (lf 6778593349) (lf 6778593349)) (lf 8523817079) (lf 837769595577647158)) (node (node (lf 3288670247) (lf 8265096213702441074752) (lf 3288670247) (lf 3288670247)) (node (lf 14966972615) (lf 693636808134836246) (lf 14966972615) (lf 14966972615)) (lf 3211535) (lf 139646433148939)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144050653854679160) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020251149) (lf 9372062987713613070400) (lf 3020251149) (lf 3020251149)) (node (lf 5704818709) (lf 765696601867157530) (lf 5704818709) (lf 5704818709)) (lf 3490077)) (node (node (lf 95118293082253) (lf 954863182198259752) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307581975) (lf 1117015860944126048) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 909831590682116158) (lf 1843297) (lf 1843297)) (lf 3539277)) (node (node (lf 1220629) (lf 8412580083304722071596) (lf 1220629) (lf 1220629)) (node (lf 140200686117023) (lf 6494001586253917896712) (lf 140200686117023) (lf 140200686117023)) (lf 69826438291535) (lf 85767678558219)) (node (node (lf 6375858207) (lf 1008906379203444790) (lf 6375858207) (lf 6375858207)) (node (lf 113263053914246) (lf 7010528436916257636364) (lf 113263053914246) (lf 113263053914246)) (lf 136905708437688) (lf 102261695397899))) (node (node (node (lf 1089541) (lf 9150404801462079504412) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 123152416637000) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 101166210138144) (lf 52232641372183) (lf 52232641372183)) (lf 3244331)) (node (node (lf 1187979) (lf 105558888153128) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651826838) (lf 666609718919331852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789635) (lf 8191246189211708604484) (lf 15369789635) (lf 15369789635)) (lf 3424613)) (node (node (lf 819742003734659206) (lf 9371900847131911159852) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223028272) (lf 999900281473581064) (lf 175926223028272) (lf 175926223028272)) (lf 1941681) (lf 123154362794024)) (node (node (lf 319523) (lf 1008908577555415098) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 8781541968785162420236) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 14093884496544902398014) (lf 116557292929096))) (node (node (node (lf 882786900221427845) (lf 9371900838335818137628) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12819226791) (lf 8412724220483030745172) (lf 12819226791) (lf 12819226791)) (node (lf 14832787659) (lf 828759099599880230) (lf 14832787659) (lf 14832787659)) (lf 3359031)) (node (node (lf 1140957193) (lf 1026937269984591912) (lf 1140957193) (lf 1140957193)) (node (lf 103916399583387) (lf 1103496271069052996) (lf 103916399583387) (lf 103916399583387)) (lf 13208400238163494748198) (lf 3482023)) (node (node (lf 12550643867) (lf 9372062976718496792620) (lf 12550643867) (lf 12550643867)) (node (lf 13356277955) (lf 6493920523659648335884) (lf 13356277955) (lf 13356277955)) (lf 2007219) (lf 837764098019508268)) (node (node (lf 56628540153895) (lf 9150620990736868098106) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989323) (lf 828753600833699860) (lf 6375989323) (lf 6375989323)) (lf 3449251) (lf 1008922873824018516))) (node (node (node (lf 9731907717) (lf 1116978477548781596) (lf 9731907717) (lf 9731907717)) (node (lf 11879686289) (lf 1117015860944044118) (lf 11879686289) (lf 11879686289)) (node (lf 15101304989) (lf 909828291207708714) (lf 15101304989) (lf 15101304989)) (lf 3440961)) (node (node (lf 936845489248239752) (lf 1117018059967332392) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1564735) (lf 7674512142180183867400) (lf 1564735) (lf 1564735)) (lf 2040039) (lf 3441021)) (node (node (lf 846763051944411276) (lf 1116992771199664182) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125908377182341) (lf 7010456379322219577356) (lf 125908377182341) (lf 125908377182341)) (lf 8523800679) (lf 100064618528822)) (node (node (lf 1400875) (lf 9371900858127027437632) (lf 1400875) (lf 1400875)) (node (lf 6510223433) (lf 855766396733489174) (lf 6510223433) (lf 6510223433)) (lf 3326223) (lf 123154631311456)))) (node (node (node (node (lf 1335429) (lf 954848888546983964) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 1035944469373550664) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098999269653364932) (lf 909811792090497050) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3244321)) (node (node (lf 774704907479523466) (lf 1116992771199516712) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 101717107957927) (lf 9371981942711529554020) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510223393) (lf 936856486981271620) (lf 6510223393) (lf 6510223393)) (lf 3342673)) (node (node (lf 14295408787) (lf 94563771940908) (lf 14295408787) (lf 14295408787)) (node (lf 140200551866543) (lf 7305658325498614562824) (lf 140200551866543) (lf 140200551866543)) (lf 13503584176538181550126) (lf 85769020735499)) (node (node (lf 12819095703) (lf 9150611981338590085174) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 828759097855049740) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3113082) (lf 105557948629003))) (node (node (node (lf 4630585349) (lf 9150449837458353291292) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 125351439925320) (lf 4228243499) (lf 4228243499)) (node (lf 6510272585) (lf 101166881308704) (lf 6510272585) (lf 6510272585)) (lf 3457325)) (node (node (lf 1695889) (lf 1116998268757737512) (lf 1695889) (lf 1695889)) (node (lf 16711622839) (lf 1103503964429336596) (lf 16711622839) (lf 16711622839)) (lf 1035953273856082082) (lf 3359079)) (node (node (lf 101165137297544) (lf 1116987273641639980) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115691421881) (lf 7674728314962298044424) (lf 106115691421881) (lf 106115691421881)) (lf 974947) (lf 125353654517800)) (node (node (lf 12013854883) (lf 1116994970222919738) (lf 12013854883) (lf 12013854883)) (node (lf 5033730061) (lf 6272586620770541846548) (lf 5033730061) (lf 5033730061)) (lf 140204243271902) (lf 123154631229512))) (node (node (node (lf 319495) (lf 1116978477548617756) (lf 319495) (lf 319495)) (node (lf 35737416622121) (lf 9371954912317672259668) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967005339) (lf 882806693175001126) (lf 14967005339) (lf 14967005339)) (lf 3522871)) (node (node (lf 2214731785) (lf 1144030862041055272) (lf 2214731785) (lf 2214731785)) (node (lf 102816351084699) (lf 5682227753418909384712) (lf 102816351084699) (lf 102816351084699)) (lf 16577847527) (lf 3252619)) (node (node (lf 1286173) (lf 9150422830154240180278) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 7305577262904345001996) (lf 13624729795) (lf 13624729795)) (lf 1859795) (lf 1008900880973791243)) (node (node (lf 88859811120685952419553286) (lf 9372062984415078187066) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449862223) (lf 7674638249566820237332) (lf 7449862223) (lf 7449862223)) (lf 3211529) (lf 1117009263874179083))) (node (node (node (lf 221195) (lf 864785690750451752) (lf 221195) (lf 221195)) (node (lf 450611) (lf 1117018059967332438) (lf 450611) (lf 450611)) (node (lf 69825364418639) (lf 891813893100847152) (lf 69825364418639) (lf 69825364418639)) (lf 3162439)) (node (node (lf 5570207763) (lf 136347495776296) (lf 5570207763) (lf 5570207763)) (node (lf 35738356211743) (lf 7305586267904576503816) (lf 35738356211743) (lf 35738356211743)) (lf 58830516477995) (lf 3359103)) (node (node (lf 8117414155484147122316) (lf 8412670160794827784246) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276495052932) (lf 747674506507845644) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7986798647) (lf 1026920777309929483)) (node (node (lf 90068884532267569981440010) (lf 1144019866924793920) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123159329751184) (lf 6494001593950499291158) (lf 123159329751184) (lf 123159329751184)) (lf 3211543) (lf 1035953265466703883))))) (node (node (node (node (node (lf 548869) (lf 1144039658134208523) (lf 548869) (lf 548869)) (node (lf 783720904639398026) (lf 1026926275271098432) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1745107) (lf 999900282413105174) (lf 1745107) (lf 1745107)) (lf 3162395)) (node (node (lf 1400971) (lf 1035922479140667432) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 139646433312854) (lf 12282388643) (lf 12282388643)) (node (lf 17114603743) (lf 7305793455477668479024) (lf 17114603743) (lf 17114603743)) (lf 3342663)) (node (node (lf 14161191059) (lf 8412535047308448284716) (lf 14161191059) (lf 14161191059)) (node (lf 96111964126363120197550110) (lf 7305604282303086018568) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 109412288176132714901618730) (lf 3539327)) (node (node (lf 4228128799) (lf 1008906378532274230) (lf 4228128799) (lf 4228128799)) (node (lf 56630151028807) (lf 936825693675978764) (lf 56630151028807) (lf 56630151028807)) (lf 17114783975) (lf 954865381221548043))) (node (node (node (lf 1204363) (lf 7822194192156302082076) (lf 1204363) (lf 1204363)) (node (lf 1062952877965025450) (lf 125351037157448) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 5839151175) (lf 828755800259641370) (lf 5839151175) (lf 5839151175)) (lf 3211559)) (node (node (lf 253963) (lf 1008908577555300392) (lf 253963) (lf 253963)) (node (lf 101717107859607) (lf 9372063008604333998182) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709958095056) (lf 936859785516154954) (lf 123709958095056) (lf 123709958095056)) (lf 3277145)) (node (node (lf 47832447049751) (lf 1116987273641525292) (lf 47832447049751) (lf 47832447049751)) (node (lf 9371810785588751548590) (lf 7231916385199915925512) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 140203773452463) (lf 102258474024971)) (node (node (lf 35736342732817) (lf 1144014369366818870) (lf 35736342732817) (lf 35736342732817)) (node (lf 44535120453641) (lf 936849886958714892) (lf 44535120453641) (lf 44535120453641)) (lf 1941693) (lf 1035933474257109003))) (node (node (node (lf 4630683653) (lf 1116978477548503068) (lf 4630683653) (lf 4630683653)) (node (lf 11879702699) (lf 139646433312840) (lf 11879702699) (lf 11879702699)) (node (lf 8120868937) (lf 111063023042592) (lf 8120868937) (lf 8120868937)) (lf 3309873)) (node (node (lf 1433735) (lf 125351037042728) (lf 1433735) (lf 1433735)) (node (lf 32439015923739) (lf 1103489672657010736) (lf 32439015923739) (lf 32439015923739)) (lf 1892455) (lf 3391851)) (node (node (lf 1269787) (lf 1026915280154820652) (lf 1269787) (lf 1269787)) (node (lf 106115624304816) (lf 8781541966586139164680) (lf 106115624304816) (lf 106115624304816)) (lf 811091) (lf 136348502523944)) (node (node (lf 827427) (lf 1116994970223034426) (lf 827427) (lf 827427)) (node (lf 182524299477004) (lf 747678904554356756) (lf 182524299477004) (lf 182524299477004)) (lf 3195139) (lf 9060565064))) (node (node (node (lf 1630343) (lf 9371954881531346681884) (lf 1630343) (lf 1630343)) (node (lf 11215908654132681342992) (lf 9150621005030519259220) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122060556288154) (lf 1071957877524906022) (lf 122060556288154) (lf 122060556288154)) (lf 3506491)) (node (node (lf 5436219409) (lf 139646433148968) (lf 5436219409) (lf 5436219409)) (node (lf 855786745484361882) (lf 7305541231908302716936) (lf 855786745484361882) (lf 855786745484361882)) (lf 15503777959) (lf 3473785)) (node (node (lf 1279039888305635348) (lf 8486367065097252634678) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1613893) (lf 7231799293808627335180) (lf 1613893) (lf 1613893)) (lf 2007269) (lf 1116987274916986924)) (node (node (lf 1035927981061849222) (lf 105560230395968) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 7674728321559367811092) (lf 13893198023) (lf 13893198023)) (lf 3195149) (lf 126450683002891)))) (node (node (node (node (lf 286739) (lf 1144040757645852683) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 9371981922920320254016) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 7674737329858134196246) (lf 1728659) (lf 1728659)) (lf 3293467)) (node (node (lf 3020136461) (lf 837769590141796392) (lf 3020136461) (lf 3020136461)) (node (lf 837769598262853778) (lf 9150612004428334268512) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 17114587343) (lf 8781541988576371720240) (lf 17114587343) (lf 17114587343)) (lf 3440973)) (node (node (lf 12013756563) (lf 9371765739143089799212) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117051) (lf 891787497707929608) (lf 140200686117051) (lf 140200686117051)) (lf 1957999) (lf 837755296490422283)) (node (node (lf 6375596059) (lf 1116992771199778870) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 7674593209172499939340) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2039929) (lf 1026922978950807610))) (node (node (node (lf 1597587) (lf 9150359765465805717532) (lf 1597587) (lf 1597587)) (node (lf 1062952877965025420) (lf 139646433149000) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 52232641470535) (lf 8191120065332397817882) (lf 52232641470535) (lf 52232641470535)) (lf 3326247)) (node (node (lf 647199) (lf 1144016568389681192) (lf 647199) (lf 647199)) (node (lf 135802505322647) (lf 1103489669972656136) (lf 135802505322647) (lf 135802505322647)) (node (lf 6913040483) (lf 8781532989073698357310) (lf 6913040483) (lf 6913040483)) (lf 3408225)) (node (node (lf 84023517546408279781031942) (lf 8486457131592242069548) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9371806279240076607646) (lf 882806691161735176) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1958065) (lf 9060286504)) (node (node (lf 10625756950164884652048) (lf 8412580091001303466042) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4899512329) (lf 8781505939988143390732) (lf 4899512329) (lf 4899512329)) (lf 69826438225983) (lf 1116998268757737483))) (node (node (node (lf 10000375941) (lf 8486457122796149047324) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 116555346788436) (lf 11745452199) (lf 11745452199)) (node (lf 14967087315) (lf 936857579513495584) (lf 14967087315) (lf 14967087315)) (lf 3473717)) (node (node (lf 1695919) (lf 139646433034280) (lf 1695919) (lf 1695919)) (node (lf 11585104749883086422042) (lf 134704134553680) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 65427854647335) (lf 3285391)) (node (node (lf 102815008792731) (lf 9150620983040286703660) (lf 102815008792731) (lf 102815008792731)) (node (lf 4765294659) (lf 666609712812425228) (lf 4765294659) (lf 4765294659)) (lf 2023669) (lf 819749693805658123)) (node (node (lf 827437) (lf 1026922976736215098) (lf 827437) (lf 827437)) (node (lf 6376005711) (lf 882786895388737556) (lf 6376005711) (lf 6376005711)) (lf 3293443) (lf 139647037456456))) (node (node (node (lf 9740205138888510980100) (lf 9371972895929856196636) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460911) (lf 9372062998708729348180) (lf 12953460911) (lf 12953460911)) (node (lf 1810645) (lf 7674737338654227218470) (lf 1810645) (lf 1810645)) (lf 3350935)) (node (node (lf 11879456905) (lf 1144037459110920232) (lf 11879456905) (lf 11879456905)) (node (lf 12953559213) (lf 828743704423596040) (lf 12953559213) (lf 12953559213)) (lf 9076870067985174806694) (lf 3375485)) (node (node (lf 103914386186389) (lf 1026920777310076982) (lf 103914386186389) (lf 103914386186389)) (node (lf 55531042054213) (lf 6125012663782550487052) (lf 55531042054213) (lf 55531042054213)) (lf 8121147495) (lf 864791188308672523)) (node (node (lf 2751782921) (lf 8412670166292385923136) (lf 2751782921) (lf 2751782921)) (node (lf 16040714439) (lf 6272586621870053474326) (lf 16040714439) (lf 16040714439)) (lf 3244303) (lf 1035951068658057312)))) (node (node (node (node (lf 1106053) (lf 1144050653250650123) (lf 1106053) (lf 1106053)) (node (lf 3288702989) (lf 116554004594760) (lf 3288702989) (lf 3288702989)) (node (lf 1531270608053633044) (lf 855768595756744730) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3522845)) (node (node (lf 6346382602072256233604) (lf 1026920777309929512) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512784544503578662) (lf 1144037459111002208) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338129) (lf 936853188446388286) (lf 6510338129) (lf 6510338129)) (lf 3178833)) (node (node (lf 1946329107) (lf 864785693569187884) (lf 1946329107) (lf 1946329107)) (node (lf 105015911309487) (lf 828753600028393480) (lf 105015911309487) (lf 105015911309487)) (lf 69826438291503) (lf 1008892084880637963)) (node (node (lf 10671579287) (lf 9150593966940080570422) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 7305676342096147333132) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1040507) (lf 1116994970222805003))) (node (node (node (lf 872488965) (lf 9150422815860589019164) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 1117015860944044104) (lf 4228259887) (lf 4228259887)) (node (lf 6510272597) (lf 855775192826560544) (lf 6510272597) (lf 6510272597)) (lf 3260715)) (node (node (lf 1187975) (lf 1026926274868150312) (lf 1187975) (lf 1187975)) (node (lf 9076653868811560468630) (lf 1103473178103300116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15369789603) (lf 3457381)) (node (node (lf 10134659209) (lf 1008900880974135340) (lf 10134659209) (lf 10134659209)) (node (lf 175926223028256) (lf 7231979435594699227144) (lf 175926223028256) (lf 175926223028256)) (lf 1712305) (lf 123151745089547)) (node (node (lf 352291) (lf 1026922976333332538) (lf 352291) (lf 352291)) (node (lf 113263322349706) (lf 8781650055176219508748) (lf 113263322349706) (lf 113263322349706)) (lf 140204310388927) (lf 9060401224))) (node (node (node (lf 1105927) (lf 1008892084881113116) (lf 1105927) (lf 1105927)) (node (lf 16040452263) (lf 8486511196778003169364) (lf 16040452263) (lf 16040452263)) (node (lf 14832787611) (lf 7231916401692590342182) (lf 14832787611) (lf 14832787611)) (lf 3408183)) (node (node (lf 2214731789) (lf 1035944469373550632) (lf 2214731789) (lf 2214731789)) (node (lf 105015911276715) (lf 936856482887630916) (lf 105015911276715) (lf 105015911276715)) (lf 16040911075) (lf 3359091)) (node (node (lf 12550660251) (lf 7822257256844736544822) (lf 12550660251) (lf 12550660251)) (node (lf 13624713411) (lf 828743704692031500) (lf 13624713411) (lf 13624713411)) (lf 2023651) (lf 864785690750451723)) (node (node (lf 56628540137507) (lf 9371981919621785370682) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449731147) (lf 7305658332095684329492) (lf 7449731147) (lf 7449731147)) (lf 3547567) (lf 1035944469373550603))) (node (node (node (lf 79174032212100) (lf 1144000075715657756) (lf 79174032212100) (lf 79174032212100)) (node (lf 12953460881) (lf 1144037459110920278) (lf 12953460881) (lf 12953460881)) (node (lf 14832803997) (lf 999900283755282474) (lf 14832803997) (lf 14832803997)) (lf 3506497)) (node (node (lf 1204243) (lf 1144039658134208552) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 6124994647185017716744) (lf 35738356244535) (lf 35738356244535)) (lf 2040037) (lf 3473789)) (node (node (lf 990878240020267148) (lf 1144014369366540342) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125358554259650) (lf 7231817308207136849932) (lf 125358554259650) (lf 125358554259650)) (lf 8523800663) (lf 100061329932299)) (node (node (lf 58827831877675) (lf 1008911876090413120) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396644407632502259728) (lf 891795194289324054) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3195157) (lf 1117015861950873696)))) (node (node (node (node (lf 1597573) (lf 85767678656540) (lf 1597573) (lf 1597573)) (node (lf 103915460059277) (lf 116555346772040) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098999269653364884) (lf 936833390257373210) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3277089)) (node (node (lf 774704907278172292) (lf 1144014369366392872) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107957911) (lf 1117018059967381604) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401457250336) (lf 999906881764573252) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424597)) (node (node (lf 14295474325) (lf 1008900880974020652) (lf 14295474325) (lf 14295474325)) (node (lf 140200551866527) (lf 7674593206973476683784) (lf 140200551866527) (lf 140200551866527)) (lf 17114718439) (lf 1116978478555529244)) (node (node (lf 14966579351) (lf 9371972910223507357750) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 7305703363693911605260) (lf 44535120453701) (lf 44535120453701)) (lf 2007277) (lf 954868679756480523))) (node (node (node (lf 1409392645) (lf 954848888547246108) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 1117018059967332424) (lf 7449468971) (lf 7449468971)) (node (lf 8120967255) (lf 891809487940616224) (lf 8120967255) (lf 8120967255)) (lf 3178801)) (node (node (lf 1302667) (lf 1144019866924613672) (lf 1302667) (lf 1302667)) (node (lf 16711688377) (lf 1103489670912180246) (lf 16711688377) (lf 16711688377)) (lf 1876069) (lf 3408231)) (node (node (lf 10067542152) (lf 8412724198492798189612) (lf 10067542152) (lf 10067542152)) (node (lf 106115691389105) (lf 8191237149027105013768) (lf 106115691389105) (lf 106115691389105)) (lf 974899) (lf 126452897726504)) (node (node (lf 15235080355) (lf 8412670162993851039802) (lf 15235080355) (lf 15235080355)) (node (lf 5436383245) (lf 7010456383720266088468) (lf 5436383245) (lf 5436383245)) (lf 140204243271870) (lf 125353386082376))) (node (node (node (lf 581639) (lf 8412724189696705167388) (lf 581639) (lf 581639)) (node (lf 35737416605737) (lf 8486529211176512684116) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966939803) (lf 891813892429758502) (lf 14966939803) (lf 14966939803)) (lf 3359035)) (node (node (lf 3288473609) (lf 123151745466408) (lf 3288473609) (lf 3288473609)) (node (lf 855787295844221098) (lf 630578716770140168) (lf 855787295844221098) (lf 855787295844221098)) (lf 16040911047) (lf 3375481)) (node (node (lf 18143888236565) (lf 7822284278442500816950) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 7453151215494289850380) (lf 14161600707) (lf 14161600707)) (lf 1859763) (lf 1026915279751708683)) (node (node (lf 88859811120685952352403462) (lf 954868679756546112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448523) (lf 882806691967041556) (lf 14027448523) (lf 14027448523)) (lf 3227913) (lf 1144030862041055243))) (node (node (node (lf 352267) (lf 94562832187432) (lf 352267) (lf 352267)) (node (lf 483379) (lf 1144039658134208598) (lf 483379) (lf 483379)) (node (lf 12913153249393488019486) (lf 909828291610361904) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3211591)) (node (node (lf 1812127763) (lf 139646433312808) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956087) (lf 8781325793804024987656) (lf 69823350956087) (lf 69823350956087)) (lf 13355992209000575549514) (lf 3383707)) (node (node (lf 990895282651824268) (lf 8486457137089800208438) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1026937276495052932) (lf 765688905285763084) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7986667575) (lf 1116992772475125814)) (node (node (lf 96218878664867) (lf 8412724209487914467392) (lf 96218878664867) (lf 96218878664867)) (node (lf 1728595) (lf 828753600967917590) (lf 1728595) (lf 1728595)) (lf 3227927) (lf 125351439925259))))))
set_option maxRecDepth 524288 in
private def p24996 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x187e367861e8c471bb4311459d8df6167237ac6f90b391bc6378859c8daf1bdc2ce45cb8dea16722a6c6d70a9900562e580148b93172400a4dc7858a063411e83069b8b0944187820c9a3f017468f4d3781fe016c69b4d8f87c2363a6b9c0651ae516d62cb85b499eb021c67a4cf7810e33da664c0671991027e041809e83c701940f143b781120eda0f5c06503d5079e03281e683cb01940f241e980ca07a2106c087041908160438204840f021c1034209810e0822660c0871981082e043820a883f15a420f413580c604d204bc083012d0276041809c898b159c26244258ad21092210c569084110762b4841c884715a421145958aca16520adc08502b50e6603383988737019c1cd4cdf86ba337a4f1c06513c5356612c8d588c7b1b5431e45df8bbe1b743218d2c9b8707c4696417785de089a0bac1770b5205d26e0c23701c60ccc131463583da09922ffc6350dba17fc6c0c18d00ba0a546c04dbf8666099a1cec067073919ae6a0866a8cdb1aac336468d8cde1a32303c6eb0c0d36f603d80d9042e01040484dbb820600ca6d5c0651b5536e6018837e826304c40894cc3810e330a6dbc2530a5117c61f18538816717c40594db58046007403b4db381e60f840684db181e636be1f180d09b5b0ccc0d64dab89c20792219c433085f10bc6624da98cfa176a2e8c059010217446c84da78c1219fa6c7c0651b1d369626886d90d7d362e1a98d8a9a3f08ec68f4da381e6367a6d0c67f0d131bb43444d9f810e091c0684d9d84ea034269fc0b31a7e04aa6cdc06504920342003c059000d366614a86029b2f0a546a645f3816617cc6cac6ab0da214726c8c3cb00b20d4c6c84d9380b236461d3838e8bdf02cc2f78d5300e1363e273839a800f001c03745f58bea02ca6c6c0590255362e27d83b499ab126c66a45eb8bd602ca691cd2303b51b6637986d90a99223e17d888e9b1312541fb4d8780b207bc01d806c9b0b09cc1a34d839aa6190a6a3c0dd03e208d43014d2d866609a2316c49b07ed180e02c86030d5618b40ec800f000a34b2301c0590bc6180c6a34d31841e09e22e3c015016634c42e346398d5618e2343c66f0d0d17b62f680b299ab02cc1fb8cd50bd5360607f812883f30b140fc4d7f8332092c1954d7d80fe07e26bdc2fb066935e638086618de619826bbcd410c3935d60cc825506550e5603383e106aa0e522f4c6390d5617a22e7c639002a1aac2e74d738492078a6b8c5911adf167437086f30de135b668682909ad7143c2774d69857e0d126b3c56d0b2135960f68cf28dc71b943714d638be602ca6b0c2b90689357e13f82908b6b15dc23d85b49abb06641974d5b85060c1416545f78bee1bb42ee4d5987ca0342318c6eb0c61355e0dc84cd03bd18a636e86289aab18746a9c6dd0bbd353602d80b31a7e04ba32fc6ff0cbd343668685908137020c04d45e78dda179a68ecd1d04c933162a6859d198a1b5a69dc5d90b69343e2ec8d0e8c671bb4319462580ba35322e9c049009605f22e8c6870166174c2fa45c58c4a18b42e285d10bb61a1469d4d518bde02ca69dcd3b00e11a0636e86809a9f18b435586849a9b06e40ed4d4b86a610d41c94d4981fe17326a3c06d000604a26a2c08907be03426a1cd3f016517362e680b29a831b742ff4d3f8bfe1b742f745cd8b9a17c269ec0b30be6099c323c5d10c8d34ee003838e8bf71bac2fd4d3980b600ec06e8d1b80da18360598d1b0bb51806367860c8b9b173430081288133020c04c4d299a52189269bc18b025134d637586249a670ae41a546098dda182233ec6eb0cf934c637685ec9a5f18640d7462b8c021b3c3154d2d825201b4695c5fb1a531bac2ed4d21810e3482693c5d10c59349638086c78de61b1a691c62d016617442f94d2184a2082268fc1b903b13476059863f1a371bac2f54d1980ce0d541cc4d17809a333265fc5750dfb16cc2ecc6fd0bb21bbe377859c865315b465f43278652032c193465d8a3e16fa2ebc5d70cb934560de81bf0ac5344e27a89449a2316042b282bf0b29343e2b68d008dbf1b7c32f4d0d8dc2192e379864a8bab1b8c2ea86750669342e12d83348d5f16142b282bd0b29127e2ce849f0d5e1bc2684c5850aca0aec2ca4d078af216d2682c6710cab1bfc32a46af8de61aba681c1ab066d34062cb85b48c9b193419b85d50ce933fe1488ce18b3a33843264cfd84fa075414b46db8db6153234fc6e50d3d33ee2c085be8dbf1bfc36f4cf985c20b8c1458206897b12f42b142778dca1932137c27704de034225ec02d005e12f267bc251040933d6127820699e715e417f829699e30c3c1704cef84ca1894375863e99db0bac1724ceb85de16aa674c0670729339e3418ce58d9e18021cbc39719c7136427185628187030c064803299c31b9437a4cdf80ce0f9c1ca4cdd87e2034266dc93d05d6271a66cc5650b02165266bc06100ed3356375869699a712842d54cd187c2333e0338355072d333603080f100ed332e03083e1072d33261f08394998f167419a86f10de619ca662c6ff0ddd330e1298208998306ec10246b38de61aca65fc5910b661b7c65ec6ff0df9102e204840b006532ee2cd828305ee0b224f1c1bb049e07aa4f0c9e1087e11044f149e193c211244fb4cb9997225ac2248986997310fc220896c996f27ec501843d13d1) (q (ReplayFast.packedGroup 6 0x38c56f4b49893212745a44e8383320b6c0ad4be18aea16ca5efcbe1075a2f7a740c3ef073539fe73d80d1010a0b9273ec3bb07722d6a70ece1d0719364e0238d928a3713ec28d4e7b810e0944068411b875e105408d806e8bef03e407f8b4c823717dc08d4e798a16026a69fc05b1a7d35f60db82151af939de25c858b0ac539d611981b7042207ea739c0cf017a39c66da81e49cb3065c08481349c630f9c7384d43830a350c0964cf783320b6c1288324901f0b6c67b480b84ee19d23fec309050a0b7a1a2c47306891f5e23a84a48f8b11cc2d5476388e6107238dc10302b50b3e167861500fa01ec3b1871b02d604543e28e5d0fad1f163b18e590e350b3e167880f0b2e1bd23b1c76308e238c23b1c7c510160bcc3b181cf0ff938c63e2880b0aca38c42d54e7186ba0e72737c61702d50d1625584a5069637cc1a24e6d8a1a16aa731c5651cc539ae203841c9cd314242d54e678aca39961798e638a1616aa1c0c5970dad0dde1bb801f070139862cb8e5f8d421bd23fec4f70ff9359613e82ff1aca0cd272ec46f080e107a72dc2fb0599396603e807b0f4d395e37786c50a05395613e82ff0531141636b86c90a09198e33182771abd394e37185909c7f01f403f8e3e9ca311c47264e4f8c2a1bd2726c15508c9392e13d82909b3b12dc25a80328fe3101c23147e784da3672385c2eb0b550b3e16787f1090e1f9c2ac85bd0a4211b43858079081a392c1db84669c9715642de85210a4617040cc8e469c93148c2908e4781a20fec2534e438a46034271cc46d090e129a3f3c2cf0fe2121c23684a7059e1fc424387e70b7a148429185c108da1c2c03c83fb01a2066423247e78b02202c3e2c7e708821f1271bc3c307e6129a6eac11f083d202630a87a7823205aa3c8c6c90dad0b3e40485991c72020403f82cf1baa167437786170d8a140c28785bf1c861e9c2388e46859f20242cc8e311c7201f4040807f0b3a1bbc30b86690d8a140c2828e2f0a1e15243fe85bf059e159c72187910b5638dc3d34e479c761c6a722c6ef04fe197c1674e4380fa01fc17a82cd061e1e42720c2730a7138fe13f82ce9c6338c436288090b321bba717c08100fe38ba71ec5b905c138ee03e807b1c6938e63f38581087e202a71bc07d00f60bb438d8e35835605a2719c3e307f60342718c08100fe14243fe88091c5f12c42824d5d84a20b6c6ae4e2d80ba1a143408d271aa2002c0ed4e2b81020f5c2f54e2980a20262713c38f1b5201c2712c05b086a1bb4673812e9c4705940484307846e0ccc1834e21846e0ccc70fcd630cda0c1a70ecda900dd386e1d483af190d38660cb810902b537ae0488deb035d385e0778e15809a335a709c15b0222118a295c52b0b5513ae1f1849289d313a427585629c2311dc2d5436186c20d7c2b14e0f9a52076a706c5210b79361e0da8d871a520762705c59b198d38261e785ea9c0f018c0ce80d09c0b0d042d54e03876201bc700c5e50d3a0fda697c5fb1a5d37fe0ce824b067e0a8c1924dfd819e0ff26fdc1a1064937e602780989bef0bcc285822c9beb0c340684df3849606846d84df1834233726f7c34f071937b608081349ab306740318d589bd7179c30d4de987da0e7266ec25919b9379e1f6839a9bcb0d546f1c3ed19d1348e0718165007e348a164c27f0591378636b86910789348e1098d229bbf12740d74ddd89be0e7200ac12b19ca00526edc3e107f9376629985aa9baf16ec2944dd58cbe1bba6e9c35519d137461aa83789b9f00c41bd4dcd8aca16aa6e5c04901d2335a6e4c435025d36ce2f58d2e9b27105408d4d5b9ab60c922f4c5e90121363616183249b1715343244d5b84b216f26abc3e10739353e0248098845319e42ce42258452169c1124d4b8b7609641964d4786620b0269dc0ed013134e6076809a9a5b0d541be4d23812217a40fd4d0f8b3a0d6e33c833686b30d6c1ac85629a0f01b46958d36996f0a5c32a8648856b17642d842b18562156c15a49e19a9e0e3a37fc05d1a451bee2cb8d3a872f019c1cb45d187a617422e2c05f0b891be60c28d3883f301fc0fc462d879e18b237bc2371a591bce0408d8a8de3017c6ab46ed87aa352a375c5971a1d0ca62cb83288dcb278465b407780ce01da36ec0671b651b6e0c28d8c8dab06146a346d3879a364a368c59b1ab51b3e2cb8d0680e30164038406d80b201b2037c05900dd01ce02c80728a0f166428345038b32140a282c5990a0914062cc850089ff166427f41d980ba07620fdc07f03f5052603e8148829b01f40a6438f80be0e3a048c07b01210e3602f838c8727017c1c9439180be0e420a5c07d0295077e02e81de83b701740ed41dd80ba0772097c05b025d04ae02d812a825b016c096412980b604a20fec07f03f90ed604083b48b63165c2d842c98b360b22167c59b059d0b362cd82cc8597166c16545b38b2e16ca360c6e50db51ad637286c08cb31b9432c46b18dca1ad2352c6f30de1172636e85c88cf71b7435245f98dba17e22f5c6eb0bd519e633d86788cd319ec33446538cf6194a30bc67b0c2d1a8635886a08d271ac434946158d621852364c6d50d911b0e36a86c28d231b5434846b78daa1ada2a6c6ff0a991b1637f86c48d7b1bfc35e466f8cde1b4a356c66f0d591a76337869c8d571aac36846a98d9e1aa2353c6cf0d4d) (ReplayFast.packedGroup 6 0x3a9c59f87ad00ad074e175815a80af1284033806100ae074c5588efd15ce0e8457241d380ce01940308025002e2d141bd8efd15ce2b8429b852d09e22b8c39f8ae880af019c032806300c2015c012801700f6074c58e8af716120e8429b852d085a061406b8b1b162a2c841bd823907b613dc6a182170526351c69e41d380ce0184012801715f60dec25f87e5161e035c29b8b29036a01040f68217046a074c13286230c811f9600b802506f614dc29684f115fe10b43f2807b00c2015c1c384cd16262cac0c280d7046a07b4583c2171a392bee03380610a6e14b457d8b07167613345a04b0780ce01841d08b0716512bee03380610a6e14b457d8b2707422ca257dc08b00f6019c031806100ae08d47428b0716762bec5868b41085a06141ed8d3f160200441c94b0780c2022c742806700c60e840218afd161e061458382171bd52c1e03380610042005c0ae8161024a2c1c22e87629dfb02dc00b8efc9e1318a40ed4ab180ce018455883a1155d3b660f68ed89a1b34340fb4b45804a005c2b4856706f92cfe0338061168a0e8459f8f07894a3c16012801708360de2781c155050a0b82771c5891dc514fe29f82909dff1eb43bc8eff0fed3c0632581f69dff11043f04b1f80ce019458f8c6e9dfb3a2c6ec4efb874a2bd2580c6830d0233946a8800902551eb624a8b008e3f1c7c0d587ac9df312bc2604c1b84823662580c77916012e161d18c9c96f32de460d816317092de60b2815f16f13bde2fd81289cd3159c7344e89852a09046a14b01889210f43f44aed819200941db4aeb83163a2256fc0c7018a2b7a19ec33d05812b7e19e832c95bb2b745768adb02c22baa56ecadd15be058c5804add82ca057c56e4ef5980e2cc2713c013000a389a774c2ed1dd13b8617782730695301e1d383ad19312cd627b81cd0f7d1de677086af166a1de40338061004a005c27b8c07074a0ec41d5837b16753006033806500c22c745f9c1f318b12cd63bc8b1f00ce01943dc849d1872019403187b7085a2fca58fc06700ca01841d283b116391de659a82bd1dc21de406480b707fa019c032806300c22c7c6008ef918dd3bce77987b908721f82779c43708861eda770c7350e5e10f43994779980e13d43bc843d1ded1fbe6c182648ef31de40ea87ee994b03240628ef295ff019c031806115fa2bfc57c873f899a07b439f4c078ee213d47704b3580c23bd459a8ef500c6019c6528c071df30ea421687b69def1f943ba81d50e653bd606480c50b2a3bce2c084929de3077c315812e9ddf0bfc3678eed866a3bae33c87069dd311c40aa81789dcf0ba41a34ee588e216aa771c06500c60c6c14282b69dc307543e14edf819202dc1fe4edd88821cba76dc5e10d060e9c003838c860f061c1834ed9846a1bfa2e2c5c503b507162ae856103893b5e10682071dab0a14769c2eb05c13b46238817e9d9f0d3c1d0838c9d9b216421f885e9d9706d4764c24303b5108600f8025005600c420584209d8f030c1ce4ec587de0e726ebc0bd0176375a761c5890b7d3b0611c80d91aa13afe02d81931ac53af61b285629d7702dc05a835700a600ca75cc23b03bd3ade0dd82069d6b043409a45198a3218ba759c1fb0c76146633785189d6305bc38d4eaf8ac63ab61f58365076d3aae36b86c909fd1ff617487fc9d53009400b837a9d4f018c030813e9d3f01940f2802901a13a7637086b309813a6617485aa9cdf147c707c5870b792f2625884c0977f11d425347938b120c442e0478f86da13021e3c08f0dae1a441e3476d85fe0cda3aacb1718ba0e8c62f475198a6318427d8c668e53383c038417582ea1d443aa876d018200a40f18729177e07543c984f103961e3a5dfc7550106021c629821517152ef61dc8c5c97030bd432ec5870cb92d9e5c08b6b07722d9a5c0c3bb077a30323fac3530b8d1d4674e81750b3616743298d5f022a05023a5c46d177905d615f874b02ea1fd43ec875116ff15cc2cd8d7096e71b842c84b238106021c11647f582ea1d543ecc2ef0106021c1398e9883ef09f4148417582ea07da386c2f1177d07de0e4872882eb05d40fb81c90e1a1fd45bf43419cde16720fbc341057e1d2c0fb846f08da1f6239ec1ef03da2c8a1a0c17506823a9c284873c8683020c043808506822e0474f8083010a08541088b7297030cf45e487f516fe0b145c04bc983921c3239ec1c9039e1cf25dec089010a121c2334b7f810e2ef45bf816102c62f225bfcbbd0106021c5a9815f16fd3a9e04480850b56154c23447f59d421fd20bac083010a05d408a8ea59abe194c751c59b0b393a86044808508de1d9a74fcb71042e30923b3c40708d11d2e3b381c90e951d9e3b382ef0106021c3a581cd045a14344024e9d817e009c09a44d789ae158a74dc4790d9d3a66285822a9d2f1b243324bcd8dae1adc2604bbd8106021c0428b71182a05945de47918f2214025c0c083010a2dd65ba8e97179a058c5c04b7596ea305a3fac027003204923ecc7d9088a1fd25dfc083010a11d40bd4b7b82ca057c5bd4b75977e05945ba4e9782be05845ac4e95849e06ec0f24d2b9a5604a2749c8d506da230265fc5970a2232fa748c1c10386158a747c56303860b92746c07f0466358a745cd3905e602626d0c3d306a60e4c6d083b49d1303fc69f4e8781020f542f54e8581b2))) (q (ReplayFast.packedGroup 6 0x298c14884411689398623684a290b707d479782eb07663dd46e6846d09ea3dfc785837114e6218c21b885a94e704647308f2d14e539862008437082e398454b4f7f9efe3d1c53d843715193dfe545843714f13dd60fa8f2f07663dd47858f55155221d4542859702320dc42008bde9eeb0ecc7ba8f7d88da12927bac1f51eea3d767ae8a8e9ef72a7c21d8a7a9ef30a1473b4f7786c60eda7bac445087629cc7858a709ee716643524f2f88e20554797435b86b61c1a67accf50b81215e21d88569ee30b0409e4eab8b3212c47554f4b8ad21c2a508c875142206ac7a54131823a04c27b7c0cd065936ee044841d083e0d5c6dd4f6d80ae1f3a7b5c0570f951e6e02b879a9ed3015c3e34f4f8b32172c282869f095a3d3a7b3c25103320caa7b2c4010d813d8e17a8d009ec310fc5264f5f887629c27aec43714f93d6e2bc82ff0b653d661b38bc896e71664259856f0db22dca36fc2fb1ace1b7c1644f578b0e13ba7aac43b088e28aa7a9c4451ea310ec5394d8b84fa362c0fb4f4f882e0d9c2624f4d9c963b4a7a5c2f506362694326c64d03ed3d262cb8f1e8a7f1a942e586e104ee14fc2c84e5f8d42105a5efce5f082d2bbe5ef8aee9e8f12cc2824a17887e112450b4f4594023d0e2228a109e8316047064f379e6e383279fc1f710160cea79ec56305ae170279dc5c10ab63b4a79cc5c11e6f153c2d54f3587d614e2646cc8d02853cce1c484d08a0f12cc28885069e630bec4e84f2f88ca154c3854f2d888610dc5154f2b94b229ac794c43f149d3c9e08c8f229e4b167428286530a920a42791c5cb1e4309dc0fb4f1f8d4a1b846b34f1d8b323c2c2e5850514aa217c13b854902320a426a1c05b1a853c6e21b8a848a0b16642824f1985720ac278ac1ab02cd3c1678a85991e0a3c5e526843d14353c5650f843d149d3c4e0dd824f04193c462c085c09e1f110c222843714593c366bc85b29e1716647824f078a960a42722c59b1c893c162588504868304641a04169835605a272bc5991cad37ae06b8dea9dff067c09a4b3f81c22cfa76dc0e11db53b0603d8ec09dfb039c1344efb81ba06ba712c1931c49348e1198d228ba303842e84b4181062d0276fc18f029939e60768e789c4700fc71141f9847a07e2316c0e50c591bde07186f68de70f4c37946f1847e1bc2376c05f0dd9339e2378ce6991f06f46474edd85fe1b3a6a5c1a11a953a2e0768e8a80ef03bc03b4cf185d233c257dc4db15f533061278cc0844308847644ed98a163b2476c80bd1c4e027276cc50b1d920edc713801f013d3b266c38ea901353ae61db840706ae108a726c3b700620d8c726820a9d53007400f8e9d840e033c1db4e858b4a16f42e1855905b61192732c4cd0b8934f62858d3c9c4f169c2d28e1b82aa3706232856105c934f62848d3d039a07243af4d87817602f41038d4f80620eda6a3c3f104a6034269ec73b039e1c8a0b4c59d0c2e05a267ac55b05bd339e0aa8b1e99bb0c447614cb5849207a2647c29d03cd32366f68144990b03b404e4c4d842237022e2ce270b89300e0dc8eb897e711cc20f4b498af615c42bb8aa6968b286c08c8842968301840748cdc967f0ec424e83f6965718ac0964b27836a09040ec4b2181d2353a58fc40708c92c6e25d8032962b0cbc19682e905c92c4e26f8ec4961b06ec67a4b0983de2fca57fcaff039207344144aff9032073c4104a0388ea39924f6caff13da10ec5014aff886e10fc4f94afd833a0cb257dc5570aa2157468a8af3849207922e3c07d01fe062c2e347e18ade12bc74e85908fab1f843ea843f0fa51f86222843b0fc12bc613e8cc495d313347644ae78bb601b2572c1b51db12b8e0c280e31a7d2b861498cf69593147419f8ac883a7339c1c9405780ae045475340b7886a04aa00bc0c5016e008400b817103a6025a56fc537173d2b262d6832c8fcb39741bc47478bf2182a39fc025002e11cc1bc47358aba108a399c2950da90cf60da81d880af1ccc012801700ae11d423983790042005c092806700c20cf457983af17c50cf61d483a115e1015e76f873300ae11e43a384a90e6a0cf403380631de60ebc1d88cb3181e106c21587d28e6b11e425480611de60ea41d2842907421f4c20d8b3c8e67015c39a87e50e662b2423c8061074a10a4251873e9593019c030847900c62d0c57e84970856128c3f0473380ce018c1d48b1f0762303c646842b0e652ac606f81f1046a17ac69f85db000601b2399c1f10e651f9676f80570f5b11e4252474780ce1d1c1d483b117d11d1e03380611df62bca39ac05708f2018429b84a30e6a0cf421483a50e7f1f8424c8b108e6b0ea458f81ef0e6610f439a433d88f2019c0318061161e2d2457e842b0fc1015e02b83a9067912fe0dc86fe867b3a9c77f805700ce0cf41d783b1097e32ca312c23b0c490cf60318061067a050a311c1ef1b0d0cf602b83af1dfe3a9c31184a1067a1eb4754873f09ee1d1c76e87328f5b1284033806500c631346048c6b15a21b5414a8dd9052632ac2438ade867b14b429b806700ca018c5648e1b18b2300c61f8c8f1bb23aa406e8185048613dc0f78d871b320a4c19e8c848e7f096c0f88c008c47019c1d78f071969015e77f8ea700ce018402b862316860eac25f8b3a8c4701841d283a1167a12fe78284aa80af018c03081431dfe) (q (ReplayFast.packedGroup 6 0x7d466f83b305aa151c2db850510ea2aa454f847105da05540be859706e2119408a86f507fe397a282cf0b0a0a395c43684ad0966143c2388155153613bc2ac84648a8f022c16a8339038616dc2a38a091093073c48c4547811616dc16a83390386151c4bd42d59b0e21241db803106c6081c12382530a720ff42368dcd05aa11924bdc951039e2a7a424c0cf0f5309e479a454782ba07d41d988490a8e11b478e4547961a07d41d9897b1b9a0b5423287a906c6151a4bdcf0b094a2a3a424c3b303ea3c2c2cc8119035621247a3859d0c2e13d40b6808f128921262cc89490b3a023c30b816c8f530ecc7858cdf08ca15642ae83631efe0edc1f584ee8b6f022c19c81c3088e10ec0fa83b31eaa3c2c513454789460eda19cc02d005e3a720e1cea91f2e0edc06181c304530de4262408b85d6022479782290116373422c82e305ca0a1419c85471e820edc01287e7044d151e79e8f2906590ce605c80cd076e007c04c822c8117151c1758f2f04523cf40458cf51e720bd418f85b71e561ea419c483d887e21223d4c59905d61ea241cc1ab1a1d022e2a3808b1f1515267c08a4e81173cbc2a3808b10a62124220883e811716642a382eb04523ca404589f30b3a152452d8f8f0ace298c0e688da8117166404586d70d6e0ce47c7856713de12c43c789de867327b44f5408b8b320bac1d9833908da3e3c2aa82df05ea1bd4663869304b608ac0458e368a9319e417581ab13e20cea19cc59905d60ce4142859d0cf2089c12d8335067606ac52e82ff12f50ce62cc859d0d4a0ce43708d6714b9151e1758f2f04523cf42a38cf51e720c7c2db8549107204647a9887490733d4c5088a948a930bac1148f2f1e7a151c67a831f0b6e3ce42a48987107a111441c498785d608a42a38cf505ea16643d4c59d0cf21ea242dc4b106e213023d4c9f1066916de044846d1e6e0edc0128e468a9308a475745478452216c2a3854905d608a479480890766284c3d48a010b2e11b47c78dc10ace055c50383711e4e1f9c251c3df0945152679782eb1e7a0ecc2a4846d1f1e37042aa856702ae0b7c17a85b7153e2aa41b885970b3a3c9c33c8d0a8a933d4454a454790b63cbc2a38f7d10ae21922a3c59905d608a42a3854910b60bac1148f2913da27da2a4c59905d608a42a4854788da37040a38547068116de21d844709460f7c1fd87b71cfd15262cc885b05d608a479483b30b6e04644c38a990b3a1b5c32986c90522152427f84f10a222a4a4c3c1190b3210ec4d28f23130d26962cc82eb050a33b416f814705ea0d0452b8cc690b73cbc114885b134a111443a49a585d63ca47a181ab088a2aa42cb81191c6a269414283390b39216e17582291e5e3ca442d8d65088a20f279ec0bb019e09b41db822b003e0262794c273044d35962cc844510f2208c2ce86ef0cf2175c65e8f291aca20d279dc1ed06693ca6175828505be0bd42da885c90b708a442d8445086e27ea71ac2ff0c990ce630b867903560bac67682df028e0bd471a833914af022c12d822a8b6f08a479783b314ae16dc5468a9710c6165c1b881191e371bd42a182910d423c062a584168b6f0bac2cc8f010b6e2a3a780c8571d5f1664175859d0232194c148827b045a33b404581470681295e52b84451e35295e1148f2f05d60ecc2cc844514ae16dc4364a578b320bac42d85b71411216e2cc82eb0356167408c86790c2e3c540b6814701160b8c11582f510b516de37a83710d2616da4f8c25b044d216e12d83388b6f0f142a3c08b045911562888eaa845307d479782eb0766216c2b38f8f1e5239bc7578f390e16115422c8f3b05ea151c79585b713e208a47a3884e93e33d1c4f842298452340a2dbcf4714ad08a62cc82288a8f3cec2a385b710ea2a5408c8a108b6f151c7cc8f751e760bd42a385b704b63d1408c8445066a265478086728a8f39bc0fa83b31e7a151c7c94f3d83ea0ecc79e8e6f1e9d3cf60fa83b30a8d16de7ba856704020bac79a83b7004a00bc1b28f3d0ab63b4c160831f0b6e39fc09a853901e2050a794c85b0ace3e3c27b8f4d1f2a3caa52ccf2914b13e5627884f703ea0ecc7ca8f4714cd3e561d98f4714ae112450e4f4d90b6159c7c78f951e9a3c6c54a4f4d90b63e542b38f8f1e5e1c2c22c8f4d1f3311144314f4d9e9a09cc7cc4f4d9f32096c7a6844514013d3608c8445152e15b42c886e10dd2192c33c8f4d05ea0cd27cccf35076e3e5e1b2835709893e5642d85671f1e3cbc27883b303ea151c7c981f50766151c2788f4e9f273d1c4394f4f9e8e218622288608a8f046428285471e9d3e461ab80c3076d3e3e236870a9e6b0f7c79a4f8d881e05642324f8b94da3e267a48a6a9f0f04646864f858876216279cc30f1e72170422c8cf18ab633c27c1c3df076d3c9e37a8693078a022c117485b83ea3cbc17583b310b63dd47578f269ef70dc43f04f279e4e3c2c7bd81cd11b13dee78583711ef621d44d2811903ee150e32886530d4216742a184169ef73c2c7aa4f279cde3c9c7bd8a609e4f3c9c7a38a5e9e4f16647a388691e4e2662757c5650b023c446e685bd05ae11547574f7586363c1e2c485c09e0b3c1c20b485b83ea3cbc17583b310b63dd47858a4f1f0229ac6e6846d1e0a29627c0c441143d3dd65328a61149a3d1c2cb8a5f0b3a1414329854909ea) (ReplayFast.packedGroup 6 0x8560ae8599011602342848ed91a7a142c2d385a50766172c13b821902323dd44168eab0a1e16f42c089ec811b022c284850b0766280404685510a12142c2d28215039e046437542159542251c04785970dae1a441e18a7b07e610dc4bb408d876616640468215011614242858a01080621bc046859907661b5c364898710d2101427a886c880b0ecc4d24403811a022c2858a011db234f42d385a50433023c08c85991f1a0ecc36b86f5068218f43488615028e0f0c0b684651b82060c072836303ea2c3475483b71e8e086409283c915ca2d42046c08b0a162804046840310620b0c1d983710b323aac36b8f0b0a261a441e283c103a235f406d85e8880702340e3c11906e2166478d408d8116142c500808d0b321424414899509ea2522046c5091a7a142c1d9890f15fe0dc428585a505860ecc08c868f011a29841b885991d563c2c37a85130a221a843b08417038e35f420184050b9d29862858a57839a2232487c5990a12142c4a5890f1289284e2cc82148b6f162c04485b70ffa11847548e911ef200ca508c47b0b6128062d282d51c4d27de0ab831f08ca15642e049ed93da10ec21c892693db24f4223891c92ef129c546490b83aa0e2462c4877896614447994827839a220222ac92d08aa24ba27fcf6114a905f621d84471449027e2c085bc8117022c0be88270f52027c2828f75076615ac27f88519d56143c2de8581109b073c49944ff8b3239bc1d98a5f09fe298a2b5c5991cde21342e58eab0dc6143c2de856b0b2121362cc8a5f12fa15f46b847a99f2e27b204fc08b02fa1ea404f85511eea1ea47378547082716644348833096615f413e85cb15e209dc20982908f5311c417689711e6e393204fc17d104e3dd4045884d0232027c1b8854303ee073c485409f82ba251c4cd808f03ee1ea432983b70b3a00bc00f809f024a2ad2427c371011e1a3a426c08b02fa3dd41d985990b3a1bd432986930a8e0464416808f078a0dac0fb896e905b07dc483482785d23ce227fc4b30dae160436485bd0a1e13fa34ac56f0b2105f60be897101161a5441688550b2e214441383b30dae1b244c3884f039e13c4426482d8d2a20b4536887709ee3e2243bc08b0d2a20b4498808f14da0ecc53085970dea1a4c1e2836d143d20b634a83b30b3220b427884f710ee1a9436b86e10d92261c6b38a6690ef13dc2cc8a6f14d215bc27b8d7114dd20b634a808b10ee20b41d985990dae1b244c38977039e298c4f9c4f514bd25de49984f5125d21de430882c90cf16646b848618b323c7a416c935039e299234ac17d12e2022c34a886110ee20b42cb81cf10d613dc78f887490c3022c0be89710d2a0ecc2cc89771f2e0edc27884f710c221e4487887290c3159c3d482e91d3211b422c82e305ea219c65f886090cf11144334977811605f434a8976934b166410a8f8492ef25c457f421586e21bd47858693042a0f124b8c47105da386a34ac08b07661a544b88f97076e13dc4bb89511552023c2cb84f70dea1a4c1e2836b148925de2b387a91d3211b47a9497181161a5408c83b30dd6023c0e78aa10b2e1bd434983c506d628f249dc3631d791bae4a3895306e2165c37a86a1082e100449d469582fa022c34a8f970dd60eda487c6d70d92261a375c4f1023216641d986eb0b3a1bd436b86530d261b240fb808f078a0dac3d487fd12ee261c4b846eb823216641d986eb0b3a1b5c32986c903ee261c3d487fd09e22422375c1190b32167432981f7121e1ff43d4469582fa022c375468f82320f1434786950d3e185c20b87a707fe051c23246eb823216642ce86530dd626942d484591c960b924d2c9a50b32023c1a081471b821194174836313db1ea41db49a58b321b5c36483b30a8e252c4a489871a251bae2cc86f50d261674329861702320ecc0fb89a50b5211b422c82e305ca0bd414289ed039e267c4c986eb011e0f0c24d816c934b26942cc86f5039e1a4c1d9808f07860fcc25389f18876111453849ed8a8e241a4d2c599132b046437a86a10b3a194c14884470a96105c1b889208f53033c05e87a8930f12cc28884fe92f7023c1e2454786e20ce6258859917990b56764854683870bb40aa84650aa616aa0bec08b0672070c0be82d512f6214423882ed1b9a293c7c08a6a92f707d41d98f0b1d922134238854785da05540bd42d582fa022c19c81c30a0a07d41d982d48a0b24c40e78a6085ab1664785892d011e1bd434983c503923a4a0bec08b0672070c0fa83b302fa0b542a385050aa2151c4bd8f0b1e8e13d4434497b90da217e0e7882e8a0b05f42a382d501160ce40e18b0d19be14142a8c82d039e21aa2a3c47102aa3a642a984648a0b07d41d9850508da11c4785844510bd141674c85530a9e154423281551e163d1c72b8d6b10d10b560be808b0672070c7548ec902ba049416a854702320ba41d9897b0a0a3734236837114e5151e0fa83b30b32046479242d587660b5408c8ec9161a337c1d985050a8e11b422c83710a8607dc2db8445132916de174828506120b822a3c33105863a642a98aab15762adc55e8ab308ca167402f83d900f6051c16d86170ca6059c55c81f70312035c1208e1e8a0b251c5508597011e167437a8b631566185c3498e9902da0f0c236849b15190b560fa8f0b088a3df47af417d81160ce40e18ec9161a)))) (q (q (ReplayFast.packedGroup 6 0x1d8452a85e988ee17a23b0c16910d61b04538843914611b060b486c110bd11fe05986a908fd0d6e1ad85ca8d8311c42f481690a8e292a2f4c4071ba90d6e13e857f0d810b9613e857f1ec90b561ad85b482d305a4238815505da1a4c2b085e905ca007416a8761092602f404d817a8ecf3a3c2f4408b8116119a37ac437144d0b56238815505aa119a349c47102aa0bb472884690ec227b2202c25319f50f06405829082d305a4492886b1e2e11dc0aa86f482d32494435856502d210141e083f506da055423886930deb101c41584688d2721ac2b282ed08e20ddc6ec8ad687831bd434983f506da0f041d981cf0ece24c2202c2ed143e11dc2d5840502aa101c55ec48f157711a408f8eb882d305a41b683388ecf11dc0aa876682d324942cc85cb0d6205a40e7891a82d33d640b4492590d624942218ab99242072446349258a8e110c0e78924956f0d841ce440588e205542028466955703341fe4a9784be3bba539c0bd0925254e187895294d3165c2cc8aa890d711c44354a6187d20eda52ec5731ae1296e00e803106f125fe2b9856f12fd295e52e84491445292e46981c91255285e12f83348ec302fc3b04a018b120b020bec17d1e1e285c5004a1392ee0b7a0beca1902fa284a50cca4b14b6110450c4a13946e10e453a4a0194a210f451049f7896a13124f9c3e907d6027a4f6c3e90925269617082e3010e25da4cac085010e0b8a4bbc28b051a00ca4a9c2e305c2021c2ad895292e333c448b4953861e33e4171894184a616fa48bc30f0b81243e1ab83b69213159c14584b70ac505a623b816890fb10fc2248a2e90e3016c6a4486b85da39a2428c5091b991d8606581a119f115467ad82ff1dd90f16142831b05c105b60d5884f02d90d8e2b68573134d05a608f8424804b022c2378169080e00942324169811605a43b0846f080e11940ab85691d320d8c285814719ce0ecc1e2846f0ad23a64284850b19ce1544237840708ca055c2b48e9906c6142428581470766397420e811506ce21442cb86f50c2a1a4c0b3849d078121464a981cf15411d860458ce702d211bc2b4876110a2218e285870a90c3073c4a8485190c21544237840708ca051c31e885090c32a3442fc1cf12811d86284876090a3213c78a816b011e245a427c6130c2e09dc2ce854505210f1654b88631282165c1e248318356097c79f4169811605a427b882a905b073c0e688849033162c25d85628ffb03ac29c4215839e08520f0c55d0ab2078210cc5e90ab613bc10c8b0d04aa0b8a2f4c2e505c2094410345b7839a221a211c56f0ae22a0a0f0c1e109dd08560e6888a82d305a4045856908de3a642848aed0a163e346738423042a16dc2f481cd103117a62b4846f1d32142c5768f8d19ce085428481cf0b6f11bc20385990ad20ecc2e586d704ee1b244c388690b6e17a44194215880e11bc23281570ad23a641b185090a16339c10a442382d2022c416856908de3a642848aed0a16101c23281471f1a16641d986d70b3a1a4430b88490ffa16dc21181cf039a21ea211c423120d1ff62cc85691d32212436b86c9130e167430b86910a12142c4188f0b03ea1ff40e789089093172c13b85e98bd207da418c423128920b6203846f08ca055c2b48e9906c6142428581470b320ecc41681cf14ad20b61e2894a905711bc203841d1cba1ea61ab84a380a60dea1b1c30f06c505a6045846f094605a23b0c70b0d8b14243d444a38a121ea42848f4a82d305a40458ce70ec2128c42f81690ec2128c424808b080e11bc232802502d21d8425186c51053073c4a146c5880e11bc23281470d8905a60458ce70ec2101c2378465094616644a48a0910da051c0128a8f011e05a2347c1c911d1128e0458ce7080e11bc2328025094616642e586b10d1e3b32251c7610766022c2cc840708de11940a3802509460f0c48a83c58dea023c30a86930789128e04585990b961bd435886150d26128c347c46f080e3d6420e44a3880e11bc23281470766128c211893e8947101c2378465028e1a3a012c4a3076e00c4012801f1b75108e04783c5878a05ac1b3811508451f8628586ea8ec3142c04586eb88de3d2a362c5990dea1854347c5e91e2918f608a8e5c8bd3045420f45d58a123e5a2e7c2ff198d15ae12f8cc68a2715cc43345058a16390222ac5d50b21105e14282e6882715bc6b84403930e349404643c3839e073443e421983c613ba10ac86f039e20c2046c5110aea16c2045c3b30116167c2d2850b0a12023410a8f75043214142b5885114c50856046808b0a12142c28282150116023428483b30786073c284850b076624d449984f508a90f0e2cc8a6514c61bbc362898713e50856046808b0a1208540e7850b0b323c7c49a421590c22992046c08b0a12142c2d2859f076602347378219080a08541e1886b10ea3dec43843c39eaa2a7c4278950842b022c285808d080a16942cf8219042a100c28483b30786284c43643c395da02241d98a13078510162d28e271c9a0fac74243c39eea39bc28483c30825100e737850b0766100c417894f1c4e07d47a3440395da02242018e6f0a160ecc1b88f0b0fc207d44b8882a880714242858829078727c42d289f71c4e3924742436395da142c2d380890b8633d41f585231b0e034210cc5811e223d042de83b71d5a0d8c23282d90ac5) (q (ReplayFast.packedGroup 6 0xf043dc843f1d510f063bc84070f721c7c3f483c10faa1c4a1e0c56d080e11bc23281470b2e045403280630f121e840d58f151c6a0f04308877504f632f47b182b68f133a3c424877487830f0414887890ca2185478a471f8e3e018c030859302851c7e3dc8e890e3d1f566ea87d48e3f2bb42ac87b9102a3aac38f481595da018c030814314021fa43dc80c9018a019c031881509262fec2168c509d573aac3f44eaf9dd625a2755cdd50fb538f62ad855902aa39441768e3c9d531de47b547898e2639443c44e9d82aa0bb417049e187b606d44f04aed8f723a245764e8f818a018c030802105723a3c184815b023e04f2747c06500c63c62744c43f1cbd3a16431808a9cd704640fb4e5f80ae1eda72bc27f0595393672687b89cab0a0c14b4ca581ba06b46aa806e95db2bb465287db0fd1393602b8e4c994b16140628061057e3232576cf6b194a15642378aed08c539363db847b0f9d205640a847b0fd130067ad8a4b19e51ee602b87b88fef096c0f68c008e6b1cd426247db8faa1f6c21b87f69c9713b45584e4984723bf2414c4711051375623b8dd4968306845a04e2381ae388a723c46f1cd5390e02e8e888b9b016c2e64e21830e3882580c05b1601278626689e115d138760c28d6a8db70eb401e806e80073b6c1d38ce50db600440018e1c84e31a943398217067509ae138826b01a139062c085bd04b23c42293c5870a4e16fa71bc46d1c4f121c2524d6f8a42390a5a4c315062603421e0c3c112d12706074809a935336ec234490d8c121772413c56d104d222e1ef83fc90d726a450a416f961a05ba362c4b71b0d1ad65a4890c884708b4117826d041905be27885670a1234942388e41084621ac362816e8847108c7138d250846159c2848e4113b611c44e08827094a11e435a8e3705f61bea0b7c4071cba05bc23444239e92159c2848e4113b6222c6b784229c8317a40be4e1b84fe386a4edc2ed10d524661c48a889227084419a488b8b3616644ed470384220b2235ac9131232222c4a7895105f615d425985110b661c0c38386b50cf23cec2694e37839222f2713c955039224026c3c5091b0d32866488c9f0b5e32826ddc0891b75387e0d082e09c370bec16545d58baa0eda6e0c0cf1b8137d61238204955702e45554dc1817a09e2541c0bb019e2a0a6ddc3570065361e00e8031045135f609580090bd535ae07c812a9acf09cc1174d2588e234926b2c2510419349628482f11a4907ee27d81fa9a9311dc7344d258ace16aa689c9c71199209e5a488268a5309642944aeb8af239524eec43515d526a64ee82f7135125a617d8336917f11c42078153117e25765308468917f11c449b8465076e054c06148af8b1632fc2b148a192ba25a2448c89f115e0bdc45f488f9142223c4484d0b94da14e248dc91f088a246a65fc287197d33e60288d3899e3249c4a184431265339e0cf814294db02ec05e8528938f29b44e34cbf851200ca592c3e307f9228617f830511412c6e02b872e9563095c0f249b380ba2ac24b4c9b3060a25a2586c2f315af14242b38ee4957b0bec6808d7905992a0e1fe853894db07cc0f68b1694af2a0c5368a56957715841594a8785f63c34166495985f60bfc4ac4a83949229bc2218a9894db111c2228a38938f31540f78b2493570a3c1ac495f93560c144af495d85fe0bec4ae49c1938226f421c89c694971964381494188ea3732083c105020e158a49bc47108c524c60ea8cf2925323b40ea8a92924b02540bd44238b22359c211490d8ade2a0a435c4750b5521861858df4909b291c2208a868a933d542a4436f86de0ce2414c15508d1209e2ba8a808ecf02ec05c832c8ec3073c4a7469387f20fec73f45b9863619722d8c5970b3229b225cc3fb09550d6e0e78826829f0bb418f814f05c10b9618e85230b7d086623a8e490b7905a618e894105bd022e045886b04322a342cc8169151e0b942b0827b19fe04544f88a5508ee107a172c5b9011621ac10c8169109a2a3a10cc08b02d221ac10c8a9f087e29ea10cc2e506b616e4435808b043227c47b042e585ca11dc2038692843308641ad85b08433166410c8477080e05542dc8e5108d209ec25c469382aa2af4728408b81161d842b081550d2639442478471157512e624784b908ee3ae225cc11519fd0a2e25c8b1a811716e40458219039a234c21d88de811716e414585b105da055417082f508e205542b686fb08f2022a145c5b9051516c60aa85b1043116e60aa85b185da0b842b4840719ce1a4c2dc8766851708641728445039e24d210cc2e502d221ac5348829154621842b0855f05160a143528701133a15e454f82ed02aa11c4728846908f202342d88a9b0a1e337c10c4861905205a443582e514d22a8c54786a50e020bb40aa82e105ea217e2da8a7c905305a4414816905ca29a417681550ec20b840e782f512aa1a9438085b512791d86172835b8ac21a4a172c35b05ca1d84435884d9ebe2952405c5210d811d861ad886b05ca11147b0435b85ca05a44358a6310d605a47ae42e585ca1d841ad843b039e24da1adc16905da2a5453a835b132e05541e2435b880212c42cc835a8ec3073c49542e58ec211140b4886102d21d841768155078a166425885cb039e24f4172890c8ec305a442681cf087e24a2360c26f068d05a6360816910d6) (ReplayFast.packedGroup 6 0xe9c00184351e3a2d8c2ed85e51aa617ac34e829f047e2d645b285bb1b12124a7e1c031017a0e727e0c3cb079a3efe5af8e3116b93ef603f8185047607bc31186f918360a4c1e783d116ae2d645b18b651f770cfc6a54fb983122d3a66ac3cf19a93ede16d8f129f6b07b47d9c53716a935f634c86971a8235f27d8c4e71ce60e727d7c019016a335a7d6c06101de03427d5c2c302ba056a6f0c187046e17aa14fc07f047a3542099c133053d368e5af8b6509be38c2157c23504762d546d18b5282672acc7d58b6102662d6415682af1f4e2d741ed8de104b22d927d5c3cd1f530f2c155cf8916b90a7e1e48ab3028a0aac14f82a316b204cc5b083cd07a22d745b284df156d04ce5a7813301e603c45aa8adb028a0ccc15382b9057a2d440f88fa5917a22d422088b0826704cc031829315663cc456d8145054e0aac14f8b511f4a2d747d3c36119913e9605280b107920ea41e983db16be2d9404480d104a609345a98b55037207c4694c1d91a5201ca7d1c35d19913e860f78b57054e2d427cecfa11f3a2d527d0ce171cf93e7e2978b649f3b3e740c28f3116953e76787805f01020f2c07285eb0d2e3e6e0728f5e9e1f08c4119823504722d4c5a88f0f16c93e2e11a83cd00be039c1f883eb16c62d7c0408b4f0312354434083a508521ee2767cb5503e6039c11c8e9504ca08445a94eb399d202f466b4de187b23e2c5b149b19d9e345c5ad466f81c201c2320c0e707ed116612983eb076e00c422c820d10c6081a31ac2110c6918ee1538b568a373784369426789f608cc03f8e75042218ec319866f0c8217b428d830304cd259e11f8eb291f7091c2b08f9b1e262d442ae85591eee03341f583e707d22d945ae84ef16c63834266832b16b216bc4b388fb13620adc0f7813915b53e6e22d80249f333a9c7cbc2a116ad12fe03f84be9f2b2d4c7c9ccf71699004e26683db0d0218a41c7801315d13e3e073824303e23e361d38c189f170f4c1e68b5f16c202243ed47298002002c3944f8999be2d7a6cccd9916953e165a68f8183062d3a7bfce9516a537861a9834f156a37827bdcb571edb04e41d48ada9ecb2d3c0c18e5916993cc609c8b568cc713341a783db072513763318e5689af137426b49d785e602540bf49d3883e375438d45f181a235bc2f88e0c93473cc4504496792ce275c17b89a2935f267c50582f713a5256e4508965060a26ba450c2ff05f6256a435c8a110d53d8e06e81ac9c9739f45f34beb9c962fac1de8b609c970efc6c3c3b916bd06fe01881bf1b0e0dfa276c3ef1c9613b4018839c9ec30614216812c9ebf0f3424e83a507ed3d662d085650ad214dc255817c9eab012c66b4f5387ba17aa7a8c3eb076d3d3e1e784971c053d3602781249e97014c0924f45947e07344664e0381c2380a7a1c43b144d3cfe74a822c93fb159c2b483768a3708fc28d49f59a7e2c044e4c0110719270e087815a930b26144e182f713e926464e4899105ee27f279ec3c3116d3c061f18aab09250ac615e82b09b7300746dc4cff82323c0467f4df7823233fa5e1c083010e37da3b6c76d1db91fd61e987f496fb058c5be4b7996f22f0a79dc601029902fe06080bf02ea0c9220bc087010a0c6c20b4da782c206ba171c087010a0ba417146ed8dda369c76f4d83806200bc1474281845a03ac04c41178502045c148482d9b0609a2347c82d0d1e24fa79cc1cd14f9295652a81cd11a536a66d487b895ab0ebc1d88ad49e6f08d40ed4d6b832235aa799c4af17993cbe07086da9e5716840d084a49a5b01346964f29812a08ba708c56905e638426e7c01d1b9d387e0cd8e1e9cab075472a4f27806200a4011801d05da284a786cef303e63c32098c407050a05640984f2586220d22775c56908de16aa732c5a50b5208aa4e0c04913812dbe029841c9577085c06c8cee941f05940af8b6e9363156455d4967941e26c4182896698330f6c7324bd184a608325c1c3e107351db6775876c96ef2ddc0b1815f17052dde5bb816518312f0e5e18b5c97772eec5a84bcf99922f1e00f8cd697832f040b08bce97872f440b08bc297772eec0b08bc6920f07340e489068f9313ec3e44ef380763bca78ec03b00dd3c6e0f481e505523452048c03701213c6607f812a840b3a441024f0f837636aa786cd8304c53bf626d856297e3061c5f84ef383e601b2776c03700dd3b6e2b9857112d53b662398145094a04fc20f82b91d9b067c75a4ec987be243a75ec3b308c53aae23984aa8597006c755428385060b2a75cc19b02b52dc603f807d16e13aae017837a935700c401789aa9d53345c2554ddf81ca377a753c1bb049e078a747ce2d071e3a2600680130dfd393657d84c49b930d5c53041778a1605da6d7c46d090e11926c2c25703d11fbe06f87ef00e10d962ae846508d20d945304ccf8d861c12628c2b906912fee1778d848bdf01642f74b1f89ce333a576c03901f6057c06e8149121a01ba500cc8f073a2adc01882a903cd20561ec8ece8fd30f342168ece8fb703c403081a11b5d1f56043824f01a11ee61e9835307191e8607d818302911e2624c81891df5046e01c811a8ef3064c6e4477588de2c7a389c4711b990f062858cea818b3a9c7b687b9018a0f0423d87790fb5184612086228783031477987d28193018c0308142818b032406284931c9a))) (q (q (ReplayFast.packedGroup 6 0x17c11f807f016617ac2fa8ce50bb61a1c3028007099a2d4465a8293007601c43ed8b4b086a27243bc400780fe08fc1ed805f1a5617d434385eb0bb60e9c003460580be34ac2fa86870bd6176c1d384c7000f001c36941fb847e07ea0efc07f042234720cec0f107c602dc5ae8061001e06745aa8e171f5e2d6c0688d9b069e0e841268b5116ca3ed44f0419d9a2e03c41f180b716ba01840078b5b069e0e840ef8b5f011203445ab8f0f169e038c12d81391696061421685f707b62d9412b825316a22d4c11281ed033917de580838c83bf02dc5ae8b5b07423c3c5a780e301020f4c5ab81391696061421689f4833b084443f418186ba0d5478640b79bc60d741aa8b5b17d6378c0788bc680d7003c11882391f5a2d52007c06b15b6003c5938b61017238541d58b5a80d7003c5938b61016e2d7406683ad1401003e5938b61001e02dc7d4400f964e2d840c08b4f001e2d640ce819903422d2c2fb8b63085604ac6d18604801f2c9c5b08d2b189a390c5a7806b16a201740c08241001e2d2c0cf8cd516c5003e0358b5100ba2c9c5b08d2b1c8606041208d510c520a540ef800f0b99390e05b8b5d019a02045af835d19d136d62f28da38d3a18b26c0cf9f16a934ae0728b4e989b131c05b8b5d019a0e6a37cce7d16bd02de5938b61016e2d2c5a7819f16c6126c25483a50852289205bcb4f164e2d840728fc700d62d447b080b70df1306e7988ada964f2d3c0358b510a6e2d5411a80e300d62d446c08b631a56306c03e8009169a065c0cc8b4b16b2313414a8b269b0336040cf8b4a9b03066c5a681a116b201ac5a882951b022c9e3158b269a570f646958b5c964f2d640358b511f6a2c9a60dcc1b15b601ac5a8805d030202cc6728f311696368c5b181a103362d646c08b4c9b472d3c0358b51189a17dc0cc8b590856390a626c181085604aa60dc06b16a201740c08c1b16b206640d08b4f169a2d8c06e807d189a2d746958537072a2d545ad823503e200f468d4d2b87ba0f546d14c4d98362d640cc8b4d00fa06845b1819d169601ac5a8818107b210d44d98fb298373ecc60d8b4b169e03740cb8b4d00fa067c5b1806b16a207c40358b51048201740c0852d0dee2d947a9863e983701ac5a88c1b03e23eca60dc06b16a2060460d80df1f6528066e98b5a93633a4410648a58bb601ca37cc29516b1074e161814c825b038c5a740b7830206740cc81a1169617dc05b8b6280d7074c0358adb0c7604b2035c03b03a62d3c06e8059033e2d8c0ce8b5900d6060403685e31aa6191c37c8ea716a6313414f8b5507ba0f3c5b2853116c11be631d81d285cf3e5c5ac42ab89ce07920e9c1d3169e2d2c56d806b01ba0aac5b28fe503762d4c01d806d0bb6178c2fd864705ce2d646268fc485cf06040cc8fd30bee04aa155cadb055600ec03586f901ba0604173806d001234aa173c05900d6060406e86f91a0e346c5a6824503322d620e9c12d1566050414e82a903a60d847d841d382822d2c0968293169e01ac5ae842d1ec2181434381d316c60f6424c89b10952237a0e9c12d053a0a8403580cb0336074c0dd8ed683a7066c5a68b5916a60b9c16288a4825b032c0f180b91b6901ae0968b4b1e6201aa096c1d3025a01aa0e9c0cb03c6007405c8cd700d504b609684c709c2139c5b28b5d07b602e470a8b5b05262d3c5008b6103a62d647f08e7181c63eca500c3db069e03941cf8fe1071e2d643418199034233942fb877916c504b605c80cb1ce101ae0658adb00d607a47d08b4b16ae0a84096406b95b601640c084c709c2139c5b28b5d07b601ac5a5819d032e067c5ac8b4d16c62d3c12285af00fa03742f9406b89c22d942738b5d07b62b6c500806b16c606840964a0196ae280427a82c094032b6c5ab81f316aa0cfc096ca01169d01ae5ae843516ca131c0c08293025a18143438fd7072601ac00680110b9a091411f8f9916b13f960658daa85570f6c1eb82aa9faf10d41c846f985263a9c5a9823f00fe032c0f1801d03d202e466b8adb0df20f6c7eb4a0195b603745ac81810196016450082931d4e07a45a984e709c207cc5ae8b6516aa0f6c14f8d531e3a0e9c7f1c53716c1280656d80dd16b2033455981f316aa2d5c2978b651fc22d742738a009fc3060412283db1fbe10d45b1819b169a17dc03e85cc9fbf2c046a1807f001a2d4c1c984c71d293c365ad8b5f07722d8275bcadb16b20ccc11b80dd1e1a083c1088eb716a53f76753807f16a53f6e2988b549fb30a4c0f14ae78dfe17ac0028ae69faf139c5ae4fd5885a2d2a7e9c4e100623b147e8c42d16b9362611f8b6504662d542708d889f9f067409a4f999f322d4a7e6c237048a2d545b280f307ca366a7e5cea716a53f267af8b4e9f8f3d7c34e86048fb709247d081e883a709540788b4f030a3ebc68b8cd70fb62d6c00e8b63069e079421a84c703a604b2665cbc719953f162978b549d1b131c1278b5300fe09245aa825716ca016c1188e8d0bd61aac30c851d019e032c2d685af16c6124c24a8b4f066606c27e1c2c502993f060c8805b052a3bc46a88d4d0c52003c0ef4ef18012002c7784fbd844a08440f9887e84cb08cc10882649b1303cc5b08fc101a603bc56d80f316c22d3c7de8b51017636245ae8fc303c936265a780ef15b6061403f805901e62d8406980bd0172) (ReplayFast.packedGroup 6 0x2d545a9812d03e212fa267c4e7085d132e017801b1d65120601783c919d110ce0848b4b0042009c0078df301e62d646cd829516a110be0178398871f0e3c1f68b6302122d2c1e4819307c22d8469580f701560f9c5af80810b990e3e0178ce885a306145a742798c56300a13ac249005a3f620d4c29303cd0436307866d0c72182c31481b9052a07e40ec825f1b8d0426017810916ca043431b81a902122d941268b5504ae2d4413a825916b204b40558b5702722b6c7b680730bbe2d3a13ac1f1183504360848b65021a042c55984d6821309e40d48109169a01f4086810b01562acc13a8b5504920b441c7842f19c62d72217cb5100ba0f6c2f683979a563f8a1c7c2d1035209d45aa824916a201740848b4d04f201f405588190bda3cc456d80dd169d0b460848b4d035209d45aa824b16b2091c5a982c504f203dc163c609029909d613a8b51005a042c0868ab316ae0a9c0f384e51df909d60f68274855f04b42668ae484eb00bc13a83d107b62d846648b5c84eb01740968279035204245a6807d021a042c055802f1ac6191c693827516b21bdc5a74275819e09445a981b915d209d45ae427982123e1213acab3072d06a6086810b005e2acc13c81a904e9081e5af84c71c6106a60d48b65040e009c010800f04f2034406982af16a204245a680ab099a0f6c16841a9858e09e40d48b59021a042c0178ab30a52131c2748b5d085e081c0138021001e09e406880d3055e2d440848b4d01560f4c168cf811ef63a3a163c207004e0084007827901a2034c0d48b59055e2d4402e8109169a01f405580f7005e00b42dd8b63031e0edc5af83d51d0e02cc6b1863f0c02349c76f82c3041a2d4c68f8293064a0cc4137826916a9081e13c810d021600bc559820704eb0e5c5ae4207804e0084007827901a2034c0d48b59055e2d4402e8109169a01f405580f7040e2d940f683db16aa2d3c0c18b57016637fc30081d2840f009c13c8021001e03440d48b59058e2d4c016820d040e0b4413a850b045d0b1e01781090216043413c80270042003c0688ab3055e2d4426b848101a606a45ac805d169a01f405580f703ea0e3c2dd8b63031e02cc2fa86010d521a34163842f876e2d7a1c7c00f162a0b9e1518b56858f063c55a83531dbe0ed416384fd0a5216b4219848284f306a45ac82af16a2042408580bd0b920b9c1c781ed16aa2d5c6ff833f19da09e21c7c109021a0e3c5ae83ed07ce11aa1c7c64516c20abc5a885c905ce2d4c0dc83c900ba04245a6807d015603dc55a838f16ca0fc41f58b6316be063c1d280b31aa21bfc30086810996133c76f87b9058e10ba1c7c1b9079204245a680ab15d2133431784bf0d0e063c1c78b6306a61a2e1f48b5e8c8b17241738b53079202f40d48b59055e2d440848b4d0156009c1f08d5907c62d745b28b63099a063c25f45c99a562d847388b4e85cf06a45ac82e716ae0a8c7b242e785ce0fa4016802504190e3e1e483a5071d0b9e0848b4d00fa02ac1e482af16a20174059860105ce2d946a8868101ee00b45af820d05863b7c5b183ed16ba13341a98f7b071d0b9e07b802d07e22d8c1738ede835304245a6818d021606a430082f501ee00b42e48fc316a512062408b6307b218de7628b5c89033b145ae8a6107a62d7a0d4c1a903fa04245a6818d055e2d4402e807d021a042c0558ab3016612041e683cb16ba2d7c2748e30890300bc085810d035204245a6818d00fa02ac1578b5100ba07f405980270042003c1e480d109022d8c3228b611b6203c45a78b551b862b6a240cab307b22d742748ec483fb0084013800f01a634ac06883e516c106a60848b4d031a0bd408580f70042009c016800f16ca07f40698d2b01a22d841f083e307be2d745b18b5f0b5e06a434586f30b922d4a0d4cd2b16c20f8c5b180a50c021aa40a4848103522d3a0fecb650c6e0abc5a8802f03fa13341cc8b5c90330f6c1eb8fbe8c6f2d9426381fd82122d340c682f5055e2d4408580ab005a17245a981b9058a18dc0fe8b5709f604e45af8adb103207bc25f4819805e0f241db463781ee3cec31b45c9841a3b4c10342af8c760aba173c2c304190abe01681e2815702ac118802d03c602ac1578b65048a0b9a157c0ab046200b46d540ab84620084013802d001e2d4411a823b16aa2d4c05587e7040d02ae5a8823b16a608c4016820d04862d941f58b5f07de2d741a983f116c600841578b6104762d4c11a8b5504822d6405580a901ee0b0c16d8b4d1dbe182c1dc8b5b036a172401d8e1715b50abe1218b65001e0f941574195832a3d941518b588da700c41cc41e1850e078440c44ed87a20f6c1eb8b6116ba2d7c04486dc801306446a9805b1a560a7c5a985db001217ac1208b5109c23a52094c19100b634ac01d86db0bb6354c33e85fb0252002400889c916ca13b45ae83cd0da60a7c2638f7e8db734ac55986db16b60d6403783a716ba139c1cc49c987a209146a847db96b2061c5a7407787de003c1268fad003201da23fc42b00ba02040c483cf093a34ac11a847e87232d440da8b5d15d218bc314868707221f6c2148b628fb706745b08d2b16a22d740da8ae90c5e1a747e4439187b6090c266805d0cc60e4c1c88b5b001a01343ed8b63033a0e945b047db969e06246a880d319ad181606e806e800f3ee41d38d2b07b6)) (q (ReplayFast.packedGroup 6 0x2d9203bc19d16c22d3c007807703a62d747ce8b5e80d73ebc70b8b5b1e622d2c035842d08562d7405bc0b716c501ae0ce8b6107562d3c24e83d11a563cc45a58185144a12a405b8b5d1f3a0d3c2fb8b5f07d201aa0cecfb3033a06a60788bce833b3c3c096852d16ca3cc45a58b4f033a2d8c1ee818516ba333421a801d009a2c045ad8663069e2d441c984c703523f7a0e9c3eb049a3eb20d8c185085a17da0accb5d16a23e2c5b28f8f07222b6a0a6cb6507e22d8c02f8d2b079206ec5a982331f72077a097c6d3055504a61ce835506ba1be2089ccb501e62d84088cb57021b0a4c15382a105520a745a5812916b104265a581911b3102ae12b84e11d3d02861aa8b1280432d3c56d802101423f6a010c0a3001e00841268db08147002c0148019005602245af83d316ba137c76340a1814a02bc007806516a21b5439981f100ae0a4c5ac80731a961784198861f036212540504021969e2b6c5aa80a316a202ac01040f7853a2d5a010cadb00423ada055cb4f15b60f2400780210b76124c0078e3281470084007873316b238cc050c5bb0792124a010c25704b22d443998b588017002c5ae810d169a00841ec83d3029a2d8a010cb4f004205640508b630226074c0848b4b015603dc0c28d3e8043074c0108b5101422d8c0868b4d02122d2c05580f708be2d7c04080a302222d9412c8b590322365a088c0a3021a2d340508b6308be2d7c0e9802116a2002c5ae8109169602ac2668fc11b422d6427d825116a5028e06781d301422d8c0848b4b01ee028c695812d16c22d54219824d048e04bc5b28b530bfa1a2408841d382122d2c0058fd0804302845b18021049e2d4c12b8b6500fe02ac1248b55025a04245a5805b04aa2d640c885f50d1a04460868b4d00162d7422f86f316bd00860868b4d022200bc00d8021004e00b455981e303ca136c457414d88be2d7a089c021004e003c0698d2b01a20f8c5b040a1805a02845a8811304aa3f640508b51022609540848b4b0326002c5ae8435021a2d3405580f7029a353403f8fb716a5053601681d2822702845a8802d16b2044c0a6812d16aa09240e9c269098e07920a6cb5900162d7407b81091696044c3bc8d4101422d440c9843500b602ac6a6829f16a6093c0ac411381422d4413a8b55025a0a4c0848b4b032600b40f38e8d03c502860898b5500162d740e98b65099a07f40848b4b032610d40868b4d0156003c0a6807f01423bc45a98fc105262d645ab833f05b60c920fec00b16ba04245a580f7048e092c5a98b59052a09e43bc414d82262d541cb814c83a7044c5aa81091696064c0058b5d086a02ac07b824d03fa34fc0acc10d169a00b403f815916a5044e0848b4b0326002c5ae8435015603dc0968b4f02262d9469f802d00fe2d4c0e98bd0822704b40848b4b0326002c5ae8435015613340f6811283a704345a6800b16ba04245a580f705860b6c5ac82950ef219ac183415982b208320a6c109169602ac0c9800b16ba10d407b8d3e822738b47448392821b002c5ae8109169602ac03e82c516aa04b40868b6307b22772086c2af16ca002c5ae810d079a14b45b0410d855e2d940898b590b760b145aa810d001e04b40848b4b031601f402d80ab01ee17b4304814d0526074c197414d80fa04245a5818b058a2d54096832c82270b145aa811316a204245a5829502990b161578b6502262d440848b4b031601f40058b5d015603dc0108027001e09340fe82c501a203cc5b083cd16ae27742e68b6305260a547dd8b58858b0abc5b281091696062c03e800b16ba016c05583c907d60fc41f285f516be2d8c5b0868706a610d41d2838c829b0434096811316a20e3c0058b5d02122d2c0108027001e0f241e680d116c203c456d8733169d04361578b6502262d440848b4b031602ac07b825904a62d645a982c5021a0532157c11316a204245a5818b00fa002c5ae83db055e10bc0058b5d02262d440848b4b031603dc123824b16a62d6416282950de20b1c313442f80162d740898b51099a04245a580f70042009c0078481085e034c695812d04d203445b08b55052a0f8c1ef8b5916ae2d8c5af833f1b1a1bb2217c00b16ba0f6c0898b5102122d2c0c5807d085e0abe1578b54885f04245a5811316a210bc5ab829516b2002c5ae83db031602ac03e805b1ac61aac24084cd001e2b22217c00b085e2d72240c00b16ba0f6c0898b51099a04245a5818b00fa02ac07b82930b9a09a60058b5d02122d2c07b8021004e003c0698d2b01a22d841f183df16c638945af4113805a09a4089812d15e62d52089c14704d2044c01681a9071d044e0058b5d021200b41ed8b6504ae07ac144840f022509a6016826904aa3e5c0f142698b922d64270826900162d745b2842f87b60e3e0848b4b00fa062c196c0f701561732134c00b16ba2d941ed81091696062c03e805b015603dc149827516aa04b475385ed16a618247e1400b82122d2c168810916960e3c2678b5116ae0a545ac84cb15b6120421784c70526016c055802f00360084013800f156613a40058b550dba0cfc5b0832d064a34ac2d6858712ee136426f856316ca04445a6807d0be5002e055812d090210bc26384cb15b607c425f8b5302122d2c1c7829516b20a4c572800b00fa0cc47c9400b825a2b94134800b1e12190a274c24b04a2) (ReplayFast.packedGroup 6 0xa74230856281130a4c0338b4b0322001c069800d15b601642f58d510c32350404480671696064400380d3001a2b6c02c800b001e2d840798b4f16aa34dc1998e21169a3eac7b14089801a044456d40718526001c069800d0c462b6a033c00b001e04d403382e716b1019e005800f026a0a4c0338b51000e034c006861115b5019e005800f0c7604d2003c08916ba028c00383ed1f722d8a003c08916ba001c0388b51014602ac5a5819116b2003c0338e7b16a608d409681090bc6191c31a40ab81562d840448b5d000e01c45a88235001a2b6c0f8800b001e04d414981090bb634d40ee84c7025104260558b6101122d740068adb000e01c45a881f102662802051c0ab16c2028c0448b5d000e01c45a88235001a2b6c0f8812d02122d6c01e83ad0bde1ca40408206821302245ae835501122d74674808916ba0f9c5af80810732131c0844133807a0eb433740ab8a5a02245ae813301562d7c5b2808916ba0f84007806702b21f6c73d8b5309f601c45a880a3000e08d40068adb03e21464312415981562d7c040810901122d74099c4c717050426051800700e22d4411a800d15b607c4096805915cd02ae04480f6814702245ae80a316ca0f5c7c440a382662d8c003807116a208d4096800d15b607c4055810916b202245ae8067014637c2099c00700e22d4411a812d001a2b6c0f880ab02122d640448b5d00ce003c1e783dd07aa2d845b28b5f04b23512055c00b001e04cc09a408981122d84055810d8a5a2d92055c00d15b6001c0388b51046a07c409683a9183102261c1800700e22d4411a800d15b607c4096800f1f1e05641d383cd16ca02245a9808704a603440318b4b05a21c24055408980e22d440068adb000e07c411a83cd025a0e9c2e284c71f1e2d941c1815901122d6412c810d05a22d2c7038085169a063c5b1814d8b7614a2086c07116a201fc1e6800d15b60e9c003823503e204b4055c059015502260388b51037201fc1e6800d15b60e9c003823503e204b402c8089015717ac4524089801a2b6c1d3800700e22d4411a81f1025a34a40c881de80e3001c096800d15b602241278b5301562d840868b5d074e01c2086c0ab16c202240678b1f09ce2d6c7188d8681ef337c5ae4071807607cc03885e30c8e0992055c0ab1b1e2d72055c0ab01ee3b245af40f78112093c5a9825716ca0f6c12a8b59000e04b40068adb00b2099a055c00d15b62d6c1d18089049e2d4c003825b1f7902260328007001a2b6c007808916c235145af81f301122d84032800f01ee2d8c1f187d501a22d4c29680aa81ef02245b080070a5a2d947dc8239025a003456d80591c56176c7794089800e003456d80f716ba0224263810d03e6003456d812f80760672086c00d15b6176c33e851a811303dc5ae800704b6003456d800f007607cc0ce85e30c8e3b3c0f2814d1d3d001e5aa800701122d4412480f789ce04ba044c00d15b607bc7d98b611a562d5400380670302003c5ab80891b3e0f241f683e707de2d8c5af8b65036a020476582431a4e03dc37f408996ae3ecc5b08d2b16aa001c0338181001a2b6c02c800f16a601fc11d86250c52349c086808901a20f241f68d6316c603de0ca8ebf169502265a980890e8203dc5af410d96a601fc695800d15b60164126824b16ca2d643ed89c881ef137c055cb6509f61d12003c537000e2d740068adb001e2d840558b53010e366c07b8b5081572d740c0800d15b62d840868b5f1b221a1469381d301562d4411d8c03036217440efc2931eca2d2a055cb5d0302003456d8b61021a2d7c6c8867f0d12001c00780ab0de62d920e9c10d16be2d740068adb16c20e9c003800f03a62d440558d9b0f922d920e9c181001a2b6c6c8867f0c6606e411d85d10a5e2d943ed81fb049634c20d8c3cd001a2b6c695805916ae0cfc5ac87db052a0a7c3148c02821b001c00780891b362d445b08b5d001a2b6c07bc52f03fa2d92003cb5d0302003456d8ab3036216942d4810d03be14bc29b8b6516c2086c5a88afb1e7e074c272822d16be0fa45b1800716a623ec07b8562845b003456d8d2b1b221a0434c8fc88437003456d81fd848607bc0068adb1a563e320efc2730219074e753822c821b06042978b65001a2b6c29b8b61074e34ac6e083c900b2074c5a88b57067e2d3c5ac810d030e3a9c5a98f1d1aa60a7a0e9c00d15b60e9c1e4824316ae0cfc5a78b59030e17445af83e916c618b42d78d950d3506c65ae8ab303a6370429a81b083a714d410781810792003456d8ab30a5e14dc5b28b610b56086c5a981b7000e259c5b184fb0d1506c67028b56833b0e9c33741819fc614bc5b2818116a213345ae84c71c622d7c1dc8d1916b506067f184c71d2a2d4c007852f16ca08fc1248e9f03022d740068adb079234ac1d3800716c60fa45af835309f6003456d803b049207940d98cb500b22acc4658fa116962d5c2e38f1b08ba2d320c0c249025d02de68a81e480ef03c4665406b84723542006c19d00ee2d940068b5d03022c4a006c06b16aa3c3c7988b4b033a2d845a78d2b079a06141d2842d016e00344fa407780d62d54787819d16c234ac5a78f311696061402d83d100ee2d747af842d1af902de1d281b080ef02dc03b8b511f1201ac5aa819d16c23cc45a5847f169d01de2738e73073501ae7d7807700d6))))) (q (q (q (ReplayFast.packedGroup 6 0xa94256856307fe17fc3e7860f032917fe02b8ee30f0a09fc5b987c6895b0a4c02b84ad09a63da428883db0f9e17fc7718e570f09183e28887c689db015c27687cb00ae2cd439744ed89da0322301c189035d152e2a5844708821f4a2a5c7b708761ed216ec5830b2908162b182dd0409150e2b78573113112ee12884ba82c7150c14885450a962f7a06dc0db02c605845e940db8006057c5c340d981b22e9c0738b9c81b3036406d8c80832306140c88c4a8bff01f443845fd85d60b7a2fbc5630be7103c206803282672d9c0998b69077e30422f7c43b088a237a2efcf4b098917462c28594831b0fec29c406d871e2434036418b831a062c0c28191182d06362e88183031a2fd22e8cbf117d9028e0c882951656028a2e6c0871a8d0b660cc82d913851726012833e8b8f111c222891e815702ac66b45c587e214e2036c03901ba01b2119c07f046635422c5c07f00f62e5a2c3ce4f1e29146e179884705e6146c2a0c8530872217229ac63d1abd146e31e82f305d63a9441b41bd837a0cda28cc1e51d2a092411244fd805e007c09244e989d21872276c58f058113a66a082ae82cf0464427816689cf166c17b8d0e897b270c25e815a89cb309460a8c2117de1b5458144e18b52169c1b284c489b706ac08c864c89b33c84309423d848208f462944cf9d5a118a265c15f12d112fe4ad89ae8977156c2aa85611361122e0858fce82b30564234448199be33a41f6833e88ff0c142da4433860a1b3a217c11d024200ca162c18305890f9e0c18aec822300f408840a38482028a1e4c57714210c1e0168306872f0354776417784e605da1c8c42910290e3e0af87a0868716b441342e78b1e0b9a168c50b05a10cfe23787f0865b01ec5b8432981da38a2114c50904510c1e00d88be85cf15b435a42d185de359a163c2e912a5070e23881c2858b035c6d342af83163c62048c21301210aae028835706f50aa606c8b06854f066473d429f853e0ea41d283a116790a7e14f83af07562d0a14fccb307622cea14ecef5194509e612a81e884eb0d541bd426988e23a12133c50b1c21099623d824684b315f472a42578a3e3372129c2bf1dc1093e2478e0c848f06ac3b6423f8d5e04d211dc475095508b62b38e6c843711cc25242078ad21f120fece4706ce0f1a0fdc6bf0d661e3a033c2ef00cd07e62b08285050e056c4d441678232059a0f1c1ed1575077e176871283bb12ec10641db845e08941758bd083b3360c1b041d390fe13dc0e68920837b341414b41bb98b20e8462b41b9833e124a0d8c2fb0b6906760d085bb07e2124c238852d0955065602b8f6b06521f3a0c7c185035d06062708d8482f3161c24585250b7905660ad819b08c504ce5b38c0a825b0d84674412984aa37ea08dce9302360dac463411b86e23a4a052c44b0d4619ec33e861d071a02bc05281ae8227356c2e04111875e1e246aa8604821b03ec08d410982f6013c0bc40f781021fd2058c1b90bfe07e2056c5cb0a821302010c2ef004102260278d3a80e325644b0406b8b0e160427c406784e60d0a007c2ed1ca2003c41440218a163baa007ce1f13d900360d084928017038c03540099a72007c7c1400781ca3822002c0511b75000e0018293001e2d440338b4b000a001c6c48fca80070034002800700062d5407a82390219000e0078b51000a019c5a58007000636245a9400380122d640078b510006019c5a5800d15b6001c069800b037600845a6803b1a0d002600380f316c2000c0338b4b001a2b6c00280b1015a034c122803b16ca01b42ed80091ded0086741880f08e2275a007c00f0009000e002800316a2003e11a82431b01000e00280b1000e02d40068adb001e000c5ac82371f9a2d545b081110211000e00280b100050016002800d0112001c07a802116be01c407b402180ce2d2c00683d707aa0082044c00500e22d7400380bd0176003c07984ed16c20f2c5b28b5f06ba3772038c067169600341e683db07b22d84010cb6500422d8a002c071000a2d4404480039f2e019c5a5800701a602ec0068adb03d207cc5aa80f309ce2d845a78b5d1faa000a044c06716960b44038800516a2022400380d3001a2b6c02c803b1a35022603f807d16a63edc5a640058226001c069808916aa04a4198882d0226001c069800d15b601b40968001000904a6089807100ce2d2c09482d1000904b603382d1169500160448b550226019c5a5800701a602f40068adb00b217ac6a88d1b1366176c314800500e6076c1c484c707362d72094c0671696001c069800d15b601fc03e80a716a62d3457086028113044c03880671696001c069800d15b62d3c0c2860316ae0a4c19f808900fe01f47ca408980ce2d2c0038b4f030a03cc5b080d3017a003456d80590bd6346c2ed803d011201ca089c00d03de2b6a044cb5b074e374c5ae407180ce2d2c00380d3001a2b6c5ac807116a20a54311407181122d540388b590213003456d803b000e044c0338b4b01e62d840c880d300b235cc75381bd16a6139414f8d530db502260068adb03e6003456d803b011102ae05d81e28113019c5a58b590322003456d8059000e034c0448d1a81470a540ec408980e2019c5a58b59001a2b6c0f9808916a20a5439240899fba01c65ac807116a2022403e8b4d01022d7c03f8b5315663a545ab84db0b16) (q (ReplayFast.packedGroup 6 0xab6156848a83c708d40f147918b321e42144c0591a3507e614481f881ef017c07b40a7814e3bc2392c0e31bc1001e0c48006837f00740df46f9880e274a2e3c5c719e11a364ca868c8b8f246c2e3844912551116392844510791bd628582068cd71bd41db80cd0e361be216cc56105b236ba154c07b055101860308441088e294a18ec31f063a19aa358c5cb1ae21ac429e85710ae613044c447799c6e1de2394c5970e511e8611a87ee8f37009423347939776283c5be8c128f0b166c2cc88aa89ff27c427f47758ade1dd23bcc5970b32269a3bac5710ae6262a267c46d0aae133a3b8c6f51cb90b6624382d90b811d6617f88ce82a3054424381128e8b192432a8cf28e8311042238a4c8e7f25bc223897c899f157424384cf018917667628de90b79148e0758df884d709ac177834686430c842918ec2879317641e4473d926e3862399c98708f23af2397cea902891ca62cc88fe8bdf02ec71443198bde0c62392c85710951c7e53080248e2712dc217448d8b120c8c246470988da16aa37fca79151610dc52f462f8b3618ba37cc77507d21bd237bc1410286012c66646f5880e11bc0ac810308d11bce05c8a72895b15a425646f1803e0eda18cc8d1087e234a0eec25103b90c5e18b831901a11b6e5b7841e8d2b0c446b0465f8b2e1bf231fc5970b322a82317c599139d18a67a18a1a80c301845114611946211fc5134547860a32f432f86cf08f20a0c0a3877489b7184441f41d389b634440e944d39d22082a0e9c4db0d5e136c2a385690c5211bc43184d30b72397408a81d30db62794463896f108620c4518462989b61abc2a384db0b02093c312846f080e15a472389d313560edc234462589223c440cc877489b7136c317862909b6151c312869508de18fa34ac1cf120518fe0118407109118be18885348c531f0426d85470046101c314846f109225ba314c5890f260ae4127849104de3c92312c0210a8d136e7a284db0c4916e6133808a8a6b197427c44db8a6a1bc431485470b7218fc26d81cd004618bc41c82f50cba232231fc5470b72022c37c45b98046099c2ce86a50cf21b8434a86f90b7210fc3798d028b7318fc2dc46298c521bc629a85470a96136c37a865d06361bc237ac4730ad2218c0e789228a6b14d4312c9e5039a22c229ac6f70a6a1bd40e786248a6b1bdc2a386f50dfe008c2ce86a50ca61b8434a8535004626d44dc8b8110711bfe13386f9839a206a37bc6290deb134c2a346f3970228a2378c0231db635c22a5c0230a9635c2376c40b083d1b9e37386ed07760ee45d146ed99360efc5d246e7974e329c1de8c9c8dbb0c4405f868a891b12342e046db839e074a36ac9ab06f51b4e0e7887e8d83360c0964639891e170a308c639108d015e24380568a8f151c30846b58ae235c22a3ce370a8e1bd451845cd839a230a00bc0170b9917de00b85f68be7005c2f9442f802e10ba0fcc01703f10a9e00b82a68517005c14546a9802e3512002c017000917c600b85f08d37005c4574693802e3672346c017142509ae00b826a8d17005c5a44687802e35ba342c01710c1086600b82188cff005c349467b802e32fa337c017134919b600b8e7a8cd7005c73f4345802e0d12331c0170fcd193600b8e328c8b005c6f84643802e37ca137c01704dd034600b80d08067005c019440b802e102a31fc02314b916e64b685b9146518ee36386be8c7310ec4204637822a3ba231ac4871ee9184650d81cd1181151e30884370a8e28aa319c4871b5e3ddc233462f923e072c462462b990a1ff404e4629946210fc5134627802e16242e083230431189648f843f1239188e70984668c230dc419c8a348c1f08345e882510b7d152e2b88a2689b7104c011c5970b32008c52340c98232177c0014061887628ba011c5990192152c50f80231e22121c7968a348047166403089e705ea38dc51a80230a96159413488450192287c18d84db12e517fe1768ee48a9703242cc8549148913b65108371147d032672e846f080e0454064841d06ce16642a282910c9e09dc35b80ad09ee28f2064c0c909a711bc71340c98b32291451a843f1455031624385bc80c3005c0308491091e008c18782e305d21b02030c02312e2055c00b8023061e170c17182e91015015e48b854f0ab20c3c2e182e919ea25c4236845908c5008e2cd85991375005e00b8023057e0322011cb1b1ed6152c72f85710046005c03080c91db20ae408a80571a1a1dc2011c057018a07240118758895b101c2b142b79406026a011c01700460a960bb8dc517f50a6e237842484c307bc5fe419585da3c0a063c2f51d3902c61e6838c80cb0bdc4898cba80c70bcc113401780ae1cbc0e687bf09e213b406482bd1ed6015c397879b00ca01843e1856f032a0a6c00b845503e607b458c40178192015c2768195050a1e1414d82bd1ed61cbc3cd87c30d2a1b9c361856f039a1efc0e487590a1a031c031806100460bec3e78ec30a1e14bc0ed8f69041a12cc11384d3002e07b40f7873d160a02c457c419589da015c39781cd0f7e159c0e487590a1a1e6c0328063032a0bd415b85570b121c7c26287cf0e7e0bec3858784832b032427682bd1ed6015c397879b0f861a5437486790dce1b0c37086610ade07343df856700ca018c0308455066e098412e81f30fee07b457b8b19030a) (ReplayFast.packedGroup 6 0x1f1c554420384063c9a173c04d06f90b8e24785251c1d0b6610080d0858f0cc417e421985c6018410c82c70ae235c42cc843f15190b1e030805705c6086416382e71e9229c442c8a7f1a060bd453d85991ae219743fe42c793f210fc4ff4219858e086435a82d884330b8c030859b043218fa16ccf4905c601840628a7e8433162417180610c6a0b6410c42e78ce619d442486a485c70b8c12887c101590b8e16381cd05c6031418c42d98ad2101c26782d885c70734056825106ce045414d80ad06e23d2446e42c780ae0bf2137c11517e502b6056853d0a762f32135c36d1439094629f853b0a8a35b20bcc1c10e69055e05a826a815311b4255405780ae02a40ab817586222fea0abc58f0152015c03081790b1e01840ba81771d4e0b440ab850501da376c173865d03ba3d5a0bac17502f3147c27c41758fb209cc2858505031a0fe4345853482af0c3c5fd40578152055c02b825702f207343c281cf0826221a02bc05702ae07340e78885087e220a0abc0a900c205d40ab817904ae20f43178d710ade07244a2417985d21a520abc06102ea02a40ab817911522dfc44b417980c205e42b9890682f301846b881c904a1055e16384ff0ad20c3c17182e902ae11bc295834682eb02a42e380578152015c0ba8307062605e432e8e6f0a3e0c5425d826f0c9a06342d284aa860f0184173c58f09f109462cd8910843326fc21d89c48153110405482e7043209cc0bb8bfb0a8609441978f2b140502a617382190e1a05dc5fd82db01510b9e10c82e7060e3d240e68825038f23740e388fe860f3d241838218815311d4054868504760f8c3eb430780c21d04173c2ef0de9086617380611e920862173c1cd1e920184152c1c91295086644681cf11ed04c668b813b0849048e6c1893a80c313c415281310b12018410c8d49060e3a84091869309c212b41b9867a843317540308131054a1624246874b090e0862098c44500c30b9c15280610262171220bc5670ac61c4c20f41318b12159c1428417080e04c425689090bee12d41ba862a85cf0b9c7a485910dc23dcc426462b885e0a6a2efc2eb078a3dd4229886280c3175403080c5054917562c7817c8b8f3374188852f18a117163b88e5d1c8e0d5c33544419e9221f42208a388a870bc46994107820e177a289c49309d61712184c3091ac9112668b862a888f0c245fd4441888229da152c2a51a4a1ac2222c58f02dd0a9622284f1088e25fc152886713010a9617e844905de1114362858f054a3d2428485670e12295a224c447088a112428988d8889311142238f490892163c71b81c90b8d112646e81c91269111e21d8447089225aa030cf4900c11126222858f088e136c2b98f86888b111401082fc888b11142ea81c90a8611240118a5d1205150e3e48904888b13c42a18d710a8a11122eac2fd0a12159c2398e991d56086c1f185d50ee1213e2d4822e9097316c0f68c7a909314ec72945ef8bde0832315ce171a16385204ec09d14da18aa422ce95138d210623684648c7314b414f45f78d2617da295c26f0a5618e241fcb09163a07b4594483d91d210fc47048378a161f0a293ce910c1d0c4e189852690633d74531482d86e23cca415ca8f10da06ac504482981e60ff2205c40b17e5209e48c8a488e671ccc04644ed8f9e13b240cc9a3154513862d384e1098a0214349481596ee2f04001480f8b3616644ec480b998634842df46bd8d7a1bba3fec5710ade29e23fbc479067d1fd641587708fe329b40c641eb819e07aa3f3c7e719560ea459b47ef99ce32323f3c3af07422ce23edc7db195a0e9465547db87420eac65840c386c2030c55b43a396160e8c62147d5819e3dba038c99100e20c144ac89ac856b165c15a47d386da25f2140c281044d1f3e1b6836b14c51f2e4c2895f05f60bfc4ab43a3874631123e3ca9508f62a123c9c50909891de66028c97052a318a371c6e315b91dd65f58e4b17c91a6e34d88c48e7f332427744b7896e1312371c1ef0f251a6e23d88ce874f0e9c58b463388e633aa2a4c01f07310e9e62f83a718c5138e1bb829e853b138c096415b853a056c5c28b328997379c740809e87d711b4319436f8aee21da0adcc07073e2cba091c37502460a6a062c48d0b1211b431a8487018a188c1f583b70c6600bc0ad428b9cee0a2c34d428983e60a2217ec2fd0a910d8e70d84cb1abd0bf61b782fd1c6e0d8c3bc8d708d630dbc17e898d0bd210ec4c041518baa18cc49b855902a10dbe1b785991ae213c43ba436f85fa1ac42cc8d710e7e15c476d836f12f11ac62a484730b3214fc08a842506ce1ac22a4c2fd1971111631e8d6c815b164437086e30d6602b217ec5130a9211142b985910dc2192c0fb811505f911163e385130ae61644370864b0f9211147358a588f9315cc2c886e10c9618f40fb47c1822a1f023e3c5130bd215223e2c50b16451f0e5e186631e5203423a0ca65087629fa39ac55b17a20b5c2df472f8b52169c39a42fd8b1e0bf2314cdcb1c2e08ba17ec2c10e5d0a663a08628824f0bf409382988f830d9c14d42d985b2158a397c4730e5e10923dfc46f10c51ede65a8d850a711ed665a81e91b0a2a0a3d0c1f10f411b761cc835f083912ee18786dc81530bbc492409181aa0242053c0a9014d0b662ad82d8860f00bc183448b83a6290216bc2d70975))) (q (q (ReplayFast.packedGroup 6 0x176a0b0c2c507760d1c611414b80f600dc63183cd00be034c1dd8c6108be308c0b08183035a052c2f582f91c15069614e8c5f006e318c07480eb025e00dc6318001053a317c1e78c5d079a0e7c06985db0bc61794323869d07ee125461a80eb18aa03a401b8c63079a017c1cf80d309ae316c2fb8c67034a3184155806109ee344a0d2c23900be38ac0d289c71c9117de2dd86f289af0bd4199872506921e721e7c0e9162e317c1cf80d3007a01bc2ed8d53006e318c61a80eb18aa0f3402f80d315860ee4630845f184601f40c18725001608cc62d8c6709ae314a14ec001017a2b0c14e4381806e0efc631429d853a379a000c001006e318c632849b1869000601b8c6300022e2c2ff803718c602f41df890f18b9001e1cf8d53072d00060008c5f18ca03ac074803718c6001c097cb17138e04ba003c5e50d3a0e7c01b8c63079e034c1fb400198ca00040038c6106ba0e045c580eb0bed0e066328001000e31841ae8381162e03bc2fbcc5504723d446334381806e318c1e7839f01a638041cf8396800f00dc63183cf073e001c34c8d530bee315407580ef07022e2a2fbc03718c608e463380a11779001e1cf803718c60eec5c580eb0c823152000c03718c631941e785f7171603a40758c550c6a2c5c61a803718c60e7c06980590d321a5c6a98007000201ba31ac39f006e190463145ff877631822fbc03718c60eb61dd8cdf18c10e7e1cf80bd075a374c62e45f382ca34bc70e43ad806e318c1d68b170be303a42ecc3bf1715173e1dc8c60873f00dc63183a718be0e7c62e80e90b9e2e2a26bc2d708b6135c6eb45cf806e318c05e83bb121e31822cdc3af075231740508c5e86db05840794037806e098e2968c6681e7117c611403781e22c5c0768b8b006e034c13185cf0eaa01bc2e78c5f07b6166c63280f318aa08e40788b1700b203b45c5807b186a034c2ed836d0bd6060c61145cf84c63174076854f1715166e61a818901da2e2c0788b1707ba03cc62a826318ba01647608d5307021d542a7ccdf083f0ef46304381872e2c5a1b6c26318ba03b45c583bd068f117c630426381e6315411c80f1162e01640768b8b006e01ec61a80d3072a317c1ed83a90c0a176c2ee85e30bd6179c3238dbd042e068c4e38262813f160404f8dfb0b7d0d0e34b8b3e84d3073445341b1838a17ca0b4c1870bd5053e1a38a0d036227540a788730b9e05a45338521152606ac1a18167028e09a44d085d91e4509a676a836d05ea29a441c41698ad2173c0d887bf13a9053e0d889d5083e022c2858aa5029e2a9c2dc8a6702d2159c54d83810d6e216a0b4c1b10bfe27520a7c1b113aa166c0a7841f05da2034045850b04d2153c7ac81690be202f43e14269883e06c413489d48b37107c0d889d50aaa09a220fc47503622754176841f1cd2253c0e78a9a8363166c1a38a0d0b9e06c44d082f70421166e1a38a0d0362268417b88730a422a4c0d583370ce6192c2fb4521883e173a0d8c52110e6173c0d88aa7068e28342cd841f152606ac41c82f51e0e11e424f83f5148514862e782f303622a9c1a38a0d0642084417a8ec31e0e148424888368423166c2ce8669198e0b2412d81f500c506c62d6863503621d840b78a9a83630d1c50682fb04220b2433481b1083e2a4a108c63f04b607d4108894f00c618d231fc347141a0bec70541b1868e283438381b1150118ee28587088c6b21cc1a38a0d0b3618be1b1859c883f13e420f89d50ace166c6708a030bef357c08a8e5d0685107e28582eb040e107a1a3c5cf068e143417785f71dd6299a2fbc5cf068e14342b382ef0e122a4c21b8a80868f0d1c54d45d98b322a922e7c94f039223e22e6c5970b9d171e06e8db28b7b1d6444944e389c6074a2b9c8350232260a2b7c4290add15c601c8e028adf0e841c886830d4e1132031c50b00c5085610a856391ea07244a444558e0611522a2c47b0825150e2bc829714961b3a29fceaf036114ee29d806688271734513853f1452008c27b8413145914fe46184f1039a289a1b1c6790ca619a41b1453d949227a417d89bc8a772fec160407381ba01ca29ac8e5087a23b2295c509098a345c70b85388787290c524851114890cf602f808107a635420f1c23503da0cf20dac1b503c607b479b418187863cf40e4891482530604094420981160822292c1cd0da50dc61b88cfe885f16a421f898f134225d41c4889d05de0b0417985a709f210bc2928c5f09760ca43db452583de07b45988e1718f910be4c789a107120bbc16085a70efe11042628c99096a0dac4c1842f0e5d147e3608ce88a0302ec05c832489c3137c7404261807a01bc79780dd187507ce13081f303da20fc2168af686c30d842ec4261907e10b41308af8891b223c448412d825a3e9c246412999f604a404f44bb9d4e32d411244b7817637f2253cde71d0216f2247cc5f07b23192246c3ed094d111640a8b79073e036e06d8c1f01b62dec5e2405580aa1312220c50d096d079623d808c837f142472681bf03c910fe6f38e3107320d7c231441f94862a0421c8a66882f18ec280408d8aee0234667887686fb101c72386db06e619ec20b405580aa1a4a1b6c2eb07890d1e0e688f88687299c08c8872865f046446d4319926604644174315886e110c461431186863402135c37104d50c1e0e7894c85fb) (ReplayFast.packedGroup 6 0x4ac0008e148257318c0088bd5162e04ac1cb85db0bca0eec303869d18c204bc632845f18460e3c61a412f8c5a30d2095cc63075a0e9a090c6f10131040e0088bd502be03ec0818d93162e041462e411180222f5407d81830c160522082c357009a1f92081c01117aa03743c4810d18ca31746f28c5f07520f9a080cfa318bd01ce0718dac8087186c304814880830eec1bc8051171500de0088bd5033e066c5ff8c351846057c0c740118086004462e8073006e317c1f08ce9006e317c008804300820d7c3b184fc80e701cc631404f8772318a01ec03d0c0900de0088c5d008600046fc8b8b083e00040218df917160e0c0208495009e2ffc2168037091e30d407984e90589013e0088c5d074204dc58b83970bb619f41c88c6508be048201bc043002231741d08041092a10b46f786830d4e086422640118086010424a8001009e317c02f801118c60ca45c5807b020231841e98103020a2c5c1cb80d5006e176c2f08429085a187c6328bff07c6067c61a87ef058a308c042871b01a20c5c118816918b5040e0278c5f0022318c1d480cc82030044631804f18be345c58b83a90022318c68b8b1700860ca45c5804f18be014c1cb85db0bc217ec30f86a702221044092810102062ffc611842d055d04460208495089610a4632845f022100460278c5f008600041e683a502561a6434b8d531bf22e2c1cb8b17026e2ffc61a842d030a0042088c111184504ae0278c5f1f3630d2027c04f072a318a027c04f075a2e2a085c53718a9013e0008df900872b0c02080431716000402782b6819b345c58b40438082057424a804318ba042c58b8c35025e318c09580d5072e03342f08c650c3e180a097c12f184630d40858b1700863174020808501aa057424a8001072a317c1d483970bba17842f3861f035e1e240c38c6518b60f8c153864318a6024462a412f986a042c58b804318ba014c0208495058a18746a9839702560ea462f8cd109e209d2095cbbf1bca0e9a085c04318ba04160008137020903fe633823918a9010e02180d71869010e0218bff021603fc090cc23008212541d783970bc2187c088c2c51869042e0218bff02ba30d41de8c61026e2c5c08880af88be3192021c043085a042a021c04102ba02bc34180430217153c62f40af82ba010424a861f031e30d2021c34f0742010c24a8ac30fd20e343dc8c63015e0f6c6308c67186a063c6f5861d1a8214c41578c551846084c22c8c52802319f42fd838d002204aa066c3970bc2187c0b04073800201ca034c27d0e8a07da020c06902fa010462e800119b203340908c631eaa0ee463083e919ce124a066cc650b1e010462e8001186a12642b784f518be0e641cd8595003e03342c28cd71919010600080530216317c0978c6508520102097c06902fa042c62f812118c60e9420983470ba21fba090ccd909d6067c37b411f89ee0dda087c537138d010620983a90081042e03480531ba1041670a814281ff04dc58b406980d2317c07f8cdf067d03fe6f28e4680d301a463183a51586104c214842d18ca2ffc090811d023e067c6f68c35093a1ef4723846f080e07e41458a3301fe124c51c83f118ce144451a40ff88de074c2c4837c80e737e42ec406980d231740398c610002047c6fc8095877a2e2a039c001111501a60008ddb18be106c0298ac3155612dc59286a918ca31842148dd91d162e2c01b804199ae2c5a01bc3a91b520e5a003c53118a900161ca8c5e800300045c580e9162e03ac0028c65186a00dc631839f138e36d40394005834a0e7c01b8c63186a01040028c5d000e2c5c130803d0bb6181c0858c2300d20efc6528095171501a607f8b8b186a042c611815f17aa0694082800518ba0f3c01b806918c60ee4630835d09023d32085c00518ba00dc631845f0b9d03fe0028c5d006e30d4631836d0b9d01a60028c5d006e318c2f88069184605740028c5d034a30d4020839f006e318c58b8261007a0efc2ed8ca51716181c04ac0eb18aa0ccc62d82ad029203fc5ff4069800a31740d28c350082157c2ad8561073e00dc63180d301762b0c0038b1700b209841df8d53171603ac04a8c55040a117c6298c61079608ca003c00505f23172002c005162e03a45c58c35006e318c003836d0bfd001e0028b17000e00dc6318c35034a010424e8005162e03a45c580ef18aa085c6f54041830e061462d82ad17fd001e07480411715001661a800717fe06140348059034a00dc63180d31bca317c1e6814b01d631540978d530466314c0e0810b010201f46308c23021e0012085c1a500d230d46f28c5f029603ac62a8059000e2ffc0c2803718c60f34069812f1aa608cc629810b05ae316a097c069006e04bc631410b80d230d46f28c5f029603ac62a803718c60f3402c87250bb604ba003c06900b230d40d2839f006e318c06980b9055a042c09a8c5b050e001c5ea80391bca01bc62f85db079a052c075800518aa31840408724800f069405c810b026a0a1c14282ad18b630d401b8c631d76318404083cb000e05743b88f4a800f061c01b8c631bbe0a7430e8c55000e03ac5c5429d80b21c941a14001853a00021a3c42d026e2ffa17cc0e907022e2a155c3bf18b9069600081a517160a7601b8c63077631841df8dc918b9052e5c58b17006e0e7c00380f50c16187412d83970296)) (q (ReplayFast.packedGroup 6 0x13dc290809b0966144426886c30e0a1afc363846d00721cca028c09b10ea211c43c885d10ee1afc3638439130e214c1d987f7011900e6278806109ee1484072846d0a12159c2ac855d0ac204b402a84c50892014401c887510f2208c04a85110a5e03345a3405189e2018427b856108da159c2ac812d00aa157420684070452142426280510892014c04b845d094901562ae8509098a1034203822900a613c4072840f0192035429c83f90fe211b425284891d3e0304037809d00c213dc1f9852b14d20152037c5090d8a146419484c480ab142402a836701e601bc1e3854081e724cc18c8162814b029452440e581c213dc0b740e18a12159c38482f113b611b471c84870e960fe4313815081bb29141c48a8481b704640b140d589e21b1455840cd83de31c2064c249037d02c649381c9119902be259841709a102961e182b4813715d42bd8a88812f1b8c02c8b7880df249c423808f1442142403780c8812b208c01c883e81230c34773406f803600bc114406d81b60eac40a4059829e23941c488cc809f241c43d81cf112d012657f868f03560602021ca15153206ac43c404182aa11c44318e3d0aaa093c74e8925063900f60bd81091cf100e642e8389108d00de2298f74802f295427b8a1880231af443b400790d63102002c3f10299000661a8001000a06240038c630256039424d8b8b00223174714815d035e187400b800718c604ac5c5801118ba0004714805101360bcc0218c6106aa01041bd84770459005e0038c6318be0e940218c6106a61a040038c63007202c2008c04318c2013c003c06d0d4600445ea804318c2001400b8c5d0092308c04083d5031200dc01e8b17082a12640008ac3000e01bc22583a100b101be23c8043158610a472c8c5f07c233241cd835f1ef21cf2036c04318c2020400b8c5d000a0f540c48037007a2c5c0008ac30cfa0e4402ccc5f077a376c0378b8a809303ec0af8d930e8e0e3a01cc429000900de29b852d01fd005e00880171a2e04f200bc0371a2e2c5c01c8c2301ba016400b804318c200141ea818901020e5462f806d071201242e38d6308f61aac296851d18cd01b668b8039184601240218c6106a6345c58b80dd00b200141ea818901020cf42f685f50d021a243568393076a120c28882628093065c0428001046203441f28c670472042a01ccb1701ba00445ea8059002e010c630800507aa0624040806d071e180430380b30c3206b412e810a806f005c002818900222f5424c80cd007218146aa8efa802f00445ea815d02ca0ca45c540058086318400283d318be0f5c2708c66800f00440a0400598ca001400380af18c5001e0488c67000a166c58b80071a2e3172003c09118ce00141d084e118bd00160488c67000a316c0c38c6500863184040801117aa00040248b170072037430280950bc208dc11e861f18aa005c003803703362e2c24e8c23043a318c0af810d19f23172024c09118ce001462d8c650022000404b80a5009208f400b819f02810296632804318c2017c62f80a518c637945de40a580be317c0088bd51bca332462e8421082a1eca04bc0e501c60292024cc650122319c1f8800518b6061c0218c61010200445ea80011ac617ac3238619000e2e2c041804901aa05740af80971846083c0cd80d1049a36fc62a40d5830e010c63080810bd618640398ddf014b31542988c62800f061c0088bd502ca04ac0398006812b01640524091812a2e2c0088bd501ae024462e800518b609140c38c65008631840408de518be017c2f685e702c2388a052c60d0c0902560488c5d000a316c1228c6500022b0c6f28c5f00be025463183e319f20ca4179850b19a60ff204ac18700863184040800101ca12746d9815d1c5102460028c5b048a061c0218c61010200f458b83bd014900f602c83af01ba183401e4005802205140028c5d18ca010c630809118ce2d0404a4091800a317463281a1000203541f1866d00863184048864301060252048c04318c2314c27d801117aa00045618c55036e348c5c5806f07f9001606a80cd01aa02441d48004812300445ea803918ca068400080d507c619b462986050bba179c0708b8b02ca024408540e18bb618c40d0800107c619b462980430106191432187511cea315206ac01117aa318c24e80d50ae22c5a06ac12b014902be1d583a518ba379462f40a59b962e2a037cb2114062702021c01100862e2c0378049014a050c62e40a5814a010c5c5806f0092000404c406f815e31941d98b1700de037461a40af815e007c53040af9b9231740218b8b00020264052c15d186a00445ea80a5184603ec6c985f90221029605780a518c6125c06a8c35031203940d786210d3a04dc31640d580862e2c1d980a518c603540ae8b2081ab2c5c070806e814b010c5c5800107be02940ae8120814b117c63283df186a0edc24c801117aa0d341ab835d18ba317c20a83a108520292021cc3501aa31940798c3500222f540b280fb030604442fc8043020503561d980d500222f5406b818902ca126409581af020a187462e86810722040206acb1701aa01be630801117aa2c5c01c806f1e9e318a037c3df162e243c0088bd5007231741d7806f0bb619f41c8812e82c3085c62a85370255052e1fe814988e60dda0a1c3570fc904de1d2812f99be317a095cc630556) (ReplayFast.packedGroup 6 0x23c0888d3d1281044617686af0fae11e4088807d00fe1d5c3ad87530e9e15fc55e8e370ed104de3a78579157904be3c1876b0f322a5c3934111839e0724008873a811f015408881371a7a20440888e2f0d9604f43b2812f011e1f7209ec1cb0e9104be097872100fa01ec404412f902204f4097811108ea0bc40a188031c5e1b343348e3f0f2e0c3418583c10a1609cc2aa867f177e067429c41438022044209ec7650222073c09bc011100504be5fd8765025b07243a4412b80fa01fc722412789e60b3a090c07d00f60d02088c07d00f6044402a81270f2e38fc33286670d22185409087210f4e05ac69e87dd022a0a6c095856908de33ac3b2412b86ce02044bd4121824e1e5c71f86650d9204844018e2f1021048617885670241049e17487eb1a7a3bac21b87dc824334f4772411182221d741778d3d1dd6005c3f184390f7504460e48736821b11c4733410b899a06d2084c84712ea27a45248247146d001e1938006820b0b0437341038b4a0a042d285ef0845011e1d18c4316162f2c61e80470f41040606f823519de078a07fc8bd104606ac47640f398fa324c1998c4481cb080c04540d5884a013437640cd8aca16041b040c993c6323c13c85fc80ab0afc27b80d505ba336468480c901fe015c07280f300aa0332079c8f711c203cc47440cd89ee035468480cd009d03fe0648cd901f6073407f88e7087a23ba07fc1cd01aa032407d84af01fe237c47581fb06dd03fe0e78ee11106079444440fb839a002a079c1e511e503964c4899f132607944cd40e187320e6c01881ea81ab13dc16e80e105ba0354770888681ab073406a80c905ba391c37f40d585ba035427b80e50b6e2512072c4f705ba03860e480dd839e23c206ac4f706ee0bbc06a82ef1cc6106c0a240d59c2e0d2a066c2dd1a1207540008279196a0d22064c46d002502b606280c9015a10ec06686b4815b0184056829906720734128841511a102b60308a7b149e02b420a8250819b38dc2d840c98baa031672e811504a1030634380d10b7e092c29c40a583de2cca04ec9c702b6002a04dc27d05fe3bbc0f68542812f09f465b81f6812b27cc1db4073830e01ca047c5690c6500ee01d8288811b165c1e4406f85e620da029c57f024d00f605c815680271abc25584a50fde333437b801b1dfd002e00985e90015004e00988c5062a2302009c00b0026233c07081d28027002c03786af04761f5c23c8013007a0bcc43f81cf011d00f611d8475007a2502009c8930026228c03781471cb21b4437b8669057e1c1c76e88b08027002c03782ed002611d44a0808d0475004e00988cf118a104c02980950b6a1c043258893001618dc0fb40958026002c176806f05ea16f46b488b080a7004c46784130d3615dc005819505ea1bea009c00b03a603840e9800b161a022a005c06f00161abc449400b8826206c00588c5012a233c04b88b10d36091a005c095119e025c458881b00de1cb439886af112616f42bc809b118204647358e3500d2192432581a3034e32f433986cf1eb60cd41ee82430016347400981cf00a6015a04dc095012e22c403786af0b7a224c46784730c7a07dc32484a5197a3a6a04bc06f057e13dc02b8ee10a4902560e984f700dd023e008805680df2334011806103a63c7c4674065946e29244de884713d206ac29f40579572015c4f2854b04a628fa02bc06500ae0b1c51f405780ae26dc285806f03be210a037c057136e0bac2b2806512de142c0378709146101be037848a80cb015c4db828505d6122c0328a3b0aea28f428884b3011e0bd416f81f50f21023e24580230df9019627a854b147d015e02b806512de023c04a89e4811f231c04b848b05f60724108892080cb122c182806513ca023c32b8661059207d40bb8ab8811f122c04d805680cb025c04e848b012e1c0438386610cf232ec6bd8065011d02762458edd08f21f5c308409780ae1abc4b7848b012e279442183630e0e3b7423c809d1c6a045472e8b44813b06ac7be8a30812f025c02b409b860a13d451d8259118d025e55c809504e60b440bb88c71b963a9c15f89c6812b0aec46384f50392248413982d102ee372c4224057947e086451f809500ae279204ac48b147e15b42c886e90cf21b8433082fb0dbe35ec22a808f83ea096c0318920811b055401e406f8a8a091a033c929132d01560ea806704f20002028c05100aa01844e6405589ee014613489ca80733a9c11340118ace142438480e509ee004471c84870e96133c06283f907f614b429583eb0b86396416981990d163ac47b8401189ee0184278852101ca159c284870908da026c028803900aa209c02c80dd00221444534806f05de218c29e86fc80df0724493405589ee13c403085210136014c07280510023015404d8a6914de29440088a6a80ab0dac06d405389ee018453484f10a4229141e184b30d7a134201cc06109ee13c4290809b0072018427b84f101ca17142e48479014900e62b385090e12018407284f709e214840288a6900720e24413805900a6072449e4053841e0bbc66d862f13f500e623680e50ace014c03084f70072142407284f10a420144236843f013a255404785c509ee018448085670a121c241748a151d56097c56f403980c213dc01c88fd00aa07244a8405581ca159c236805390c6171201cc4f100c2)))) (q (q (ReplayFast.packedGroup 6 0x175c19a833719e6038c0c4812c826f238c09b81cd14f104de27b813682a705d409e4137829e04dc0308a7882a305444598011039a27ba0a8c01713be10f44f5414d8016236c21c88e4828b0dcc4fb41439d4218aa09ec4f700c20044058813d039214d209ec93d087a250a09bc1cd11c5041e2b38106802b3d2c09f40098012005201dc009007504be0048db2825b0024572412b80122b8a093c0091a8504860048d3e81670024059411180123472006c3f10b760032086c0b51c2900de17580371cd103ae49e80a791ca3ce4008850b02fa384477582eb0b89023e0cc819b1e2102061fe8b251e8101fe2ae873e80fb073454f407b86260b8c0684079870e0e2c209402588a20092004c0ad001201ec391800900f601e40e684f70ebd01ee03c84f7039e072439d40098256023c03e807b00120434040878305d601fc3cf87a702321362040c00901d634f403c80a7021a04ac2b2807d010238ec0d586130c2a09dc33b81f71cd60cdc08a82f51e2239743c3870b08a6114460e40eb814e38dc086800900fa01ec07586510c2a1e9c00b863d02d503ae71b81f71cd618f400b40a7821a0024053808f0f62044407587fa822338ec309827703ee39ac08a8e5d0fbd0436053810d02561e6417580eb0ff601fc3ef84370fd903ae09580a70f320bac03c8d3d01d5043609580790aca38dc08680510bbe1dea086c0790256159469e810d08de1c2c357876a821b04ac0868787086e1e2a086cd3d00f21594175870b006e1dcc21b8776806f00dc1e2407f9a7a3baa004c00900f213d4040807f059e3d1c38e40eb88da3732053c08f00fa01fc053810d01d61e543d58e5b0cce185471d87f300221ffc0e6874281d70444053808100fe38fc0758f0b0f1903ae05381111c7e023c3c1810d0b2e00440758050822301e4040807f0cca1b24283814c821b01e4004808100fe1c7408686650d9238bc28381270e310436004808f00fa01fc3878e5b0e21029e05382eb0b2e01e4004810d0e3a398c23680eb0fe504361758597021a01e4004807d00f6398c236846f0e2e0d0400b410d8012165c03c808101d61c5423d8403029903ae7278e3a814f0bac2cb8009011e01f403d87110a163bac1a0879e80f30024390808f0f5e01e43fc8e3b0c2e20442cc859c80f300444018079039e1d9203cc0790fba15a4236807d00fe218c722879680f338dc40b8597001204843904009801201e43b2800902ba146c040807f10223c2c56b880280f304b4004c08f0222043404580eb014e002403c810d025e0af403e808100f601fc5d28c3118ea05cc7b38c9505f60512097c0a70b0a002403c810d010201fc3a9812f05ea0af463a8cc1188e0acc19981c11bea31fa097c07d010204bc15e8c30825f020403f812f1afe3d9c639825f0e4d04be04082bd1929029e004807900fa020403d8327014e04bc3cc876b05fe30cc5d6817102e6020403f8e690f1a3c2c3ca412f80f20024053832700fa020403d812f0f020bdc1418c33175a19940b881730d9239a44038e2f102504be03c80a700fa01fc72d86691d45029e03e87830f621e943b786d10cd21c1c23f87a2801301f40048479027a029c09787830ede1b446bc8432825f04340048479027a029c09b8079025e01f403f8abd0aea15e40e782cf09e61df209bc07d00fe04dc3a940eb821a03aa053c10d014e00242c2856508b6134a09ec10d014e330403c800907d21ec43b48799028604f417a81b9056104f603e807f027a0b320a1c7990ed21ec403e878105ee0a0c09ec6610ce6285c3a640a780f204340a1810d014e03ae0ab8756814f01e4004845f00fa01fc05380eb064e1dac17f8c2881d701f403f815e814f11e403e807f157a0bec2ba85790aee30a419381a1065609546138c210546029c5f7400980fe04f4075800900f62e6c0b98079021a051403f813d01d601e40a8878302a60c9c3b582ff18f1054e15e8c7682a3043403c80eb00fe054403e81530aee2af40abc1c90e55054e3d180eb00fe01f455e85750299054603e807f0eae1d4c3b48abd0aee1d6a075c0eb029b13d4167414582e205120a1c76903921d32075c4c7027a002403c810d1c62050c075814d0fda05442c583890fa105460b881730289053603e807f08f615d43c58a870f4505163b481cf10a2201a0a1c13d001201e42638e31029a01ec03f858b099a2e240a18d751729050e0a18156827b002403c810d0aca01ec6608cc31ece0824065815308c2134c2c28583026a38c41678145027a05440ab8b8d099a2eaa0abc5af0f621e6417b878082a32ebc5da8b6d086a01c20a2c471044205c46e64009821a0024104820b019e353a004c07d00fe30bc086800909ee1a3a004c07d00fe0cb40868009185a126c60a40eb80fa020403f87a50ff601443f98e5b1d2e140a03cc10d0aca16040a289f302a2055c7888e41101601e409183b680f30c8c03c80d1052601f403f832d184e03a407582a3054213920abc151028a04342c0856500fa01fc0ab815b02bf0af4613415b824629820abc581101505462c0810d101605140a6845f1e2239040cc814306490516086858100fa020403f8145101630aa0a2c10d028a05362b2817102e634f42d541458b02020403d807f10162e620a1c07b00fe0af45c9411188ea399c088413d97222edc2668bb28223) (q (ReplayFast.packedGroup 6 0x13741378a6282a7158c0a4c15d029103ae47a846d01d602442b1414f90da045408c8e5d14c503ae4e88331134607244a4846d01d621b41b1870714fa15dc3d68d00829b046426e41498a3603ee28580fa818b03144e8863d1d4905161b587d28287085c5d8412f903a10e440f412d853e003a095c12b18da0e84637412b874a0eac635412381a219b420241118b4a213a05bc0b70945043e0a484aa821304244fc81cd1169042627b80ad13f501960328122820f019436a410580ca0762081c0650a3d040603285268187019406140fb80ca3b92079c065078103ae0328a0281c7019425e40db80ca0782063c0651d2102de03283588163019467540af80ca16aa053c0e30221029603282ef0c7502862cb882c8047165c011409d8c9232f43d68edc81330754034409180ca218a011c0230079023607181890221020e1bb811b190501962d1808d010604ec7ac859f1b9616840bf822f0ace1594032408d801e020c0468acf01222b341d08d1715950246041808d03522b3a046c00f074a0eac5668acb0106159c2b48d2c81130eac00740838112159c2b2800f01220ebc04683ed013202740cf8de519d2363c041802f158a02b409a81f111ea0a4c0e78100811b0234048409d801e02441d780890ace15a404c83770a5a020c55f8ad91582037c0c28de719be363c2638ad3158a0f5c09640999eb2167c29c80a115a9024600785670aca15a44fe8aaf015a1f3a046c00f0ace15a41bb83af07522b42044c5a10aca15a4252817c810b137c27c40839eb22ab41d78ac680fb0ec400740658432085202bc4ff1061014e3f38ccd0fb5011e17f86570ce61c046798053066a3b747ad824301c611f4097403d8d4a16743808156801f003c07d80568047167432986a50e02195c2ba84af15e23d6c0fb82ff15d63b7468785cd01fa145c28a84310255003e27b80ad001d004627680da801f02c4007847105e639a47a2400f801e211c4de827f0046001c0e98df70b3a29245108363004227a2007ca45000e074c0088a4913d200f40aa84710f3611e401186a50e023b744ba8285001d00f652280070022074c02b82eb0a16008c42385cb0d3e0dc451082070b9211e400782850211004602b850b002200840e18a2109da211c42d81190d721aec35086531e090046177800f0aaa142c00282730e12074c0488512801f00f41758011146e011c00782e11d3a051c42389e90356008c0b385870c7a2882023c00703a5003e17a8065001e011a01ec50b05d6387c3e6800504e6074c289846d090a00f425c8684807b0bac16f803d05b10046209850b05d6081c510801103a629242bb84790e12155427686fb01b6031c26d40658826113c28585530b56218c17982ef00c9019e71b80619e2e005a02cc4f714990146056807d11f901061798040808716040be40378ac2270c6c1895c801704f4003cb0d000e13c427b8061029e00442b3800b008616241908ec3006e129c287852f101e029c2bd805911da28dc0288a95071209fc25980af1b4a07d41ff8225016e372c41f405989e213dc030814f000e002c02180a70af600dc4078ec30a1e01644de8a4504fe12cc7b98cc50d7e109c268405989ee018402c404389ee018400880431532292421e8a888087004427b806109e2053c0218a75146e2a547b986bf06dd010e27b806109e2010c21e83c30119010e03084f7014d002e00284f700c2004417a800b008e010c432843d10b9010e008800509ee018400586e50106010c0d5808500ce1c02042c01109ee0bd4278814f17c20c4428882fc8107004400284f700c20bd40058047066e19cc02c80679ee62a5202cc43d014d011e4f48a37108e292420981ab05a9002e00582f5000a13dc03080070022162418d8047101e0164033851b13d220e451b4067808e001c18d85890a1a002c0a280590cd613c427b8061029e083c28d80eb071216a4023850d001605141cc806701120214041408986ea1bb2041c08316f1019e02384c3000e16240058287095901661ba850d0ace39a4081828108323a42023c50d001605142208142801713dc008817c800f13dc00282c10a1a004427887b5000e13dc030814f000a002c70b8e150c52345c175842f0a721384280800103aa22f402c80f28017018427b84f100220004033800b008e0bcc6a4814c808f004403084f709e2001c00080670016001407f8d1900b23112005c001029e0754087897507ea0292003c4f10882079c3c984b509ee001416080071b96083c0088061161a011c04c8001029e143429c82230a463bac00581d512ea15cc577400b8016208c1978aee808f372c00085371aae02244e380ff008d02662978b130139001e586850d0022110404c81070a6e1e4c25a855709e2079c03084f7000a0414160871f076e0004211824f000d041e112822f05d614e425b820c813314bc0ed4007829e0bac217800703aa03fa012c22717a2007404c822e802b372c168400582ee3b8415c8bfb004a1434586802109e20b440028dcb0aba103c2628fcf002900160a98bfb1aba1434139800508d63cd4294402582a60bbc2b380110a0a2aac139850d0a26008427b84f1161a16ac5fd815b088e009416d858d08d6157475a852b020e04fa0a9c15302be13dc29d415f861e00840bb815b8d8a35920abcf5b1dba0f7417f827d0cf2) (ReplayFast.packedGroup 6 0x1c012405580aa0092038c1e903ce032c016813480df01bc01b8039167101be59b803b195501b6596803b0072324c68c8c9080d7047c0124051804a13d41cd402580a20092033c46f02b101962cb84010aee1532030c03b189d016e5888041161d014e13e85790379012e251841c808f01f45984045928e0724479400f870a003a021c369001d01061d2800e80770ea40074039875e003a01bc3a1001d00d6221800e8067035c2f9401b89ee373a00cc57d19f900560338a648013016c004401181be00ea006c2ff0ce6011c19b40079a2e333400e8019003e18ac68b86af000e13d403b8537199a00740f38dcb001e13dc00680110036003c27b84390029006e02a80330872054412f801a8067242c483401b839a24b2008c00f00220e2421c8881023600e2008c43911ad003600384f509ee004400684f70036238400280a111cd006e27b8881039e235200ac92f0396297a008c00509ee1abc00384f50a6e01dc666801d00aa079c0e680111272003c68b898903aa06ec12f8180802326644a28a9d140a165c17f856a800f083c35784f7000a13d42968537199a372c00a801d0032006c01a804b022214640488e6701aa345c03b8027064e03c40088b25155612dc0034027801e01c421c87ca8023372c00884951b96212c09c84a51d72062c5ba8027171a37ac61b4027839a00a2008c11b010632bc6348cab02162ea2003c6a90c4500160038027000a010400840278d5e00940a280068023001c71b808b0009001e0088007004b008409e84f8802300940078011000e38dc27b81c9127e10f449c4025839a004600580070262001c71b84f7001e0044474843d11c100460e78010801b037444340078a1638dc003858900861bac0024007804e0014172800d01220bac2858033049e001c2df85c10a5a14bc248845301a23b4c05680f5051a024c09a8125027d001e01380050066093c172800d05d6001c2858021063e01440688663015a003c2658377008a093c006831f0cc60b9406882eb0a160092019c0270fc20012014c833104207544344027800e008427c82bd19b10096076822e801b0bac3e24005800a00a401284f7004238dc00784cb001a02e4312808f09222aac1bb84e308ce372c66b804b08e20182006c0050b0201540948595004200a4265802509ee00dc67d852d001a014c01384e300661a1a029cdd50fe900ce0078dcb00ea04e408380530256013c14a8132801b001401b8cfb0a5a13dc02a81290042132c006840f081a101c0e2802709c600cc03a8686806f00142c080550226009427b8129004200a4265800f001a093c71b80bf0a02020406085a50b4e00dc203845d03620ddc2718dcb0096174c030c06d15fd00de23480e30df2138c6e58cd700963b42014c58100ca0252013c00509ee0ddc2c080211c6e00a400c8027016a0a3c061808119ae04b2012c0251c6e142c00680050b02093c0408829096e03b473280b10a5a027a012c037000a1604010806100d6009201bc0050b0213dc0108267080e11bc31280e306ca119401b84ac80d7041476240618a160014282853904da027a022c6390a71009600284f706ee00340128dcb025900960bb8005044a09b4297809e801b00142c0824f09ee008471b808702023c4c40581790c1e103c20684070a16033400e81b303fe003467d8f110922113c22d8ecd08ba048c331806f1b9a034c092821f06fe14b4007818b088a04cc3ba80f900a604bc095806103da01141208c8901ee321a006c0050b02040471b880b0c1e07fc129809f001a33dc280850b081a025423385a908e214bc0124011910610f444240058016004409881cd000a38dc08b80fb1f4a139c17b821101fd0086278802109ea014201cc143190d008627a8130800b029400a8021000a09cc2858377010a2aac177850b000a1f6413984f90a5a01fc32e825700f60c3c03582e3007203b408184ef03ba08aa03fcbfb0a5a001427c82ef0a1609cc0758227164a376c445807f01b60c2203fcea71aba11ac2ac840d00fd03ae07682d0810b14e4042812c815b03a41174051800e01442cc80110dae1adc258878f001d01460758050802302b40084145815a052207fc0ad01fd04c60568214822f02b445640fb815a2272079c46d012103ae056800712a2072447e40c583e629fa059c2f301f501860a281d504d60dac03040578872003a008c15310da00444368057129203ac75583f3018a2a8c2cb81fc80af03ac02b8a091d5611cc05989d104fe0314551880505de0d1415c8131133a3b6408a82910a8e1922059c0c50165015e02b80c582a6051c06280f3141238dc547814710da2a7c2cc882b08de024472e8949022a045a0a3ca631c6e3d7208bc27102d903ce2b180f314fa003c236843d151d02ce05980eb951e29f4073c43d001d02ce02b8a0905d22a8c2cb880501ce02cc1a282b91e462672073c15310da00460088a6280af051c55180eb00ad02ce0a9814e80af0b0c198815310da2004547882b029a0c0c1808a7d08f615dc2cb86a5093e0ad42ce867300ae0f44329833b1cba045c073811501663cec2c3414d82a60cc44158a8f066e19c465e885e828f0cc4551815313a2206453e8147151e20ac29f41478aee054c43683630e0e340423c81551082051c0a6415582a621b413f8597080e37dc531414d829a))) (q (q (ReplayFast.packedGroup 6 0x2c62000c50f00020bac2858539044e001c100813f01c62c6201ac00b01ad0036006800b01a10036006807480270cdc01a8334801b0bfc13e85150a2e15d42cb800b0e7200cc6798aeb099200dc23d84310db200346c581151cba004a01bc76d006a3bba004c08f0aea0bfc0e784af04fa145428b8597005a01740ea81d700662bac01b8eef066a07440c986730d66192c36c829101fa002201bc515011e15d417f81cf0a2e00b402e81d500662bac01a876d032609f419b86730c960a442cb84af0db203f435981d103ae00260048351098100d60c280a68067175c32c87070cea340419b808d066900b6257827d05fe15d402982970a86062432d86590d8619d40e684d5066a017c053400181920002012c13b0001006e06e8000802f016c02a401382320052007c08f013204da000c017002600040108b830016001c1fc83fb001e052c25240138002128400940018042002c043801700360094019800101d6013c07682ff1d56046c1bb8c9101f601041cd8c98804b005c00d80330002002c02780ed013611e4730401b8066008400d8007010e00940778e170082022401a402581d6005c003850b0a7212a41f88dcb1b6e089200dc021004a03ac00d80871706003c00585370a1614b400b818d07f2052c04880c3138e0182012c02d0066009475380210a1603846e587b700c60ca4007402d806600b425d403599ae152464c4001800200b606c80aa8003002c0758001003b02140e68a9c800303ac0428001005a033c05d800b00a202ac06d81e71b9e007466b800e805b00b40f4803381b602aa016c0eb010a000600081d501d6021400580ab01b607344cf401781d600cc0038087002e3854379804d0156156400583771b9e0b2c237802c802f010404480ab01b603ac64c805101f6005a019c0eb00160084055801b0ab2021c5c1800f00d62aac6e782cb08de1b6c275802d9f22118a013c19f01ed006e00d80411a32011a00dc08900fa2cba00bc04119320fbc1f68c9f1942125c041400f801e2cc401c8c98801f00dc01d8b2e800706cc01880bb017a00f407880ef01d200140058021073a01dc07381e9005a04ec09c801b05ce009c03780a90006005c007401b807a00b409d846f00361092016c00b01561564016846f1b9e1072016c03d004202f4078802d017201dc09a8141000a039c018839d00160b9c013802d007a03c400e80a9024a01b407380e4802f0224020849d05ea00b400e8057002e03940928035007e00cc0528be2807f005c01a803317b62f5c1998295012900ce0c38033023235ac5cf8d7700e500d652d8c08801f010402b8c3f17ee30e40f680a2800700f407480f101a606cc001803517f230ec5c38c4f00ae064407c8241007e04840078008806b00f407480ef01e2010c5c78ba116d60a5419980cd006a0252021c03d01e2000c021805780ae0202021c03f02ca061c01e80ef01e206cc52d807b1ad603e40048d41008618740398c8a80f7303c01b8c0c804f009c037c06f196200dc656406f81120104655406d827603aa01ec03d00da02f40188021073a02e4002800b00de1c7c249833e807b01b405782ed017a00c4010839d00160bac002806f018202ac06f868f006a005442a807b007902be05e803100420e740058db9025a14cc036801d015e03fc346866f0182115c06340ff800a01dc07340c18172036c06e8c8c80db01dc005806c80df0fec087812c80db02e400280210176030405e8031073a006c037804b004d016e03e805a80c303fc036405580c22c42012c0211969006e00d8024804f0154013404980aa0122009c013004903fe02a848c81f701543ea40f7847e009207ac055097d03b602a818081d7336401240e780aa1d9a071c05515f9037e15e802481bb164c01240db8b0a009206cc5830049035e02a8a0681a3015445b40cd80aa0542065c0551075030e02a83268183015419240bf80aa22ea05ac055140902c602a8964815b015445c40ab8b2a009204fc0551229025602a896280f3015450540039cba0094043809f17d200ec57a809502722ee45e981851b96000c15e8e1717ba017c0528bd9046a07b40da8079055102960128e150176013405581e909e636e204fc0950042346204ac02517ce00e457a8dcb006e2fa427a8e310ee900f602a802502a201fc00c84f712f900662cb86ef0caa0bfc00c803c8127005440e408f80aa0422025c46f080e012c72e408b800a0212043c02509ea022c04780871665023e0458051073202f45e3408b994600ec5998dcb004a015401d8b33006e327470b8c8119b2036427b8595059638542c280bb017202f4624810f0ece07a42498135192e32a46028779046e0f642158126810f00e468c8c9c80cf11bc20385e90016397420e811d0f52019a042c00b11ee021404385e911b9021e02b88e6810b20940e380250d5e227c72e81150e523c8a041c02509ee2a440e688ee80b311bc68c86dc802b016403b8083002a015400b815104ca225401284f7039a25f200ac005004a005446e40839c6e020c46e80250106005627b80148107020c042807f00aa054404d846d0f59021602a81510046020e012807709ee01ec4be408181ce005a03bc6af004900560e6801480b301dc02c802480ff009427b88d480f701540a88023039a225203bc1cd11a101d600588e0800f) (ReplayFast.packedGroup 4 0x7c03b8896803f002c06880011eb61c043258e6b0166208200cc4b301ad0046008808b0026002c00282a48023004c2ba80010032002c03b80110cbd0066005801900ee241a00dc00b00ee02c200cc001002609f40ea8c010016072404f4017800601fc009c1cd0006004c04980b306b5004e0e6800501420212008c0d105fe225a001c46f00220094001810d08490046237800b00ce0014010809100b200442dc8e5d080e10740098f010092005a009c7a9067d0046005804b1d56002c29b821b004201dc00d8031005600bc00f84090816079c0138763022a0d9c05b827b00ce11bc04880050016008402c80770522193c35b80110032004c0274019818a0212009c09d01d9000e237802501aa10940018e1480232f2477c8306800f00840038001002223c40008019016900460038001039a003601180ac800f0004003800980422662003c0010042073444c4001801614440008077113607344cd40018a2a145c2ba859704fa00042578007001a0bfc016805d03aa0022006c001039a144405f400980662bac01b80130ce61b642188008800f073c000c00b0002083c2888044800309f414985110a2a145c26385ad0a1e00340ea803505fe026c498806900a6196408a81890cea0cd412d80110016251c00080c30a1614e4003813f00e2)) (q (ReplayFast.packedGroup 3 0xc0008007001a23c4004827d0aa207b4600400d839a01dc000800d1131002600080088007000c0008021039a02b2001c001004202d2000c0110166002c0018015002e00040668013019604647358649000609f406684c7000a01e4007801900c900560008013003500060058077002a004c263801f005220cc13e8001000a21ba000c0011801007e0598010802b000c00a8119002e0044009800b000a007c03b899f0afa075404b80f5004603cc548402380060054002800b086e29fa00fc5970d4a00042ba800b0022004c3808f5b0b6601dc450898900063d6c0058015086e03cc4c940178022004c00b808b0016) (ReplayFast.packedGroup 0 0xb00420014000801d00ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24996 : (runProg 6 (evenMask 217) (s24996,get4 s24996 0) p24996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h38 h44 h46 h54 h64 h76 h80 h84 h90 h100 h102 h107 h109 h116 h117 h120 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u108 := (R u44 Z2242 44)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24996 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4685,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1051,(R Z5634 u117 117),Z1051,Z1051⟩,⟨(R u57 Z2086 57),Z7222,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3427⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5063 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5809 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2425 u45 45),(R Z7692 u28 28),(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3645⟩,⟨⟨(R u65 Z415 65),(R Z5192 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1562,(R Z6764 u80 80),Z1562,Z1562⟩,(R Z2741 u54 54),Z3882⟩,⟨⟨Z705,(R Z5469 u117 117),Z705,Z705⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z6937 u80 80),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,(R u121 Z3045 121),Z4367⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4915 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1112,(R Z5670 u100 100),Z1112,Z1112⟩,⟨(R Z2186 u108 108),Z7320,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3475⟩,⟨⟨(R u7 Z302 7),(R Z5102 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1372,(R Z5859 u117 117),Z1372,Z1372⟩,⟨Z2482,(R Z7747 u28 28),Z2482,Z2482⟩,Z3713⟩,⟨⟨(R u76 Z481 76),(R Z5252 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1597,Z6817,Z1597,Z1597⟩,(R u120 Z2859 120),Z4115⟩,⟨⟨(R u71 Z751 71),Z5501,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1820 44),Z6987,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u126 Z3205 126),(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4993 u100 100) u107 107),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u7 Z1146 7),(R Z5697 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2250 44),(R (R Z7444 u28 28) u80 80),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3546⟩,⟨⟨(R u71 Z325 71),(R (R Z5128 u84 84) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6318 u80 80),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3787⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),(R Z5294 u117 117),(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨Z1643,Z6862,Z1643,Z1643⟩,(R u57 Z2942 57),(R Z4172 u84 84)⟩,⟨⟨(R u65 Z854 65),Z5549,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),Z7060,(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,(R (R Z3260 u125 125) u128 128),(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5037,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1199,(R Z5775 u117 117),Z1199,Z1199⟩,⟨(R u109 Z2339 109),(R Z7591 u28 28),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3591⟩,⟨⟨(R u7 Z341 7),(R (R Z5159 u84 84) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1496 u125 125),Z6718,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u116 Z2646 116),Z3859⟩,⟨⟨Z654,(R Z5434 u107 107),Z654,Z654⟩,⟨(R u65 Z1701 65),Z6896,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2963 121),Z4233⟩,⟨⟨Z958,(R (R Z5589 u100 100) u107 107),Z958,Z958⟩,⟨(R u71 Z2010 71),(R Z7132 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3355,(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4695 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1073 u117 117),Z5641,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2117 121),Z7265,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3443⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5069 u84 84) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5816 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u109 Z2431 109),Z7706,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3663⟩,⟨⟨(R u65 Z424 65),Z5217,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1580,(R Z6780 u80 80),Z1580,Z1580⟩,(R u126 (R u120 Z2809 120) 126),(R Z3903 u84 84)⟩,⟨⟨(R u7 Z714 7),(R Z5475 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1773,Z6959,Z1773,Z1773⟩,(R u121 Z3057 121),(R Z4386 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4931,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1125 u82 82),(R (R Z5675 u100 100) u107 107),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨(R u44 Z2194 44),Z7334,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3501⟩,⟨⟨(R u7 Z309 7),(R Z5109 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1376,(R Z5871 u117 117),Z1376,Z1376⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),(R Z7760 u28 28),(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,Z3754⟩,⟨⟨(R Z514 u12 12),(R Z5268 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1602,Z6832,Z1602,Z1602⟩,(R Z2877 u117 117),(R Z4136 u84 84)⟩,⟨⟨Z773,Z5508,Z773,Z773⟩,⟨(R u44 Z1827 44),Z7001,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u126 Z3209 126),(R Z4454 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5012 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1161 71),(R Z5707 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2259 44),(R (R Z7448 u28 28) u80 80),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3563⟩,⟨⟨(R u71 Z329 71),(R (R Z5133 u84 84) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1469 u30 30),Z6506,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2626,Z3806⟩,⟨⟨(R Z621 u45 45),Z5301,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6875,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u57 Z2946 57),(R Z4183 u84 84)⟩,⟨⟨(R u26 (R u18 Z875 18) 26),(R Z5558 u107 107),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨Z1977,(R Z7070 u80 80),Z1977,Z1977⟩,Z3321,(R (R Z4500 u100 100) u117 117)⟩⟩,⟨⟨⟨Z141,Z5042,Z141,Z141⟩,⟨(R Z1207 u56 56),Z5782,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7597,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3596⟩,⟨⟨(R u71 Z361 71),(R Z5172 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1530 126),Z6730,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2651,Z3864⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5441,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u38 Z1713 38),Z6911,(R u38 Z1713 38),(R u38 Z1713 38)⟩,(R u126 (R u121 Z2997 121) 126),Z4251⟩,⟨⟨(R Z968 u84 84),(R Z5596 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2018 71),Z7153,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3378,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4715 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u18 Z1077 18),(R Z5648 u117 117),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z2136,Z7278,Z2136,Z2136⟩,Z3451⟩,⟨⟨Z268,(R Z5089 u84 84),Z268,Z268⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5842,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2443 109),(R Z7733 u28 28),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3675⟩,⟨⟨(R u65 Z431 65),Z5229,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1586,(R Z6788 u80 80),Z1586,Z1586⟩,Z2836,Z4071⟩,⟨⟨(R u7 Z722 7),(R Z5480 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1790,Z6968,Z1790,Z1790⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4403⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4936,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,(R Z5687 u100 100),Z1129,Z1129⟩,⟨Z2202,(R Z7356 u28 28),Z2202,Z2202⟩,Z3517⟩,⟨⟨(R u7 Z316 7),(R (R Z5115 u84 84) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1388,Z6002,Z1388,Z1388⟩,⟨(R u57 Z2512 57),Z7777,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨(R u76 Z522 76),(R Z5273 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1606,(R Z6841 u28 28),Z1606,Z1606⟩,(R u120 Z2914 120),(R (R Z4143 u84 84) u100 100)⟩,⟨⟨(R Z783 u12 12),Z5516,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u44 Z1836 44),Z7009,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R Z3232 u64 64),Z4467⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5017 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1169 71),(R Z5759 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u109 Z2323 109),(R Z7471 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3569⟩,⟨⟨(R u71 Z333 71),(R (R Z5148 u84 84) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1475,Z6602,Z1475,Z1475⟩,(R Z2634 u52 52),Z3824⟩,⟨⟨(R u109 Z629 109),(R Z5308 u117 117),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u1 Z1668 1),Z6888,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u121 Z2951 121),Z4196⟩,⟨⟨(R u26 (R u18 Z884 18) 26),Z5575,(R u26 (R u18 Z884 18) 26),(R u26 (R u18 Z884 18) 26)⟩,⟨(R u7 Z1987 7),(R Z7075 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3326,(R Z4511 u100 100)⟩⟩,⟨⟨⟨Z164,(R Z5047 u117 117),Z164,Z164⟩,⟨Z1222,(R Z5796 u107 107),Z1222,Z1222⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7617,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3614⟩,⟨⟨(R u71 Z367 71),(R Z5178 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1542 126),Z6740,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u120 (R u116 Z2693 116) 120),Z3874⟩,⟨⟨Z686,(R Z5449 u100 100),Z686,Z686⟩,⟨(R u38 Z1729 38),Z6920,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u57 Z3021 57),(R Z4322 u100 100)⟩,⟨⟨Z976,Z5612,Z976,Z976⟩,⟨(R u71 Z2023 71),Z7179,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3386,Z4655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4904 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5665 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2167,(R Z7299 u80 80),Z2167,Z2167⟩,Z3469⟩,⟨⟨(R Z295 u102 102),(R Z5097 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1364 u28 28),Z5852,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2461 44),(R Z7741 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3691⟩,⟨⟨(R u26 Z459 26),Z5245,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1591,Z6809,Z1591,Z1591⟩,(R Z2848 u56 56),Z4099⟩,⟨⟨(R u71 Z745 71),Z5494,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6976,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u62 (R u57 Z3129 57) 62),Z4419⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4984,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1139 7),(R Z5692 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2244 44),(R Z7416 u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3524⟩,⟨⟨(R u71 Z320 71),(R Z5122 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u76 Z1426 76),Z6134,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u121 Z2547 121),Z3782⟩,⟨⟨(R u76 Z580 76),(R Z5279 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6849,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R (R u120 Z2928 120) u128 128),(R Z4165 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5527 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1925 38),Z7048,(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3256,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5023 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5770 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u109 Z2330 109),Z7581,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3575⟩,⟨⟨(R u7 Z337 7),(R (R Z5153 u84 84) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1485,Z6626,Z1485,Z1485⟩,(R u116 Z2642 116),Z3835⟩,⟨⟨(R u109 Z644 109),(R Z5422 u107 107),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1694 65),Z6892,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2956 121),(R Z4206 u100 100)⟩,⟨⟨Z938,(R Z5582 u117 117),Z938,Z938⟩,⟨(R u7 Z1995 7),Z7102,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3341,(R Z4576 u117 117)⟩⟩,⟨⟨⟨Z194,Z5056,Z194,Z194⟩,⟨(R Z1229 u84 84),(R Z5802 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2401,Z7657,Z2401,Z2401⟩,Z3619⟩,⟨⟨(R u1 Z389 1),(R Z5185 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1555,Z6753,Z1555,Z1555⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),Z3878⟩,⟨⟨(R Z701 u80 80),(R Z5464 u107 107),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6925,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u57 Z3031 57),Z4342⟩,⟨⟨Z1044,(R Z5619 u107 107),Z1044,Z1044⟩,⟨(R u120 Z2064 120),(R Z7197 u80 80),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3415,Z4667⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4687,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1054,Z5636,Z1054,Z1054⟩,⟨(R u57 Z2091 57),Z7241,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3428⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5064 u84 84) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5810 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2427 u45 45),Z7697,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3647⟩,⟨⟨(R u65 Z418 65),(R Z5210 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1563,Z6767,Z1563,Z1563⟩,(R Z2743 u54 54),Z3883⟩,⟨⟨(R u7 Z707 7),Z5471,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,(R Z6938 u80 80),Z1765,Z1765⟩,(R u121 Z3046 121),Z4371⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4919 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1116,(R Z5671 u100 100),Z1116,Z1116⟩,⟨Z2187,(R Z7322 u28 28),Z2187,Z2187⟩,Z3489⟩,⟨⟨(R u7 Z304 7),(R (R Z5103 u84 84) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1373,Z5862,Z1373,Z1373⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z7749 u28 28),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3725⟩,⟨⟨Z484,(R Z5253 u100 100),Z484,Z484⟩,⟨Z1598,Z6818,Z1598,Z1598⟩,(R u120 Z2860 120),(R Z4123 u84 84)⟩,⟨⟨Z761,Z5502,Z761,Z761⟩,⟨Z1822,(R Z6993 u28 28),Z1822,Z1822⟩,(R u126 Z3206 126),(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4996 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),(R Z5700 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2253 44),(R (R Z7445 u28 28) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3547⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1447,(R Z6410 u28 28),Z1447,Z1447⟩,(R u116 Z2589 116),Z3789⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),Z5296,(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨(R Z1654 u128 128),Z6864,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u57 Z2943 57),(R (R Z4175 u84 84) u117 117)⟩,⟨⟨(R u65 Z856 65),Z5550,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),Z7061,(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,(R (R Z3261 u125 125) u128 128),(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5038 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1203,Z5777,Z1203,Z1203⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7592 u28 28),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3593⟩,⟨⟨(R u7 Z342 7),(R (R Z5160 u84 84) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1497 u125 125),Z6720,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u116 Z2647 116),Z3860⟩,⟨⟨Z657,Z5436,Z657,Z657⟩,⟨(R u65 Z1703 65),Z6898,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u121 Z2964 121) u125 125),Z4235⟩,⟨⟨(R Z964 u84 84),(R Z5591 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2012 71),Z7145,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3357,(R Z4595 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4703,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1074 u117 117),Z5642,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2119 121),Z7266,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3445⟩,⟨⟨Z247,(R Z5071 u84 84),Z247,Z247⟩,⟨(R u121 Z1279 121),Z5838,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2435,Z7707,Z2435,Z2435⟩,Z3666⟩,⟨⟨(R u65 Z427 65),(R Z5218 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1581,(R (R Z6783 u28 28) u80 80),Z1581,Z1581⟩,(R u126 (R u120 Z2813 120) 126),Z3955⟩,⟨⟨(R u7 Z716 7),(R Z5476 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1782,(R Z6961 u28 28),Z1782,Z1782⟩,(R u121 Z3059 121),(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4932,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1126,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1126,Z1126⟩,⟨(R u44 Z2196 44),Z7337,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3503⟩,⟨⟨(R u7 Z312 7),(R (R Z5111 u84 84) u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1377,Z5883,Z1377,Z1377⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),Z7769,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,Z3756⟩,⟨⟨(R Z515 u12 12),Z5270,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1603,Z6838,Z1603,Z1603⟩,(R u120 Z2908 120),(R Z4139 u84 84)⟩,⟨⟨Z774,Z5511,Z774,Z774⟩,⟨(R u44 Z1829 44),Z7002,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5014,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1163 71),(R Z5754 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z7456 u80 80),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3564⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1470 u30 30),(R Z6538 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2629,Z3808⟩,⟨⟨(R Z623 u45 45),Z5302,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6884,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u57 Z2947 57),(R Z4184 u84 84)⟩,⟨⟨(R u18 Z877 18),Z5566,(R u18 Z877 18),(R u18 Z877 18)⟩,⟨(R u7 Z1981 7),(R (R Z7072 u28 28) u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3323,(R Z4506 u100 100)⟩⟩,⟨⟨⟨Z160,(R Z5043 u117 117),Z160,Z160⟩,⟨Z1210,(R Z5784 u117 117),Z1210,Z1210⟩,⟨(R (R u109 Z2347 109) u125 125),Z7605,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3609⟩,⟨⟨(R u71 Z363 71),(R (R Z5174 u84 84) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1535 126),Z6732,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2656,Z3866⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5445 u100 100) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u38 Z1723 38),Z6912,(R u38 Z1723 38),(R u38 Z1723 38)⟩,Z3018,Z4315⟩,⟨⟨Z969,(R Z5608 u107 107),Z969,Z969⟩,⟨(R u71 Z2019 71),Z7158,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3382,(R Z4615 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4719 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1079,(R Z5649 u117 117),Z1079,Z1079⟩,⟨(R u44 Z2140 44),(R Z7294 u80 80),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3454⟩,⟨⟨Z285,(R (R Z5090 u84 84) u100 100),Z285,Z285⟩,⟨Z1341,Z5845,Z1341,Z1341⟩,⟨(R Z2452 u107 107),(R Z7734 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3677⟩,⟨⟨Z436,Z5233,Z436,Z436⟩,⟨Z1588,(R Z6792 u80 80),Z1588,Z1588⟩,Z2840,(R Z4086 u107 107)⟩,⟨⟨(R u7 Z723 7),Z5488,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,(R Z6972 u28 28),Z1791,Z1791⟩,(R u116 Z3106 116),Z4404⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4960,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1132 7),(R Z5688 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2206,Z7364,Z2206,Z2206⟩,Z3519⟩,⟨⟨(R u7 Z317 7),(R Z5117 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1389,Z6030,Z1389,Z1389⟩,⟨(R u57 Z2518 57),Z7798,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3776⟩,⟨⟨(R u76 Z525 76),Z5275,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1614,(R Z6843 u28 28),Z1614,Z1614⟩,(R u120 (R u116 Z2916 116) 120),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z811,Z5519,Z811,Z811⟩,⟨Z1871,Z7019,Z1871,Z1871⟩,(R Z3233 u64 64),(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5019,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),(R Z5760 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u109 Z2325 109),(R Z7568 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3570⟩,⟨⟨Z334,(R Z5150 u84 84),Z334,Z334⟩,⟨Z1476,Z6606,Z1476,Z1476⟩,(R Z2635 u52 52),Z3825⟩,⟨⟨(R u109 Z632 109),(R Z5309 u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u1 Z1672 1),Z6889,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2952 121),Z4199⟩,⟨⟨(R u18 Z887 18),Z5576,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u7 Z1990 7),(R Z7077 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3328,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5049,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u120 Z1223 120),(R (R Z5798 u107 107) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u126 Z2386 126),Z7637,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3615⟩,⟨⟨(R u71 Z370 71),(R (R Z5179 u84 84) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1546 126),Z6741,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u116 Z2694 116),Z3875⟩,⟨⟨Z687,(R (R Z5450 u100 100) u117 117),Z687,Z687⟩,⟨Z1746,Z6921,Z1746,Z1746⟩,(R u57 Z3022 57),Z4331⟩,⟨⟨(R u18 Z982 18),Z5615,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z2030,(R Z7189 u80 80),Z2030,Z2030⟩,Z3388,(R Z4659 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4909 u84 84) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1104,(R Z5666 u100 100),Z1104,Z1104⟩,⟨Z2180,(R Z7300 u80 80),Z2180,Z2180⟩,Z3470⟩,⟨⟨(R Z296 u102 102),(R (R Z5098 u84 84) u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1368,Z5855,Z1368,Z1368⟩,⟨Z2463,(R Z7742 u28 28),Z2463,Z2463⟩,Z3694⟩,⟨⟨(R Z462 u12 12),(R Z5248 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1592,Z6810,Z1592,Z1592⟩,(R Z2849 u56 56),Z4103⟩,⟨⟨(R u71 Z746 71),(R Z5495 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6979,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4985,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u7 Z1141 7),(R Z5693 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2245 44),(R Z7418 u80 80),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3525⟩,⟨⟨(R u71 Z321 71),(R (R Z5123 u84 84) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1427,Z6142,Z1427,Z1427⟩,(R u121 Z2548 121),Z3783⟩,⟨⟨(R u76 Z586 76),(R (R Z5281 u107 107) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6856,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z2938 57),(R Z4167 u84 84)⟩,⟨⟨(R u65 Z849 65),(R (R Z5528 u100 100) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1928 38),Z7055,(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3257,(R Z4487 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5025 u107 107) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1182,Z5772,Z1182,Z1182⟩,⟨(R u109 Z2332 109),(R Z7588 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3577⟩,⟨⟨(R u7 Z338 7),(R Z5155 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1487,Z6713,Z1487,Z1487⟩,(R u116 Z2643 116),Z3837⟩,⟨⟨Z646,Z5425,Z646,Z646⟩,⟨(R u65 Z1695 65),Z6893,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2957 121),(R Z4219 u107 107)⟩,⟨⟨Z940,(R Z5583 u117 117),Z940,Z940⟩,⟨(R u7 Z1996 7),Z7121,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3351,Z4582⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5058 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R (R Z5803 u107 107) u117 117),Z1235,Z1235⟩,⟨Z2407,(R Z7688 u28 28),Z2407,Z2407⟩,Z3620⟩,⟨⟨(R u1 Z392 1),(R Z5186 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1557,Z6756,Z1557,Z1557⟩,Z2735,Z3879⟩,⟨⟨(R Z702 u80 80),Z5466,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6927,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u57 Z3032 57),Z4343⟩,⟨⟨Z1046,(R Z5623 u107 107),Z1046,Z1046⟩,⟨(R u120 Z2076 120),(R Z7199 u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3422,Z4671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4688,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1070,Z5638,Z1070,Z1070⟩,⟨(R u57 Z2093 57),(R Z7252 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3430⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5066 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1274 121),(R (R Z5812 u107 107) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u109 Z2429 109),Z7698,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3649⟩,⟨⟨(R u65 Z421 65),Z5215,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1566,Z6768,Z1566,Z1566⟩,(R Z2744 u54 54),Z3884⟩,⟨⟨(R u7 Z710 7),Z5472,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1766,(R Z6939 u80 80),Z1766,Z1766⟩,(R u121 Z3048 121),(R Z4374 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4920 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1123 u82 82),(R (R Z5673 u100 100) u107 107),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨(R Z2188 u108 108),Z7332,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3498⟩,⟨⟨(R u7 Z306 7),(R (R Z5106 u84 84) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1374,(R Z5864 u117 117),Z1374,Z1374⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z7751 u28 28),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3727⟩,⟨⟨(R Z491 u90 90),(R (R Z5254 u100 100) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1600,(R Z6829 u28 28),Z1600,Z1600⟩,Z2868,(R Z4131 u84 84)⟩,⟨⟨Z768,(R Z5504 u117 117),Z768,Z768⟩,⟨(R u44 Z1823 44),(R Z6995 u28 28),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u126 Z3207 126),Z4443⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4998 u100 100) u117 117),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u7 Z1149 7),(R (R Z5703 u100 100) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2254 44),(R (R Z7446 u28 28) u80 80),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3548⟩,⟨⟨(R u71 Z327 71),(R (R Z5131 u84 84) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1461,Z6418,Z1461,Z1461⟩,(R Z2611 u82 82),Z3801⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),Z5298,(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6866,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u57 Z2944 57),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R Z859 u82 82),(R Z5553 u107 107),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z7063,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,Z3318,(R Z4495 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5040,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1205 u56 56),Z5778,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7594 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3594⟩,⟨⟨(R u7 Z343 7),(R (R Z5163 u84 84) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1498 u125 125),Z6723,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u116 Z2648 116),Z3861⟩,⟨⟨Z663,Z5437,Z663,Z663⟩,⟨(R u65 Z1704 65),Z6900,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 (R u121 Z2992 121) 126),Z4247⟩,⟨⟨(R Z966 u84 84),(R Z5592 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2013 71),Z7146,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3359,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4704,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1075 u117 117),Z5645,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7267,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3446⟩,⟨⟨(R u38 Z265 38),(R Z5072 u84 84),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u121 Z1280 121),(R Z5839 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2437,Z7713,Z2437,Z2437⟩,Z3670⟩,⟨⟨(R u65 Z428 65),Z5220,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1582,(R Z6785 u80 80),Z1582,Z1582⟩,(R u126 Z2816 126),(R Z4052 u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R Z5477 u107 107) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,Z6962,Z1787,Z1787⟩,(R Z3069 u107 107),Z4399⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4933 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1127 u82 82),(R (R Z5678 u100 100) u107 107),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u44 Z2198 44),Z7338,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3505⟩,⟨⟨(R u7 Z314 7),(R Z5113 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1379,Z5986,Z1379,Z1379⟩,⟨Z2507,Z7771,Z2507,Z2507⟩,Z3757⟩,⟨⟨(R Z518 u12 12),Z5271,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1604,(R Z6839 u28 28),Z1604,Z1604⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z4141 u84 84) u100 100)⟩,⟨⟨(R Z779 u12 12),(R Z5512 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1831,Z7003,Z1831,Z1831⟩,Z3211,Z4462⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5015,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1165 71),(R Z5755 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z7461 u80 80),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,Z3566⟩,⟨⟨(R u71 Z331 71),(R (R Z5136 u84 84) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1471 u30 30),(R Z6542 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2632,Z3809⟩,⟨⟨(R Z625 u45 45),(R Z5303 u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1659,Z6885,Z1659,Z1659⟩,(R (R u57 Z2948 57) u58 58),(R Z4187 u84 84)⟩,⟨⟨(R u26 (R u18 Z879 18) 26),Z5570,(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨(R u7 Z1984 7),(R Z7073 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3324,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5045,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u120 Z1212 120),(R Z5785 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7607,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3611⟩,⟨⟨(R u71 Z364 71),(R Z5176 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1536 126),(R Z6733 u80 80),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2658,Z3868⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5447 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u38 Z1724 38),Z6916,(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R u57 Z3019 57),Z4316⟩,⟨⟨(R u18 Z971 18),Z5610,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u71 Z2021 71),(R Z7173 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3384,(R Z4619 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4730,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u18 Z1082 18),Z5652,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u44 Z2151 44),(R Z7295 u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3456⟩,⟨⟨Z287,(R Z5092 u84 84),Z287,Z287⟩,⟨Z1358,(R Z5848 u117 117),Z1358,Z1358⟩,⟨Z2454,(R Z7735 u28 28),Z2454,Z2454⟩,Z3679⟩,⟨⟨Z440,Z5241,Z440,Z440⟩,⟨Z1589,Z6807,Z1589,Z1589⟩,Z2842,(R Z4087 u107 107)⟩,⟨⟨(R u7 Z725 7),(R Z5490 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6973,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R (R Z3120 u108 108) u128 128),(R Z4407 u117 117)⟩⟩,⟨⟨⟨Z35,Z4964,Z35,Z35⟩,⟨(R u7 Z1135 7),(R (R Z5689 u100 100) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,(R (R Z7413 u28 28) u80 80),Z2207,Z2207⟩,Z3521⟩,⟨⟨(R u71 Z318 71),(R (R Z5118 u84 84) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1392,Z6031,Z1392,Z1392⟩,⟨(R u121 Z2541 121),Z7800,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3778⟩,⟨⟨(R Z545 u107 107),Z5276,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6845 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2917 116) 120),(R Z4162 u84 84)⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R Z5525 u100 100),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨(R Z1897 u45 45),Z7021,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R Z3234 u64 64),(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5020,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u71 Z1172 71),Z5768,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u109 Z2326 109),(R Z7578 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3572⟩,⟨⟨(R u7 Z335 7),(R Z5151 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1481,Z6610,Z1481,Z1481⟩,(R Z2637 u52 52),Z3830⟩,⟨⟨(R u109 Z635 109),Z5312,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u65 Z1689 65),Z6890,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2953 121),Z4200⟩,⟨⟨Z926,Z5579,Z926,Z926⟩,⟨(R u7 Z1992 7),(R Z7097 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3333,Z4562⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5052 u117 117),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u120 Z1224 120),(R Z5800 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u126 Z2390 126),(R Z7646 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3616⟩,⟨⟨(R Z386 u80 80),(R Z5181 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1553,Z6743,Z1553,Z1553⟩,(R u120 (R u116 Z2697 116) 120),Z3876⟩,⟨⟨(R Z699 u80 80),(R Z5452 u100 100),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1758,Z6923,Z1758,Z1758⟩,(R u57 Z3029 57),(R Z4334 u107 107)⟩,⟨⟨Z1023,Z5616,Z1023,Z1023⟩,⟨(R u38 Z2041 38),(R Z7193 u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3390,(R Z4660 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4911 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,(R Z5667 u100 100),Z1105,Z1105⟩,⟨(R Z2183 u108 108),(R Z7301 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3471⟩,⟨⟨(R Z297 u102 102),(R Z5100 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1369,Z5856,Z1369,Z1369⟩,⟨(R u44 Z2472 44),(R Z7743 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3696⟩,⟨⟨(R u76 Z470 76),(R (R Z5249 u100 100) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1594,Z6811,Z1594,Z1594⟩,(R Z2850 u56 56),(R Z4107 u117 117)⟩,⟨⟨(R u71 Z748 71),Z5497,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1817 u107 107),(R Z6982 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R Z4423 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4989,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),(R (R Z5694 u100 100) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2247 44),(R (R Z7434 u28 28) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3531⟩,⟨⟨(R u71 Z322 71),(R Z5125 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u76 Z1430 76),Z6158,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R Z2556 u117 117),Z3784⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5283 u107 107),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1633,Z6858,Z1633,Z1633⟩,(R u57 Z2939 57),(R Z4168 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5530 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1931 38),Z7056,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R (R Z3258 u125 125) u128 128),(R Z4488 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5027 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1187,Z5773,Z1187,Z1187⟩,⟨(R u109 Z2334 109),(R Z7589 u28 28),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3579⟩,⟨⟨(R u7 Z339 7),(R Z5156 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1490,Z6715,Z1490,Z1490⟩,(R u116 Z2644 116),Z3854⟩,⟨⟨Z652,Z5429,Z652,Z652⟩,⟨(R u65 Z1698 65),Z6894,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2961 121),Z4227⟩,⟨⟨Z942,Z5586,Z942,Z942⟩,⟨(R u7 Z1997 7),Z7123,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3352,Z4583⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5060 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5805 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2418,(R Z7690 u28 28),Z2418,Z2418⟩,Z3642⟩,⟨⟨(R u1 Z396 1),(R (R Z5188 u84 84) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1559,Z6757,Z1559,Z1559⟩,Z2738,Z3880⟩,⟨⟨Z703,Z5467,Z703,Z703⟩,⟨(R Z1762 u100 100),(R Z6933 u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z3033 57),Z4347⟩,⟨⟨Z1049,(R Z5624 u107 107),Z1049,Z1049⟩,⟨(R (R Z2078 u100 100) u102 102),Z7216,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3424,Z4675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1072 u117 117),(R Z5639 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7254 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3441⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5068 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5813 u107 107) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u109 Z2430 109),Z7705,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3651⟩,⟨⟨(R u65 Z422 65),Z5216,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1574,Z6772,Z1574,Z1574⟩,Z2745,Z3886⟩,⟨⟨(R u7 Z713 7),(R Z5474 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1771,(R Z6941 u80 80),Z1771,Z1771⟩,(R u121 Z3055 121),Z4383⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4927,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1124 u82 82),(R (R Z5674 u100 100) u107 107),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨(R u44 Z2191 44),(R Z7333 u28 28),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3500⟩,⟨⟨(R u7 Z308 7),(R Z5108 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1375,Z5868,Z1375,Z1375⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7754 u28 28),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3729⟩,⟨⟨Z512,(R Z5256 u100 100),Z512,Z512⟩,⟨Z1601,Z6831,Z1601,Z1601⟩,Z2869,(R Z4135 u84 84)⟩,⟨⟨Z772,(R Z5505 u117 117),Z772,Z772⟩,⟨Z1825,(R Z6996 u28 28),Z1825,Z1825⟩,(R u126 Z3208 126),Z4451⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5000 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1158 71),(R (R Z5704 u100 100) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2256 44),(R (R Z7447 u28 28) u80 80),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3550⟩,⟨⟨(R u71 Z328 71),(R (R Z5132 u84 84) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1464,Z6502,Z1464,Z1464⟩,Z2613,Z3803⟩,⟨⟨Z599,(R Z5299 u117 117),Z599,Z599⟩,⟨(R (R Z1656 u80 80) u128 128),Z6868,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u57 Z2945 57),(R Z4182 u84 84)⟩,⟨⟨(R u26 (R u18 Z873 18) 26),(R Z5557 u107 107),(R u26 (R u18 Z873 18) 26),(R u26 (R u18 Z873 18) 26)⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),(R Z7069 u80 80),(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,Z3319,(R (R Z4498 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5041,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1206 u56 56),Z5781,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7596 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3595⟩,⟨⟨(R u7 Z344 7),(R (R Z5164 u84 84) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1499 u125 125),Z6724,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u116 Z2649 116),Z3862⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5438,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1712,Z6909,Z1712,Z1712⟩,(R u126 (R u121 Z2996 121) 126),Z4248⟩,⟨⟨(R Z967 u84 84),(R (R Z5594 u100 100) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2016 71),Z7147,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3373,(R Z4603 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4707,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,Z5646,Z1076,Z1076⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7273,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3447⟩,⟨⟨(R u38 Z267 38),(R Z5088 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1282 u90 90),Z5841,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u109 Z2441 109),Z7717,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3674⟩,⟨⟨(R u65 Z430 65),Z5221,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1583,(R Z6786 u80 80),Z1583,Z1583⟩,Z2825,Z4067⟩,⟨⟨(R u7 Z720 7),(R Z5479 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,Z6966,Z1788,Z1788⟩,Z3071,Z4400⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4935,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1128 u82 82),(R (R Z5679 u100 100) u107 107),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨Z2200,Z7340,Z2200,Z2200⟩,Z3506⟩,⟨⟨(R u7 Z315 7),(R Z5114 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1386,Z5998,Z1386,Z1386⟩,⟨(R u57 Z2509 57),Z7775,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3759⟩,⟨⟨Z519,Z5272,Z519,Z519⟩,⟨Z1605,(R Z6840 u28 28),Z1605,Z1605⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R Z780 u12 12),Z5515,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u44 Z1833 44),Z7008,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z3231,Z4463⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5016,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),(R (R Z5757 u107 107) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u109 Z2322 109),(R Z7469 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3568⟩,⟨⟨(R u71 Z332 71),(R (R Z5137 u84 84) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1472 u30 30),(R Z6550 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2633,Z3823⟩,⟨⟨Z628,Z5305,Z628,Z628⟩,⟨(R u1 Z1663 1),(R Z6886 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2949 121),Z4195⟩,⟨⟨(R u26 (R u18 Z882 18) 26),(R Z5573 u117 117),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨(R u7 Z1986 7),(R Z7074 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3325,(R Z4510 u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5046,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u120 Z1217 120),Z5788,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7613,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3613⟩,⟨⟨(R u71 Z366 71),(R Z5177 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1541 126),(R Z6738 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2665,Z3873⟩,⟨⟨Z684,(R Z5448 u100 100),Z684,Z684⟩,⟨Z1726,Z6919,Z1726,Z1726⟩,(R u57 Z3020 57),Z4319⟩,⟨⟨(R u18 Z973 18),Z5611,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u71 Z2022 71),Z7176,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3385,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4731,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z1088 18),(R (R Z5663 u100 100) u107 107),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7298 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3458⟩,⟨⟨Z294,(R Z5096 u84 84),Z294,Z294⟩,⟨(R Z1363 u28 28),(R Z5849 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2459 44),(R Z7736 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3689⟩,⟨⟨(R u26 Z446 26),(R Z5243 u117 117),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1590,(R Z6808 u28 28),Z1590,Z1590⟩,Z2843,Z4095⟩,⟨⟨(R u71 Z742 71),Z5492,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1814 u100 100),Z6975,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u62 (R u57 Z3125 57) 62),Z4415⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4977,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),(R Z5691 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2243 44),(R Z7414 u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3522⟩,⟨⟨(R u71 Z319 71),(R Z5121 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1393,Z6118,Z1393,Z1393⟩,(R u121 Z2542 121),Z3780⟩,⟨⟨(R u76 Z574 76),(R Z5278 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6848,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2923 116) 120),(R Z4163 u84 84)⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R Z5526 u100 100),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨(R (R Z1920 u102 102) u117 117),Z7035,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,Z3255,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨Z88,(R Z5022 u107 107),Z88,Z88⟩,⟨(R u71 Z1174 71),Z5769,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u109 Z2328 109),Z7580,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3574⟩,⟨⟨(R u7 Z336 7),(R Z5152 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1484,Z6611,Z1484,Z1484⟩,(R u116 Z2640 116),Z3833⟩,⟨⟨(R u109 Z641 109),Z5421,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1692 65),(R Z6891 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2955 121),Z4203⟩,⟨⟨Z932,Z5580,Z932,Z932⟩,⟨(R u7 Z1993 7),Z7100,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3339,Z4571⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5053 u117 117),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u120 Z1228 120),(R Z5801 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u126 Z2393 126),(R Z7649 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3618⟩,⟨⟨Z387,(R Z5182 u84 84),Z387,Z387⟩,⟨Z1554,Z6751,Z1554,Z1554⟩,(R u120 (R u116 Z2703 116) 120),Z3877⟩,⟨⟨(R Z700 u80 80),(R Z5453 u100 100),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6924,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u57 Z3030 57),(R Z4335 u107 107)⟩,⟨⟨Z1032,(R Z5618 u107 107),Z1032,Z1032⟩,⟨(R Z2055 u56 56),(R Z7195 u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3413,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4912 u84 84) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1110,(R (R Z5668 u100 100) u117 117),Z1110,Z1110⟩,⟨(R Z2185 u108 108),(R Z7302 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3472⟩,⟨⟨(R Z298 u102 102),(R Z5101 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1370,(R Z5858 u117 117),Z1370,Z1370⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7745 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3710⟩,⟨⟨(R u76 Z479 76),(R Z5251 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1595,Z6813,Z1595,Z1595⟩,(R u120 Z2856 120),Z4114⟩,⟨⟨(R u71 Z749 71),Z5498,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,Z6985,Z1819,Z1819⟩,(R u126 Z3204 126),Z4431⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4992 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),(R Z5696 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2248 44),(R Z7437 u80 80),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3545⟩,⟨⟨(R u71 Z324 71),(R Z5126 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u76 Z1439 76),Z6202,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2560,Z3786⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),Z5292,(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨Z1637,Z6860,Z1637,Z1637⟩,(R u57 Z2941 57),(R Z4170 u84 84)⟩,⟨⟨(R u65 Z853 65),Z5545,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1937 38),Z7059,(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R (R Z3259 u125 125) u128 128),(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5036,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1193,Z5774,Z1193,Z1193⟩,⟨(R u109 Z2336 109),(R Z7590 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3589⟩,⟨⟨(R u7 Z340 7),(R (R Z5158 u84 84) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1495 u125 125),(R Z6716 u80 80),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u116 Z2645 116),Z3858⟩,⟨⟨Z653,Z5433,Z653,Z653⟩,⟨(R u65 Z1700 65),Z6895,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2962 121),Z4231⟩,⟨⟨Z943,(R Z5588 u100 100),Z943,Z943⟩,⟨(R u71 Z2007 71),(R Z7129 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3353,Z4587⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5061 u84 84) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5806 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2423 u45 45),(R Z7691 u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3644⟩,⟨⟨(R u1 Z398 1),(R (R Z5189 u84 84) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1560,Z6763,Z1560,Z1560⟩,(R Z2740 u54 54),Z3881⟩,⟨⟨(R Z704 u80 80),Z5468,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1763 u102 102),(R Z6934 u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u57 Z3034 57),Z4364⟩,⟨⟨Z1050,Z5632,Z1050,Z1050⟩,⟨Z2083,(R Z7217 u28 28),Z2083,Z2083⟩,Z3425,(R Z4679 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24996 ok24996)
