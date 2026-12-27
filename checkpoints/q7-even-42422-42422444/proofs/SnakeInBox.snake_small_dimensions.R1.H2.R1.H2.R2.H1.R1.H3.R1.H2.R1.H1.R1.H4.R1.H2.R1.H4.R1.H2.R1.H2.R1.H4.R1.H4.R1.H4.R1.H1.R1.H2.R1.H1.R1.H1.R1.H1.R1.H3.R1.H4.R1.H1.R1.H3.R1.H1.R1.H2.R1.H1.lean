import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s32245 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119856096428122) (lf 792724799251415078) (lf 155653)) (node (lf 26940786663461) (lf 954862082821095476) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 137998105182220) (lf 5302214727) (lf 5302214727)) (node (lf 3350935) (lf 1044928581165465608) (lf 3350935) (lf 3350935))) (node (node (lf 614411) (lf 85768618328092) (lf 999903577189777470) (lf 614411)) (node (lf 4228243499) (lf 119853479051322) (lf 4228243499) (lf 4228243499)) (node (lf 16711885013) (lf 134703462531104) (lf 16711885013) (lf 16711885013)) (node (lf 3408201) (lf 6125012663782550487052) (lf 3408201) (lf 3408201))) (node (node (lf 1220629) (lf 8043645199630836695080) (lf 1220629) (lf 1220629)) (node (lf 11584834533905444192282) (lf 112156897624140) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1603336999258325028) (lf 1130514568956166192) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473779) (lf 747680004065984534) (lf 3473779) (lf 3473779))) (node (node (lf 2214846487) (lf 7822284272944942678060) (lf 2214846487) (lf 2214846487)) (node (lf 6912925767) (lf 123152416669792) (lf 6912925767) (lf 6912925767)) (node (lf 131957436235982) (lf 6124949611188743929864) (lf 131957436235982) (lf 131957436235982)) (node (lf 105562176487482) (lf 882790194729222170) (lf 105562176487482) (lf 105562176487482)))) (node (node (node (lf 1204359) (lf 1080990361923141643) (lf 7969885243834116915238) (lf 1204359)) (node (lf 97318121808009) (lf 981883681524891700) (lf 97318121808009) (lf 97318121808009)) (node (lf 7583965261) (lf 1130514567077117972) (lf 7583965261) (lf 7583965261)) (node (lf 3244303) (lf 7305793433487435923464) (lf 3244303) (lf 3244303))) (node (node (lf 7527046280383705464964) (lf 9150503880653881835548) (lf 999906875724660804) (lf 7527046280383705464964)) (node (lf 132503030833321) (lf 131948912394298) (lf 132503030833321) (lf 132503030833321)) (node (lf 9224371956382669815962) (lf 1130507971080994852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3424597) (lf 7305649320498383061004) (lf 3424597) (lf 3424597))) (node (node (lf 99516339626117) (lf 8486457129393218813992) (lf 99516339626117) (lf 99516339626117)) (node (lf 516155) (lf 1008922871206690900) (lf 516155) (lf 516155)) (node (lf 131407143526599) (lf 1130525565012131902) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473791) (lf 1044926383081701398) (lf 3473791) (lf 3473791))) (node (node (lf 53330676293661) (lf 9150539918246993887276) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973254153) (lf 1103463281693196296) (lf 5973254153) (lf 5973254153)) (node (lf 811059) (lf 7231799291609604079624) (lf 811059) (lf 811059)) (node (lf 136347495383051) (lf 91264834125856) (lf 136347495383051) (lf 136347495383051)))) (node (node (node (lf 2483134469) (lf 756690506419077148) (lf 8781505956480817807402) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 9150620987438333214772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531272257522515988) (lf 1130507970141470742) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244321) (lf 999873890375827464) (lf 3244321) (lf 3244321))) (node (node (lf 1695903) (lf 1035913683316555804) (lf 8781623065464292442182) (lf 1695903)) (node (lf 12148170915) (lf 981890277923536960) (lf 12148170915) (lf 12148170915)) (node (lf 6510338127) (lf 1103486373450989606) (lf 6510338127) (lf 6510338127)) (node (lf 3408225) (lf 7453340366678639755276) (lf 3408225) (lf 3408225))) (node (node (lf 1269787) (lf 8486511172588747358248) (lf 1269787) (lf 1269787)) (node (lf 12953567408) (lf 1035944469642133588) (lf 12953567408) (lf 12953567408)) (node (lf 1117024664621465768) (lf 134703462613062) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 1080956278606266408) (lf 8191237156723686408214) (lf 1080956278606266408) (lf 1080956278606266408))) (node (node (lf 15235080355) (lf 8855473077860397006892) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 1103489669972656136) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 747672307484590088) (lf 1728691) (lf 1728691)) (node (lf 1080969471201902603) (lf 111056043720736) (lf 1080969471201902603) (lf 1080969471201902603)))) (node (node (node (lf 581639) (lf 7527082315773431414812) (lf 1044957171152568368) (lf 581639)) (node (lf 97318390292621) (lf 1035940071326974010) (lf 97318390292621) (lf 97318390292621)) (node (lf 12617969311018801217558) (lf 1130507970409906202) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3211569) (lf 7010429357724455305228) (lf 3211569) (lf 3211569))) (node (node (lf 96766755176584) (lf 8264952085320225423400) (lf 96766755176584) (lf 96766755176584)) (node (lf 4228177943) (lf 8855446067257749012544) (lf 4228177943) (lf 4228177943)) (node (lf 1585320401457315872) (lf 1103489672254357546) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359083) (lf 8191327223218675843084) (lf 3359083) (lf 3359083))) (node (node (lf 18143888236565) (lf 8486313016404165951532) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 7114358870) (lf 1613893) (lf 1613893)) (node (lf 62129856929895) (lf 138003608223824) (lf 62129856929895) (lf 62129856929895)) (node (lf 1116987274916986924) (lf 84667764310042) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 6641602578041397330052) (lf 864790090273521716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121509793849541) (lf 1130484879725854732) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056413) (lf 8781388844198808289288) (lf 2056413) (lf 2056413)) (node (lf 1117009263874179083) (lf 1044931881579446308) (lf 1117009263874179083) (lf 1117009263874179083))))) (node (node (node (node (lf 155659) (lf 123152013983755) (lf 7231979452087373643814) (lf 155659)) (node (lf 26940786663433) (lf 8486457135990288580660) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 138004279689228) (lf 7449731143) (lf 7449731143)) (node (lf 3211529) (lf 7453277314084833198088) (lf 3211529) (lf 3211529))) (node (node (lf 1663115) (lf 1116978477548388380) (lf 1044953873557159998) (lf 1663115)) (node (lf 7449600047) (lf 1117012562409111610) (lf 7449600047) (lf 7449600047)) (node (lf 52232909840411) (lf 16844980256) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195211) (lf 7969687071156861091852) (lf 3195211) (lf 3195211))) (node (node (lf 10182981059645083369476) (lf 864783494545932328) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 483357) (lf 8265123241897275113548) (lf 483357) (lf 483357)) (node (lf 61029808365639) (lf 1130525564072607792) (lf 61029808365639) (lf 61029808365639)) (node (lf 3408249) (lf 7010501420816051503126) (lf 3408249) (lf 3408249))) (node (node (lf 4228112411) (lf 8486367059599694495788) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177349128326) (lf 8855473106447699329120) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 202317723713616) (lf 630578719991365640) (lf 202317723713616) (lf 202317723713616)) (node (lf 5771837451) (lf 972862187813601306) (lf 5771837451) (lf 5771837451)))) (node (node (node (lf 1335435) (lf 136347495776267) (lf 972868784883367974) (lf 1335435)) (node (lf 792726454291169416) (lf 9150566944242804670516) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7583965201) (lf 1130525562193559572) (lf 7583965201) (lf 7583965201)) (node (lf 3178773) (lf 8191237149027105013768) (lf 3178773) (lf 3178773))) (node (node (lf 385035) (lf 9150539909450900865052) (lf 8781623064364780814404) (lf 385035)) (node (lf 106114751733905) (lf 918839882871832640) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832853149) (lf 1130512369127571492) (lf 14832853149) (lf 14832853149)) (node (lf 3408215) (lf 7231871351402665394188) (lf 3408215) (lf 3408215))) (node (node (lf 1237015) (lf 981877083784003624) (lf 1237015) (lf 1237015)) (node (lf 1573055) (lf 1117009263874195540) (lf 1573055) (lf 1573055)) (node (lf 135805189808295) (lf 1130512371275055172) (lf 135805189808295) (lf 135805189808295)) (node (lf 864776899422322716) (lf 1044931880639922198) (lf 864776899422322716) (lf 864776899422322716))) (node (node (lf 87046201075363972919820304) (lf 1035922479141011500) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1477229061658411016) (lf 134699301470216) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 2007267) (lf 8191029983444245594120) (lf 2007267) (lf 2007267)) (node (lf 105558888153099) (lf 972874282441244704) (lf 105558888153099) (lf 105558888153099)))) (node (node (node (lf 10000343173) (lf 7084324429206577840156) (lf 127554757984298) (lf 10000343173)) (node (lf 11544125578) (lf 918839882200645690) (lf 11544125578) (lf 11544125578)) (node (lf 121510330671253) (lf 1130514567211335702) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178789) (lf 1044953869933281288) (lf 3178789) (lf 3178789))) (node (node (lf 2214731789) (lf 9150666010240467468316) (lf 999910174259544138) (lf 2214731789)) (node (lf 434213) (lf 105560230510656) (lf 434213) (lf 434213)) (node (lf 123160269373646) (lf 1103490771497566246) (lf 123160269373646) (lf 123160269373646)) (node (lf 3514795) (lf 1044942875085275148) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 1116985074618499112) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581232) (lf 9150666041026793046100) (lf 1581232) (lf 1581232)) (node (lf 61030076801099) (lf 134705745281094) (lf 61030076801099) (lf 61030076801099)) (node (lf 810742500255236140) (lf 8191246163922941165590) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 29140078370853) (lf 918833285130829876) (lf 29140078370853) (lf 29140078370853)) (node (lf 981897982156300426) (lf 1103492968507588616) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007221) (lf 972852292208558088) (lf 2007221) (lf 2007221)) (node (lf 981896878281670732) (lf 130857453862944) (lf 981896878281670732) (lf 981896878281670732)))) (node (node (node (lf 1630343) (lf 8264952078723155656732) (lf 8191237178713918963774) (lf 1630343)) (node (lf 130304007577741) (lf 1008922871206674490) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287348821) (lf 137999044706330) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408183) (lf 666609716033650700) (lf 3408183) (lf 3408183))) (node (node (lf 1812127763) (lf 8855247895680004816936) (lf 1812127763) (lf 1812127763)) (node (lf 991285) (lf 1080969471202197568) (lf 991285) (lf 991285)) (node (lf 15101313244) (lf 1130514568553513002) (lf 15101313244) (lf 15101313244)) (node (lf 3285391) (lf 747678904554356756) (lf 3285391) (lf 3285391))) (node (node (lf 18143888187405) (lf 864785690750566444) (lf 18143888187405) (lf 18143888187405)) (node (lf 6778691653) (lf 136347495776342) (lf 6778691653) (lf 6778691653)) (node (lf 7584211047) (lf 138004682096720) (lf 7584211047) (lf 7584211047)) (node (lf 864790088797028363) (lf 7231871359099246788634) (lf 864790088797028363) (lf 864790088797028363))) (node (node (lf 810742502000967812) (lf 8486367063997741006900) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130305886822541) (lf 1103472078054785036) (lf 130305886822541) (lf 130305886822541)) (node (lf 137455329968348) (lf 7231871349203642138632) (lf 137455329968348) (lf 137455329968348)) (node (lf 123151745466379) (lf 1044942876695887908) (lf 123151745466379) (lf 123151745466379))))) (node (node (node (node (lf 548899) (lf 1117015860944044043) (lf 8191210143922015158310) (lf 548899)) (node (lf 2751766537) (lf 981883680853770292) (lf 2751766537) (lf 2751766537)) (node (lf 16040714443) (lf 137998641659924) (lf 16040714443) (lf 16040714443)) (node (lf 3178765) (lf 8781442887394336833544) (lf 3178765) (lf 3178765))) (node (node (lf 81000833945388945089052676) (lf 8265006121918684200988) (lf 891820483728162884) (lf 81000833945388945089052676)) (node (lf 62126769446957) (lf 1080987063388209210) (lf 62126769446957) (lf 62126769446957)) (node (lf 1558295504352788506) (lf 16443572256) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440973) (lf 855760899175350284) (lf 3440973) (lf 3440973))) (node (node (lf 99516339626131) (lf 918826688732299304) (lf 99516339626131) (lf 99516339626131)) (node (lf 434221) (lf 9150593979034708475980) (lf 434221) (lf 434221)) (node (lf 1612345298024710182) (lf 1130534360165761072) (lf 1612345298024710182) (lf 1612345298024710182)) (node (lf 3506553) (lf 1044925283570057238) (lf 3506553) (lf 3506553))) (node (node (lf 6375858207) (lf 7822338316140471222316) (lf 6375858207) (lf 6375858207)) (node (lf 5436399685) (lf 1080990361923141732) (lf 5436399685) (lf 5436399685)) (node (lf 132507192107185) (lf 1044916486537379848) (lf 132507192107185) (lf 132507192107185)) (node (lf 123154631229498) (lf 1044953871141240858) (lf 123154631229498) (lf 123154631229498)))) (node (node (node (lf 1597603) (lf 756690503197851676) (lf 1044957170481479718) (lf 1597603)) (node (lf 1044931881915941000) (lf 8855446060660679245876) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6107619411) (lf 1130488178931875862) (lf 6107619411) (lf 6107619411)) (node (lf 3227927) (lf 891787498379329544) (lf 3227927) (lf 3227927))) (node (node (lf 1187979) (lf 8486484144393913319452) (lf 8191264204709729747014) (lf 1187979)) (node (lf 864788446778294416) (lf 954868679890862144) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14832804045) (lf 1103500666968145956) (lf 14832804045) (lf 14832804045)) (node (lf 3359067) (lf 1044926382410612748) (lf 3359067) (lf 3359067))) (node (node (lf 14563860629) (lf 1080956277062549544) (lf 14563860629) (lf 14563860629)) (node (lf 1581121) (lf 1008922871475208276) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 1103500669115629636) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1035913683047514123) (lf 855766397941694486) (lf 1035913683047514123) (lf 1035913683047514123))) (node (node (lf 2617548835) (lf 8265123224305089069100) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 1103473177297993736) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 6051225685288554807304) (lf 2023651) (lf 2023651)) (node (lf 105562176782400) (lf 972881979022753824) (lf 105562176782400) (lf 105562176782400)))) (node (node (node (lf 11074117765) (lf 8264916049926136627228) (lf 7969849220534656024624) (lf 11074117765)) (node (lf 26941055131685) (lf 1008911876090232890) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002017000365523092) (lf 134705744887830) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162407) (lf 1071984263790706696) (lf 3162407) (lf 3162407))) (node (node (lf 3288473609) (lf 774711501998358568) (lf 999917870841004112) (lf 3288473609)) (node (lf 134152566751380) (lf 981890278594658368) (lf 134152566751380) (lf 134152566751380)) (node (lf 123160269275294) (lf 137999850012710) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457381) (lf 7969885229540465754124) (lf 3457381) (lf 3457381))) (node (node (lf 85232590957989897477251082) (lf 810742494819418156) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 119853881704534) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098538) (lf 134703731048522) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 864785690750451723) (lf 999881586957221910) (lf 864785690750451723) (lf 864785690750451723))) (node (node (lf 88253503491431971867082756) (lf 1008905279020417076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921925) (lf 1103500665089097736) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905775456473) (lf 6272631650169745866760) (lf 136905775456473) (lf 136905775456473)) (node (lf 112157300195339) (lf 7231871364596804927524) (lf 112157300195339) (lf 112157300195339)))) (node (node (node (lf 9731907717) (lf 8855247889082935050268) (lf 7969885257028256448574) (lf 9731907717)) (node (lf 1062946280693907596) (lf 1117009263874179130) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526963769431) (lf 1130534358689366042) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211577) (lf 8781316788803793485836) (lf 3211577) (lf 3211577))) (node (node (lf 12013707411) (lf 1008898681950650408) (lf 12013707411) (lf 12013707411)) (node (lf 4362510377) (lf 9150620994035402981440) (lf 4362510377) (lf 4362510377)) (node (lf 7181475939) (lf 1130522265135022122) (lf 7181475939) (lf 7181475939)) (node (lf 3408241) (lf 1044926382947483668) (lf 3408241) (lf 3408241))) (node (node (lf 121506572181645) (lf 981879282807029804) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111747289221) (lf 8855446081551400173658) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076833871) (lf 134705745477726) (lf 61030076833871) (lf 61030076833871)) (node (lf 1008905281637974068) (lf 1044926383350136858) (lf 1008905281637974068) (lf 1008905281637974068))) (node (node (lf 6912548903) (lf 7822338320538517733428) (lf 6912548903) (lf 6912548903)) (node (lf 1062970472097464460) (lf 1130496974353940492) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 25636356158) (lf 7969741112153366380552) (lf 25636356158) (lf 25636356158)) (node (lf 131950455947350) (lf 1044957170347261988) (lf 131950455947350) (lf 131950455947350))))) (node (node (node (node (lf 1204357) (lf 131948912345099) (lf 7453367402570055188518) (lf 1204357)) (node (lf 128104447402149) (lf 98963160743988) (lf 128104447402149) (lf 128104447402149)) (node (lf 1071978770998051014) (lf 1130507970007253012) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3293453) (lf 7969849198544423469064) (lf 3293453) (lf 3293453))) (node (node (lf 112710479093893) (lf 8855301932278463594524) (lf 8781541999571487998020) (lf 112710479093893)) (node (lf 91882494649641645491191824) (lf 136347495727162) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9224371956933029675210) (lf 1130494776941264932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211601) (lf 972854491231813644) (lf 3211601) (lf 3211601))) (node (node (lf 14295474325) (lf 954855485751328808) (lf 14295474325) (lf 14295474325)) (node (lf 4362592315) (lf 1117004865827799116) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777095) (lf 1130514569895690302) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359103) (lf 7453232285785140805654) (lf 3359103) (lf 3359103))) (node (node (lf 12819095703) (lf 9150503889449974857772) (lf 12819095703) (lf 12819095703)) (node (lf 5436399625) (lf 9150666050922397696102) (lf 5436399625) (lf 5436399625)) (node (lf 1085498367919587504) (lf 6124994647185017716744) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 7114014731) (lf 765703198936973344) (lf 7114014731) (lf 7114014731)))) (node (node (node (lf 1409359877) (lf 756690505076899868) (lf 7453340383171314171946) (lf 1409359877)) (node (lf 58826892337187) (lf 1080962874132430900) (lf 58826892337187) (lf 58826892337187)) (node (lf 14698569923) (lf 1130494776001740822) (lf 14698569923) (lf 14698569923)) (node (lf 3244315) (lf 8781541966586139164680) (lf 3244315) (lf 3244315))) (node (node (lf 1302667) (lf 1008892085552283676) (lf 999907975236288582) (lf 1302667)) (node (lf 1080969475564830864) (lf 8486457142587358347328) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1826911) (lf 1130534359360454692) (lf 1826911) (lf 1826911)) (node (lf 3490139) (lf 7453250294686092181516) (lf 3490139) (lf 3490139))) (node (node (lf 14496743572) (lf 981877084857778216) (lf 14496743572) (lf 14496743572)) (node (lf 4362592289) (lf 9150593983432754987092) (lf 4362592289) (lf 4362592289)) (node (lf 132506789404841) (lf 1103512763743715396) (lf 132506789404841) (lf 132506789404841)) (node (lf 92368037134376) (lf 8781505945485701529622) (lf 92368037134376) (lf 92368037134376))) (node (node (lf 11208532131) (lf 1008900881645305900) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 1103478674856214536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056403) (lf 693629114774667272) (lf 2056403) (lf 2056403)) (node (lf 105560230330379) (lf 107757508788256) (lf 105560230330379) (lf 105560230330379)))) (node (node (node (lf 13221798021) (lf 8855211860285916020764) (lf 1044942877501194288) (lf 13221798021)) (node (lf 24741897609229) (lf 1080969471201902650) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775720983) (lf 1130493676758532122) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195179) (lf 6051198665889813790732) (lf 3195179) (lf 3195179))) (node (node (lf 5436219409) (lf 7527082322370501181480) (lf 1071978764487606352) (lf 5436219409)) (node (lf 417815) (lf 9150566950839874437184) (lf 417815) (lf 417815)) (node (lf 53332690018337) (lf 1103512761730449446) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424615) (lf 8781559983183671934988) (lf 3424615) (lf 3424615))) (node (node (lf 981871590655615114) (lf 810742496698466348) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161600707) (lf 1035951066443415638) (lf 14161600707) (lf 14161600707)) (node (lf 16175177901) (lf 138004280197194) (lf 16175177901) (lf 16175177901)) (node (lf 1035922481355735084) (lf 8781623039076013375510) (lf 1035922481355735084) (lf 1035922481355735084))) (node (node (lf 99517413499043) (lf 1080962874132086836) (lf 99517413499043) (lf 99517413499043)) (node (lf 1495239061920104516) (lf 138004279656456) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1121531563521933528) (lf 7453223270889304653832) (lf 1121531563521933528) (lf 1121531563521933528)) (node (lf 116554004594699) (lf 7969741127546529169444) (lf 116554004594699) (lf 116554004594699)))) (node (node (node (lf 1138699) (lf 954848888547131420) (lf 7969903271426765963326) (lf 1138699)) (node (lf 3288719399) (lf 126450683002938) (lf 3288719399) (lf 3288719399)) (node (lf 8120901717) (lf 134701985955872) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 7231799293808627335180) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 1116985074618155048) (lf 14161207443) (lf 14161207443)) (node (lf 1405189058732654632) (lf 8486457149184428113996) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15504007363) (lf 1130507971886301232) (lf 15504007363) (lf 15504007363)) (node (lf 3506545) (lf 999880487445594132) (lf 3506545) (lf 3506545))) (node (node (lf 990878240020267148) (lf 94565114003500) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 116561454579844) (lf 8855473103149164445786) (lf 116561454579844) (lf 116561454579844)) (node (lf 110620845065368920025317422) (lf 138004683096174) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 98963160465419) (lf 7231979445490303877146) (lf 98963160465419) (lf 98963160465419))) (node (node (lf 1035920284480454790) (lf 8486421107193269551156) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436465227) (lf 1103490769752735756) (lf 5436465227) (lf 5436465227)) (node (lf 3227907) (lf 6494019600652427411464) (lf 3227907) (lf 3227907)) (node (lf 1035947770123173978) (lf 7010555472807673069606) (lf 1035947770123173978) (lf 1035947770123173978)))))) (node (node (node (node (node (lf 286725) (lf 1117012562409111563) (lf 7969786164642314584102) (lf 286725)) (node (lf 2751782949) (lf 8043735278220454035508) (lf 2751782949) (lf 2751782949)) (node (lf 6375989323) (lf 1103500665357533196) (lf 6375989323) (lf 6375989323)) (node (lf 3482023) (lf 8781415865796572561416) (lf 3482023) (lf 3482023))) (node (node (lf 1155211) (lf 1035913683047759900) (lf 127556100161598) (lf 1155211)) (node (lf 7449468971) (lf 1035947767908483130) (lf 7449468971) (lf 7449468971)) (node (lf 16711950553) (lf 138001997414432) (lf 16711950553) (lf 16711950553)) (node (lf 3457353) (lf 6272586616372495335436) (lf 3457353) (lf 3457353))) (node (node (lf 46732801187861) (lf 8265006128515753967656) (lf 46732801187861) (lf 46732801187861)) (node (lf 532539) (lf 112157300277324) (lf 532539) (lf 532539)) (node (lf 1603336999258325028) (lf 134701986218032) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506547) (lf 855766396733489174) (lf 3506547) (lf 3506547))) (node (node (lf 4228128799) (lf 864785692227010604) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 1080987063388242016) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040902862) (lf 7231754255613330292744) (lf 16040902862) (lf 16040902862)) (node (lf 105557411708939) (lf 1044942876024799258) (lf 105557411708939) (lf 105557411708939)))) (node (node (node (lf 1335431) (lf 1117019159478976523) (lf 8191246172719034187814) (lf 1335431)) (node (lf 128104984289445) (lf 8486484157588052852788) (lf 128104984289445) (lf 128104984289445)) (node (lf 62128917192781) (lf 134700107169812) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260687) (lf 7453367386077380771848) (lf 3260687) (lf 3260687))) (node (node (lf 7527046286980976582794) (lf 8265096193911231774748) (lf 127556502814788) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 136347495776314) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305051) (lf 1103489671851704356) (lf 15101305051) (lf 15101305051)) (node (lf 3473749) (lf 738667310071709708) (lf 3473749) (lf 3473749))) (node (node (lf 117110136348821) (lf 954855487093506088) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228341807) (lf 116554944135252) (lf 4228341807) (lf 4228341807)) (node (lf 127008828350631) (lf 138004280098878) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506559) (lf 8781397859094644441110) (lf 3506559) (lf 3506559))) (node (node (lf 10625612834976808796176) (lf 981879282807259180) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5973352457) (lf 1103464381204840456) (lf 5973352457) (lf 5973352457)) (node (lf 203416228479026) (lf 7305586267904576503816) (lf 203416228479026) (lf 203416228479026)) (node (lf 136348770959418) (lf 972868784883023904) (lf 136348770959418) (lf 136348770959418)))) (node (node (node (lf 4630618117) (lf 9150341751067296202780) (lf 1044942877098541098) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 1080962874132480052) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1531270608053633044) (lf 1130511268676403222) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277089) (lf 127552476282888) (lf 3277089) (lf 3277089))) (node (node (lf 927828394321723526) (lf 8855473069064303984668) (lf 1044957172628963398) (lf 927828394321723526)) (node (lf 12148170899) (lf 1008911876090413120) (lf 12148170899) (lf 12148170899)) (node (lf 6376087639) (lf 1130507971215212582) (lf 6376087639) (lf 6376087639)) (node (lf 3440993) (lf 7969849200743446724620) (lf 3440993) (lf 3440993))) (node (node (lf 32437539397651) (lf 1008898682622050344) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953567408) (lf 9150621005030519259220) (lf 12953567408) (lf 12953567408)) (node (lf 131957033582760) (lf 138001997496390) (lf 131957033582760) (lf 131957033582760)) (node (lf 1080956277062172683) (lf 8781532967083465801750) (lf 1080956277062172683) (lf 1080956277062172683))) (node (node (lf 12013887651) (lf 9150620983040286703660) (lf 12013887651) (lf 12013887651)) (node (lf 120410416439491) (lf 1130511267736879112) (lf 120410416439491) (lf 120410416439491)) (node (lf 9224480056518695862450) (lf 882780298318970888) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1116998269764829248) (lf 122052099571744) (lf 1116998269764829248) (lf 1116998269764829248)))) (node (node (node (lf 1122439) (lf 7822230220953321111580) (lf 7305793463174249873470) (lf 1122439)) (node (lf 95119232770189) (lf 112157300195386) (lf 95119232770189) (lf 95119232770189)) (node (lf 12617996333166656798742) (lf 1130511268944838682) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3244337) (lf 7231790286609372577804) (lf 3244337) (lf 3244337))) (node (node (lf 1204243) (lf 810740298614734888) (lf 1204243) (lf 1204243)) (node (lf 1396149972701069334) (lf 9150593972437638709312) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 123710025212121) (lf 1130511270018580522) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391851) (lf 6125012668180596998164) (lf 3391851) (lf 3391851))) (node (node (lf 18143888236557) (lf 810742498040643628) (lf 18143888236557) (lf 18143888236557)) (node (lf 6778560579) (lf 131948912345174) (lf 6778560579) (lf 6778560579)) (node (lf 7584211051) (lf 16443572304) (lf 7584211051) (lf 7584211051)) (node (lf 98959939239947) (lf 972862187813208090) (lf 98959939239947) (lf 98959939239947))) (node (node (lf 810742502202319010) (lf 8043645206227906461748) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 112713566560397) (lf 1130485979237498892) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007277) (lf 6272640657369000624136) (lf 2007277) (lf 2007277)) (node (lf 1117009265149542484) (lf 7231979450987862016036) (lf 1117009265149542484) (lf 1117009265149542484))))) (node (node (node (node (lf 548875) (lf 1035951068658057312) (lf 7305766428382346068006) (lf 548875)) (node (lf 2751782921) (lf 954862084163272756) (lf 2751782921) (lf 2751782921)) (node (lf 7449862223) (lf 1130534357749841932) (lf 7449862223) (lf 7449862223)) (node (lf 3227913) (lf 792708306576998408) (lf 3227913) (lf 3227913))) (node (node (lf 1155085) (lf 7822284264148849655836) (lf 8781623061066245931070) (lf 1155085)) (node (lf 1450033) (lf 123152013983802) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275530) (lf 134704670638112) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260747) (lf 8191048000041778364428) (lf 3260747) (lf 3260747))) (node (node (lf 10537312403) (lf 8855301938875533361192) (lf 10537312403) (lf 10537312403)) (node (lf 532533) (lf 981896876067078220) (lf 532533) (lf 532533)) (node (lf 61029808136231) (lf 134705745100848) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424633) (lf 7231862349700968775702) (lf 3424633) (lf 3424633))) (node (node (lf 6375596059) (lf 864785693569187884) (lf 6375596059) (lf 6375596059)) (node (lf 126457193447558) (lf 1080987063388291168) (lf 126457193447558) (lf 126457193447558)) (node (lf 202317723713584) (lf 8190984947447971807240) (lf 202317723713584) (lf 202317723713584)) (node (lf 119852807700491) (lf 999883785980477466) (lf 119852807700491) (lf 119852807700491)))) (node (node (node (lf 1597579) (lf 136348770959466) (lf 999890383050244134) (lf 1597579)) (node (lf 1044931881915957412) (lf 1008905279289163828) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 101553901350691461298487312) (lf 134705744871444) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3195157) (lf 1044942874816839688) (lf 3195157) (lf 3195157))) (node (node (lf 385055) (lf 85768618557468) (lf 1044957172494745668) (lf 385055)) (node (lf 132504104607913) (lf 8043699256020504772672) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101305045) (lf 1130514568150859812) (lf 15101305045) (lf 15101305045)) (node (lf 3424599) (lf 7453232280287582666764) (lf 3424599) (lf 3424599))) (node (node (lf 10256777031044682629126) (lf 1008898681950879784) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12886466718) (lf 8265123246295321624660) (lf 12886466718) (lf 12886466718)) (node (lf 9076870068535266394310) (lf 1103492972534120516) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 864776894657298443) (lf 7231979443291280621590) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 10625756967207516225552) (lf 94565114232876) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1663051) (lf 137997836353544) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 1044917586049024008) (lf 2007251) (lf 2007251)) (node (lf 981890277923356683) (lf 999895880608120864) (lf 981890277923356683) (lf 981890277923356683)))) (node (node (node (lf 11074084997) (lf 7822194192156302082076) (lf 1044957170749915178) (lf 11074084997)) (node (lf 94569476931722) (lf 954868679756480570) (lf 94569476931722) (lf 94569476931722)) (node (lf 9003002018649834406084) (lf 134700241387542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195173) (lf 8781623031379431981064) (lf 3195173) (lf 3195173))) (node (node (lf 3288473613) (lf 6641602578033813061672) (lf 127556905467978) (lf 3288473613)) (node (lf 434197) (lf 1080969471202082880) (lf 434197) (lf 434197)) (node (lf 1008928926708908190) (lf 1130512369261789222) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375461) (lf 8781532961585907662860) (lf 3375461) (lf 3375461))) (node (node (lf 50031738707987) (lf 1035920280386322472) (lf 50031738707987) (lf 50031738707987)) (node (lf 1597507) (lf 1008926169741606998) (lf 1597507) (lf 1597507)) (node (lf 61030076604459) (lf 138004280164422) (lf 61030076604459) (lf 61030076604459)) (node (lf 94561892663307) (lf 1044943975268007958) (lf 94561892663307) (lf 94561892663307))) (node (node (lf 55528357437477) (lf 954862082686664756) (lf 55528357437477) (lf 55528357437477)) (node (lf 981896882577490058) (lf 1130514566271811592) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16712130791) (lf 127552475889672) (lf 16712130791) (lf 16712130791)) (node (lf 1008918476045942860) (lf 6272640672762163413028) (lf 1008918476045942860) (lf 1008918476045942860)))) (node (node (node (lf 1122313) (lf 810733701544968220) (lf 1044942878440718398) (lf 1122313)) (node (lf 130303739076749) (lf 116554944118842) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973401685) (lf 1103500666297057306) (lf 5973401685) (lf 5973401685)) (node (lf 3424567) (lf 7969660049559096819724) (lf 3424567) (lf 3424567))) (node (node (lf 5570256915) (lf 9150395800859894513704) (lf 5570256915) (lf 5570256915)) (node (lf 532521) (lf 1116998268758032448) (lf 532521) (lf 532521)) (node (lf 15101313240) (lf 134701583564842) (lf 15101313240) (lf 15101313240)) (node (lf 3309935) (lf 855765297221861396) (lf 3309935) (lf 3309935))) (node (node (lf 86322065875085) (lf 918828887084318764) (lf 86322065875085) (lf 86322065875085)) (node (lf 6778560517) (lf 1008926170010091610) (lf 6778560517) (lf 6778560517)) (node (lf 7584211023) (lf 1103503968992739416) (lf 7584211023) (lf 7584211023)) (node (lf 918833285130780683) (lf 7453232287984164061210) (lf 918833285130780683) (lf 918833285130780683))) (node (node (lf 810742502202318980) (lf 864790091615698996) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1062970472097464516) (lf 1130493675819008012) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449862207) (lf 7305658325498614562824) (lf 7449862207) (lf 7449862207)) (node (lf 126450683002891) (lf 8781532974780047196196) (lf 126450683002891) (lf 126450683002891))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117015862219309152) (lf 1044939578295173158) (lf 77978150488493595035746308)) (node (lf 3288670217) (lf 1008905279020646452) (lf 3288670217) (lf 3288670217)) (node (lf 14966972615) (lf 1130493676355878932) (lf 14966972615) (lf 14966972615)) (node (lf 3195149) (lf 7231979435594699227144) (lf 3195149) (lf 3195149))) (node (node (lf 81000834017446539126980612) (lf 864776897073512476) (lf 7969885260326791331908) (lf 81000834017446539126980612)) (node (lf 62125695639569) (lf 1117015860944044090) (lf 62125695639569) (lf 62125695639569)) (node (lf 12765570287405265141786) (lf 16846225440) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3457357) (lf 882782497342226444) (lf 3457357) (lf 3457357))) (node (node (lf 117110136283283) (lf 8265060171711282511912) (lf 117110136283283) (lf 117110136283283)) (node (lf 434205) (lf 1035940071327170636) (lf 434205) (lf 434205)) (node (lf 1612349146650951718) (lf 1130511271360757822) (lf 1612349146650951718) (lf 1612349146650951718)) (node (lf 3187075) (lf 6494001593950499291158) (lf 3187075) (lf 3187075))) (node (node (lf 10671579287) (lf 918828887755554860) (lf 10671579287) (lf 10671579287)) (node (lf 5973270597) (lf 136347495776356) (lf 5973270597) (lf 5973270597)) (node (lf 132507192074417) (lf 5682272789415183171592) (lf 132507192074417) (lf 132507192074417)) (node (lf 6711361547) (lf 747687700647411744) (lf 6711361547) (lf 6711361547)))) (node (node (node (lf 7158066364012550996100) (lf 7084306414808068325404) (lf 8781650069469870669862) (lf 7158066364012550996100)) (node (lf 1400875) (lf 9150593965840568942644) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 137998775877654) (lf 14698586323) (lf 14698586323)) (node (lf 3277079) (lf 7969885227341442498568) (lf 3277079) (lf 3277079))) (node (node (lf 1187975) (lf 981870487788011548) (lf 1044946177512521798) (lf 1187975)) (node (lf 1080969475564863656) (lf 8043735284817523802176) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14832803997) (lf 1130525563267301412) (lf 14832803997) (lf 14832803997)) (node (lf 3391835) (lf 7010528436916257636364) (lf 3391835) (lf 3391835))) (node (node (lf 14563860617) (lf 1116985074618384424) (lf 14563860617) (lf 14563860617)) (node (lf 4362592305) (lf 8486511196778003169364) (lf 4362592305) (lf 4362592305)) (node (lf 9076870068535266164902) (lf 1130525565414785092) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1116978478823964700) (lf 7969849206241004863510) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 2885984291) (lf 981879283478380588) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 1130494775062216712) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 6125012661583527231496) (lf 2023635) (lf 2023635)) (node (lf 1035933476472012864) (lf 999903577189629984) (lf 1035933476472012864) (lf 1035933476472012864)))) (node (node (node (lf 13221601413) (lf 774704904525938716) (lf 8191210149419573297200) (lf 13221601413)) (node (lf 3288703019) (lf 105559827677242) (lf 3288703019) (lf 3288703019)) (node (lf 9003002018649834291348) (lf 138004279771158) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211559) (lf 5534689831825006821388) (lf 3211559) (lf 3211559))) (node (node (lf 5435957257) (lf 9150359772062875484200) (lf 127557845057616) (lf 5435957257)) (node (lf 1098977826827436180) (lf 8486484164185122619456) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610177917086) (lf 1130525563401519142) (lf 122610177917086) (lf 122610177917086)) (node (lf 3506533) (lf 1044943974596919308) (lf 3506533) (lf 3506533))) (node (node (lf 85232590957989897410068490) (lf 7084360466799689891884) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 1080983764853276758) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545428901930) (lf 138002265931850) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 981879282806915079) (lf 127553415806998) (lf 981879282806915079) (lf 981879282806915079))) (node (node (lf 88255274414891845003001860) (lf 98962757861428) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388921869) (lf 1103503963624030216) (lf 44535388921869) (lf 44535388921869)) (node (lf 1121531563521933528) (lf 6493992579054663139336) (lf 1121531563521933528) (lf 1121531563521933528)) (node (lf 1080976068271767563) (lf 7305658340891777351716) (lf 1080976068271767563) (lf 1080976068271767563)))) (node (node (node (lf 11342520453) (lf 9150395794262824747036) (lf 8191246185913173721150) (lf 11342520453)) (node (lf 1062944631225090188) (lf 119852807929914) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8120901719) (lf 137999715434528) (lf 8120901719) (lf 8120901719)) (node (lf 3227961) (lf 675616912067182604) (lf 3227961) (lf 3227961))) (node (node (lf 14161191059) (lf 1035920280117526568) (lf 14161191059) (lf 14161191059)) (node (lf 8120705077) (lf 1080969471202246720) (lf 8120705077) (lf 8120705077)) (node (lf 6778806339) (lf 1130525563669954602) (lf 6778806339) (lf 6778806339)) (node (lf 3441009) (lf 8191120062033862934548) (lf 3441009) (lf 3441009))) (node (node (lf 86321998758028) (lf 1008900880973905964) (lf 86321998758028) (lf 86321998758028)) (node (lf 116561924366530) (lf 9150593986731289870426) (lf 116561924366530) (lf 116561924366530)) (node (lf 7449960527) (lf 138004280361054) (lf 7449960527) (lf 7449960527)) (node (lf 98962757812235) (lf 765696604417376282) (lf 98962757812235) (lf 98962757812235))) (node (node (lf 88859811084653856798556166) (lf 8043699249423435006004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854107422429315212) (lf 1130500272888872972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3187075) (lf 8191102041038283653128) (lf 3187075) (lf 3187075)) (node (lf 136347495612427) (lf 6494019617145101828134) (lf 136347495612427) (lf 136347495612427))))) (node (node (node (node (lf 1335429) (lf 136348770959460) (lf 882796791798988838) (lf 1335429)) (node (lf 97318121824393) (lf 1080962874132316212) (lf 97318121824393) (lf 97318121824393)) (node (lf 6510223439) (lf 1103489670777962516) (lf 6510223439) (lf 6510223439)) (node (lf 3326221) (lf 8191210127429340741640) (lf 3326221) (lf 3326221))) (node (node (lf 112711552966797) (lf 9150449837458353291292) (lf 909834882237677636) (lf 112711552966797)) (node (lf 91882494649641645491159056) (lf 126450951569466) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9224371956933029675162) (lf 1130496975964553252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3342673) (lf 127552744325132) (lf 3342673) (lf 3342673))) (node (node (lf 12147925125) (lf 8043735271623384268840) (lf 12147925125) (lf 12147925125)) (node (lf 4362592315) (lf 1117004865827848268) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777063) (lf 134702925742142) (lf 131407277777063) (lf 131407277777063)) (node (lf 3383707) (lf 747680006884605974) (lf 3383707) (lf 3383707))) (node (node (lf 14966579351) (lf 954857684774584364) (lf 14966579351) (lf 14966579351)) (node (lf 5973270537) (lf 1117024657037197418) (lf 5973270537) (lf 5973270537)) (node (lf 132507124990128) (lf 6272568599774962565128) (lf 132507124990128) (lf 132507124990128)) (node (lf 9329000506) (lf 855775192826560544) (lf 9329000506) (lf 9329000506)))) (node (node (node (lf 2483101701) (lf 8043537106642709839900) (lf 7969849217236121141290) (lf 2483101701)) (node (lf 58827831877675) (lf 1116991671688265780) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569875) (lf 1130496975025029142) (lf 14698569875) (lf 14698569875)) (node (lf 3277083) (lf 909801896888844296) (lf 3277083) (lf 3277083))) (node (node (lf 1695883) (lf 1035913683048103964) (lf 127556637032518) (lf 1695883)) (node (lf 1466419) (lf 954868681233039424) (lf 1466419) (lf 1466419)) (node (lf 53332690034775) (lf 1130496976098770982) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277151) (lf 8191120057635816423436) (lf 3277151) (lf 3277151))) (node (node (lf 118757323341960) (lf 8855419032465845207080) (lf 118757323341960) (lf 118757323341960)) (node (lf 35738356162593) (lf 116555346903124) (lf 35738356162593) (lf 35738356162593)) (node (lf 136904835915945) (lf 1130534361507938372) (lf 136904835915945) (lf 136904835915945)) (node (lf 1008898684568207400) (lf 7305793441184017317910) (lf 1008898684568207400) (lf 1008898684568207400))) (node (node (lf 11476967587) (lf 1035922479141126188) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 1130500272620437512) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056371) (lf 8191047997842755108872) (lf 2056371) (lf 2056371)) (node (lf 105562445267008) (lf 127556502716448) (lf 105562445267008) (lf 105562445267008)))) (node (node (node (lf 73735) (lf 9150359765465805717532) (lf 891809488611885104) (lf 73735)) (node (lf 3288703013) (lf 1116998268757737530) (lf 3288703013) (lf 3288703013)) (node (lf 52232641372183) (lf 1130494776270176282) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244331) (lf 6124985642184786214924) (lf 3244331) (lf 3244331))) (node (node (lf 9731940489) (lf 7822230227550390878248) (lf 1044957173836922968) (lf 9731940489)) (node (lf 516135) (lf 1008911876358930496) (lf 516135) (lf 516135)) (node (lf 53332689952801) (lf 1130534359494672422) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457383) (lf 972854491232206860) (lf 3457383) (lf 3457383))) (node (node (lf 981870491076804746) (lf 8043591158634331406380) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235342531) (lf 123152416637014) (lf 15235342531) (lf 15235342531)) (node (lf 15906480301) (lf 1130534361910591562) (lf 15906480301) (lf 15906480301)) (node (lf 1035922479140667403) (lf 1071984264730230806) (lf 1035922479140667403) (lf 1035922479140667403))) (node (node (lf 99517413531813) (lf 1116991671687921716) (lf 99517413531813) (lf 99517413531813)) (node (lf 12248998395249496195084) (lf 1103512759717183496) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 136905574121688) (lf 738665111048454152) (lf 136905574121688) (lf 136905574121688)) (node (lf 981901273039798283) (lf 8191102056431446442020) (lf 981901273039798283) (lf 981901273039798283)))) (node (node (node (lf 106507) (lf 85767678803996) (lf 8191264200311683235902) (lf 106507)) (node (lf 4228259887) (lf 131948912230458) (lf 4228259887) (lf 4228259887)) (node (lf 8120967257) (lf 138000520839200) (lf 8120967257) (lf 8120967257)) (node (lf 3211591) (lf 7453160222693544607756) (lf 3211591) (lf 3211591))) (node (node (lf 12013756563) (lf 7527136365566029725736) (lf 12013756563) (lf 12013756563)) (node (lf 4228341787) (lf 9150539935839179931724) (lf 4228341787) (lf 4228341787)) (node (lf 15504007331) (lf 1103489672657010736) (lf 15504007331) (lf 15504007331)) (node (lf 3359091) (lf 6125012669280108625942) (lf 3359091) (lf 3359091))) (node (node (lf 120956816359564) (lf 1080958476085575724) (lf 120956816359564) (lf 120956816359564)) (node (lf 954875284410613892) (lf 1080983764853407834) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16108085478) (lf 5460866824533992112136) (lf 16108085478) (lf 16108085478)) (node (lf 1080962874132037643) (lf 855768596964950042) (lf 1080962874132037643) (lf 1080962874132037643))) (node (node (lf 126455112851590) (lf 918833287144243252) (lf 126455112851590) (lf 126455112851590)) (node (lf 5436465223) (lf 1130512367516958732) (lf 5436465223) (lf 5436465223)) (node (lf 3252619) (lf 7231889363602151653384) (lf 3252619) (lf 3252619)) (node (lf 1035947767908483083) (lf 7231916401692590342182) (lf 1035947767908483083) (lf 1035947767908483083)))))) (node (node (node (node (node (lf 548869) (lf 1117012563684425818) (lf 1044931881713664038) (lf 548869)) (node (lf 22542605918217) (lf 8265096207105371308084) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731147) (lf 1130525561656688652) (lf 7449731147) (lf 7449731147)) (node (lf 3547567) (lf 7231916385199915925512) (lf 3547567) (lf 3547567))) (node (node (lf 1269899) (lf 85769020981276) (lf 1071961172301447230) (lf 1269899)) (node (lf 4228243495) (lf 119853881704506) (lf 4228243495) (lf 4228243495)) (node (lf 136354476007636) (lf 138002265882656) (lf 136354476007636) (lf 136354476007636)) (node (lf 3490121) (lf 7010456379322219577356) (lf 3490121) (lf 3490121))) (node (node (lf 10182836931262867980292) (lf 864783494143279144) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 483381) (lf 1080976068271849548) (lf 483381) (lf 483381)) (node (lf 195719848296484) (lf 138000521101360) (lf 195719848296484) (lf 195719848296484)) (node (lf 3252619) (lf 882787994900365334) (lf 3252619) (lf 3252619))) (node (node (lf 6375612447) (lf 8265006130714777223212) (lf 6375612447) (lf 6375612447)) (node (lf 127007486173379) (lf 1117015860944076896) (lf 127007486173379) (lf 127007486173379)) (node (lf 1974385) (lf 7305541231908302716936) (lf 1974385) (lf 1974385)) (node (lf 112155286781963) (lf 909811792493494298) (lf 112155286781963) (lf 112155286781963)))) (node (node (node (lf 1597575) (lf 131948912394251) (lf 1044943976341749798) (lf 1597575)) (node (lf 128104447385737) (lf 981883681927544884) (lf 128104447385737) (lf 128104447385737)) (node (lf 7584096337) (lf 137998642053140) (lf 7584096337) (lf 7584096337)) (node (lf 3293455) (lf 882780299124572168) (lf 3293455) (lf 3293455))) (node (node (lf 253969) (lf 8486457122796149047324) (lf 8191327254005001420868) (lf 253969)) (node (lf 132504104607917) (lf 1117024657037197370) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832853205) (lf 1130511269615927332) (lf 14832853205) (lf 14832853205)) (node (lf 3490133) (lf 1044925282898968588) (lf 3490133) (lf 3490133))) (node (node (lf 117110136283269) (lf 8855392010868080934952) (lf 117110136283269) (lf 117110136283269)) (node (lf 516127) (lf 116555346788436) (lf 516127) (lf 516127)) (node (lf 135805726941383) (lf 1130534361105285182) (lf 135805726941383) (lf 135805726941383)) (node (lf 810733698323546123) (lf 7453250300183650320406) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 10625756950164884652048) (lf 1008900880974135340) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1477229061658427460) (lf 1130485978969063432) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 2023669) (lf 7453160220494521352200) (lf 2023669) (lf 2023669)) (node (lf 918839882200645643) (lf 127554489204768) (lf 918839882200645643) (lf 918839882200645643)))) (node (node (node (lf 4630683653) (lf 6641602571436743295004) (lf 1044943976610185258) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 1116991671688314932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1531272257522401300) (lf 1103490770423824406) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293473) (lf 1071931485487497224) (lf 3293473) (lf 3293473))) (node (node (lf 1187857) (lf 1080949679992946716) (lf 8781650087062056714310) (lf 1187857)) (node (lf 98968060313746) (lf 105559827857472) (lf 98968060313746) (lf 98968060313746)) (node (lf 105784551419033653416149022) (lf 1103489671985922086) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473761) (lf 7453367388276404027404) (lf 3473761) (lf 3473761))) (node (node (lf 50029725442067) (lf 9150593959243499175976) (lf 50029725442067) (lf 50029725442067)) (node (lf 1581246) (lf 1080980466318524500) (lf 1581246) (lf 1581246)) (node (lf 136355080093864) (lf 1103500669249847366) (lf 136355080093864) (lf 136355080093864)) (node (lf 1116985074618007563) (lf 891795194960723990) (lf 1116985074618007563) (lf 1116985074618007563))) (node (node (lf 15235113123) (lf 9150666019036560490540) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 1103490769484300296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040053) (lf 891787497707929608) (lf 2040053) (lf 2040053)) (node (lf 1116998268757737483) (lf 15569911840) (lf 1116998268757737483) (lf 1116998268757737483)))) (node (node (node (lf 1237127) (lf 810733700605444124) (lf 882809985938522174) (lf 1237127)) (node (lf 97318390243469) (lf 1117004865827602490) (lf 97318390243469) (lf 97318390243469)) (node (lf 12617996332616565440534) (lf 1130512368456482842) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3260721) (lf 7305577262904345001996) (lf 3260721) (lf 3260721))) (node (node (lf 1543675923) (lf 8486313014205142695976) (lf 1543675923) (lf 1543675923)) (node (lf 532533) (lf 1035933474257403968) (lf 532533) (lf 532533)) (node (lf 123709958095064) (lf 1103490771766001706) (lf 123709958095064) (lf 123709958095064)) (node (lf 3441003) (lf 7010456383720266088468) (lf 3441003) (lf 3441003))) (node (node (lf 2214830107) (lf 8855247897879028072492) (lf 2214830107) (lf 2214830107)) (node (lf 5704884293) (lf 136347495727190) (lf 5704884293) (lf 5704884293)) (node (lf 62129856929871) (lf 16846225488) (lf 62129856929871) (lf 62129856929871)) (node (lf 98965375107124) (lf 6125057707475405668378) (lf 98965375107124) (lf 98965375107124))) (node (node (lf 774711505958748292) (lf 8265006135112823734324) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 130305886871693) (lf 1130488178260787212) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007261) (lf 6494001586253917896712) (lf 2007261) (lf 2007261)) (node (lf 119852807929867) (lf 7969849213937586257956) (lf 119852807929867) (lf 119852807929867))))) (node (node (node (node (lf 286739) (lf 1035951066443415563) (lf 7453340380972290916390) (lf 286739)) (node (lf 3288670245) (lf 8855392017465150701620) (lf 3288670245) (lf 3288670245)) (node (lf 13893198023) (lf 1130485979774369812) (lf 13893198023) (lf 13893198023)) (node (lf 3260681) (lf 7969786148149640167432) (lf 3260681) (lf 3260681))) (node (node (lf 42334217805837) (lf 864776896133988380) (lf 8781650082664010203198) (lf 42334217805837)) (node (lf 62125695688745) (lf 1035951066443415610) (lf 62125695688745) (lf 62125695688745)) (node (lf 1558297154224275482) (lf 134705073340448) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375437) (lf 8781343810401557757964) (lf 3375437) (lf 3375437))) (node (node (lf 12147925139) (lf 9150449844055423057960) (lf 12147925139) (lf 12147925139)) (node (lf 532525) (lf 8855419052257054507084) (lf 532525) (lf 532525)) (node (lf 1612349146651181126) (lf 138004279984176) (lf 1612349146651181126) (lf 1612349146651181126)) (node (lf 3449251) (lf 7305649325995941199894) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 8855301941074556616748) (lf 4228112407) (lf 4228112407)) (node (lf 126457663250566) (lf 1117015860944126048) (lf 126457663250566) (lf 126457663250566)) (node (lf 202317723467824) (lf 1044912088490803208) (lf 202317723467824) (lf 202317723467824)) (node (lf 119856096297018) (lf 127553684242458) (lf 119856096297018) (lf 119856096297018)))) (node (node (node (lf 1335443) (lf 6346436651858344083484) (lf 127554489548838) (lf 1335443)) (node (lf 1044928033423917192) (lf 8486511179185817124916) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5839167571) (lf 138004279754772) (lf 5839167571) (lf 5839167571)) (node (lf 3227925) (lf 8781532959386884407304) (lf 3227925) (lf 3227925))) (node (node (lf 647215) (lf 1035913683047989276) (lf 1071984267817238596) (lf 647215)) (node (lf 132503030800529) (lf 8265060184905422045248) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101305037) (lf 134701180911652) (lf 15101305037) (lf 15101305037)) (node (lf 3473751) (lf 747674509326467084) (lf 3473751) (lf 3473751))) (node (node (lf 86871553228934) (lf 1035920280117755944) (lf 86871553228934) (lf 86871553228934)) (node (lf 12886466718) (lf 981901273710936148) (lf 12886466718) (lf 12886466718)) (node (lf 9076870068535266394278) (lf 134703328395332) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1008892087498440732) (lf 7305766419586253045782) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 10625756967207516209168) (lf 1080958476085805100) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 50032947060803) (lf 1103472077786349576) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007219) (lf 8781325793804024987656) (lf 2007219) (lf 2007219)) (node (lf 981890281211904064) (lf 882809985133166624) (lf 981890281211904064) (lf 981890281211904064)))) (node (node (node (lf 13221568645) (lf 774704903586414620) (lf 8781650071668893925418) (lf 13221568645)) (node (lf 11476942986) (lf 105558888153146) (lf 11476942986) (lf 11476942986)) (node (lf 9003002018649834406036) (lf 137998776270870) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260709) (lf 1044957168468213768) (lf 3260709) (lf 3260709))) (node (node (lf 5435957261) (lf 774711498777133096) (lf 1044953874362466378) (lf 5435957261)) (node (lf 99517816152213) (lf 1116998268757917760) (lf 99517816152213) (lf 99517816152213)) (node (lf 123160269373598) (lf 1130514568285077542) (lf 123160269373598) (lf 123160269373598)) (node (lf 3391845) (lf 7453376395475658784780) (lf 3391845) (lf 3391845))) (node (node (lf 85231410240267290920763402) (lf 9150620980841263448104) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 119853479051350) (lf 5033746499) (lf 5033746499)) (node (lf 58830516477995) (lf 1103512763877933126) (lf 58830516477995) (lf 58830516477995)) (node (lf 94567328596012) (lf 909809593470238742) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 55528894308389) (lf 98961818337332) (lf 55528894308389) (lf 55528894308389)) (node (lf 981897982089117834) (lf 134699301863432) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2039929) (lf 1071931485487104008) (lf 2039929) (lf 2039929)) (node (lf 112156897542155) (lf 6494001601647080685604) (lf 112156897542155) (lf 112156897542155)))) (node (node (node (lf 2751602697) (lf 8486313007608072929308) (lf 8781532989073698357310) (lf 2751602697)) (node (lf 792728653582860428) (lf 1035944469373550650) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426882133) (lf 1130525562596212762) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522871) (lf 8191020978444014092300) (lf 3522871) (lf 3522871))) (node (node (lf 10134659219) (lf 864783491727310888) (lf 10134659219) (lf 10134659219)) (node (lf 991297) (lf 1035933474525855808) (lf 991297) (lf 991297)) (node (lf 15101296856) (lf 138000118448170) (lf 15101296856) (lf 15101296856)) (node (lf 3342703) (lf 972858889278324756) (lf 3342703) (lf 3342703))) (node (node (lf 121506572230805) (lf 954857684640153644) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042086981) (lf 8486511200076538052698) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584210991) (lf 134705745428568) (lf 7584210991) (lf 7584210991)) (node (lf 954862082686615563) (lf 747682205907861530) (lf 954862082686615563) (lf 954862082686615563))) (node (node (lf 2751782947) (lf 8855301945472603127860) (lf 2751782947) (lf 2751782947)) (node (lf 990904631520952460) (lf 1103473177566429196) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 25636487262) (lf 7453232278088559411208) (lf 25636487262) (lf 25636487262)) (node (lf 7114244103) (lf 7969885242734605287460) (lf 7114244103) (lf 7114244103))))) (node (node (node (node (lf 1106053) (lf 126450683117579) (lf 8781505954281794551846) (lf 1106053)) (node (lf 97318121824421) (lf 98962758090804) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040714439) (lf 1130494775867523092) (lf 16040714439) (lf 16040714439)) (node (lf 3244301) (lf 7305766411889671651336) (lf 3244301) (lf 3244301))) (node (node (lf 112711552868493) (lf 8486367050803601473564) (lf 8191246189211708604484) (lf 112711552868493)) (node (lf 91880723694654925561987088) (lf 7114358842) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610245066907) (lf 138004682096672) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490125) (lf 891789696731185164) (lf 3490125) (lf 3490125))) (node (node (lf 10537312389) (lf 918826689671823400) (lf 10537312389) (lf 10537312389)) (node (lf 368669) (lf 112157300392012) (lf 368669) (lf 368669)) (node (lf 131407277777123) (lf 1103490773108179006) (lf 131407277777123) (lf 131407277777123)) (node (lf 3219847) (lf 7010510428015306260502) (lf 3219847) (lf 3219847))) (node (node (lf 12819095707) (lf 918828888695078956) (lf 12819095707) (lf 12819095707)) (node (lf 4765294601) (lf 1117024657037197412) (lf 4765294601) (lf 4765294601)) (node (lf 132507057856689) (lf 675614713043927048) (lf 132507057856689) (lf 132507057856689)) (node (lf 126450682773515) (lf 90165322481696) (lf 126450682773515) (lf 126450682773515)))) (node (node (node (lf 1089541) (lf 7527028272577902870556) (lf 1071984265803972646) (lf 1089541)) (node (lf 32438747504683) (lf 1035926877187637300) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916739) (lf 1130493676490096662) (lf 14295916739) (lf 14295916739)) (node (lf 3162395) (lf 8191246156226359771144) (lf 3162395) (lf 3162395))) (node (node (lf 1302673) (lf 9150566931048665137180) (lf 8781560015069509140550) (lf 1302673)) (node (lf 1080961228892078224) (lf 8265096213702441074752) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14832738461) (lf 134705745002532) (lf 14832738461) (lf 14832738461)) (node (lf 3440987) (lf 7231889365801174908940) (lf 3440987) (lf 3440987))) (node (node (lf 14563844233) (lf 8265123222106065813544) (lf 14563844233) (lf 14563844233)) (node (lf 4362592289) (lf 1008922871877861460) (lf 4362592289) (lf 4362592289)) (node (lf 9076870067985174806694) (lf 134705745264708) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 864783496492089384) (lf 8191210135125922136086) (lf 864783496492089384) (lf 864783496492089384))) (node (node (lf 2886000675) (lf 981879283881033772) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 1103475376321282056) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 7231817306008113594376) (lf 2023603) (lf 2023603)) (node (lf 105560230330375) (lf 127556100014112) (lf 105560230330375) (lf 105560230330375)))) (node (node (node (lf 11074183301) (lf 8486276978811053899804) (lf 1044939578966261808) (lf 11074183301)) (node (lf 26941055131661) (lf 1035933474257109050) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106587159) (lf 1130534358420930582) (lf 48934106587159) (lf 48934106587159)) (node (lf 3227943) (lf 5682263784414951669772) (lf 3227943) (lf 3227943))) (node (node (lf 3288604689) (lf 810740295796162600) (lf 1071975465952673872) (lf 3288604689)) (node (lf 134152566636692) (lf 981890278997311552) (lf 134152566636692) (lf 134152566636692)) (node (lf 1843297) (lf 134705745018918) (lf 1843297) (lf 1843297)) (node (lf 3359079) (lf 909804095912099852) (lf 3359079) (lf 3359079))) (node (node (lf 711654513434574986) (lf 7527082324569524437036) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235326147) (lf 1117012562409111638) (lf 15235326147) (lf 15235326147)) (node (lf 1630361895557480490) (lf 1103500669518282826) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 981879286095626284) (lf 1071939182068891670) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 88255274414894044227608580) (lf 1035926877187293236) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 42336231399437) (lf 1130525561388253192) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905708437736) (lf 7231862342004387381256) (lf 136905708437736) (lf 136905708437736)) (node (lf 1117004867103031372) (lf 7453232293481722200100) (lf 1117004867103031372) (lf 1117004867103031372)))) (node (node (node (lf 11342585993) (lf 864776894657544220) (lf 1044943977952362558) (lf 11342585993)) (node (lf 1062946280693858444) (lf 123151745466426) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510288981) (lf 137999849668640) (lf 6510288981) (lf 6510288981)) (node (lf 3277113) (lf 6051207673089068548108) (lf 3277113) (lf 3277113))) (node (node (lf 10403111059) (lf 92366090747944) (lf 10403111059) (lf 10403111059)) (node (lf 8120606761) (lf 1116998268758081600) (lf 8120606761) (lf 8120606761)) (node (lf 6778806307) (lf 138004279935018) (lf 6778806307) (lf 6778806307)) (node (lf 3457393) (lf 8191264177221939052564) (lf 3457393) (lf 3457393))) (node (node (lf 120956816408724) (lf 94564711350316) (lf 120956816408724) (lf 120956816408724)) (node (lf 954875284410613892) (lf 1080983764853358682) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449960495) (lf 1130534363252768862) (lf 7449960495) (lf 7449960495)) (node (lf 1035926879402246196) (lf 8191120065332397817882) (lf 1035926879402246196) (lf 1035926879402246196))) (node (node (lf 127004935774371) (lf 8265060178308352278580) (lf 127004935774371) (lf 127004935774371)) (node (lf 1062970472097415308) (lf 1130507969470382092) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3195139) (lf 1044926382142177288) (lf 3195139) (lf 3195139)) (node (lf 1008926169741606923) (lf 7453250308979743342630) (lf 1008926169741606923) (lf 1008926169741606923))))) (node (node (node (node (lf 1597573) (lf 126450951569419) (lf 7969876236634862157862) (lf 1597573)) (node (lf 128104984289447) (lf 1116991671688151092) (lf 128104984289447) (lf 128104984289447)) (node (lf 62128917192783) (lf 1103490770289606676) (lf 62128917192783) (lf 62128917192783)) (node (lf 3162383) (lf 1044939576281907208) (lf 3162383) (lf 3162383))) (node (node (lf 6346382602072256233604) (lf 8486421093999130017820) (lf 1044946177378304068) (lf 6346382602072256233604)) (node (lf 106114751766697) (lf 1080990361923141690) (lf 106114751766697) (lf 106114751766697)) (node (lf 9224371956933029609626) (lf 1103478676735262756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375445) (lf 6125057699778824273932) (lf 3375445) (lf 3375445))) (node (node (lf 14295408773) (lf 8265096200508301541416) (lf 14295408773) (lf 14295408773)) (node (lf 4362592303) (lf 9150666036628746534988) (lf 4362592303) (lf 4362592303)) (node (lf 135805324288199) (lf 138001460625470) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408255) (lf 7969741119849947774998) (lf 3408255) (lf 3408255))) (node (node (lf 14966841503) (lf 8265096202707324796972) (lf 14966841503) (lf 14966841503)) (node (lf 5973352517) (lf 1103458883646619656) (lf 5973352517) (lf 5973352517)) (node (lf 132506990739632) (lf 6493929528659879837704) (lf 132506990739632) (lf 132506990739632)) (node (lf 131948912001035) (lf 882796790993436704) (lf 131948912001035) (lf 131948912001035)))) (node (node (node (lf 4630585349) (lf 8264898035527627112476) (lf 8191210146121038413866) (lf 4630585349)) (node (lf 58827831894059) (lf 1035926877456089140) (lf 58827831894059) (lf 58827831894059)) (node (lf 1744981) (lf 1130500273559961622) (lf 1744981) (lf 1744981)) (node (lf 3178785) (lf 1044946173351772168) (lf 3178785) (lf 3178785))) (node (node (lf 1302663) (lf 85769021325340) (lf 8191327255104513048646) (lf 1302663)) (node (lf 434227) (lf 8855392024062220468288) (lf 434227) (lf 434227)) (node (lf 6510338139) (lf 1103478676869480486) (lf 6510338139) (lf 6510338139)) (node (lf 3318163) (lf 8781415867995595816972) (lf 3318163) (lf 3318163))) (node (node (lf 14496743560) (lf 9150566937645734903848) (lf 14496743560) (lf 14496743560)) (node (lf 532529) (lf 1080980466318475348) (lf 532529) (lf 532529)) (node (lf 136905372803241) (lf 1103492972668338246) (lf 136905372803241) (lf 136905372803241)) (node (lf 1035920282332479528) (lf 7453367393773962166294) (lf 1035920282332479528) (lf 1035920282332479528))) (node (node (lf 11476983971) (lf 1080958476085919788) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 1103486371437723656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 1044919785072312328) (lf 1859795) (lf 1859795)) (node (lf 1080969471201902599) (lf 972886377069330464) (lf 1080969471201902599) (lf 1080969471201902599)))) (node (node (node (lf 188423) (lf 810733698726395932) (lf 7969885249331675054128) (lf 188423)) (node (lf 26941055082509) (lf 954875276826345530) (lf 26941055082509) (lf 26941055082509)) (node (lf 12617996333166656897094) (lf 1130496975293464602) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3260715) (lf 6272559594774731063308) (lf 3260715) (lf 3260715))) (node (node (lf 11879456909) (lf 810740297675210792) (lf 1071984269159415896) (lf 11879456909)) (node (lf 516119) (lf 8486511185782886891584) (lf 516119) (lf 516119)) (node (lf 53332287299617) (lf 1130500274902138922) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506535) (lf 999876089399083020) (lf 3506535) (lf 3506535))) (node (node (lf 981871590588432522) (lf 8264952087519248678956) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235375299) (lf 1080987063388209238) (lf 15235375299) (lf 15235375299)) (node (lf 131957301805228) (lf 134704670638160) (lf 131957301805228) (lf 131957301805228)) (node (lf 94565113888779) (lf 747682203089240090) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 99517145063557) (lf 7527136372163099492404) (lf 99517145063557) (lf 99517145063557)) (node (lf 1495239061920104460) (lf 1130534357481406472) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056411) (lf 8191093033839028895752) (lf 2056411) (lf 2056411)) (node (lf 1008922873824018516) (lf 1044926384021225508) (lf 1008922873824018516) (lf 1008922873824018516)))) (node (node (node (lf 221195) (lf 981870486714007580) (lf 1044946176975650878) (lf 221195)) (node (lf 7449485359) (lf 136347495612474) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930389) (lf 138001460477984) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227975) (lf 675616915288408076) (lf 3227975) (lf 3227975))) (node (node (lf 14161240211) (lf 7822284270745919422504) (lf 14161240211) (lf 14161240211)) (node (lf 3959775259) (lf 981896874993303628) (lf 3959775259) (lf 3959775259)) (node (lf 195719848542276) (lf 1103490772168654896) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391859) (lf 7010456384819777716246) (lf 3391859) (lf 3391859))) (node (node (lf 1302559) (lf 1116987273641410604) (lf 1302559) (lf 1302559)) (node (lf 116561924366468) (lf 1117012562409242714) (lf 116561924366468) (lf 116561924366468)) (node (lf 131957436235982) (lf 5534653800828964536328) (lf 131957436235982) (lf 131957436235982)) (node (lf 1116991671687872523) (lf 7969849208440028119066) (lf 1116991671687872523) (lf 1116991671687872523))) (node (node (lf 126455045701766) (lf 8855355988668131672116) (lf 126455045701766) (lf 126455045701766)) (node (lf 6376005711) (lf 1130514566540247052) (lf 6376005711) (lf 6376005711)) (node (lf 3285391) (lf 7305676339897124077576) (lf 3285391) (lf 3285391)) (node (lf 1035947770391609434) (lf 7305703377987562766374) (lf 1035947770391609434) (lf 1035947770391609434)))))) (node (node (node (node (node (lf 548871) (lf 123154362826848) (lf 8781442903887011250214) (lf 548871)) (node (lf 3288670247) (lf 954862083760619572) (lf 3288670247) (lf 3288670247)) (node (lf 6375989319) (lf 134705744805900) (lf 6375989319) (lf 6375989319)) (node (lf 3178761) (lf 7305703361494888349704) (lf 3178761) (lf 3178761))) (node (node (lf 1400971) (lf 1080949679992553500) (lf 8191327250706466537534) (lf 1400971)) (node (lf 7449468967) (lf 1080983764853276730) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 16442327072) (lf 1794139) (lf 1794139)) (node (lf 3162443) (lf 7453178237092054122508) (lf 3162443) (lf 3162443))) (node (node (lf 10182981046450943836164) (lf 8486367057400671240232) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 483373) (lf 1117004865827684428) (lf 483373) (lf 483373)) (node (lf 1892455) (lf 1103500667773452336) (lf 1892455) (lf 1892455)) (node (lf 3375481) (lf 6125057705276382412822) (lf 3375481) (lf 3375481))) (node (node (lf 2080595991) (lf 864785693166534700) (lf 2080595991) (lf 2080595991)) (node (lf 113263053914246) (lf 1035951066711900256) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129856716849) (lf 7453115184498247565320) (lf 62129856716849) (lf 62129856716849)) (node (lf 116553870163979) (lf 8191264180520473935898) (lf 116553870163979) (lf 116553870163979)))) (node (node (node (lf 1204363) (lf 136347495776263) (lf 1044946175365038118) (lf 1204363)) (node (lf 128104984289417) (lf 8855419039062914973748) (lf 128104984289417) (lf 128104984289417)) (node (lf 6510223377) (lf 1103500665894404116) (lf 6510223377) (lf 6510223377)) (node (lf 3326223) (lf 7969876220142187741192) (lf 3326223) (lf 3326223))) (node (node (lf 385041) (lf 8855392004271011168284) (lf 1044953873959813188) (lf 385041)) (node (lf 132503030833297) (lf 7822338327135587500096) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832853197) (lf 1103490771363348516) (lf 14832853197) (lf 14832853197)) (node (lf 3359063) (lf 6272640659568023879692) (lf 3359063) (lf 3359063))) (node (node (lf 7822230220957683957892) (lf 9150539916047970631720) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12886466718) (lf 1080980466318360660) (lf 12886466718) (lf 12886466718)) (node (lf 131407143297191) (lf 1103490773510832196) (lf 131407143297191) (lf 131407143297191)) (node (lf 85765799510027) (lf 7010555464011580047382) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 10625756967207516225564) (lf 94564711579692) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1477229060987322376) (lf 1130488177992351752) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 2056437) (lf 675614716265152520) (lf 2056437) (lf 2056437)) (node (lf 105562176667712) (lf 1071947978161569824) (lf 105562176667712) (lf 105562176667712)))) (node (node (node (lf 9463472261) (lf 774704901707366428) (lf 972870983906623530) (lf 9463472261)) (node (lf 94569476931722) (lf 9150666023434607001652) (lf 94569476931722) (lf 94569476931722)) (node (lf 119311307415701) (lf 1130512368188047382) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326241) (lf 8191327221019652587528) (lf 3326241) (lf 3326241))) (node (node (lf 1140957193) (lf 1116978477548781596) (lf 1071984267951456326) (lf 1140957193)) (node (lf 1482805) (lf 1035933474257289280) (lf 1482805) (lf 1482805)) (node (lf 123710025195679) (lf 1130511269750145062) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490145) (lf 882782498147827724) (lf 3490145) (lf 3490145))) (node (node (lf 50031738724379) (lf 1080956277062664232) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953567408) (lf 1117009263874359380) (lf 12953567408) (lf 12953567408)) (node (lf 136355549880488) (lf 1130525565549002822) (lf 136355549880488) (lf 136355549880488)) (node (lf 810742494416699403) (lf 7969885235038023893014) (lf 810742494416699403) (lf 810742494416699403))) (node (node (lf 1351717) (lf 864790088797077556) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 1130512367248523272) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007253) (lf 74772159660040) (lf 2007253) (lf 2007253)) (node (lf 1116998270033264704) (lf 999917870841004064) (lf 1116998270033264704) (lf 1116998270033264704)))) (node (node (node (lf 1368199) (lf 8043591149838238384156) (lf 7969876249829001691198) (lf 1368199)) (node (lf 130304007577765) (lf 116554004594746) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777753) (lf 1130514567479771162) (lf 1777753) (lf 1777753)) (node (lf 3309873) (lf 7453151215494289850380) (lf 3309873) (lf 3309873))) (node (node (lf 1812111379) (lf 810740299017388072) (lf 1812111379) (lf 1812111379)) (node (lf 434217) (lf 105560230625344) (lf 434217) (lf 434217)) (node (lf 123709958095064) (lf 1130512369530224682) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506539) (lf 7969687075554907602964) (lf 3506539) (lf 3506539))) (node (node (lf 15944730714125) (lf 9150395803058917769260) (lf 15944730714125) (lf 15944730714125)) (node (lf 6778626117) (lf 131948912394326) (lf 6778626117) (lf 6778626117)) (node (lf 62129856929839) (lf 134706147213392) (lf 62129856929839) (lf 62129856929839)) (node (lf 864790093561856052) (lf 6272640667264605274138) (lf 864790093561856052) (lf 864790093561856052))) (node (node (lf 810740302977712260) (lf 864790091213045812) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121509793800333) (lf 137998104789004) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941725) (lf 7010510420318724866056) (lf 1941725) (lf 1941725)) (node (lf 123154362794070) (lf 882795692287361060) (lf 123154362794070) (lf 123154362794070))))) (node (node (node (node (lf 548883) (lf 1117015861950873696) (lf 7969849215037097885734) (lf 548883)) (node (lf 26940786647049) (lf 9150539922645040398388) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972619) (lf 1130488178797658132) (lf 14966972619) (lf 14966972619)) (node (lf 3293449) (lf 1044931879700398088) (lf 3293449) (lf 3293449))) (node (node (lf 80999653353768227677749252) (lf 8043645193033766928412) (lf 1071984267414585406) (lf 80999653353768227677749252)) (node (lf 62125695672361) (lf 123152416636986) (lf 62125695672361) (lf 62125695672361)) (node (lf 1558297154224209946) (lf 138003608223776) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391821) (lf 747674506507845644) (lf 3391821) (lf 3391821))) (node (node (lf 14295408787) (lf 7822338313941447966760) (lf 14295408787) (lf 14295408787)) (node (lf 532509) (lf 1008918473428697164) (lf 532509) (lf 532509)) (node (lf 1612349146651181094) (lf 1103512762401538096) (lf 1612349146651181094) (lf 1612349146651181094)) (node (lf 3473785) (lf 738672807629848598) (lf 3473785) (lf 3473785))) (node (node (lf 6375596055) (lf 9150449846254446313516) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177349128326) (lf 9150666047623862812768) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192107241) (lf 8781280757807751200776) (lf 132507192107241) (lf 132507192107241)) (node (lf 123151745236999) (lf 8191327230915257237530) (lf 123151745236999) (lf 123151745236999)))) (node (node (node (lf 1597587) (lf 6641584557038233780252) (lf 1044953871946547238) (lf 1597587)) (node (lf 1044931881915957384) (lf 1008905279691817012) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6107603027) (lf 1130534358286712852) (lf 6107603027) (lf 6107603027)) (node (lf 3162391) (lf 7453376393276635529224) (lf 3162391) (lf 3162391))) (node (node (lf 81605370723245044590002182) (lf 1080949679992782876) (lf 909835981749305414) (lf 81605370723245044590002182)) (node (lf 132504104607889) (lf 9150503900445091135552) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101304989) (lf 137999715794980) (lf 15101304989) (lf 15101304989)) (node (lf 3490135) (lf 7969741114352389636108) (lf 3490135) (lf 3490135))) (node (node (lf 10134659209) (lf 92366090977320) (lf 10134659209) (lf 10134659209)) (node (lf 1564830) (lf 8855419056655101018196) (lf 1564830) (lf 1564830)) (node (lf 8781695141208057757862) (lf 138001863278660) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 1035913685262712860) (lf 7453340372176197894166) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 1335331) (lf 1116987273641639980) (lf 1335331) (lf 1335331)) (node (lf 58829040083011) (lf 1130493675550572552) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056439) (lf 693629111553441800) (lf 2056439) (lf 2056439)) (node (lf 1008911876090232843) (lf 104458973855776) (lf 1008911876090232843) (lf 1008911876090232843)))) (node (node (node (lf 10000375941) (lf 8043555121041219354652) (lf 7231979457584931782704) (lf 10000375941)) (node (lf 1417261) (lf 981890277923356730) (lf 1417261) (lf 1417261)) (node (lf 9002984002601856041108) (lf 1130525562327777302) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3309861) (lf 8781650052977196253192) (lf 3309861) (lf 3309861))) (node (node (lf 2214731785) (lf 8043555127638289121320) (lf 1044957172897398858) (lf 2214731785)) (node (lf 134152566751396) (lf 8265123235300205346880) (lf 134152566751396) (lf 134152566751396)) (node (lf 1008928926708908190) (lf 134701315129382) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424613) (lf 891789697402585100) (lf 3424613) (lf 3424613))) (node (node (lf 85232590831888008332066826) (lf 1116985074618548264) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 1035947767908483158) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098570) (lf 1130534361642156102) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 864785695515344940) (lf 972859988790345750) (lf 864785695515344940) (lf 864785695515344940))) (node (node (lf 55528894341157) (lf 981883680853540916) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 137997836746760) (lf 1679437) (lf 1679437)) (node (lf 25233924184) (lf 6125057697579801018376) (lf 25233924184) (lf 25233924184)) (node (lf 1035940071326973963) (lf 7010510435711887654948) (lf 1035940071326973963) (lf 1035940071326973963)))) (node (node (node (lf 9740061023700435124228) (lf 810733701947621404) (lf 891817185193279550) (lf 9740061023700435124228)) (node (lf 1062946280693907620) (lf 1080980466318344250) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510288983) (lf 138004279803930) (lf 6510288983) (lf 6510288983)) (node (lf 3178809) (lf 1044916486805815308) (lf 3178809) (lf 3178809))) (node (node (lf 10403094675) (lf 981877083783774248) (lf 10403094675) (lf 10403094675)) (node (lf 991273) (lf 8855473088855513284672) (lf 991273) (lf 991273)) (node (lf 6913040483) (lf 1103500667370799146) (lf 6913040483) (lf 6913040483)) (node (lf 3375473) (lf 1044925283435839508) (lf 3375473) (lf 3375473))) (node (node (lf 121506572230797) (lf 94563771826220) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747289283) (lf 1008926170412744794) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449960551) (lf 1103512765085892696) (lf 7449960551) (lf 7449960551)) (node (lf 98961818288139) (lf 7969741122048971030554) (lf 98961818288139) (lf 98961818288139))) (node (node (lf 3154452519) (lf 9150449850652492824628) (lf 3154452519) (lf 3154452519)) (node (lf 1062962225558880396) (lf 1130494775330652172) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 25636487230) (lf 747672310303211528) (lf 25636487230) (lf 25636487230)) (node (lf 7114244107) (lf 1071946878650286116) (lf 7114244107) (lf 7114244107))))) (node (node (node (node (lf 1138821) (lf 131948912345095) (lf 7305793449980110340134) (lf 1138821)) (node (lf 92919941079177) (lf 1035926877187522612) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040845519) (lf 1130496974890811412) (lf 16040845519) (lf 16040845519)) (node (lf 3260685) (lf 855758701360300040) (lf 3260685) (lf 3260685))) (node (node (lf 95118293049477) (lf 864776897476165660) (lf 1044943978355015748) (lf 95118293049477)) (node (lf 91882494582086001678942224) (lf 131948912345146) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610245001371) (lf 1103473179177041956) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178833) (lf 76971182915596) (lf 3178833) (lf 3178833))) (node (node (lf 12147990677) (lf 9150503887250951602216) (lf 12147990677) (lf 12147990677)) (node (lf 1564735) (lf 1080976068271964236) (lf 1564735) (lf 1564735)) (node (lf 135805726957799) (lf 1130512370872401982) (lf 135805726957799) (lf 135805726957799)) (node (lf 3416479) (lf 7305658333195195957270) (lf 3416479) (lf 3416479))) (node (node (lf 14966579355) (lf 918828889097732140) (lf 14966579355) (lf 14966579355)) (node (lf 5973352519) (lf 1117019159479009382) (lf 5973352519) (lf 5973352519)) (node (lf 132507124990184) (lf 6051207670890045292552) (lf 132507124990184) (lf 132507124990184)) (node (lf 7114014727) (lf 127554354970656) (lf 7114014727) (lf 7114014727)))) (node (node (node (lf 872488965) (lf 7822176177757792567324) (lf 7231979454286396899370) (lf 872488965)) (node (lf 58827026571307) (lf 98963160858676) (lf 58827026571307) (lf 58827026571307)) (node (lf 14295916691) (lf 1103473178237517846) (lf 14295916691) (lf 14295916691)) (node (lf 3195163) (lf 1044943974328483848) (lf 3195163) (lf 3195163))) (node (node (lf 1695889) (lf 1008892085149630492) (lf 972886377069412422) (lf 1695889)) (node (lf 1080969475564863632) (lf 954868680830386240) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8265136760400524181660) (lf 138004279885860) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3473755) (lf 7305676342096147333132) (lf 3473755) (lf 3473755))) (node (node (lf 10067542152) (lf 981877084455125032) (lf 10067542152) (lf 10067542152)) (node (lf 4362592305) (lf 8855446078252865290324) (lf 4362592305) (lf 4362592305)) (node (lf 136905372803303) (lf 138004280148036) (lf 136905372803303) (lf 136905372803303)) (node (lf 864783491727163403) (lf 1044939577221431318) (lf 864783491727163403) (lf 864783491727163403))) (node (node (lf 6644129827) (lf 1008900881242652716) (lf 6644129827) (lf 6644129827)) (node (lf 99739700883462732043010058) (lf 1130496974085505032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 7305604282303086018568) (lf 2056419) (lf 2056419)) (node (lf 105562176831552) (lf 891820483057057824) (lf 105562176831552) (lf 105562176831552)))) (node (node (node (lf 13221666949) (lf 774704904928591900) (lf 882802289357127728) (lf 13221666949)) (node (lf 3020251173) (lf 105560230330426) (lf 3020251173) (lf 3020251173)) (node (lf 52232775721031) (lf 137999044313114) (lf 52232775721031) (lf 52232775721031)) (node (lf 3309863) (lf 666609712812425228) (lf 3309863) (lf 3309863))) (node (node (lf 5436088337) (lf 7084360464600666636328) (lf 127558247759952) (lf 5436088337)) (node (lf 516147) (lf 8855419045659984740416) (lf 516147) (lf 516147)) (node (lf 53332690018385) (lf 138004279902246) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408231) (lf 8191264172823892541452) (lf 3408231) (lf 3408231))) (node (node (lf 8043492070650799079562) (lf 7822230229749414133804) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 123152013983830) (lf 13624729795) (lf 13624729795)) (node (lf 16175177933) (lf 1130525565817438282) (lf 16175177933) (lf 16175177933)) (node (lf 94564711235595) (lf 1044953870872805398) (lf 94564711235595) (lf 94564711235595))) (node (node (lf 99517145063587) (lf 98963160514612) (lf 99517145063587) (lf 99517145063587)) (node (lf 44535388872717) (lf 134705744773128) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905708437720) (lf 7305649318299359805448) (lf 136905708437720) (lf 136905708437720)) (node (lf 116557292945492) (lf 747687703466000420) (lf 116557292945492) (lf 116557292945492)))) (node (node (node (lf 756683911430455428) (lf 918820090991296540) (lf 8781541996272953114686) (lf 756683911430455428)) (node (lf 3288719403) (lf 6711590970) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769429) (lf 138000118136864) (lf 66526963769429) (lf 66526963769429)) (node (lf 3359035) (lf 6272568601973985820684) (lf 3359035) (lf 3359035))) (node (node (lf 12013723795) (lf 1080956277062320168) (lf 12013723795) (lf 12013723795)) (node (lf 8120705065) (lf 9150666030031676768320) (lf 8120705065) (lf 8120705065)) (node (lf 7181492323) (lf 1130534359763107882) (lf 7181492323) (lf 7181492323)) (node (lf 3482023) (lf 972858889278717972) (lf 3482023) (lf 3482023))) (node (node (lf 120956816408716) (lf 1035922479140782124) (lf 120956816408716) (lf 120956816408716)) (node (lf 112163408068740) (lf 1035947768177016922) (lf 112163408068740) (lf 112163408068740)) (node (lf 7449927727) (lf 134706148212846) (lf 7449927727) (lf 7449927727)) (node (lf 1035926877187244043) (lf 792718202181648410) (lf 1035926877187244043) (lf 1035926877187244043))) (node (node (lf 92370185240710) (lf 918833286741590068) (lf 92370185240710) (lf 92370185240710)) (node (lf 1695823) (lf 1103489670241091596) (lf 1695823) (lf 1695823)) (node (lf 3219847) (lf 8781397851398063046664) (lf 3219847) (lf 3219847)) (node (lf 1008926172627337306) (lf 1044928583178731558) (lf 1008926172627337306) (lf 1008926172627337306))))) (node (node (node (node (lf 1138823) (lf 1080990363466727526) (lf 891803991053746214) (lf 1138823)) (node (lf 128104447402121) (lf 8265123228703135580212) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223437) (lf 1130512368053829652) (lf 6510223437) (lf 6510223437)) (node (lf 3211535) (lf 8781505937789120135176) (lf 3211535) (lf 3211535))) (node (node (lf 7526974222789667537028) (lf 918820093004709916) (lf 972885277557784644) (lf 7526974222789667537028)) (node (lf 97318390276241) (lf 1117019159478976570) (lf 97318390276241) (lf 97318390276241)) (node (lf 9224362949183415074970) (lf 1130500274499485732) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391829) (lf 7231862344203410636812) (lf 3391829) (lf 3391829))) (node (node (lf 14295670933) (lf 954855486690852904) (lf 14295670933) (lf 14295670933)) (node (lf 532543) (lf 981901273039814740) (lf 532543) (lf 532543)) (node (lf 128108608413863) (lf 1130522266477199422) (lf 128108608413863) (lf 128108608413863)) (node (lf 3441023) (lf 8191102048734865047574) (lf 3441023) (lf 3441023))) (node (node (lf 999903581552459926) (lf 8855392013067104190508) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5436383241) (lf 1130480481410842632) (lf 5436383241) (lf 5436383241)) (node (lf 811091) (lf 7010438362724686807048) (lf 811091) (lf 811091)) (node (lf 136348502523962) (lf 909818389160312864) (lf 136348502523962) (lf 136348502523962)))) (node (node (node (lf 1409392645) (lf 756690506016423964) (lf 1044939578563608618) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 8855473082258443518004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1531272257522516036) (lf 1103486372377247766) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211553) (lf 972852292208951304) (lf 3211553) (lf 3211553))) (node (node (lf 1695879) (lf 1080949679992897564) (lf 1044953874094030918) (lf 1695879)) (node (lf 483379) (lf 9150539929242110165056) (lf 483379) (lf 483379)) (node (lf 6510338135) (lf 1130500274633703462) (lf 6510338135) (lf 6510338135)) (node (lf 3375457) (lf 7231979437793722482700) (lf 3375457) (lf 3375457))) (node (node (lf 14496727176) (lf 1008898682219397160) (lf 14496727176) (lf 14496727176)) (node (lf 4362477601) (lf 1117009263874310228) (lf 4362477601) (lf 4362477601)) (node (lf 136355549880550) (lf 1130514570432561222) (lf 136355549880550) (lf 136355549880550)) (node (lf 92368037298216) (lf 882787995705966614) (lf 92368037298216) (lf 92368037298216))) (node (node (lf 12013854883) (lf 1116987273641754668) (lf 12013854883) (lf 12013854883)) (node (lf 113813212455107) (lf 1130507969201946632) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859763) (lf 8781343808202534502408) (lf 1859763) (lf 1859763)) (node (lf 1080969472745799744) (lf 127556636950560) (lf 1080969472745799744) (lf 1080969472745799744)))) (node (node (node (lf 319495) (lf 7084360458003596869660) (lf 1044953872617635888) (lf 319495)) (node (lf 97318390292645) (lf 981896874993221690) (lf 97318390292645) (lf 97318390292645)) (node (lf 12617996333166656897046) (lf 1130500273828397082) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3178801) (lf 6493920523659648335884) (lf 3178801) (lf 3178801))) (node (node (lf 11879456905) (lf 8043591156435308150824) (lf 11879456905) (lf 11879456905)) (node (lf 319511) (lf 1008911876761583680) (lf 319511) (lf 319511)) (node (lf 1585320401457315920) (lf 1130507971483648042) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3539303) (lf 127552744718348) (lf 3539303) (lf 3539303))) (node (node (lf 1286173) (lf 810742497637990444) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 1117015860944044118) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1957999) (lf 138003205521488) (lf 1957999) (lf 1957999)) (node (lf 94567328989228) (lf 855768595756744730) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 99517413499013) (lf 7822284277342989189172) (lf 99517413499013) (lf 99517413499013)) (node (lf 1495237412451287052) (lf 1103463281961631756) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056429) (lf 1044925282630533128) (lf 2056429) (lf 2056429)) (node (lf 1035944469373550603) (lf 8781397866791225835556) (lf 1035944469373550603) (lf 1035944469373550603)))) (node (node (node (lf 352267) (lf 1008892084880883740) (lf 972881979022901310) (lf 352267)) (node (lf 3154468903) (lf 1008926169741606970) (lf 3154468903) (lf 3154468903)) (node (lf 15101272277) (lf 138001863180320) (lf 15101272277) (lf 15101272277)) (node (lf 3260743) (lf 1044917586317459468) (lf 3260743) (lf 3260743))) (node (node (lf 7748434236364146507923) (lf 864783493203755048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 1008918473160179788) (lf 34638576050203) (lf 34638576050203)) (node (lf 195719848542244) (lf 1130512369932877872) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424627) (lf 8191048005539336503318) (lf 3424627) (lf 3424627))) (node (node (lf 2214846491) (lf 7527136367765052981292) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 9150666044325327929434) (lf 1630279) (lf 1630279)) (node (lf 16108085454) (lf 630578716770140168) (lf 16108085454) (lf 16108085454)) (node (lf 1116991672963498036) (lf 8191210137324945391642) (lf 1116991672963498036) (lf 1116991672963498036))) (node (node (lf 1384489) (lf 9150503893848021368884) (lf 1384489) (lf 1384489)) (node (lf 7449747535) (lf 134699570298892) (lf 7449747535) (lf 7449747535)) (node (lf 3318163) (lf 765686708812726280) (lf 3318163) (lf 3318163)) (node (lf 119853881704455) (lf 7453277330577507614758) (lf 119853881704455) (lf 119853881704455)))))))
set_option maxRecDepth 524288 in
private def p32245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9328efc1b503e5477606b8c7aa3b70d348ecc45b0705475e8a791d5805a09328e9c5dd080a1024680911d19fd47462a5834d09120ef28bcc08522f1473e88e8d46a39b038c074875318b9472e632911d18cd472602590f8a37303641ff91b8a36f46dc05751c7811e0a54330c6130e2a19828e2c7050c61470e579856f15dd470606a833f22ed46fe19f8c8ea37b24242b1890aa37718c43828620a37302bc2c391b78c4a0a642ffc5ff0ccd46d62a58c48a36701f403f8c5ca3631c4c3174c138106057c0b0809d009e304a3aac05d0ea945c602e803b019e329603780af22e2181a345c6e90c7517ce6528baf072a32a211bc349065107ae2ef81eb046e020c2f991a90d1609bc49dc1bd04991a2e8d48067046e020c0f585dd062e0a2c3458329065e0a7415280c1033a06540fb8d7518e200c41e68d5b091224ec8d7c6f50bdd46b62838382a3570cc40d1468b8be646a40338cb9046e1a2c0ff8211232a2f728d4ccdb065e066416f8c548bf70a7403b45f3846e07ac127826304ca33dc688807f04ee17ec0be819d033235d462a8c9522ca017406a85f319b6081c8bb918186620ca22f9c5fb02fa08dc0f5826319ee01fc1328d1104ee06746ba91650332315402e8c9501aa02bc30e85f30cbe02f412781b923020a548d2c1ff03ed460664a823703d609948c0462b8c561942617c12f185d467601c806ea2ff1c4c32845fb846e07ac1329156846f08dc2fbc0b9065d08de60581eb234a3254064807b0bbe17dc67b8273046e0cbc05e819d033206546ba8c5518e2058c02e916522fe17ec057827f19b608540fb42378bbe07ac2fb827319ee302c64a80c922fe01ec3458023005a06e43a98cdb18e2017c13f8163233a302c0f58c95005a1d4c63881630bee33dc2ef82730372336c13f805f006203248bf807b0bba03040ce8199079a35d462a8d5b22ca03a42448236a34f1c5431b45f7981607ac8d28c95019245fc03d824f0bba097c1268cb9005a00c4020875318e2058c04786110be618d42fb832b018206740cc83cd1aea31546ad80e90912053a2fbc753197207ac12783311816010464a80c922fe01ec6388163011e184c2fb863f034546962ef827104ea45ae043916aa34709d48b5c1bb04991a2e0f580b506560a8c1a445fd8bba44741f18d4f1a760e446b44237829e02bc31b82358e2a187a003c14f0c6e18ec2fb85fd0c3e1a2c0578007076d07ae0f5919119ee32548bf832f016a06740cc81951aea31546389165134a45ac074805d00fe17742fd80af046a08dc0a68a850c6a12f42f991a18c7a06922fdc0e900ba17ea8cfc07f04ee0cfc06a919aa33b0cac061833107ee466e0d180af233345c431e5197825e05d28cac04700ed45b62ee9169810a05624d2d16902c6020c605475581d202bc2fdc61d0c3e18842f985f70bf618f431b8631034a053c25d812a8ea706548a7462b8e26181a082c1a3020a18fc38a862a83d7269419785dd0eaa1d4c0f5919119ee02d40ce8199032a35d462a8c7101d245b46ad911d1a9e116c4d151938e361bea8c8c0870491463e2ee84d2a21b022488649a5865e17840ce8d75098612f427489a4a31b1c74371c7170dc5462e06b81a2a313066419751878cae461605785ff0c49460e0cc832aa3030cfc68851798bba45e20f5d17f1929078e0f1801b03d545fe0be85dd02fe06046388c5522fb02148bc517b89a635d28bcc0f502b945de14a9175815e45ce32f91718e2618728b7c5dd01b20a5432f85f30c3a02bc1fc83fb22c545b66388c9522d2459403e85dd091226d44b8823d029e18dc2fb861f015e45ae06b8d68a2d3057c0b08163185e302c8b3c04f013945962ee84070806458e6a7911d1ab5458605e832ea2bf02d4197515d80ce456e0dc81f6a2b3018c8ac46f58e42162c301c6030de9456603b80b501be455e1a4832aa2ab17bc878d0f10b9d454e06d8076a2a3037c15a514f8bba4536042815ca297104c269466d88f6109489246058c0a19b20e0c1bf0382170a8a4c4812265451e1558348a28b0ad41a45143870211728a0c19d0655174e2e285d2a27f0c3c429513d89be44ee34f87170d8144e608c8174a26f0ba44af5135885a1102899c5c50bad1bfe37f85a28d431c34350513185a201540f2512f8b8a14dc2e585d4a25b1a74358c71b0d61174e29b85d2a2571174894c69d0d4f1c6c3535127855e030a38cc5ed0b121c6438d86eea24b173c891c4df0e171c2c38686c2a24311ac88fc42d087d091e04381bb048d0f161ab83c4a23b022420683570799446e2e482cea2331944389865ea22f0e5c71b511580d20e1a889c6e90c65444605d80bf0065443e034840d070d443620783cca217105c0615109895a0fc2883c5cb0bb144161fc842aa20700bc1a98355024e0b342e15101895a0fd287fc55b0bd1176e2e285daa1fb151c2a185cb0bad43ee03180df044201da87cc063044a01da1e2c089081a0f12266cbcb09122f52264c4cd0182132287bc4b50bd143d638486cd8e2e1b32879c4ad0bd143c638388998e361c622b3c56706060c3c443456791320c2452c4435886a10dc01945658aca159c05750efa11a41cc2859010a1db06f40fe50eb897643a6218848aa1cf11cc23d8ac2a1cb0bb417788ff08e2240a871cacd08de2b8a870c421084a2c4286fc3810749) (ReplayFast.packedGroup 6 0x1e0a1d7d17918660654620833b032e313c317817d015e1874389865f0536161492e41eda2f2175c5f18037032e313c317819518820a1461980cf02fa016c94c80af0c3e1c542fa861d0e2618f4303861102820b3c05a80b90bba01bc0ff81ed075e056c0af81a3011e0cc412782b0875f45e461980c10172177401780e301de0f340098c0d18920ebc0b480908baf45e40cb8c4f0c5e065462082851866033c0be805b253202bc30e87130c7a181c91c8c0d007201bc0ff8205186a175c900529980fe01ec61d9297a5122f8a317c5dd0806101c624911d188d02a60ca80b900b61774170923b18fa033c03786070c121c4c38a861d0c5e184c94980a904f209fc67c8cdf24924a24126824f17ea00b4047815f02b54a4e0ca8c7d019e065c690817d00b617749498c1901ca04ac22d8d17223a34640409295880602ba949c19518fa033c0cb8d2102fa016c91c8bf500f602bc948c40307fa101c9088d18a35733e41708c3c8baf057c8bc817d186a30cc8d585d6a51f0c7c52b4235802602bc11a85f4a2d7164c2bd4c9f993e45ac66e528da51a31c293cc1bb24f14a3617f8cf6a51706ec13852898106098412452878b2615fa942d1f7015d4a0e38a92818c3e02ba93fc0cf18e949f666e82ff19f149ee043893aa4f3021c12f824aa4ef48940d1527585fe0532939c0b5056149c69118614a4df0bfc11f448d886212ec246526d832a0caa935c30313ad056604285e10bba0ac405a80dd02b2453c077817a8f7702142f085dd0032015402887baa4d31ba432e5267873231a230dc69b0cf2186a932c0dd04ca0ac2900c08301ba09949005263a1e217c2300c6010d3549862d385bb05a149768bc80c1032e15fc627925b8bd63152927cc6907323192512c019008e1eee0bd815a859f0b3c18f92510ca70c5c1a245d78bc202d492d82b0859f493c167832918c21eec2d385dd0b76175c51282d0859f0b3c329834503fe45841978195033230c416f915b18b5496e132817a859f169c2dd82cf0bad2896086811702b5175e32985a70bba16bc17782e7144a29142eb8483143228bc21884c3249a4956246871d0d671c5c359524f85d6194a4dac625015d1d7e63091791881194e32988f50ebe0c5c18d89b48ebf194c3af871d0e2e1acc2ee8653127224bc21884c30919490635786c90e451a7e38b869e8ebf177449c875f0be126d61a289088ebf130c49746538bba49044d589b50ebe493c8bc925519f2310402e8c7d0302496c06081971a42194c66f824d127600c466183cd04f2346404084032381194e06a807f04ee4974692857f0b06161428391750ca6101c66185271a2d4976205925ca4b745e492a8c4118fa060402e8cf90ebe17740ae802d005e093466f925b1a4a49741fb840524bf0f3468c525d84ee01fc8e0525b98fa31042f09259082e105468e8d2109d2345c26d845b16b549662ef857f0b0614e42ce5257849a337a92ac31f06864942929c9790636262a928c32114ad493e4d589b50686493a3afc5df010e020c138875ea49f26ac62f89b518c249444da832118c126d64d5924f2466317a4d5d24124a6491c92092530bba0ca4197829d033a26d463684c31355494e92a8c610642494a92ad17924a60c8462082df1986087469152538b4e16ec4bc829d14ae0ca49299179063e310416f82e51986275c10a82cea4a70c7c6305241a482491c9209253060e49548c49242a4ab169c2dd821518b20b3c92a89d6a48730c416f8c5aa4830c1c92b8c610b4e16ec18f8a5724823164167924313ad495e2d385bb0b5e45e41a28a57063e310417282ed05be275c5518cc3059e08642ea5253860e08dc9295255839e2a52929c34314ae0c7c67c833f18f9494619b8a56a49f06548ab524d897e17c2925cd19080a3492924c0850491491e0ca832ea48b06bc1255243839e0d145735241862e0d0c10a923f85b6316a91ec25118b145e60c99178a47302142ee9238a47702142ee803700722fd460c923981de05ac0ad523798ba152c6335235899a2e9a919c28b046d48c61cc8ceca43f101c201921ea45f036c8f9516781de1d4a608c0b50172459a607cc11181e2f840b08be4981f05a40b18c0e9823304462b816717cd48b62bd85830b0a0fdc8db522b881210141ff806324222ff40239152a4531774674911d19cd489e1008209175d489632092238e0a182a8ebc5dd179644745e3519d80be08248ce407980f201f403f8c5b197606548eb5215a42a01742ee812b06520cc40d584d5099212fc66952218bba1014204921f999a4474665521581c603a490a521d8cbe0a6a90dc0d9015d48662b1829a8cef1c6c33b521786a20fd290ac75318b5484e060832ea423177488e8d42a41f03540688baa95db2bb42b491c2a41b1c543095175a2ea0a5a905c0d518e9482644c86caa40f350c8c78d60a40b13fc8c9c5a323261b2a901c2fd15094806028809ca3ff465c8f9465380fe017c0da91df0482194c8fec7150cb147ee02f91dea31f104c8c751f982fe058c057809123ef18743898610a3eb032c12e8296a3e7020c023809ca3e3158c54d51ef8bba2de454e81471185465e2f09196a3db1784023804902f133c66768397026633c28f5c405081234fa300c0af0c02189a8f4c621015d479e382867ca3cb017c0308ccaa3c7103c26951e1835e)) (q (ReplayFast.packedGroup 6 0x5f402d807d015e18743898607258649fc63a92b103d949fe205929702fa016c03e80af2586187438986110c5e06642f5807d0172337c1249289049e49fc5fa52c98bd6337a63fc39518fd4b0e31785dd03324b0c88e85eb258f3474962c3991a2d4b0e2ee85eb25863462960c54b15094a5e067865181a63222317c57100f202a40be80b900b630c461c8c4f00fa194431792c11876093401881bb186a08149628c55050e4b1c8c380d1018e4a5c61e52c7818202f4283850b0712311a962c079015230c42b88c4f017203042ee92c11876093401883cd1892122461c81bb186a0814124862f0ca201f40be805b0bc2160c2bf8507258e461c13c8c3d054230cc62684e909b624d28c3d18703e54b0603c8571189e18bc61c8651015230c403e817d0182016c13f92c118aa160c28392c503e6195c35e8625015e4b1e0698c4ca58b082461e861918a54b0603c8571189e02a461885dd25823124961c4892407152c90152c1818202e42ee911d079a311c621c351072a310a943c20b03e515c603c819b187215c40f88079033630e42b88209187a314c30c80a9186206746208205186a49e461d82ff0ca201f41428c33019e05f402d928718aa17742db85af048a2a6c32c85350e2a447430f8c49080a02ba943c19b00f230e42b88209187a314c30c8c55040a30d493c8c3b0bba152c624911d189a0e64623461981824a1a2b8c079033606746208c33067201e40cd8c390ca202a4618807d033a31041428c33019e05f4060805b0bba18640f985070ae2160c61e8c550a16311c88e8c49080a02bc30e861f0e261c543088659258230ec17f854b048915c632880a9186201f461980cf188205f402d828b068e494488c8c550ae22bb2328c0b9035e06d41268c3a8c33016c03c819b033a31040548c31187230cc067807d050a05f406086570ca21af438986250cbe18648d58347053649442c285650afe315230cc19b00f230cc06780a9186201f461c819d18820a140be805b0cae1af431280af0caa1c1432d8619018217742db85af258230ec0da82ff048a15cc62a85830afe164c2988c4d223a0fe462452c18152066c618807d1866033c05c82492512093c93f8be2a57f17742028409075d4af62a58cde95db0a1c02d80d1015e187431087130e0a197c32a829b03e616142b0850715d9446613c80c10b0615fc283858503e6446414d52bb849a31da95cc19d18f901e616f80788dfb1c5c37e85a2a56f06d417f92b3849e08fa03cc07918e94a7e2ee8321149d48562618a4c982b17ac6614079815205f406080b900b617842ee80cf253e067416f8c5b00f2334c90f92b306524ad466d8c15053a485465d824d251249e40188bef02ee32641e6816304223334244883aa42b01e414180af0c3a188438987050c7a18c490a4c15a43e05f405c824919760a0c3aa815f02c2058c60a8c1117dd4ad6060857f0b26335a959c237253d4ac602d8205255f00ec037529f85be4a7a956d2230cc54aae074807d254a053292bc0b9035e06d492b52a99a3a030405e8399073e345c68992a7869e0e1a952c5dd0c6e1c5431f92a3834a1354264529f85ba330a949c03b042201ba93fc03702c6023a91cccf724f232e290bc5e100fe020463b922908b613a467684db0fd134ce140827719f1331e6ab911d079a351c1a883951a6502a690b8197032a02a416e8d208c67030420084051a8e35d4309c5270b050c762a58d56815302a40ca817d018202e402d85dd0c6649fc6618c75243e48e46638cbb24920934127802d006206ec0ad83cd1932057c6668081063a1c54309808f17de4a2465f833b04f6083c8bb431d8c3e18fc057831d0345331e054921f242e0654661927f02820b3c0be80c100b601fc14080af0c421c1433e8cc7199a152c66d85830a0e476c665851919ad48e601b803917de48e460a4cc78152030405c85dd223a0f346658351072a331a90fc5dd243d18ce060863324b7102c2039165235b496c2c14633a4f6485c0ca91ad0cfa19fc38286e90c4218cc94f8cdf25260a0c69291e11a454a861448cf6a53f0b7490b529b86760a6a92ec2dd1a3146b690b819500b6497416e91ac8be7030405c806b0bba32ac88e83cd06a217ca8d6c0c1017a02e42ee8d19223a0f3468b80310696116c8d681fca4bb49ec90b8141059e065492e854b25330b7466f525da42e065402d925d25324a6c28391db253a149c16e8d16a53b0b74692529b818202f40fe8583037232e294cc08124f6485c0ca817d01824a6c2c1808124f6016c28391db0a4e345c641929919cd4a6e6928c9519ee4a661409170a4bb02f402d81ff03f6141c8ed925b1a9e147c6bc525b8a4e47846a55217a2f2065c6278195188202a461c925b18a64786060851b0b0547668f08cf2a333102c8b24c0d9926164c64a43af990a447464141ef8bd633da0f6cc7724f231ca054c141059e065c0ca817d018202e402d85dd03da0b840548c7d1a4207fc104820503de07c40678cf91942348c93c8cdf00fe0ebc1988c0d0afe3494205854b015e3464310911d079a1c1468b834b0cfa4762606c5931a4a347420584db0baf02bc8cc81aa875f49e466f80c1016a02e42f085dd0bbe0ae493285931a4a152c68c83c9242e0f320f6c19522f2016c6198c41019e0a140f683472356082419d83af0642) (ReplayFast.packedGroup 6 0x152c2f951e1a3c233da90fcd0d0152030405c85dd24be4b2c1e64d5f815201e493d91b322e605f402d8d0d237a02bc30e87130c7a4abc6af8cf7243e31da6afd2af015201e493d91b322e605f402d8d0d237a02bc30f87150c6e0bfc0a680e907360e646af8c4d0262039c61252b398ee058460b52af82ca0e6464452a183664aca93fc05b0255497e03c927b0152496e167923718e1495e2a583bca4a717ac6ad521fa3c247ae054807924f631740be819b18764aac18c81a2a3c317ac67951bd85024a82671c39519c545ce686840907f635a2686c07923c2331e1cc8d648c5f4ae464741ed83da18bc11b8cf899270a0417f800f0022054c1da82448c5f07b468681ed00f2478468885eb1a12066c16e8c3c8acb17ac68441ed8aca01e48f081ed192515960f6823718fa18bc03c927b046e07b40548c9518ae31dc1a382ff14ae152c2b24c7f84a20a52317c1ed046e0cdc63e4565818202e42ee8c85223a0f34641835118fd0a3e88e8d56848301e493d8cdf015246cc06080b900b6177401d81b3002609041a5854b24bd07b619f81ed00f203042bf8237068e18bc147927b0ae202a48d9817d00b61594109916f1ad11596054807924f646cc0be805b0ad6084c8bb428f818215fc03c927b05220a3c2b28d2519be46f41288d23043232822b2c29124a20a3c14880c10afe01e493d856511da158c67b8251197208646bc4565851e0a44060857f015201e493d91b302fa016c946823b0aca46f430e8cf504321c4c64d8607255d18be03c81ed046e0d1c93d862f067e2964579823b0642337a317c07924f603040f6857f046e15c41a380a902fa016c19f91b3236e29645798573251a34920f6c07924f602f42ef81ed198e08dc2cc83470ae218bc8b9826ea3b347ac6a784011ab5304e690819b188118be2c280a900f249ec8d9817d00b6182c3178c1323b20954954833b0ca2494c8db857318e14766054819b00f249ec0be8c5d19be30ec0b183212555182e02d803b041e01bc30587050cc60a5c94d825119bd304e03c927b015205f405a862f0336476461a8ca118b22fac6098c9b05fe4aaa8ecc079017a45ce0dc821903ed18be65982190c5d44c630e80ae998f177c03c91e10b39194619d82ff12d107b603c80c124b61614054807924f646cc0be805b046e15c410981ec8c5f169c2dd81b92262078a2b8cd3304f6337a1d7c0af22ea1874389865f2536337c1288ca083db02bc30e87130cbe0cfc14d4079815205f406080b900b617842b8862f033207b42bf8585198e01e462d8c751986334c90f807d019e0ebc1a38cbf067646dc1278249197613a466882ff09b629421d7c079256a07b203cccc7018207b42c185070ae202a405c805b00f20ebc6368c8f00fa033c8ec917324ae342419d9119035e06d432852578182160c2ee85b70b5e18642988d61223a0fe46ab51d9875e07b42b882091a12472e30c8d72a2e705f405786210e0a195405c918723be4762328c24d19e50ebe66380c103da160c28380a902fa02e402d85dd25860ebc62b80cf0ca245cc1268031035e0f348c3808118cd45ce8d98c5d036a461a328c5dd0806101c8e543afa586331c06081ed0b06141c0be805b0bba01f48b992570ca2461c2018407075d495e05c81af036a4aea8b9c0cf00fa4b0c03c8cc7018207b42c1850702fa016c8b981b1230e0ff496986191ac945ce067807d258601e466380c103da15fc2c2857102fa016c92b92d324fe02bc19d917305354b4e06085830172100c20392d1067644640d781b5049a48a2968cd0d0a3233fa961c0790412081493fc0a903da4b3c2af80c10afe49fc96152cf98be4b3630c8c6ea587303463d527f818207b42c1857124ae343428c8cff0732341292bc0c10b0617842ee85b70b5e18642988cb709d2359488e927909b6356467a8489239f0bfc53f4079998e03040f685830a0e18bc0cc857100f205f402d875f18fa495c690807d019e4a448c38209239d331e0f6862f0332331c1428279239f33e48b2c6191a45331e0f6862f0332330c13d92b5197d30560b184db107907b6317819903da2bb657682870512330a576ccdb050a34920f6d2970c5e06642b880a902fa02e402d81ed19b631c464a8d251aea459403e80af0c3a1c4c3038aed19ee09340dd92b119712bb60548c7100fa05f402d9165015e187c38a86590c6e030405a80b90bba0bfc0da823f049e26940a884891ab644741e68d4f06a20e5469d41eda52e18bc0cc8571015217740f68cd31a4231b45768cf305fe30542028409193f473c6ab4c1595da33cc0da80a918da01f40be80c10172016c2ee80af0c3e1c5432c82450a96331a576c0a918da01f40be80c1017a02e402d85dd049a00c40d781bb079a32cc6ab8205080a461c283850b0712351a0f6d2970c5e06640f68aed24fe305496692c30412081464f52cd833217ac92b52c3881605f402d807d015e1874389865f0332461c2f580b919be33e4124824f0ad20a5a93fc62f033202a42f58c6095db18bc0cc81ed068e102c054817d00fe4b0c62d8c6118ae317c0da820906762bb20f6c40b252e02a406080b90bba07b41678c5b24fe48dc88e83cd18ca4b2e1a8839518c549fe054817d018202f405c805b049a4a2493c8031035e2f9462c807b040a461c283850b071231920f6c40b252e))) (q (q (ReplayFast.packedGroup 6 0x3040a1916303d60a0c63b81ed245218cc05680a9236602d405c805b02be4acc0b18bf12402013c64d809f007608441e7806f0c0e1c4c343857507750c76317807903da050c31980ad015249ec8d9817d00b61774057861f0e2a18dc344831d033207ac8b8814f001e03a46238c3b223a495c62451718bba49d488e81ed243e02a403c927b236605f402d80af0c3e1c5434480ad22e2321493f9256a2e3177488e815f015201e493d91b302fa016c057861f0e2a1a2430e87130c0e02b40f68163252649fc92b8bfd240245c4655527f818202f41c3527582be050c0f680a900f249ec8d9817d1906311c0b18bfb240245c4654521f82be02a403c927b236605f463b8c3b02c62fc4900917119350c7630f87150d12196431b91b302fa177418e8151029e003c8e882ff1a2e349488e92571a310c760be80b5017217740af91d123d60c7468b8c7d223a05840b18d1918322fd42a5804f07760f3c04f431d8bba0bfc3aa8a85223a17ac18e51eb992a34944d282ff049e054c006823ea3a3478466f46278c4e02ba8dac5eb1aad45ce17f854b062a090a6afcc4f091231222fccd750912310a0a5cd4f0bd6351a056c14300f205f406085dd029606740cd80ad22c6357c8b98165223a184c92582ff235a4aac2fc51ad98aa10146244165833606740a180a900f249ec8d9817d19064a940b25173a4f6339c3098ce2a2c7458c14082831a2e184c6925163a4f6337c67386132379357e056814b033606740a180a900f249ec8d9817d0182016c2ee80af0c3e1c5431b865902ca44743098c111abe053400680e9048a46d462a4d5f829602b4608861d0e2618f40ce817d0bba0bfc9518c7c98231874389863d033a01e493d8cdf23d631da0b2cc4719ce345c0749274815b059431780ad0bf34afc64a40ad80f249ec0a18ce3015a05140a3815f03da02a48d980c1017a016c0b081631abe0ffc202921118422ff469f9201182232ac127803b036608fc32d87050bf2004c1c3c34b070d357e62183f91ad1343638285f899c748a42028cf682cb052c0ce807924f618bc0b28c29a37a4b4a0b2c14b033a066c317814702be050c0f680a900f249ec8d9817d016a02e402d85dd015e187c38a86370cb21a242f98755223a059464a92b9190a324c2a583b904860f3c046824f01462f9a3aac15f190605840b18c1f17f6480460892a1195117ce03c927b253230ea0a5c143015201e493d91b302fa016c0a5863319c6067c31781eb050602bc30e87130c7a17cc3aa9181191d1d562f9807924f6050c0a580a919c6067c31781eb050618cc8d9817d0bba1224614911d190a1d546244c29828602a403c927b236605f46418755188d17ce054807924f646cc0a1863302fa016c0a58ce3033e18bc0f58283015e187c38a86590bba057c0a385f31852351a2f9c14702be02a403c927b236607b40a1863302fa016c0a58ce3033e18bc0f58283015e188438286310c3e1c5432c85dd0912343488e8c8502c2058c6108bfd240217cc6084d0d828a05f462384c324fd338e03c81430c6649ec0a580a9236605f402d85dd0332090417f8281015e343430f87150c6e1964317814d001a09146718d471aea447418e4ce38286338a319c0c10bba344c8cc8d470c660a3a689c6131a8e0ff46a14d0d82be01e493d814302960664120828105fe02a48d9817d00b61774057861f0e2a19643178d0d1a8e35d4614cc8f223a05840b18d57185230142a58c11049e090a686c24119c712242f58c438bba458a317c14300f203048d642418bba345c690911d091234620a5d229091233ca0a1d21f1abe343403c927b0bba050c0a58a850482067466f8d251a26152c68c4241829647448b98d0d015201e493d91b302fa016c95d80af25ae4b0c07483991899052e0a191d11abe05f40a58241033a4ae49558c40848347448b98d0d015201e493d91b302fa016c1208ce3015d09060a5862f01d2310a0a5d1d11a1a0514120819d19c64ad20a1c14323a2357c8b98d0d015201e493d91b302fa016c0a592d7015e4b5495dc5dd033e4aec0f552d7a3a2357c054807924f646cc0be861d0c3e1c4c38a863d0c6e053c0748c411866067462781a509b631320a5c14323a2357c8b98d0d015201e493d91b302fa016c0a5862f015e338c96ac19d25a7337c1418d2499c701e493d80a9018202e42ee819f03d60a0c679848919d20f341a88ce28c5f357c0be85dd0c3a1c4c31e862f25464ae2317c6210e0a18c430e87130c7a47446af80a902fa067c3179181a302068a621d1d1018202e42ee8c4f0912312462183cca3a3357c8b98d0d015201e493d91b302fa016c09481991826337c6928283015e187c38a86891a26474468c4d139abe030405c85dd079a0e541a88d128287051c0a192c384820674686824103d6066403c927b0bba4ad495dc283187633cc22d857516a14ad6120819903da01e40af8d5f22e602a493d91b302fa016c057861d0c421c4c38286070c6218bc0b1929324fe116c6029201196645c61089170a527016c5f19201252630d2317c17d00b618bc61992af88b604aa120c15f1abe45cc68681ed015201e493d91b302fa016c66f8d2518fa0a0c0b08163015e30645fa861f2402304438a8ca1049e17d432c82409abf357c90f45f3849e02a403c927b236608fc12181b31972) (ReplayFast.packedGroup 6 0x15fc92fc5931ac91e4620984171a9d05960a2828100fa062402d80af0c3e1c5431b86590f220594121c2ff0502062403e854b048a090c0068315029948c62c1851b0b39452e2bf85831953164c2984791863a0e6403c85dd09a60ebe20b8d68828b0c740a285dd075b01e48f14145863a01e48f5925f063a01e42ee814524f649d493d9230828b1e441448189063a49fc0a283ad075d32668a58d3e875f0c740c4807d075e2fae03c85dd2296332a1d7c28900b602bc04380790bba0924126824f035e06ec8a5861d0e26197c324828919fe32a4104803b03a20c2c14a43ad8512062403e805b015e0eb465f80870c3a1c4c303805b049a06ec64c803b041e01ba1d6c08700b6142c1cc824d1a0a06bc1d74145810e01f402d80af063a01e493c92890492093412781af028a463c69f861f0e2a17d430e87130c2201f402d8ca917f600ec1d6414580fa016c057861f0e2a17d430e87130c222fac01d9293199a2fbc1a68144a527016c2858205230d2fae30f87150bea1874389861100fa016c6558beb069a00dc0a2c145011d49fe03c85dd246249d68a58ce68f230c748f58790a4bf463c8ec479180f217743c8914b1a9d24ee30e87130c0e33dc043893b19b64ac491c5229a45234fc92cc3f91a8548a620083fb1aa5487e13d8285197d48462ef857f0b0614642ce51ef80b6332c6738cff010e093410481af03e547ae2ee80790be547362ee85f3882e134a18ec5f3063a177488e8d470732358218ec5f3063a033c647517399a635d42db85af1a8e18ce29a85fd8a162a6a18ec5f31aae01e4319831d0be635d4202807d00b6062414480af0c3e1c5431b86590bfa49ec679854b05fe45cc122800d029917f618e85f31aea101403e818900b60a24057861f0e2a196466985fd19e6152c17f81b5048917f62f98cd3063a35d4202807d0312016c14480af0bfa34241048d2f0b0e3582697c289015e1874389865f182b0ccc14d45fd810e187c38a85f50c3a1c4c30885f300fa016c9448249049a301412781af006e0eb6608808f075a05160a280128be74a5c18e919900fa062c2fe85f3182a3494141805b015e1874389863d1a5d30562f58c14a35b02dc15c51818bd635a2697cd2f0bba447403c84bd0732345c19583310356320a697c07919c70cbc68e4c158bba44746a78791873235a22fec0790bfa1e4493d832f19bd1e46697831d0bfa34942f98089028201e42f08ce3049209340dd879115da09f4143832b197e3264668829d25122fbc274817718ea084460a47918bba0224126803107960f3c124824f0b5e44742db85352332062c03e805b0bbe02bc30e87130c221a5c60887912512026c2cd84bd22e247bc2158cd10a16350a8b8c5630ad247c40a388c09a4b07ac6924d2f8bfa15cc66f45fd863a338c2fe927b03dd338e06880c701a633b46829289180117f618e831715da17cc8cc818b00fa016c057861d0e2618442f585fc982300dc049479198020e645fd45fd811201f42ee8cf704920934127803103760f2c65c83cf0bfa00ec0498c0a8be70c74244807924a617ca3aac2db19990c7618e8d610eaa160c18e83991a8e14646b94755863a358420a83991a8d18be0da83af8412461a18ec31d00f217842ee85df075e18bc044911d07920f34012835101860fd406e8c1107320e54697462f863a1d52305c4db0f2115ce03c832e875f0c7424484110c5d0c7618b80790bc217742ef831d04660a041d78089223a10441e483cd0afe160c0188025003a0d442c280c307ea031404a80dd24b2167428d81e522e232a4641860b19fd0ebe1d784891abe354c2b983991a7e184c1708ccc97fb2ff4138865184aa19421d7c065062e062c03e807900b617842ee85df063a08cc1408ce30112447420883c9079a030c2bf8583006200741a880c50b0a0fd404a80dd0b3a496428d81e522e2350c6658c8319fe0ff410483aea2e3062c03e805b080e0e646578cd11912341410283ae99c712246a98ce30b060e6469f85191ab1338e24485739aa610541cc8d3e863b12240c5807d0ae615d418e92288ae733a4043893b049a05940d781bb0ae5007e011801f04993046120923319fd1d56244862e8c670cbc690462f80f217ce1978d188aeb021c12680310bba10441e6457380b634fc6a98ccd1956105406983fd050a08142c18507230d0c7624485dd02ca022420883cd00620e640f6c24d19d905961cc8d528287184c6a140ad9aea116c62a40a9a36a356a03cd29700f202a406085dd028602b4632911d0c26497a056c0ad028602a403c927b236605f4060805b0bba0c740ce819b22c618bc0f68165223a15d42f986370e2a187c05791ad24960bfc54292ab0ae632522f9c14f02a203a417f8c408aeb030403c8143033a458c054927b236605f402d8ce3182202ba0f6c62f063a066c0ce80ad028617742ba81ed0be644748d6924b05fe2a142b9929c8be7353c8ec83ff242107b62ba862f018201e40a1831d033a458c0cd80ad03da02a493d91b302fa02d402d85dd015e187c38a86370cb21a248f585f3223a18cc074815305fe4aa2319cc411892324c92b45f39a2e0bfc3aa4575863a06740cd85f2863b02b40a180a900f249ec8d9817d018218bc18e9163033207ac1418c77187647342ba814f0c6e1c5431f91808aeb01e493d831d0c5e)) (q (ReplayFast.packedGroup 6 0xe7c006823f04a249fc54184f70a1a1b5438d86cb0a022a0293fc5192526332a8f7c00500fa016c1cc923104f602bc31087050caa305490885830a0e47ba92fc399246215fc60ac00500fa016c20b84150ffa332c68b8285041202bc30e86210e261c1432f865524be141c2bd85851829497e665805b23be47ba918c00519fe105490851818b0e050a5bcc5df2461200668c854b16f50eb62b18a86828717745bd856f16f1001603c800524f620041fb925f24fe050c8cc91811a4a10141d65181a332051403c9181239d49fe92f83f70802101c1d6c5dd1ac2354c1d684cea4bf0fdc2ee83fb07fe0fe46048c43099e184c1d68d3e900301e492f8800a4eb4aa493a927f1a3a17ac8e7527f9ad249d620a8d42900301e419788009277105c6b048019276001493d814500b601f468e880119d924ee03c893b24bf0624955516389a61ff249dc079065e24ea6a5c4db0fed24ee49d800500f20e648b18d4b24be34848c78d16a4bf49ec0a280790bba480e26991cf8bba351c6798d75223a0bfc9608d56a2c701f402d893b000a0e648b180af24f605142ee925f239e480a92fc93b253200128e7c4b90bd6473a3e4c3d30f9124ee03c832f1275495e1a6925696a32dbc25f8b5097f7177453f84bf14e524ee1cc893b03121ff42098d1692770e64002927b17f605142ee893b2407337c68b8d25223a480c68c493b800a49ec5fd8c2900fa016c0578399028a17742ef893b0bd6335c17f8a850a96158c2b78a871506165c28f8d47081e34fa66bccf30826339a5fdc00524f6051403e805b082e10543fe83991a2e339c400c2ff050202bc30f87150c6e19640a88153001a335a3fec1890316348211ec5e109b613a411e432398fa0a0463b423d8bba29fc5b7823d0646337a002c079065e00120a5c4db03550016002814b1a391fe606185dd010e4af4400428f9a4a330c2ee85b70b5e0dfc28585350ff21ff4061414b800a01e45fd83f7029605941479181a31e350a147c4091ad1052e2ee9181233235d42048405051e052a8c0c3f70bba452c88e8d610806354a5fdcbfb000a2a840a285dd0b6e16bc05d8413082e103c1d792a919a2354c29a850b16ee2a0c2a5831b0ac649fc5698b79054a09225fdc00517f649d46944bfb800a2fec694d1811ac1335e18a823e97f70624002814500fa01e402d8411082a354c6b08cd11a860a14057861f0c421c5438286370cfa00448ed91bb18990046283925f0af50016002801100f217742698413258919ee33d83c98e2a1a22002c01100f200141fb83fb07fe0fe40b28c42800b004403c85dd000a134a1ddc08701850e1e04483c8800b0044209841715da00141cc8cca800b01f40c4805b015e187c38a86890cb218743898611081e104c05d814507321e4469f8d2907760edc2a5800517f500460a2807d00b617741cc9287181200446908d17031601a488e8d1919ae2bb469280af0c3e1c543448387256d335e2bf85931a4530262ee83fd07f2327a008d28700220b6c95d401180f217748a5857f0b0601a488e85930a0e32dc0088cd70312051403e807900b6177414280af0c3e1c543448d5919ea0edc1e982ff18121e3406e80c28023004466b4cb7810e092415380c2802300440c4807d00b60a1405791870c3e081438a8d59196e18dc32c8c9324f233d2943c399028a01f402d85dd07ee4a1c6908d170316447420a8d1915da3494057861f0e2a18dc34492b7001e054c184814ea56f495c1db8cdf07a64a245fa528787ee0e640a2807d00b617740c492b715da02bc30f87150d12052c88e893b250e4ae492b91b4a57317ac6ab8cf3076e4a241e98c04a50f0e6402d8145256e0fdc03e818915da02bc0a592bb0c421c1432a80bf069600441c58507250d24ee30f87150cb218dc0c4807d188624ec64992b8a577334c2f58cdaa573187c38a86890c6e06241fb80b70176051403e8c4312760edc17f83cf07a20f4c0a88d3b1816057c029809ea56f06241fb80bb00fa104420a8d3f19960a14057861d0c3e1c4c38a86110c6e19643448d29076e00146498bfb99ce4a241248bfb049e024a694c285016e02ec03e83cf07a20f4c6948bfb2512014c67392b701414ad665d928917dd473e2f084e9028a17746ba8c951276136c8e752b397ea4a2466f51bb817e04b40c480bb00fa00b407180ed049a054c0a782ff2565455e03c9156863b02bc8dd812a828b177418e8079028a134a955c17f065e31f28f8c0dd2549338e2ee8ca981120f32550c5dd1951051603c8145063a104c550832f1a2d2a8603c81450732338a54eca9d0ad22a8254ed1f11539298e2f085df01160f4c1f88a6194c615bc53052a98826350a0a2d29702894a9603380c28c67354c6b4854b0c654a8e63b928917cd4a86600928919d94a7667b92891815452e2db85af2295359610e8d64848718dc32c82428c670dfc2db85af0c663342918d2310afd0eb604485dd079a0d4401283c90bbe030c06e9100828b05142ee83ad063932a603c84d2828b0c7403c85dd028a0fdc2694c998676295a0b2c5b70b5e15fc2c1918f195105160a2828103120c7403e807900b61774057861f0e2a18dc32c8165253a090c64c529d82ca4a7418e4d4b8c26160c28d8d4aa53b177403c879109a54a66309857f0b26352a949c05b0a0e461c10492d0a4eb) (q (ReplayFast.packedGroup 6 0x9348e94791817e02ec008800500f217742db85af07321e441048c9324f646f469d815d005a07f48f0911d189d478693d8005059e106428f91e11af2152c2b2c5eb0ac9324e00283990f2208240088aed23d51e4605d8005059e01e43c8918f081e324c2a58d3ea3d702ec03c85dd1a7645e40ae802d049a474c88e91db999647561708c46a3a700141678d6522c6152c8e7cccd23030b84624516398aa455e1708cda9acb32ec1708c3a9a77034c1fb80bb000a0b3c02d85dd18ca31c488e923718ce49e49448249010231645f2824f015e00ec1e991f70125313e295821d03ed30360c68c55189230262a58c3a80db001463885eb18d9004600280790bc21774036800500f217842ee8c0d1812303400880050f920e64627857f000a01e40338613254a449c63282ad054e0562627cc0d0afe004403c914b00d2449c40047c98bc217742ef8085010602245f283f10f92319a606c011000a1774606839918d224ec8bc8c4d08b60c845394c0d800a105c104841507ee02fc05d929700b6324c632807f050245e40578c470c3a1c4c3038d3b05c2332a0b2c2851975004600280790bc21774008806d98c23474042916d02ba00840778165082a4b12008d297000a01e42f085dd002201b4604cc69076b02148b6815d004203bc0b2cc4f018501b694b8011000a01e42f085dd073201b43098c65010a45b40ae92a501de313a036c5dd252e00448a5911d073215fc2c9806d050201fc002807900b605941048c09015e187438986971ab2164c2c292970abe001416783b1220a35cc26d8c0c8023001420b8209082a0fdc05f80bb00da0a0403f807900b61774057861d0c421c4c38286070c62004469d839918d224ec8bc815d076a313269dc00500f2016c2ee8c6502ba00b40778c1f193f00e460ad1a500dd0ed607192ae802301b403f8281000a105c10483f700b602bc30f87150bea105420880bb076a0e640088d52876b01fc00282cf00f2016c2ee8c65199634fc0ae81b5076a038c07780130072307a036c00500f217842ee806d24f633b462e808522da05740778c15254a313e06e817a982b001462e8085082a0e646494c01800a01e42ee8c6119be19f60428c0080db01e4036914b0b0615fc0348519196e33d2036c06d000a02ec2088417082a313c6498c1504120a14008c08107ee001402d80af0c421c1433e839918d224ec008917923b63132649c00500f217746328c0119cd313e00280790bba316c6008cba982b001403c85dd18ce33a4600d1d502b908260c68191189e45e463640058ae600120a2ccc31a4a17742db85af0a6a345c2858b7680db031c06792a2800b001406980c701a205142ee8d051a3a4a8417f820900da3594477406d80da0012104cd1d05b63342002c00522ae0822550c33b149d082610483f700f21774550929117d7134c6904aa1828a0014543c34310030c7c94f45658bba327a280d1d31a210eb61fb8575242248a2104c209000a455a104c2091a3a14045438209000a051417f85dd150a177c2cd83ad1ad11406543880100fa016c28080050aca49ec2b880af0c3a1c4c32f814519ee337c2b885dd06860cdc109921915a92a1e104880100fa016c28080050aca49ec2b880af0c3e1c5432c8637150e34741048005028a01f42ee82ff0f1a054c0a8800d01ce057c11f824f04aa09446128c01195e2de402a80b701392a1e93d8cec900306240bf8c7c8acb15940028209028a177468e82ff06860c7c52745658a0208246688ced1a3a0a1404382490312093c8f74501800a3414104c20907f60ffc1fc8c0923d6310a104c005046e00142ef85010b360e640a280790bba1594649820924f6200454385eb24052a1e280820924f630a403e805b028a0e6400285df0b3615944008189015e187c38a86890cb218dc0a085dd1829082664980790bba458c2808aed0aca00142ef859b0732051403e805b150e349466188010b0e460410480870a0e45d48c3824f24892a1e2808aed00fa016c057861d0e26197c2b280050bbe166c1cc81450bba2a842c385eb150e0c6c14d820917d6334a550c501028a0e6400285df0b361594550806919260e7c9538d3a9927159400285df0a02166c1cc8145239e49ec61488010312324a400c5dd1a4a345c66f8587223a2002649c07d00b602bc30f87150d12196431b927b000a177c280859b073205140a085dd24be104c649525f8bba353c673858705fe2a1a8e7c565000a177c280859b0732051455084130ffa17740a283990a0200142ef859b0aca2a8488e8aed017601f402d91cf1a4a330c68c858704122dec8ba854b049e48c61248cdea39f05141cc8501000a177c2cd8aa1082602ec8e78249049e4aec8f7c07d00b6082418f9176a39f01f402d80af0c3e1c5434486590c6e00142ef85010b360e640a281410bba324e8e785eb182b310c67b928d19262a1c21083b6954316dc2d78d4f0a6a46022b2c0050a020e6467c8cff1a2230545508564982b001420985648a0301e41978399000a051403e805b2462140493d8b790ae2105c20a87fd1a2e339c05782ff0c3e1c5431b865902a60034129823e8a030e6491880790bba30548b183992462305400285011503484468b4501873248c42af8005028a01f402d85dd0bbe09ec057861f0e2a18dc32c925f0b3a47bc17f8a8502a6) (ReplayFast.packedGroup 6 0x90403b8049008e47b460788b28f9707fc03b479b85b6182a3c6c31f10e9182e16e8c388bfb0b846238c55181217f22fcc22700ed15960028bb305c22e92147c077044e14b20b2ccc300f30b7c620406d82ca01b492d8079051e463c1bf860b01be01942b28d1904821fe46924565a31e0dfc92d85f90aca0bfc06f80650a961e6c06145f985fe463c1bf80df00ca17742fc878d018502a66ba85e101510a3e2d785b70a6a182c06f87cb1a32330c68b8d25051e142c2a5893a8f9717743e58d5b0bd630c23e5c5dd09a61f2617f87c90a9617ac8b947c98bc235d424480a989d21f246b4407980f21d5468c40798b5e01b42db91b302ca182c054918f0a6a12e403c87cb1986345c692850b0a96051449dca9b028e465c46047cb85fe1f2c31992068f970bfc2d785b70a6a47941fb87cb0a96090c54d87150c3e02bc06b8c750a16320a3e5c3f7016e336c64a81b501ae02bc30f87150c6e196411f824f134a05340738c2e815310641bf80a90bc213a41fb80790f9634846698d75191e358402f87f781ae4a0c12147cb8bba122493a87c918fa349426d854b16dd1f262ee82ff0bd629fc26d8c94815302a468c460b800a17742db85af17662efc5e58bdd05fe152c5429235231e14d42fe8bc680db019403c80050bc2177c30582cf18ce2e9c6348c5701be035c036914b0186463c04187c909d231b41f883b109b61f2a305c1651276452c2c1918f0a3235cc2f0918f09d20dfc03280050fee48d4120848901be0bfc6a98c850c16030a3fbc5e1231e13a403280050bba2fec17f8bbf1a3a31f406f84db0fee030a49dc16500f2105c036863118022fac64780d7127530066a980d719092fae17f85e109d212245fd46319a3a035c63e4621800a2eac06b8bce82cb059431085dd09a64742310ccf7000a2edc9648cf119ad05966768005176e037c62e8ce900ca01e42f085dd18ee035c03691cd018613a467984891a9501e603c828104fe330a03cc16519bd01b620a91e5082e0fdc8d980af00da0d1403c8573a47e318203cc417000a01e41da8bbf079b089c69143b590021d54056c48905b6334a03cc3f7082a4794057861f0e2a196431b8417016e0ae41588593049e01e417f8d2280f308fc00681b502a633342448cd280db187c38a863719be33a462e8cf3091246ea008c417229500162b9800500f2016c2ee801100da31843af808522f20574612802d005e038c0568d19223a0f3468b83f70822103c600824d1852348403f818f0c4202ba056c00500da1d7c63085dd010a01e40ae8021005a0044612923b059e02040568cc324f6337c2b8854b1a4a18bc1da805b182a02ba317c3f70802184c68b40ad800a01b43af80ad076b060463e40ad802201b467c800518c21774042807902ba03bc60c8c25233a181c389861d04f2020402d80af07ee100c5f5406d8022001403c85dd015a0ed493d8571182e30342ee911d01120eac002807900da310c632815d005e0f34207856480db1774044807900b601b4317815d184a00bc07183cd07ee103c31080af00fe30ec90b8cf28c43016c31087050c620e6462692af1ac101b6002917900d9305e2088b78981b478c10443b58bba02b488e8005076a3194665917923a90ed605683b50bba022403c8c0d02ba00bc1e68399081e34a2606c3b50c5f0014036c06d2596338a036c40f00d90ed62ee911d000a01e42088ce3005e0d448a78c63072a3192056c005059e0ed4317927b192645e460683b50c5e49ec64985dd010a01e40ae80ef005a004461291bd00b602b46108ce9007201fc60b80af07ee4664618c4d31aad305e0338c1580b618743898607182902b61da862f24f6324c2ee808500f20574077802f005a004461291bd015a016c0408c17015e0fdc201840522f5305e00282cf24f6019c02d861d0e26181c618854b193e305a618c0671a9e35e428f838a83db0b8461840ad876a004400282cf0c5e49ec6499179184a30348de80ad0bba01e40f684d2815b324c2ee808500f20574071917906fe476400282cf00b6313c04080af0c421c143188c09198e152c056812a998f016c9578cf29813302462a4c4f80b633a46248d5700fe116c18e47919a0233742a58d1083db0e640f6462f876a18bc04291790bba01e4627462f800a48fa1dac011076a2de400883b50c5e1e448bc85df0b0615fc2ce851923b51e46002921118c918be1da801116f20ed43c880110c5d309606780d118f518be2ee808500f20574010802d22f2160c061824d0a0e0314269921f000a08248e7805b010210041cc8ced19a218bc6824c1f8a3631ba3c8c00524cd0ed6008800500f2016c2ee80bb017e0fdc20b8415252e08241da815d005a03bc12685710f2233fc69f8c1f010200e4057861d0e26181c8ce806f234a332a3c8c0bb0bba01e41da815d005a02fc3c881fd0a36331a2b8cd330ae233723c8c0bb0bba01e400883b502ba00b412680ef22f2001420b8209252e0fdc02d921f1aca01fc057861d0e26181c1cc929719a230948ce8d04876b001420a924e8023001416785dd00220ed469287910a96346488e92c68f2330041dac7910bba01e426980110f2201e403685e10bba0ed2649c00524b51e463c88c9303db02ec00282cf00f217741d7840f18d2354c0ae854b005a07b2649c0110f2234a2627c15d005a))))) (q (q (q (ReplayFast.packedGroup 6 0x177c036888f0456018c0a4808301b6030c209859b23ca14d432882ff0c6602b430f87150cb208fc0da824319b508fe06d8047047e0914128854b197243e46bc465199ee31dc676833b0c4b161c8e141498022008c1a3806d0bc2177c13881770c4a19440088023068e01b42f081770c4a223c2ee84d3036a017c17f921f031201f420986550e2a187c0a486338c66350a32ac2ff00fa1964121823f04aa302a312c5df04e231dc5f8833b02c621241d6c30710e908ae0028bdd176e2eac2a582ff193101b63c8927d251d008e0368087049a06ec124824f0022487c0c4807d004633346808cab190a017c100833b01aa0eb48bb4023802201b4043824d037606bc011801b0c4a02d406085830afe195432b8755045601da32bc00517662eac907922700be0cec88c46558046006c00285df17761d542ce46258bbe021c124824d037609d4011824f243e062403e8005075a1fe420b80c301b62eec0028bb31756483c913805f067645da2b2c5e10bba31ec684848909d2341426d8acf063629fa036c01100da15940028bcb018215fc2c180b5017a0d1c6428619134a35622b2c06d018215fc2c285830a0e02d405e8011243e062403e8347111e066c40087c912760bfc2b2804700ee07fc44f862518ea482c61c833b2536017452b866707664612312c2ff031201f402f81b523be195c32a86bd0e0a189432d8245076602bc06a8a6385c230ca4d2c0470ea924ee0cd8d648f9301b4447819b0f91194663a865117dd227e8d58cbe911f00443fcc2db02991d5629c807680db01b43aa47f78bba293c90a8d568c3333a468085df17f9185631180ae876b17842ef827102ee0ed417f86150c3212246478651180918662ee8a4f12e20cec12a8be68c2b177463d8bf31a12058c244887c876b177466e8bf118ee33cc0b1833b0912223a0f6c0050bba2edc5dd8bab246a0bfc550415185de296a0a6c07919a501b60368cbb05fe004465f85dd068e31d419d8a4f091217cc66940ad87f2486a03cc489150d01b6008806d243e17741a380790be6036c02f818900fa023417f81b503da187c38a86370cb208fc12791f3015a057c0a8814d01d2357a0f6c1491a0a32246b080d5252905261fc80af01b24772056c0db23fd02362f084e90bba337463b8cf319da0cec24484db159d01e600883470bc217742ef83f102ee17cc2ef82710bc21774274807905fe1fdc244887d14be29fc5278971011a06845f340798bc213a466e8bf118ee33cc67683d30676136c556406d800a2edc17f85dd0be60592008c011017205f40368c6118ce316c040805f050a4b3492d8c7124f24a24124840518b22f94127804100f205240648c5680f30f4c634406d802202e400280ad177e01b466f87f9049901b605681ed1a4a00446618d1900da152c1da80788c17347468c85e10bbe2fd41f8817707a60f360b1889e876b00145df80b503360f341204389803601da0f6c0ad22ca0042056c0ad199a460430580ad1ab607b400840ad802202e4056824d00620924127928924f216bc305806d00fa05f406080bd0b6e18541da852d071102b6056860b0c3122c62a5928e8c33359417f91630a960c7c1a28a56815312242f580a88c17004430c8d5900221864458860b05c2314a3e4c5e10bbe0fc40bb8d6505fe24ec1708cd118ea1f245f7493b986631343e48be2916300444588489068a2002458c19b23951fde6028c8f1ac21f260b183d310ed05962f084e9000a177491a8bd5179e2eac0a2c4db14fd01b6008806d1a3205140b245fd85be330a0a2ccc30182452c6928d170a1616bc2db85350bc217740948c1318fa12240a2854b19be4acc944816302ee22c2056c01103360d14056880080db0044060914b00da17ee6668d5b230207b60cd91b480db0044060914b15da16bc2db853523b2479403e817d00da07b4045928922c617ec95a8cd10fee31d22fdc2e10bfa0bfc61d41ed8b5e16dc29a893b22c501b600880c122962bb48ec91e500fa066c3e491d124f20d144008489196635846479289180a0f4c066804123f100460088c5b18c217ec0f6401180da021c126800500222efc3fccd23076b037c011801b0bf10a3e2db85af051d0046008918f068a0ed230ac00517ba10145d9805f0ff10046008806d0bf6473c94480870492093c12685af0b6e14d48f281af0466185449dc60b05c231345f1832114c5185603e8c551ad24a7491c8d4f01d218522fdc06d010e24ec1264209800a2f742f58bd4802301b4043824d0022318462d893b03d900460368209082a105c2ef85e125120fc4043824d046617740088d191a3a4acc6908d1712760f4c2448c4108b62bf2104c087049a008c65b857e802301f4104806d010e0924127824d251249e48f29229134a24ec8e78011229602dc8f2807d2512021c12681af0046006c124824f24f22a6c0748beb091217ec4004beb9ac2351c6598c050c2b0d3402083d3019a024c0098d0d0c292a6e2ef85e107e217746af8c4d17c60f4c1908a5e934b00143fc8bca927700b4011812c8ff300145d98bcf175e2e7c142804107a603340a4d285012501b62db85af00da082492d81890ffa34646618cdf1a4a463c2a585351a2e051428581491535082649d8c610ff2082249dc7fd0ff3463c008406d80da1e6c0b24241800a2efc1bf80690bba) (ReplayFast.packedGroup 6 0x337c650854b04a2349431791c0828b050416f875e80db05240ff800d015208ac0a082cf068620041d9806d24f6085c2b882dd010245e46198c3d02b20cec0a24149801a08ac006814900c6057405a8076847f17842ef83f082bb00340a48063010a17842ee916d02ba03bc8a9817a845745e40028bbf05ba2e920acd179186630f461a818301aa0cec8bb824f04a2492461d4145a4f601843da8c47028a3022054c00d028208ac0ac89ab043602a20acc22b24f6019c00681410bbe0d140ac82cf22b607dc13980a90036037403b40a9845649ec0028bcb176e02a42a58bdc815b02b4679423d805e00641bc422b801a01b40a085fd0ebd082606f81ef80c601da0a4c049010a17842ee8a2480db00348bc879a8023012c87d400d802249ec0068c6724b60514632840100da05220f6c30512d1052662f814518ca0184630927b18ba0a040028ba72366315c0c180d5067605240ff8217247a45da0a4d27b18c2315c0c18c5d0502317c06a833b00ce456c62f814518ca018493d8c5d236631641288c1f245901b6006801124f6496c0368c6e815f00c41bd40a9800a01b45ec408d822e4982036c51b22d500360368d19002249ec66f800d011a34942a58c7d19f20d1c2ef859b1a3a161c19f8af2811b31f493d8cdf0bc2177468e8b79082e13a4690848909b60bf453f406d801a0d1c008927b00ce00142ef806d179634046428ce90c320cec17f804701b6295c3fb80af1ab6158c2b78a5914aa1d542cc407983720792036c01124f600341a381ed011a087c03c80a900da35e2046c011001a0d1c0f6927b00f202a417f8149011a019c03b85dd029b02d405b84d28153177c2cd8cdd19ee31dc676833b0b0e0bec52c408d811a02a417f8d09191e0cec0a641498bc217742ef8049008e47b40268c0f07e621f444283b110ed01e6008800d068e07b493d857123662de405b8417076a02342b280470bc213a493d8145029207bc0c4806700ee07fc10b8801041201e424480d904a246fc8bb41eda4f600145dd81ed045602be20b8b78801b02bc68c801124f6337c0068d250a9600145df80df043631f403391950c1502be057800517960044006823c815f004493d91b3001a02bc11ec5df047a165c06f821b00ce07ec3aa801b03ed08f606f821b068a0ae2057c18924f630a40028bdd176e10142a582ff0f2e090c38a861f0c4202ba006c011001a105c2bf8593035e008a0f7c40124b106be06f821b02cb019c1c481f6804700145ec400d802249ec8d98067000a17743fe800d177e346466f8c7d1a42086c06f84030912008c6928c290a961ffc1208d1724ae1a2438a861f015e03248ca8bf4804734842018005177e31f493d81451a3a18c468b823d09b6018405786230dd21aec262845b08ae31040998d1e801b004493d800d19d20bfc6ab8c850bc217742748d5309b629fc2618a74801b004493d800d068a008c6478cf305fe0ce40a6402383de0bfc2f5814d06723252006c7fd002249ec8d985a70bba16bc01180df028a05240b281af04360d1415882b9049e164c2ea8209001a035c63b8c8f05fe12245448a4f05ee23ba104c5dd19123584676848905fe0ce4527400d815e187c38a86590c6e35cc2448cf505fe49bc0068152835f0a041918cf319da122411e416587ee100468941498bc213a40308ce71a8e350c64182ff09b61e3a0a2c4150c2501e62ee8c9b196631cc17f84890289008e0028bb705fe0592008c5730046330c0088cf904f2017c68c807d18fa05fc06a80791a4a492c057861d0e26197c19f82070536161c68e407999f231f406a817f068e330c13c805f00fa0cfc10381491a42105c03c80af08022a0203cc41701aa09e430e87130cbe01e414d414980fa1774201848922ee1eb45278ad5049e08ec91840798b0a15fa036c2ff1161008e01180790bf601e405c8011068e008c447819b00da09240a482630412093c400921f031201f444f833b01aa49441d981af075e30e402e823e875f494402f823f8ac646da0d7ccdb1972017c100917680db0d1c03681af0413298c63a41af8676494460491570a960b8465d414d8bba293c52b8489015b152c6ba40798022008c90f818900fa00142ee8079179633346808d5b190a017c19d80d5015a494c6ab81490116053426782090c861ba43118665015e48ac2b581ff253505361fb823e815b3404642833b1ab60d1c2ef8ce905fe295c2b1859b14b101e60088347004602b40d780790292053419b918f192a31d42db85af0a6a1944641414da43e062403e85dd067603540a68cdb24420ebc26782090c861ba431180af231e47921d7ccdb0b6e16bc2ef84130b36334429a8624829b035419d818900fa0534202823f80be021c124824f04c646e48bb8201195d053619d818900fa17740a684d2841313540d5414d80be021c1d78249049e098c8b78201197101e60088023047e0824280814d01b6011c31980d500f2101402f8063031201f46b085870f9634ba328c50b05f62952319c0791ae908fe1a385e102ee08fc280c079191d08fe19d8079180a058c17d8874835f487c0c4807d000a17745dd8cbf0a02344403c8d090292011c06d84d300be00145dd806318f6021c209824d1a0a33fc0d780d70a161f2c8c34149810e177c8d18248815b00441a38023243e062403e85b70b5e)) (q (ReplayFast.packedGroup 6 0x29862198498909f213c1ef4a258b4a17a24d8c119089926ae040807b08420f724d1c07d0102128c25589a2934b0a941a449a38ff612443ef493b854a166a462c08100f6223a400c08100fe2002458c12305a9227e14e8342911f108c1ee484f86da205241ac08100fe205440e880189e21552180c2bf06420c02248c42f0921078600c81e08fff129c24f46fb83461bec0474191870e32a41a89100831b06340c387fe831b063477e818f1efd06360c6818903223bfa3ffc18b03123cd23fec5c903cd1fe6257817a8fef011c04f47cb832603d40aa47c98ab60fca3dac2b1056e164c11647038e060ad23d6c0fb02a91d7e06f804d0ebd1e6e19d818304811e5e0f181e505820b4235cc0570d711e463c883fd080e42ba3c8d0c907f642c2290c5210a4a170a3c7c4b30bd10d6e1ad83590b851d7e11381ee8eab10540ac46db80ca1b6a38dc01703dd1c5e2fe864c8e2b02d41954713896217a2386c2d103cd1c160ce910a8e07155c2f4470181da04b237fc6030bb100e601c806e834b069404886fba41a18fa37bc04b03dd1bb61aa83788dd700dc0b182408dd3104c36446e188260e3236dc19901851b6691281a48dab104c88a46d18b0a150a367c3d701211b261a791148d8f0d3c1ba46bd8b8a17a235dc65123411ae622383788d5f066409646ab81b607ba352c34f06f10d561aa83530b8509ae13585e88d37192c26f46958196010412e8694800f0204003415d803a057234ac07b238d1a4e02f91868d1f015c88146898972485a343c27b25351a1687390e28d07018c4d245f980d217e233cc07b1821001600292348ceb0e8c88b44cd800a1332037c05b00dd024e03d8092829f01f40a7415380fa054a047c07b011d0ee604083b8870701841c141f380be07ca095c05d02550ede04083b6812301ec048424580fe09121dec081077919ce38686fe8cd71c3436c46678e1a1aaa32dc70d0cd5196638686ce8caf1c5c34746558e0a19ca316c7050c59194638991308c9f1c4c343464b8d921b1a321c6c90d7118ee36486ae8c6f1b2435246358d921a52319c6c90d0918c637b86da8c5f1bdc34946258dee1a0a311c6f70da1175638d85d48c3f1c6c370461d8e361b5230cc6790dd9184e33c869a8c231af4375460b8d7a193a2fec6e90ce917ee374864280271c5400945f58e2a192a2d1c7030b45176638085a28bab1bec2d140138bea004a120c0cf00b609022e9c4b32271169e2e291068143020c05042d38b920b4a0fbc06703ed0f1e04483c6879702241e541fd80ce07f20fcc06703f107ee03381fa849b021c126424b810e092a226c5c70899126e2ee849a893b177424e449f8bba127a24cc5dd093104b6032812c813f020c04f409d81060272051c0830145114e2e38452889f171c227444b8b8e112a228c5c708a10b462e482d085ab172416a45998b8a17522b9c5c50bb1055e042815682ab02140aa415b810a056a250c5dd09410e2e034838a871b01a41c64077875601da2b8c00523ad15ae2e585d28acb0d5c887450180ce43b2267c00517b913160028bd4876b00145e743b3800a2f2a1d7c005178d0e3e0028bc2871300145dd437b800a2eda191c00517650bf60028bae85f700145d5428f800a2e92140c005174d090e0028bbe848349dc037423f81a24672115c55b04dd05162ad83ea815b02b40a2415d806207a20a4c07d02910566034838e8293054c12292690c75050e1038142828b403416f8f2e8287082c70440ad85b60b7478c4077801a491c00680810bc20cbc8af9161065202e4060817d0332067403b9279251246441268177049e0a9400d857f03d6051414780ad02860b3a056c00d22be458419780c1065201dc8c882a50afe02e4126801b010205f40cc819d24f24a241278145051e07ac056815c828b00140a28ba4815b003419780c1065201dc8c882a50afe07ac05c824d00360a742f0928902ee49e40ce819922c2457c0029235076208fc1478a612486051c1214077801a0cbc0cc80c1065217742db85af00ee02b40a4824902b20aac113857f16f614b412081ea82b30034197819905f609220a4c07705020b3a056c077059e0034197819d0bc217740bb80ad050222cc60782fd026a139c5a840ad800a48d40a44077801a0cbc0ce819901820ca48b0915f04920564023822b015a496c2bf82ab00ed08ae006832f0332092406083290b6e16bc115800d065e0664124815905f7011c8ac40ad8912472c0564159801a0cbc1458159259e496a0acc00d065e066412480c1065216dc2d7828102b208ae15582270afe08aa0acc5e1001a05dc140832f033209240ce80c10652457c2ee81590a9646a42bf84e9054a0bec43e823b109d0bee17d82fc82b3056463b42fd991e058c60242fb8bba2fec11d89b1097e268a140c00d065e06740cc8d5f09120b7c6694249800a2e9416f8bb2848712241d88cd31966080c41a41438bba050c54e814722e223120a1c143048315a45bb422b8a5a07ac0aec563028505662ee8cbb17e2058c41d820319ea472464d4149800a2eac16785e10bba05dc5cf8163116505160028ba7175648d45d78b9f01d201040b180c9011e053c054c61100db1c4c31a400d801a45e4036925d189101b6040800d02820b3c054822b029207fc036875f18fa33e402e8181028a330c93d82170ae2) (ReplayFast.packedGroup 6 0x11242f48bb78ab2156c4ec8ad5139111264e689d1097e12942588449099227244e9846f06ce429256ac569176d112e13386ff06120c1456a81190902219419082bf16ee21a4926871d0d9a112c252886708621bf4277886a976f108c38c444b8b66112c1b0886f10d613dc27e4b77895613b256ac26716ee0c1c182830902022b54422886510c60c84411886909060d141a482a3053a0cbc0cc813d009207ba56ac6ff04ce2ddc080834506920cbc060819d103a0c14183831715aa25744ac882312ad2b5614583170b960a9414e858103f62b545d98a1a95ab2edc4118ad4976f28c45d9c569235d2b565028a0d11b612fc56a4b77860a0c24181810110be2784190811913be208c4f28a678906213a3f5c5690e31099e37f85b5102a047c88d81c704ce299c18183091116223415f842d0fd6224a533ca6710ea0c3442381db05d620c2533c1c7061e0c54526896903b623b452981f109de29ac365861d07021442426c4bf22850b6643c830f1495099e2da911b023e1bfc080884d062a0c2413382d914ce25bc53bc6531045299e37f811f0b6a446c42683150612099c16c81c70692040414582a50ca6208c53b8a6714d529ce16e8f1c94d713bc27f4a678da61b3431b86f1112a29ec4d8c5690b152256216846908810b660e38a6712da12fc53584ef09fe1b2c44c924d0bda0c5c2b48343054a29ba133c84d06120c542da911b038e047c37f89b104ce29ac27784ff068a0d243658317054a22645768a6e84cf1bfc2da911b109a0c2418a89b103b6172c0ec81f90b4a16bc44a8a7506920b64133842f0bd2128c5394aed8ad217ba4d8c9731357120c451c345065e06742754895885a076c0ec81f905b3071c1a28349054a0cbc060819d033216044d588f115162a440f885690fd60b64791484d8b6a446c0e3811f102a1bfc08085cb068a0d2418b832f018206744d589b1060e213457688a3085a0afc44a4aed860e0c5c411884b097e076c152883722ba229c2c08ad583e215a4819484d838e21340ed82a5107222ac45781f1150713bc2b484ff0a1e28b630e86ca936321ec43c882310fd26ae24184ea904710b441148b78e3a13bc36684fe912b22dc3f5c4ef24091bfe2e585b50fd60c0c18483071356205408f8855112a22b445282bf085a1bfa460c64b0e451bfe45d834905160a9446188c10ac613c437f858a93570c141848303020227a450b886d02320c841a28a09085a0cbc0ce881d145a208e234924d08822086350871e903b120c25784e68fd7172c40e89d506260c2c44187eb14a920762e58823023e29b23f5c7eb0b9629e40808119068a29b418b842d08821a7444c88210be11fae2e58467103a1fac4ea8a8d0626220c427c4af09d91fee4278a6d09021fea427c82313aa0c4c188830b110625dc52a8835868a0d24151829d065e06540cc8173026e025c0f748238b6a0b4440e8a79085a0404220869d113220842f88317063e0d1452a482194f212e426184bf15062a3425184e8903b29e42da87df08d629b240ac11705a1203625989b08fd7119c53c846914da1fec08f81190fd51fee2d9844d0f9e12cc3f5c9d50626220a3efc11f05a11f3e2da82d08f2b12ac225477781de055230fc5630bdd0f6e3ca83db0c3e1fec5bb88230eee120c406477788ce2ddc411807d010212f453f86b50d661a8433386c109be12043ef87eb085e44841c8845c8c3f2ddc41185c50bba12a42f4861f1042020403f8ad50ab620743e785530eb71b9c31a89aa8d6f10cc225461f8c3e12a42ee86b68c3f12a42ee8b771046171430f88210bd2156456a461f895217745bb88230b8a17a430f875b101a23145db87ce8eb7187c5bb8823010201ec3ad87df176e213c3e7475b88fa2eaa30fc08100fe1a3430f8aec8d6f2ddc41185c5010201ec41a85e88d23105c2c043dd86ae05621edc07d010201ec5dd880d0d220f6c3ef84b1094a1f3c1ee87fa8d231ddc5bb882317662eec40686910eb61ddc5bb88230b8a1adc23a87fb0bba17a42ad85590f9e205441083670842427a5ddc4ed09560f6c3ef4bb38fbe112c2d991328eef20541b0881d09e2200427e87318cb21b9235bc07d01021adc24846918d220c443bb46918d220c5408b873086fb071c88d437386e600741be49a387c60d441ba469197661f7c1ed8b771046171403e8081134612443fd85dd0bd22ecc3ef808100f62edc3e783650d220f7a5dbc55b15a9268e5d987df0d6f2edc5df86b487b70f6c40689a3095a1ad43e786a106ca2eea1edc07d010201ec35b84910ff6129c3e7841f06ca0f6c348c691177f1a845ddd1210fd51ade040807b0d6e18bc5dd87fb094e1f3c20f836507b52eee35a86a108ea10bc21f8bb786d220525d9c07d010201ec5d587fb176612c425587cf101a0f7620f8a7f0d6e18bc1ee4bb3889a16cc5bb913310452dde5bb84730fd52ebe25e84e097571294219844c96ef298c40a86e316ed2e9e34f86cd09fa167c21f44938986124a5d2c43308a12e7e04d817a96ef200440e47958e620c243ca4835906a155c2ac88150dce1f3c3ad863516ed2de62e485e896ef0f7c18a831106da1cc43bb81230fbd2bb62a9881c95ab1d6c1838794955b1104550c637153b1c442e745538ac6154a54dc61f0d192a1e34f84bf15031b0426f4a7f897a123a531c7090b9d))) (q (q (ReplayFast.packedGroup 6 0xe442688e3499a3009400a8378998f0e647264cc3998632640348063198e391c1cc90bc9987326466383971985333623a846b0fcd332e40581f10e75331e05f80bd09a1326605f80bd09a2019c0328c98998701a403380651e920b7c8114cbf8be21a6c3914cbb8702368a65cc4a90bd132de894843e996701a40338caf8702409239cc3810e7132ae1b490169943318c5404c9f885a450c26f8c9b8d4e1afa64cd02b05be3d423fec7fd04e5325613c8692815303340c5816709121b3c0548c82992712a40bd4c8f83620a1c0f94c89816e160a642c1830672466a641c0e702ce053a24ac495229931f60e081f698f712240a94c77816602c41a880570065186607c812c8af318642bc46118c2215e263ac5c921fd31ce1b48c6f89e213f2636c4af09d131a61b384fc889712f4225859f0a9e46342f641eb8af607aa225c4bd0896122a631c47518c30da45d34c5f8de2163262cc17702ea013c050448b897a122a62bc6590de5315614e834898a7170488d4c4f8a96401a626c2dd1f9d312679c82db1e45311e79c8c4385be4052620c1cb1e160b7c7e84c3d8842162261ccc391cfa0f4473c4c3987a60f5479f46eb82fe1baa61ac5cb0b3130ce79a82df202130c620f84de985f120c8994c29913217ba612c36d09f9168e2d18637087d308631b85a2983f12d41f84c1986d210fa60bc0b9182b0cbc1a246118c2226d2609c3b1091530462178440981f44a42204c0d84760ec481c8f2505c23fd2605c03700dd145628a85c29813188c27e4c05839629aa600c4f109fd2fae0ed827297cf2fac5f38eeb02ce3a425f5cbeb1ebd2ff6008834897f7009c00b85c90b8e049a5facf7d1f62058c7614bf381060214257817697df009c05c812c8ce719cc38f4beb9dca05a47424be782c2058c7304be582ce3a625f1c1bd03f12f760dc821503f12f6602980a0923f247c1b3890e838b070c0e285c28cf706e410c81f8877b10041a683830cf60ef25eac0e906392f3e7d681631ef12f2e04084030ca12f1e7b583d51ed1081610281b103a12f0e08d82d4977710541c64bb7976e383c1059004976f081c1098df4976713c42814b9f8b16180c3874ad589120eda548c52703f929ee938808e936303940748e5492df03ec8a648719b5a152c6d2431d80ba0c72434c0b70afd20d605b81f9003607ba3fdc58705351bfe0c980f502590f7620683dc8897190c39185630bd9112606e80a0868712d45cf42678b6a099c168834306120c141838449089625bc434883512b9112e1828309060616d416885cb0b6627a44f0885f13ca12bc19082bf0906139c22684b913be17c421689eb0e3a13dc37e444984ce16d4168834306060c2418283070b9616942d7844913d2278442f8953097e0c84926871d0e461a7c359864b089617a42ac855b13da2b544ee444b896612d425489df13ba112c4f14449860e0c1418484490ff62112224c309060a20d4436886506424934390860306920a2c15289b110e10d0e22483430dfd1126133844912de16d4168834313a125be2418139103b46241a246ff889216d413382d106261bfc41a8bbb10fd1bfe18883131766299c42343438892099c1a1831306221bfc42387fb868a0cbc05a8195033205d40b98137096a011c05046ff86860c4c2248267106a0d2414e8bc6868711242e582670ff616d416889cd097e207437f885d062a25445488343054a25bc4ec86ef0ad229ea548c85d062a254418b924d0e42180c1a4896f85160a944d889d88dff12fc1a28317249a1c74391869f0d66192c37f481d8b6a099c16889cd097e11242e587fb0b4a16bc2f48bb712a20c5442e83450a13491c0ba44498b96099c3fd85b505a216942d78449061a0c3c185895110ba273418f850913a212fc926871d0e461a7c359864b176e17a437fc4b3096a12a44e589c90896273a284c5b504ce0b44224830b061e299c42e44498b6a099c16889c70a1211245284509862225a41898875149a172c3fd85a50b5e12fc37f85ed0e3a1c8c34f86b30c9614242f485590ab6296456a8a488dff15bc52b4509896612d42548a4b1492293c225c42d08d210fc87583d109bd11262da826705a220744e3426782021bfc22584490a12099c189830b10ea293452c81190ad2292c548896f14a12a4644a84bf0d3a29ee44c85ec92df112c2248267061620761898a6710e9099e28482670896112437f81010b4a16bc4e689d9138e0c7c2b4830d061e17bc4a8885d0e3a046434f89cb112a10b44e88443095e17a42ad89c906da274a284c2670896112408085a50b5e14244e689c7063e0c34187895110ba156408c85e9139612bc41189d08a13112c22486ff020216942d7831306220c2c43a8969149a04642ac82bd149617a421684a9095e293c52884bb112a11a434e88990d4e17542f6850908b9112622582670dfe04042248119068a0d2418b828b065e067440e8a7b054a2a444b78a7717672744188897292df25bc18889cc9523272c188896c94f72ecc53d8a6f14ee2a42224c44b0dfe0404224831310f62eec43f84bf14ee21e424085db1786221c29e8bc785ce20c25e1c5690e33109438c44498896099c08089cd10ba0c544a88449139629dc4e88bbb868a0cbc0ce8bbb177f120c2ed4bbb8ba213aa224c2670896273437f85a50b5e12045bb89d1097e) (ReplayFast.packedGroup 6 0x21b27b4c3131ed144c6259811908a1233e0e788cea25b130c5ab51138efe21ca5bbc47f16ed217e889885e9277156449d5129861a255a88cc42d1f9f0da4803485f9f9e2114186885ea2270c2c1899112a22f107c8504c1988ea3062889c3111091216e188885aa2070c2c881510f8ade17b2885c36d174d26ce18889b2a20f0bbc4715007a00e1a8c21f51038622263a880c30d12cd43ee1858aeaa1f316942d4852aa1e312b4272486392ae0c5443148d791ae1b4a435c31510d543b625f85eca1c70af42ea50af83e23f72690c4f70ade348281cc4731649356e325863b0c6e10b425f8d5aa0671a9c815c2dd08bd408e7a48c72a02b0aac2cd500da24e0d22803c62318dd3fd62da85989fa314f42cc4fcf862a0c3c4a94f7f8622212a7b4c31110a53d8e73c8a0f05ca2afa73cc2e91cf13d7e2b789e89ae33d7c6b888729ebf0c3c18989ee9e9343d42e748d78c6e111217ac2ef11ad0bce17982f49e6b44bc51e4f2f85421672746c36d223d3a2e83f90710722419a742c2eb11d51d8e7428e8d0bd63a2a392c72506260c1439347258e4a0c243b14f258b9614d2791c0c106590bc61788af48e17138438585ce9e3b12fc5a646e58dca19646374f1985da27aa785c2e90f853bfe016824c9ae703046b94a818d662a02775c30b1dd53bf64e8830313c93bae1828a5a9dcb0c2c1828a4e9d3300740f34e91885a2b02744c2ed13d139e617689de9c1f0bb44f34e0985da279262ec4c31425219e18488668f9b31743e64dc58406143a6bcc6370da535d62088d73849a00c46544d718616226a199c3330b1535a6208857e9acb1bc42c44d618ad217b26afcb450ad22d025c4c5630ade2e2258fc4bd097e2c7a6adc43f08ba0e4426f4d5988ea11ac509448b891644b421f4b5989862d626abc05906f10bc617882f3129d354e35886be981f303c09e4d4385de2352690c3810a193416333845c99b7040c44a4c8d86d2448263dd1150a6931c644c8aec98cf13c437e4c6585ca2bd262ec30506262212398c73109fd0bd617a89088ff71fec4004c5b83422bda43ac9ed05da291a437cc911ae2136c6b1472d8ee20c4c39647d18fa2135c26e8c8c904b0c14189830b10e9200642f8309138d1ff64e9830910d51fee187830310b91f4664584db1ad51f364eb830910dd1b6606786d88ef7066c096475d8bc61ff23adc0d90ff5041e07381068eaf0104682401380be004a225c56308951d1e0c58c7a840b00ec10246cf819a1b3a249c43109251a1e06a86868dcf065c6904683896a336a33cc0db0d0517e606f85f88aeb031c33c43db80fa17740408c67223a319403f8c5d24f6316c2ba8c710b6e16bc1ed46ab8bba056c0179169018232a40ca800c892b065c24a4635808e1aaa1efc74707be18d21edc50b0a6a0f6a1efc3110eb61b9c040807b0eba0f7c3ab475d8dce020403d855907be20623adc8250ab21d723a3c6350e8e0c143cc434785160d1a3a3c7470eb61b9e37387cd0ab60c443ab4747810201fc2a946e786221d1c2ad86e70eb91de62c6876b85160d223a3c7d10dcf200427886e50cb20b2427f46358dce18d43a387730ef22004278876b0dc918d6040807b0ab618d23b5c65904b613fa373c08100f6350c3bd85570c6b1de43b5877307bf2004373863506ce0f7a6a1c7791a861de437186f10ac6162a6a7c4ef18d1352e29d8c349a8f13c46344d4390021dca69fc1b903f134762df8530983708548ae4c0f8e0204fa230c42d08c10b6616c83030612222a40dc30306122232230c46108da303a230c46d085a11823bfc313062a259a399c77f10361ccc3ea810306da306a5f2cd1d17ca3d8a67bc4ab089918b61cc862c8cff037c15c46758cfe390c33a8e488cff33dc33f4a7b806e29ea69dcc570b15125607e84948fef036c3fb46fb8376079227dc4fb006502ae87885ec814f02ac053816304b2010437d47558a321d52699c1bd049529ee0638a7b00dd20b6067806e8faf1f5c4168845039a214a416c1c9039621aa3ebc82d107e073c4174235895e3252074c07d01d2061c11a44719a661f7423887d69a6711dc23687e69a5f12d40bd4d0d80ca34341ca83991e7d34a625884509a4b0e447204d23885e10fa100c1b10401348624b8156863b060406a831c9a3f032437d4d1d82d20584744418f831e346622d812a8c730da423590928c5b425c1cf90ba802701fc0da8012820f00fc0b38106815318b431c4045808a02a268bc55b0139344e6e18dc707223712688ce371c560e447214d0d80ca018c6d08d098722369a36cc6d900dd341612e80928c0318042154d018ad2143267fc569063e17ba299c533074933e66a0839f1a4d33de1cd839921a533d62858c8e99e306d43494ced84fe47ea64ac5590bd108061008c94876706040d5407780ee0eca673ce3b07aa362266fc6d9256119fe85d83a3217d18ce33f91e7222647a4004812a8b63172487b45338c661c42297c5330b6214ba66ec1811eb9336e2ad809b07e92f560c38bd4998713bc8a184fd0d9a1aa265bc369085a32dc8a14c999986120464c4cd389de13f2668c42d2285326664c8cd319b63264034806707320e7c668901699b701a40328025002a0b7c1bc8399073e3cea669ccd3017e02f40318025002a13441bc8e2899af129c5bc4cd3993202fc05e806900c6)) (q (ReplayFast.packedGroup 6 0x2242665c6310e4114ce29985ce9967180c27e8d010722162245bc8b715d91dae2b18345062e187c39086030ed532ae2ee8cd6955b016491a480f95e20b9452041c1838207e20a7c0e702fe053a405c1f10a25201e34f86808e27155c38947e7802a1f0c64c84bf0f4d1f760a3848c8ee310b422e473b85ba402a396c06900ce019479c8f150a163cb22eac2dd05b63c7a00ac0150fcd11c625c926288b328b4288413b8576175200ac015101e04ec1748770827704ec00a806500c604dc08f848482770054407806500c604ec080845908e21f7222cc06500c604ec08f81190e59005639d87e710163264034806708b6116481084810fba01a40338025002a201c1bc8caa90170b7c39dcaad0e7601a40318025002a19d44058d0c955b1cec03480651e951cee034806500c6009400a873b1e8a368c1cf83a31e763d1c405c48106f11cee556873b0a76202c1c087e6955b0bbc40781ff00d2019c17387710fce492c2da85cb0fbe202c66587dd070232cc66685d1204111c6238842d1559492e403806900ce01940318025002a0bbc4078c9922920de43f387dd06d2368416f845b202d337e1c3855703211d6e13e875a8f93026c3e4475781961d5a35bc4a50d6d18ce0678cde87df017431943ed87de179c1f6524983b6446a922c1c70a0933de23f8cf6a48712f42f85181818215fa1f9c08301120fca8a6c5b30b6a03fa06dc0db01412cae5959051067e3ec2704d1811c113ebe7d78172886f10bc2214433886610dc8a65157896604640bc4b21a2ae2c845b9523f849a09ca91ec30312a1482e23c920aa46b022491a5233822e05ea1c4c3892466003291dc0b1056148e6268849c8d9f010c3675167a2ce0d1291bc1952299078601681e0a3f72d548fd8b68a46b0d44019523186220c144b9522d854a09d23a9c031005a17748a687530182416e671800ca0af17041684bd588b62f52705ce0b20ae0e5482d4cb98bba32e2915c92708ea251290dc31f243548a61a79226a1871dec09b4cc7a186331c86b4111822200ca913c2c1058600ca912c19b02794886703845b1b39487e18f832111d9486e1908a5a964312fc5aa4b1f963e2c827afcf5f13d52a7e551856f153d2d2e2168b4aa34711d42378a00983f026c60f5053822e0b527d4c47923452cae19b83391f512c8659084c316553eae7d58337067e3eca7d5d05306723eaa32dc321149503ce32d871e81e303c407985c28f9312d43e45219895212628cec41f233944f625e913c9d0b0bd4742519d86ca11d484f4e85a33a3a1217ac2e905e9485e21c83c6a42b11cc50c521185ca2802907c47908e6266a81cc4792071482e2398ab09b433cfc6d083991e75155637f8174846708cc1d5855485e30bc45225207839e073446952058a8e14aa901c5b5226547fe1a7838a8a9f13c42a751fb87622c1a8fcc42f085a2d4a1a3c317068d47de17682e913d547668ec911a9d2310bc7484b9f8ac62e7c2e751f38aba17a28f7c9c5039e291a5d9cbb31a451dae3b5858aa3db120c27651eb8c621ab2129c56104a547a61748a209c1f0ba4707425784ae173a8f3c2dd0be11c662b18718a273050489c44fb89f213ea8f2c4731425478e1b78450a3c300c40f251dfa482117a8eec1cb21e9476e329924ca3b3075c0ee8032a3af0bb448051d585da23f28a9d153155d474e1748a14a2c3458451951d185da0ba44f151cf931e0b944b351cd85ca2912632cc651489454e17289fe8aa3454c5144257a2161c22129c2530de21b343718c0104ae1542372c6e50aa143d62e790f518011cc6366869f18021cc42204bb39af22eca614cc290ddd472e21884c324aa17c2584c3671611026604c8d2e919f07344674a23a25e288a650c475194126ce4d98a20a38f48246005169896a45a2398c101038e0b4a12dc05500f1094e278858b04a6096c3988550a38712f425f8b528aa313c42a851c198ae1632650c425194135962128c631ac946fe2179006a37b07c428751bb88ea3f3a8dccd790a0946de05b84d0a36b1be426f51b38de6162a8d7c40f070d46ae1d5836107d5448623a8a87950e448289ec365083e11d489e8d22a35312fc6b046f98c961be28d2c61d0ddd440e20783c68c5f0d94890443f885e0ec423a8365083e10fc1ec862f0d4502be00d80aea203440c88089ee85eb0bb417a51a388f62ad28d0d1a1146611d450751a188f611e4502519d85ca0b9c486516d80c6019409e4b29a2da11d423d8b28a2db467423c916ca33b2c842398b38a3374454297516d88d62d7a594c46f1651354e2598119090245b42264a81891a12ec540495992b20c344f0448f89be354c24751998afe14aa682cd050d85465e1d89186a32b12fc25e8a10a247448c2e74e859d0a27ba8c7c0dd05693ebe37f813689bb02dc26544d789ae420426e8fb289af136426b8faea31b3ec483f84db210d05e6042808302f1448e20f912288970ec4225518989762a04875469b88de1a6a8c3c41f2191461608c817aa3030ba48b0517b8a6214b48bbc415222945ce29d8598a2e314ec2d3448b885e122a8b7c3811a0145b62d99148a2d7117433386b4a173428485c83951c8145a62ab86bca2cb0c4c45d511786ce445a78ec4bd1e39458e18f924ca2c30b94571515b809e037404e5157898612f45af515385ca2b628a5c961062a) (q (ReplayFast.packedGroup 6 0x17c328833f040e48724d8c0d71cad09ee13d89b11ca509ee13d8e5b03320b6c73049b184f6136616f8e5a838b0714126427ba5e609ec72f821b1af61364983930b1cc239b430685fb1cae0ce49388e6884f709ec332c0d51cad136697981992602394a13dc27b067e395a13dd30f236205f413d86630cca488c2fd930b1af6395c0d584d918fe399226cc9b11cc233c426c8e6c99e3066c97a44d99cae136473582dd25c931fe9798c7f0a4e39c49808cf098ff030495881fc84f70a2c97992fb261a09ec73293051cb208c428f85011cba09dc63f427ba61a4c3c8d892f3136239849828d7b04f639624d8c17d033206540ce8e5313623464736530f8c0e4c2c6bd930da5ba4bca985d2f31cde087410c8e5f1cb24c260689250a60b08647375303843a39ba13dc0d1066e09ec929824f04a234cc72e52f3a5e64c1405a8164a5e706640cd8e611cda4c0c97952fb83fe07dc00d80b503de35ec73793090cf64bea984ce6f0a3639c497e8cf19ca606640cd8cf0a60f066c982d2fd1ca54c0e97681faa6034b7497e52ff84be0ad297ec129026d4bee1088e58a4e3034c938414b867e052a97cc21f10694bde3af92daa5eb0b7472952f38bd639c296cd2d91cb54bc61cb8e6aa5df0e6473452ed8a3639ba975c39d1cd520d628f883502b14ba603180df01854b560c1827b0ca10a6603083f90102035c1c883971cc639ac026875f1cbe06f497386510c7a197c9708425067e0a6c14c8207041a093c72d92d51cb14b9e0c092e58266394a14ac0811cde0e44731875f1cbe06f472b80d707f601840c2865125c906f613b827904fa397472d8e71037a087c14a52e59cae136c0c283911cc639bc3af8e5f01ae4b8e31e92e1867e06aa96fc51f1cdd4b7610f8e6ea5b70e447314cf18a2e3982349c07f19e1000e32886930c0e000c41652d9873235ec1cb92d79cd604cc16f8e52a5ab085c03c45178bd639b228ac5170a29389e96a8e270732427a96ac391072a38fa238c559054211c2969c1ed060e0c344e352d1863e0c845294fe1863e3f82967c31f064225a2966c32114a12fa66568ca307ae2fa20f6c30b062207b2965c4b507d54b262a28596a58f17942e285c725414ac60188158a5334a646ae4c8fa56218ac64752c5809e049a4d1c0530b8e268a961c057024d4b0626a8484a57f01340f7529185420a9494852bd80a649fa95dc35106f14ae67ee82111be917562ea8c329043208469152b787320e4471552b5890613223b2c01b00620de23a6c12325691d263a68765060e1d2295ac4b302f14ace08b81789dcf10b4236844097d7020c0438bea97cb2f94773474d860a0c443a65239817602e40448085247143de2ad90f6a55f16d42df852a82cf059c7474d1d8b6a3472951c5db026a1f3e3e785989b3704d4168471b81621c6a438c8711b3537de6f1854b1bed493e0ed90529e93156435e401f84e6007c1dd47ff805e10e43ff924f0931322e7a48c6e98f3037404f447183b609ba165c2cb08e121be31a813688e317142e48a1d251e21bc2e4834913c231e42e385e50b8a4a8c19f847119154a8e2e385c90692278463c85e50b8a341c238c48508e213a2437c2ed25464abc2f284e90b92284c437822705de2372957c5e5254613a408085c50b8e4ab6242813ea5572f5c61fcc3f1ac54aa60998d6ca54f0a7431a52a3a51e17244f0929fa53e0d12950c4e9090931e619c833718f149c626d8185035515d69388574a53f0c5c238529d8a6a14fa946c425143533061cc839f251a352261fc3991a9130de61b8cc105be30fa94dc5930a8d4a661cc8d44986f0b7416d8c36a52f0bbc46d529581a60344681529388f62472948c5c50b923a12947c4670bca17142e384ed16511f5e0b487d68377172402581e70376078c2f18635002209c28c9d19309f94a3669a805924fd4a26653839919594a1e1d083a31a59343e14382791a1d4a162e285c716514a0e02686a4a4ff171c352527d8c6a04fa8e3d1c70c3d0a7e14f82748f1f171c3c7527798fa14d20dfc1f7037e446a078c0f10065298e5d38a62a4eb0ec41e5909aa4df0b0488d51c18422084c8e08504a4d3016c02e80611b451a560c3817f1b2906a626d81a886770cec13d8694a4a749441079252a3bf10b492684bf08d2477a933c4a3095e055a06dc5e704e1011e02380daa0b7416c1a8800ca4c331cc23c8f48a257447c216912a982710c4609525f882e15fa92ec4b308a140160b481611d013f861908a548c4f060c06b86269ddb3bb4101820d20093bb67f082071fb93ba629e85da9dc73b8c72d4ee79cd63b9c0b18eec9dc73b8c0b18ee8a4b700bc09648d3929223ac0e788d2839307240e58a3aa4a300ec92852598ac6378292bc02b06ed495601b80411bbd0a5628d81f884ab095413b8294a4a74ab414a5251841e01ba927c19702a93a0e03f807d1d05492e2ab8868858b00c401782c4a31b037c1a442c5858a0d520f9c507036207ca783c2db1e0d1cee16f873a93cb0bac17389e489af135c8c6500b837a07da7a3c2ed05d227720f4c05903d13ce69138033021a0b42339c6730be13c7e2ee84a90d793c56210836718af162462b84fc9a77047c16a4d0d8b6a446a66bc8b7068e15a469d8a6a999b2a0c16d88b690ff159429a4851912220f4666829d10a20c1c43f4ccd8692) (ReplayFast.packedGroup 6 0x3c643e6c7cd13f6139c2338483148a173c387860305e21de452147cd895e1f324fdc2f1148613a4256842113f5275e27791bc85e31f341788c6c91cf35e427e447d8b9644ca178c2f108fa485452242f193ae239c2cb847d148a173c38486cd05e214e451b8a3d09de13f41b48b7714150bc623e8a450b9e1c1c44c84b90be20c5c1a282f091cf28642af847d148a12e4055847d08e6291223ed12f1432239c23e8a0b085a119c25c8a3d22861aa434f8c8d146d239e51b8a1911ce27ec57bc4ad09d9239e2b58a3d070213bc63486cb0c3a14442ed853d03e2239a4ebc4b90bce155c51b89fb1432275c52284ed06ce119c23e8a0b22560e0479a49d78aae27ec51b89d708ce095c23f8a0a93af179c276496388f2095a24bc497216d0bde4b1830713ad0bce1b9837900a64422178c2f105e6239c17b89ea90eb21d417282e915ed2e5e5cb8b990ade2e6a5cbc5630ad22e5a60fc4ef1ac22f866658d0097bf30a42c44bd58ad210425e5c36118de2d925b6d20322352d3e63886ca961b13bc6124ad5808e04da4dac2bf0df926c60f181e70ab24a2a48fc1810481212623d841b098244921d6c3ad10920c0c42343ad861a0eb228ac40f0a292456034922882ab05540ad819709310f4e71283d31c451e6e61c8f3c8eab1d543cd8914808700dc02080431ba920d61ad91148db3060436c479b86ca247a3aac369123d1d1e9048c6e8e870fd42538ca907d91c6e10d81f88dcf3e4c74782591f311a4e7408f6704b23d92345c20f0f3519ee2018ad48ccb434c853839f1c9119767e08f8502c63b52322c04f013d18f670491608c2b109420f8b0c8c174a3450945f9a572082c1018dde8afb16942d790fe8aab00c41254521805a00640f245178aae43ca1b8c3711a5114561a88ca889b32d3c25f8b6c8997470c5b844ab8702144a24bce27073e38ca208c4ef18ad101e13f869287df0d8464543838ac2162218ec46d1d190a661b09244852f257418389d0852b155409b427b8b6a2052128c19d09a109162ad8c1e837b06540b941b587c62f62004c1b51ca6002497e400b84ee002a0a5ce6303f904ae25583728043164c15c400f8c16183a005c251052d002673781b51ca6145473489b11cae06d4729818100ba0a5472f81bd048a39c40048e650a321d541ee8c7f1cce39b45e584db25c500261228e711cd2395c14c8e67082206d4729802104f6002422d8e6d001601f472a86e7092e1fe4265400b852a397c0de81b51ca6017472b81811cd226c41fd86510c7a002422d8e6d048a39c414c8e67082209ec97084d509a1002672b81b51ca639a44d882951cbe06f41fd818107de002418e800f0706141c0fd84d880130a5472f81bd036a394c73483fb1cae06044d883ef072e39ac1228e710532399c2088009001604ac1c191c50a0e15f4320867b029639b2122ce69080e39949788e65048a39a2203ce6907fe0a5472f81bd1362395c0da8e530302017419f8cf11cda136c20386450c7a17fc328875b00fe081c72e900b1cb50a5638d81b51ca6037c14a8e7103de007409c85171cca20d426c45179cd20dfc122c24519110a567348e5704f617e414a8e650532399a28ac21f09b1101e33292e0852b10449744245a5ba395c14c8e6706fe4bdc72f92db00c6008402692bf246a02dc0dc8d191cca4b647378e570532399c044858704fa018c1fd8061136209ec96e82450bfe04cc7298181067e26d43a1900d0e6d091672b833f0eb506d6010827b025903e61a787548043008472a924701f2398207ac40717a9008607a8e5309b2008401681fc804300b40fb82951cbe050428b80f51ca6061c03e81b51cca017401092ed1ce2091496e8409043235ec3288e590c0e494214ac02d260607da122d14d255e14ac2de80fe81fb03ec07e82ac836b03d472984d925be03d4729802d03fa136207cd2f501eb09ec07a832f1cc103d607a8e5501c600b40da82950d1603e420b8411048a39b207cc1b501f203dc5f08bdf0a42145473745218b0606d2269c48709a50916733874705fe091214ac1b50a2e03d472a8189052a396c02f807d01f203dc0108be117be185473483fb07f23994733852107b906d60da8517936239a2122c24d1cb906d673880f51caa062414a8e5b00be01f401080e3005e00b41268e5d036a0bfc32e82450a96399c77f86150d16054c243910d0a2d3bfe1ff8e688cbb01f401080e30cba47f4345928102a6102420284871cca4474733429581f203dc0168be117be07f414a8e65055b148c29485c2852b00b40fb92dd25de35ea010ceff004239c4141927b1cb900860108415082e10447348e651cda399c1cc829480433bfc0108027005a09ec061824d1cba09dc72f92ed0afa0ab40fc4eff9cb609fc77f8e5c852b0a546bd4e6380620e2a2fcc41504f64ba400b85f91cdd322672d8e6925ae0e5c732467b9cae0a64733840f011209ec33d8e5f01be4a942c98e5b0a1639c233dc507191219ec68cc20d1cb119ee33d82071cb5322672b92e70a0e322472c81330cf613647294c89837a16142838e570532399c1fd89b100c2018c7318d191cba3224738850b1cb6087c5f14e63881e022413d80c29a3301fc128917499e31b547378c7f803a17e472f83571cce02041a78e631cd20fe497581bd1cae035437092e70a32147c7388e5b0b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123602c86a488bb0c843c64447818e302a1bbc0c901250cd67a3915285ff2e3c62d88c8851328e41748b94821316d42d68108831b0ba451c415381ee1aba084c5bb0b82071207dc155093d02a607d815a806b119c23f8565222a104c5218035058204240a980a906fe173c38386a700da0ba450f406d886201b20a9c4670aca44542098a4306fe054c0c685cf0e0e0a2417489ce85132264190924c83870c842f84153829e17048e98c8b06c244c417489cd061221920a7c2e905e104262b29177222a02dc20980350582070c521801b02a60dfc233848105120aec0a7837705fe0cd40848b06866b107c8cb927509760d9c5b242ff96d22c6c5c984bb222d053e2b29115016e104c01a82c10386290c0a9837f08ce11fc24082890b8212c42238451066a053c17f8b9a829f45dc2b2911508260aec1bf8069021202ec0a7433586c210941d286810c4a1b3436284df09762f2c5b442898902290c0c4ca89060a28a20a9c48108fe2dcc5c68b5f08622e1423f84810576170427885d90c4613f463483611622111c69440a985d2284a036c4c308b900d601a847f090201a488a80bb18e202a40c4806d08ce054c15d837f0862130c22e86a90c761acc37e87230bda1524874406d88ce054c2e0806d16ae322c1b083671a522bfa036d11508260e2c8bb856508ce12f42e0866d232e0a2449d82ff1602264c8ee80ab00da14e448842ff8b76171c3894289960a34a41f78b6282a70e2c283815316b61fb43f784bd0cda15e20a9c37f0862130c0a941898716141c88a83f708ce0dfc17f882916d2209c5c6843109761174354863b0cce1acc39186c3091a49348768baf09be0a240c480d7084a184217fc565222a104c52180bb08ce0aec1bf8069029e10c417f8b2108ba1aa46338b8485ff01a42b291150176104c0a7917708ce0aec1bf824d0211053e52185c116be053c1b8922714fa0c1450e40a98aca44542098a43017645dc15d85c106fe01a40548d2906e20d84913824d05fe319419a843d959a0c2c50e433588ce10c40848a9316422b8c5c2831b09e219ca17fd1f708ce0bfc64582ed15890bfe233863d021310c425d845d0d521acc37e90eb0a92153482640a98aca44542098a4308ce0aec1bf810901520bfc19a843109761174354863b0d661bf439190eb0a9217b219ac467097a10f45549263066a1c2a21ec4bd232d0bfe1bf818d160612f4891418d886212ec0a9c45d0c762a72054c14f086212ec0548b1b1a0a30c20a7d1fb160e2c848c340a9897610c4054845d155e18ec39185f106362992084c565222a104c521846706fe04245c68b5f164202a4588410982120bb456f410982120bb4561410988ce0aec1bf84310212130c22e86a90dfa13c4587410988ce0dfc08440a9886202a2084c431098602a68b58c12806b01a488a80bb18e215942098a43090211fc233803516e6290c2e08b6f16d6322c1b08d29161101b6867854b049a412a01ac4810aca45dc88a841315fa119c30a80ab0aca44542098a4300d2119c2409177017631c457e85330c2a0fdc06080b70b820dfc01a8d2906e20d840199213049a25bc07180f7031a498c2e782890e1e18941d283a7084e01b47ba8f870a960c84542406d80b601f494091a702a6053c17f8ef2806b31c41268a431616119c4b78b5501ce170421e832f16fe02a45bd8b7d127647441639227006a0424314806d029f053c3854b7f831205fc7d94b7d97b244c40514b0b9df23bcc5858ef496f73b5c76e8b0b1d752d567ba8f871f162c2e2a5841f16151856521861516fa484c1268a89064241ec2a5903c8c2b484c5448321211914ce2b291150826290c8bb853316fa2dfc212856321b114ce2b291150826290c2e0837f0c2a34a41b0853316f6322c5ba4533884a14ca30aca430c2a449257ed1150aca104c52180b7090211fc1bf8b551642119c63d8afd1612315a57ec4bf083e2bf263dc4670b9e1c3c31283a516123c7425f836715f92c265848b6a98e3043c08e803296ab290c240847f08ce17042238d2906c22d4462b84bf16aa322c5a64c5796d62c846458b6e888f12c4223811d02320fb468b83ea8fff11ac6ad425587821ffa065c0cb04a915f6256857c9853156c6554c1f84c2463a5ccc24f25a5298e25891e294c3020c8f8414f82c2053a522c5592459290e2528a60947b01ec7414a37832645f2399c5c90e6528be2ac923e9433172c63d40e980ba03a22a8c56507e1041e8e885508153320c0548106877706541dd4497892e389c1cd83970726389224bc49714320e841ce8e30943342441d18e20892f125c84949eb86da11dc53142f185e249ac4f5478f897e32fa313c5590f1d0bde1c084ef03e21442178c2f71486189c52282f1145e286425f866c8c4f28641788a2f097e0bdc3134a0b85520d224d8c369225521261c084bf22550bde4d282f69017156415289b124591a6e2b48bde8c4f290c1788a2f084a189c39191a9147a11f42408a371942282a313c2f10d3628ba2bcc47b0b9e1c44325926301560a24892884909c215e431342f185e22e646178a448f9b0e0440542f194322e6452287cd09720bc452185cb147a0e0460f8a3691cf239c6464b9994322ddc505846d1e324a7c3e649fb88fe20323e6c7cd13d60c7c4fd82f114862f7c2b48a3d17322914241847c9733) (ReplayFast.packedGroup 6 0x4962f1859c8227049408943d784de0f5c13847a7861e0eb204bc019012e18a20adc5e70b2d03be077815a8227044c019479f85d246823bac2c3095e1fe411a8517008e1d9e86184e88eb3026c25a81768e83155c2d8473f895e05d451b81388b7b12b463a43d780a2079a1e9cd3b05a2077c0ec85c114c61cea1e8c3d319ce0f441eb8d868a9b089414a44e78b7a17042a64495832a05d221dc4b313f6046423f84e7092a05d2051c0dd0145005600a843a877700541dd44fb802a13ea39ec01515591cee00a8f388e73005491a4735802a489a382c0150e091cbe00a9126818700540614033802a00ca396c0a301ba166a394c6030ef11c2e1098de88dcb156c35e46b9862e227a359c55b013609ca252d0ab213a12247c14453802a4762088c015024204421e9c3d31b050c9e1ca901a863300ec48f42918e163c1c78440bd895a2de200ac015017a30520d6c21104163f6a0d3c2031bb902ce0d680a5034d01a611d86e480cf0da427788e680cb12945d240638d4613bc60440258246415c92e4015802a0bb400a80b322da02f4193879f063201a4229839500ce019403180250d7204da033c06700ca02fe3948f2a8167005405e80b3065a02fc29b853d063e01a417587390e7902fe05e832d002a0c7c03480b3017e0bac229853b07321d04148855f17bd01a6034806700ca1862148c06700ca1cfc2b18c46817f02f41968015063e02cc05f806900ce1604148881f0e5a1cec1c087f08523150c00a831f05ca019c03280630d661dd4397822903b61d641488f2705be3fe2397c543002a088c829830f0e5d1ace03386b28e530b7c80446b38ad2310c39646198e763cb2229c06700ca018c6f382df1b3d02ce05e80b2802b02f400a80b3865a1acc30c4015816600547858766816702cc29d87b308a61efc05f80bd00d2019c032832d0b021e9c2b483810e763122059c0150ece0b9c39a401588a61efc059806900ce019403187290e6a0ae43d887df05de1f0c24187a7002a32642129221040e37ba3efc72908a602cc15c873500d2019c10582131ffa0e6480047b18e521ec23dbc2071ba51ec63d884530f03151c3a7c47d0a851ca639481db0e9e0c1c3c047298f02414c18487288f63114c059806700c61cd415c8bb68d67019c032862d85ba0b6c790461980ce0194291c6b32025114e05e806900ca018c3c083270642114c6cf8f2d07323cc2229c5230f6602f4193806900ce114c39d45238a4601a4033806305de1cd429c822d038e1ec43db867508ce43d2291c0bd00d2019c03287c30f4e148c2e5832d0f660e04294c73b1e5a0b6c78b45238f8630bc3f3445387021e9a228cf6910d6257a21acb97211d10367fb820b1c010ab608f82d50fbe0b0c1a481f5802204dc0c5c6af068905960b2862d256e38da0b2ce4321460e5485d4145849a09c207fc975062a220207ec17501e305ec37f8ad481c712cc2294045a11e41f42a5903e806b179c0bd400781fe085c0b2821b008a159400385e30bca0fac2068046800f445420983f70a4e059410d856514fa018c03981f5008a020c01985230a5203fc3cb80f101fa051421a815f000e00d42cc8484800f00cc07185a7055a2ca4853905f1f22434c86e90db219a036413e848903160f44003414591da1fdc91784ad028910d610b87f7245e156c206d27b04dd01160229114855b10d449d404582ca086c2068a7d03ea01cc8888413018203fc3cb8451025e04cc30c86ff01ee169c275844f055a2ca46138d551ad634c46018d5d008a31aa228c0ff081a059410d8a7d03ea01cc20980bb0a4614a43cb821700c6114409a80f10b4e13ac566445183ea103453e8413017614a409c8451006a217a4fbca0706ca27da42fc1390a5216642428c6d05aa09d41a4885e806b171c01a8435055911462f3859908a24a8250fd19518ba287a566c5c7165235b20b2d115016e059254ec30512d92a262f5907e94fb08dc006444d87fe102c20290c881ff01341a780ff23fe0de493f9115025e04cc060812d01ee186422685e1055903fe8ff804d24fe0d3c03183790d9202ec05b840d03de07d40198c71086a29f415680ff248e003253ecc71006a04e210bc1b9042e07da215d0a7217e0e448694093812610aa532c07b01023a1a30dd0b70b0e4172049c61b0125290e03f807b01023ae2228c43508a103d603e80f49327264c56682ef11fd264e17682eb126524ee638844e919310c4559443b88762322476c4af02e9232621c803282a30c3c184815111d9226e44d894905d62baa44dc2ef05da2412419c83305d60bbc44d483390860bb4419479b98721e6c73d83d71e99211e2368477125503ce07982e290530844416482786120c1443947ef970612fc5b141878fde05fc0c38f008fdf337477d46958d2a36bc0c08d928fdb076c16a4797843e4be428f803103f11e360ca87ac8e272be41b48b128e170b7c62646c5a15a410c2a5909c8d7f017402f8f208d670b7c79b40f180c601240784673860a211a025c04b0f2d19b618a896c8cc306641a292728c2b18540b9462982e605ec254923681531eb405480bd094e09549134615992628da308c07f00f63ada2f6c36d11ae3092207c197081e453c0178ce28bb316d42df852c8af31afc26f454d906a14d22a4c7570cc247d2299c01724ad049e017801d024d)) (q (ReplayFast.packedGroup 6 0x22de2e4853524ee306c62948b3a36a1632457c2d105aa17042df81c709420d7c1b0806910f625d4545487b9f9e2ecc5a54069933a2cc40348a688fbb31bc36586b10fba47e48dd47dd964e29bc3ee8b2e909722fc4579119114d20ce4928947223224c2400c8b716811ece49181f116811cc62358b688e0f153c5ad8b35170e019c5c046e397162d9c4118b448b3b0da48dc8c8c8a9f10942c686f10dde22649268b2518c62d82239c6e106bd11b62398309117211b44594473951e2a14236c4bd19410fbe1a483d3868a0df6470832e854f1b343718c6f2356153a04fc2a7013e28ba18ec32115d909c6043808301620ae413842a1823e0f4a071c2ed01c60a8417787b312110a8607191f68533021c041827282f713dc2b791bc82a30544419412182420c0c2ce40e385da038a09dca9d02f5038e2e6813b01c61ecc44d417b8b9215643f681db0542492428b811b04ea0a9c04f40e382f604ec07185cd063a0a6438485cf08da1ecc4c9431d85de0c7214cc299085a1cc218ec7b311f90a6627886cd0dfa300415d837c84673a44464417b827626dc0bd41ed89e2464a0bdc0e302760bbc11990e70b9e1c24366829902f621ec6398af882f7439c2e787090d9a07b434f817a8533173444d8c7311f908ce09d90e701c60eb408f85cd0fda34ec54b889a83db2b146398ab082f71fb40808ee705b104ee07182e91001038e09d84af01c6045c0bd81750dfe04dc3d9863481c70ba409d89e11c1e11cc2e692611ec6046423f83ef01c504ee177813b0b9a18f43d98902827708cc7d485cf0e121b8c366813b12d62594600884b038e414c0f6413b84663ea42e7870902760a64562413b8b9a08cc177896d1f52173c384869f0e0e0ba444a810112ca04ec18e496d9ec623f408b87ed12d90486090898492d71a7c080811705d2277c44a89e085332aa48858ab08467439c119411382260b42119c5cf0e121b8c36681190b9a259427890f518de0a640e3836103da08cc6a3833492cb17344358e0f0fda226a14cc299116123d639a911a910b107c4fe46838d061ce412242a78ab20a9c084826e863b27844ee831d13bd0e0e212838290f30c0c186896a90b325fc1838a4890af0c0c536484ba1ea13c464581c706c208ca414c0f705a11ace2e286b28227170408941a981ae06a240dc30711e9203e01d882884ab129c12a480d80fa2992001c05f00051cce02d8ca48d672fec399468b80761a2a06ac0d525a919b60689252835306140d444f393f6203a119c6b304661f221b1c36309e613f2284c66d0f660ab42e6880d0a122ca2406c66d0f660ab48a38c5513b22162336c7b3055a17343368815022e414c2848485027e04e411081530681142608b8345095e1422336c7b3055a203418a866d204603fa406cc550f6519b640683090cd9203643c830710950c564068315060e2212406c9790612215a3d9c96508ce1ecc1d688150b822034905830d241d1ece0ed924f1a7611e416c473190361ecc398496592ca0eb44c59053152e21aa4b2c1db249e34ec56f82d9204625924b6c96d13020c1c525496d861a0c0c4b6413b89e204ea52bc89106122942398c81b149904ee216813b0e61262e57e898b060e295a57ec30d060625e257cc981062a222a56fcadf112f295c184889689cf16cc2734adf861e0c0c4424ad5a492076c14e810904550a7e2ad8095053d2b3612686b2955b16fc2da85c106be35a429a4a9d8b76492252ec36906ce297214cc29900492a5e0e390f493b31dac81c49b7823e415c67b437187d21fe2089c2c102260dc439a48c991922ac2229c73508a50efe1df919892f723a418288f690a7214c4ab83071395214e1888a9c852b0a5425a89b681ff03fc183830910a5259654b8881061e294a473c8e7110f2764183896490b325ec443830710b125ee184831512f52a5e1818309112526de7d78a0b0141114e39d802d08a5267e4cf830714dd261e0ce832e889309942244977868a25466078199027921760ee8bc2908b2544422830710b9209688f88ae8bb317042da8c7d0bb11f9e78e87e68ff720943fd4975860e26da42fc85f061a0c0c4bb41679dc640140b38f5c90d725d443544d989b212f45ac487b90f6261c449488391062154184897691070c54183888293f70ba474447778f1a06543bb82d082430c1c5284111824207740eb811093a7035c3004121a2360b54090873492bf27ec4e9830712bd044639a811105a107b60f68b99247a254a4a8c3150612254253ec02f0e7524ee476893a81fb12cc08c80fc94b3065c2684987862a261a4c6c98d06060c344bd498d931a0c1c52c48f5862a0c4442e484191ea0c244204a6388e611e4591497586060c344ba47758b92205408b85bb0ee929561b28b16937b26f41838a9693f70c14188897492e7011c0bd496980a201540bd493b92c20c1c4ea48ed86220c144bb48e786220c144bd48e1816a0ad2423c8472525131e25184c709d123367708f8f02c63f1a465c9030616238243dc30d227d21ae4c3830714a5217e4c4830714a9207e41191df02024bf23d3c4a30bd10eb61d687a706120c544b447f1806200740f247e7a25a2daa3efc7df06220c1446647df91aa0c1c46547c3919e237a26ec0b509b91efe05a91b68f670c3c43d47b1834220e22e1c4990bca170a2cec30d12e5) (ReplayFast.packedGroup 6 0x4c41e18b970af63f247ad8e51019e0eca1e1c345137a0434505809d06a614741a983c28a3b444488a857f0a5d0f0e01183310b920b1c27c83c30a3a0dcc1a784ad0a5e497c2744925888e24c474d43c386ee14c21aacbfd07861ddc1a48345137a015493c920106a60d54419c1e5056a00c405b8379222a05921aacbdd00460cc416385bd06e605942b28bbb06a91dde03c8bfd11650f0e1e183488d4b249c45f894887870d4c03c80232402306c4598345137a49e41668055021a1a942de837307851a960f282b5006202dc434919a8787008c19885c9058e07641e1851d82ca1594292835586aa10a21e1c37702c90d4e1a4835300f2147414e885d0552027410e82270a7e07fc19882c705f217f430686550c82446c2df85b5116613541a2877702a617dc1e18535124a111c3528832916712144bb435386a61472330d18d03dd147603c8546881b14741bbc35b222220d212fc13d0cc2303a054c40d085101e619880a9034601e42cc85b522360b4402a8c351a7e15ec1a4920104be0ddc95d927908510dde0b28565071a02dc97f842884bf01542bd82c704be091c1bb4883841640941cc902c84bf0b1c12f837786aa47fc1bc83510cf6103401b84b686ab05942b2840d06ee0d52206c20b081a40d42a5902683472ff40d14079815201e42a14671842608441058fcc8cc706b438b835112ca220c0d8820305f219c42fa81d30082198a441cdd91bc2152c6e8471792ea16dc021887f0362080c0e9871705f121fe6eb8ddb072237520d6c84b06a206b425b8037007639d416f8e9c9097261425b8037106700ec42545b790fe37ba03cc3450bee01e2053c96b1b66378c6c080a71b81069e7e983991fad01e603c82d52236170405485b50b9216ec1a28109023622e42df92770d4a069c1f741ad8422082c7ef8fcb0a963f520d3d11b0b6a17242df85c10b7649dc2b28c7d0f1a2db42338331058e093c4c384a10b6e132c41981ad034e25922dbc5b712ca220c45989b7040649622dbc5630b6e00ec10882f90ce217f42fa860d040a20b47d345b79fd60e7c7f74079868a0d244de811b021a268405485b7016202dc15184fb00f207940188869143121fe6f483911bd516de2db85f7a42615fa2dbc349015226f408689a1059a0ad40ef81d90b9645742fb85b710fe01da2fbc5cb0b92276441a8f250bee13ea4ecc5c90176444427d835b116d26f61688153026d050e0a18e110a9637e24dbc833084a24fc1b4891c81b70dcc63a83e701b52686054854281eb363c6d68dbf1c8a38e472780cd01e921ee43d898584160c9e1938981873e0e6480b4327864e407a4bfcead073e3aa24bacd831b120e446c2496b9b0237bc066896a92db3fcc6278ffe92d736646d98deb01ea37ca4b2cdf71bd908be0fe822e928f37ec12c8dd4815322e40544931819e06aa492c2f90bfa183441684471ce60b7c74748b39bf638b42a58e22915f19746d0487b85f217f4306806f088e034c76783951d8d19761cf83951e8912de17c85fd0c1a20b4239c4470cb90f0e34a887b0cc603240d543778c1a17f417c40cb80ae016416a40a98196352c0ff8331058e217450582f90ce219bc32a85fd241a45fc320860d0152176c2cc8c550af616d404e911b05a204d41238355085215946884355888e3b7c1cf8ec881530ddc054835486ef08940d1cb6d026a0b52054ca0b10ba352c0ff833118aa0274054855d0692088c10e911b05aa17042dd85bf0582042460b8131068a1af439d878d096e11cc2b283c30afe030c0be88af0cc621ec1bb80c90356068c20f81631b7111ce23984a081530f3c42e8a0b18aa02740ff83ed0112159422980310af60d24111821d22360b5412580a902620ddc457c4470cba20b4407884b807a3a7a1bbc66310f6010c06483770122058c3498dbf1b6e33d46d846639afa03ee16f8d808197352c8ff837303fe0cc4163885d14162b5417c809d06f219c432a85fd00620d441e486410cc6183442580fb08ce2db411182250af6091c065839b0746111c76740cb91060e5c6c28e07019637f2441ce451c76152c6ff484b95aa352c0ff85db0b3215ec2da82d1026a092c214875b888e19ee49183991dbd10a671e8e010a96394207dc0fb01ff089c1a440fb86e603ec2f084a701fe0d565b6835384460d2207fc85d06f20d441a5802b00620dcc56a8a0b013a352c8ff81ff0b9217441aa80a901fd03ee505837315aa217404e8d4b23fe07fc19880fb16da088c2bd8353088e3b6c1cc8ed086a738fc706875b1c9503ee42e837906a2282c1b98ad5013a0fc42ef8353069600bc01580311a9647fc0ff85c90ba20d5405480fb01ff03fc16a8131069207f41458429088e19744078ea307323a8232ece9707323a52214c373079e0cc434a887b0852212c26584c91b76058c6c54429885206ac0d184250822197433d8db8885310a40648d8890f736543eec2df1b81104621288b281ff21741bc802b06e602a41a88ad51a9647fc1b081c7059a132407f884b10f61f744de40ff910615844578883084a104407f4009888e00e40044923a18e42cc2a5904492130ed41c78391075d0dbe2b18bde82270dbc08944cba386132a46bc5bf06bd232630e869c917f0da446b8c72847708ec4d048b98692120c5b6801112ed21ee59b887b1705132e5ae84c30995))) (q (q (ReplayFast.packedGroup 6 0x269412f8013069248041a289a5018e04c4053859101ea2eec2af802304b6119c18b805506620b1c0b292bb00ee2de427180eb22aa0002053c013018e008c4d280f500aa056c27486e1014d03d60098023134a0d24063825b059a01542e480f5021a15948bb852500ee0d6a086c013134a008c02a80a681eb14bc0ad84e9082607940189114818f031c2424001910612dc17c8001006e19bc8d88cc71cfe063c76940eb9bea0b7c6d540c78026008c61a8345134a01540d680a781b60592011c013004602965fe82d50092451c33040238026451c1a480a722360b0c0c5813d014e0b5488d82c30b76004c2ca8b790316046c15782a5013a464416081f70b26305c39d81010b7e170401185850662172424283450946145c063921319be0dcc1af837f0149029e1a480eb002604342ca80230316029c063c345027a03d424240a78046004c2c98c1b054a015406d80a70b2a159403b8b7924020dfc08082470b0a0cc4052ca43027a121426a84e30946031c02f81870d2a02941e881911afe37346e3844d019a18020c8c0a50d2a017c52182df1b4a369c6d4840313a5061e1f6820b05be1e6c48b890f08c22442063c3ed030e031c4b28dc11b0236cc1e883cc818f0fb44bf81a7018e24c432086472446184c223819105de058c46388a9114222d41b283b1203107066f8901d073e40a20d3cf9d073e3e820c8cf6b1eda2f1c88240a780260a9402a80db021a306c90085930b2a008c24b8485068a04c405380f58d5606549338b78814f032c26a9269054a091c1988a3d182e069c34a8975014a344c05383f70e5e0674263819101e9069e06582df115d06460c8844c814f03242eb40a584fe0a1c701402380260cc42e482c70b9a22e429b802322360b545b685c10b7616d416182c1182e040408d8467068a04c40e08033134a0d24084878d055e164c04e81ad014a0cc40ea836106e6095405387b3088a1a7435381a70406082c16f8d96834f24bc4a1894b127210b425d9142814f0cc44c38841014e08440d341d581961ecc42589750e2e21fc1b48203128e2342052c1ad0202173405241ada4260e32052c1d506a2075c0d680a483af06b44b241d5819606b4331887f117e080c490891905be32ea011c3490026008c15283148287081c105814283a72594109896c836306c46f783971bd506c61cd83a3203d008e0098023134a097a0d1c1a3040e082c70641a39be2084c801407980f237c2054c0a905be0b6c79940a994e6403a011c349004602a429081f482a709fc1438285208102a60098537004645742e68055068a04c40f280db0df60d2401885950b264804198838b058e484c3a183c70196029443d8037007a0772052c2df10e1008e4d280138046004c0d180a906920d1400880df22360b540d78153009204d40f7822706a9008e0118c550149032e19385b6815340e43988b468047008c4bb40a580260c52011c02305aa446c052802322360b042da80130b3207dc2fc81d3129d02962da85bb0b82150c2a383450f1a0d241458345062e004c241811b02021b8c4c380a50aca12842a78b3508da2e02011c0a90196008c06dd1e106f1008e06d80a906e606c424280230b7906c60d880db8152032c00985c90a86151c1b98379006200bc0f28c2903aa16ec166824d03ea036a0eac37906a2120c2e586ed059e4ad42668b51098902a6054801303a70bbc42040a9838e004c0548b69168e16745c940a9815206c60098483186a16642da82d102020d141a4831705161c1c37140a987de457405485df0bba17841a282372426480403b80bd87ea0e1a054c5470a8645740ef81d9015202f41a480eb85a20b0c0fa40bd8b920b34086840c8153172c05282d10b7e0b0c29a857f155a4442052c10d068a0d2419785f7116e02e427d4079a03a0e54810401380f2004c5fe82d50236463428481ee802701e42848079015206c416a811b22360b04198834903ee004c2fc837318f21d541a28fbb1d9238ac3c686eb1f05004e16a811b22360b0416182bb0b76173419885c9058e07dc2fc81d309aa0d1405e85bd095a054c084878d182e1c0c39d80b701ba0d2c92585d9071a05941b08c770852248c3ad80a50cf60e6430481ed24aa41248168f8d01d6004a0e9cb29090a40bc4a882db211106c60eb8078814f029c6e740a583aa08e401d81b103a617d41a98609014a01ba11cc2df1e1e0e6478641d5830e069c01d835303a6075411c86e70d261bac75343538c9a17d42fd8609126211ca1a0c4eb0946053212fc95104be0d020eeceb51d8a152c76540a98152142403c40a992ee01e40eb8349068a26f41668055021a20cc2e6848503ae008c0ec85bd069249e40eb81dd17ba0dcc2bd81650aca02a20eec3730692008c2e48c1b02ca15941bb8525015302a43aa86c483af1734284854680f3075c16a81dd026a228c0eb82d5023607748c681ef026a04bc03c835316520d2410d83559eae0b7c81741dd8662075c03c82d50236446c1608353058e07740ff8231045a0be4154829d1a6619542fe81fd013a190430688b303fe16fc2da833109aa0d1419792130bee46640be8565124a10a20eec2d50202446c160897708ce07dc2fc86a483af0d540ee81d703b61ddc1a48345002208544de8247059a25dc1988345137a135416381ff05f21954320835300f2) (ReplayFast.packedGroup 6 0x9409081c516d9048609d84a9075a4b4409d8499131a048425c8ca080d3007c06580bf069e00940c380010aba0ca42e484670dc232e409d8069038b08940e281c1931a262c2b0885e80d30ca401282d5020221ac0e0906520d201a426d8fac83832974183823882774b3c183830d131a04844c5813b0896293a0c3c34f00020ca429d8b29090a038c052d21b014a41fa091c857157102fe00f8001065202fc00681870b92048a0c3c0bf003e067c40a4123830e0dcc09187ed23e5067e2e088d6817f007c1a88025000217240fa924f065215740e080bf0756119c65c819e83eb007c927835103ea007c0b2849683eb157400f8351004a0eac00083290b92119c65c819f02f305e40ad41d184f615ca0e0d075059e420a0cfd2d1075a4b3c1b48307061a04842458a4e82f3007c0b2c22520a5032e0008329003e032c08d800d02ca12d49598111069e00943a0800101c60d64194857b1a9605e20b2c01f0196046c0008329033e04440148087002e009c5f78a912566179c2548beb01c605946a5882b100a1f543b08c0d0f45067e065819f082a352c1c6419f803e032c1a7802506b2046c000832901c605e690d819f0765046e04483570221032e00083290236003400f80cb096a16c40bc83e9246505e600f8815022e17042df817906be0442078d1690b5e3f42065c01f01e2032c0d9c27b1fa1067e2549219093e105c52c4165a222160a078c001003e046c06580e324360ca4000924f01c6414c08b800d0b920594078802506aa41aa0b2c58f02ca061c2f440cb803e414c08b924f102a032c078c373030e03c42e940cb8af6000401280ca8237007c08d81170f9e046c00f88150b6a3f4429d857a8237007c829808902220d4408d801f011204441a8802509090596112815a8197032c17c81c081970ca428d822502b60b6c065413b90f2216208dc497044a02fa077c321063e293205fc42b017e428c1cb9096817f0e741c990ba813f030460740638236032a019c13502c9007e18a81db013e2db418a92490b6a027c7e881f510ba04ec2ad8beb08a61fb416081db036600cc0778d3b053e04042dd8001065204d409892b5033e31d423380630af60b04194801f122a07140fe822b045a074405f422d8ac62a5418488bc8457132c619401f8ab6056c1a883e70832007a031d2d1075a0da403141f590ba0c5409d855b17d6114c3f692490582076c04f81b3006603bc69d80010b6a3f4408085bf0b820ca429d917106ee0424233813502624ad41158273045a067c1458a61070a4abc1af855f06c207d419482c39c3a420c1cc907483eb0eb422286a30c06162c2b341559c3641cc1cc908080c74b441d68fe100c6111209dc31503b6027c5b68001062a076c69d87ed020249242da809f1fa206cc6a5813b06e60b0c16085c1065204d40ad81350202093c0ff8565071a02dc3228155049a179c139415582760dcc194815505b204ec2bd8373065207d40e242d99c263afc5e78a7a83eb074411b8563048d07461b482d8838b387c836839f210906ce2418b6c8277117496883ad1fc20da466986d30c6e111423a830f14ad027e18a809f249216ec2de809f062a04ec18a87ed0202076c69d800106520dcc17f80e306aa06cc29f8b970af642b20d9d249058216d42dd85c103b621742e482c70a0e07140d98fe2838b07d40e241b3849e07fc63c824d1d7e40dc02081b303a219242fa917f0c1233b42239009035e384a0fac7f703ea056a04fc3152492027c000885d058200cc0ed8d3b0fda040419482ff01c60eca1e3c53f08690ece2428b2909922c8484342ffa5a2486c1d683b306d22a84222409f862a076c69d924905820004194885d01c6027c90d837305fe0d561a98355167d0bfe83290e105fe3eb21e1c4831dd10efe4008b448767486c23c83ad863e196a1bbc4f9223a0efa019c03304aa009c39d435586ca0da458c435386ce0da457d432795320c1c4df431580020eb217cc2171a390b3e1c8906a857741e481d854b21150a3e071921a850f17743d3427fa0fe38641cc907084db38641ca90708067095425392390065097e4e283071549096e02482d4838b07141364205840a0da48e38b34848f295459e423986ce0da44c8423796760d9458a420597060da459b406980d226e41838a8e80d32e2445f8068817b17842ee85df001a416c05e41d3908e48aa0a1c14303a507d6118851f045107061b98164818f031c0e041e582fe06041409179051d077605b82b483af039c08240db80b2036a0eac4891c79056e0d3815b072a0e7c83741a7a0ca384c1cc9062832319940c883a1073a390a0c8ce2b0746428a02ac42112250006000805517fa0b52000c1170001063e0ce8c6c82271d34091811283170da48904187896612d41b940558002045c02a415b9c2a0e4470b4001855a000208dc2df1b4219746848da2821b02c415a40f58196081c4c28e071c160e4470240eb9bd60e4c6f440c7818e37bc1d0901a818f0e8c1ce8de8814b438458e8b49233a2e3a02bce4d041640c2007c00f0409008e7148d251c69004e02b83788003004c05280230026172402a80010236446c2da82c10b3216ec19889a5228e0d241a2825f055e07dc3c68485013a17e428b83730eaa029e7dd8f831d921bac7154001802601548a3800080ab26f41a240018026)) (q (ReplayFast.packedGroup 6 0x8b21bac36919a50a7e31a81ef009a0fd211bc211032d08ae1b48367154d07d6436830913a9069606481a4838b000407ec0fd0692269414e82370389053e25a809b02ee491c44f40fd82a207d40a7834501fa0a7c505822b054f065460a41f582a2053c07e814f05d207d20fcc5630c3e0a9c38e414f83f2054408c84b502ea1bfc09c8467029e0d841ba84950689053e645814e83f307e40a8818f868a063c60a4371896a34bc0bb810b246d07e60fc914706ed07e61b88349051607e21bbc2ef0fbd0dd625a8175086634a21afc03d123d09166b4824484db16bc5124099822a026212bc0311d3107d6136830706be09b40fa830704ae272a1b8c5cd0f3d0d7e4e8847713950d4e1038a82846f0ba411b415186a617340a887fb06a7000417482ef06a6350c184882e86a7315400a8224864f13bc8714315a02a4b2217fc36d0885033606685cd05fe054600a815085ff03343fd42f985d20bb44f042d991c60c4c41f425f862620f2066c00105de03341748239905e0c2446a41db89de19643358dc514d50336066801504bd033611c847b019a076c0ff8331050f0c4c428425389e2158c78a40cd8472076c00a80cc8473094c189830510ee076c0ff833104a60c4c42885cf0e22192c38786250e12195c366823884a7005414385cf0e12005412942cf86ce1c4a160c4ef22dd076e5bb81da853f0aec174829e83b7000417481db05760a7e94b8963053d0aee1749106853f0bbc46c41db96ee005462a81da84bf097c3fe42378ed60bc20edc1db08a2173c11b8708852f48c414b415989de0562001c20b00050a3e2ee85c2850f218418489c884f70c4c182883084db25744aa89eb12ad097e18983051101094e3668d4705e108e66a78238847715a461e423988f630c420f83671a8e12f425f83d9077a0e9211bcc61038105360a684ea845b12cc8c241f991ce2e7c178831103f108ae2578c58844b211440d83130ce5085e09a8972840b0c144b841f9860a25e20fac955060e27220e2c2ef0389076e23c81c0838b0ba447441c190c60c4c7bf41b381fe04fa0cfc2e9019b11ec8f24093819a024a0cbc575088d061e07783811fc105e60cb80c282cb0bbc8ea415b955e2bd41d88ad880a30144224415983e21164602413b907a0c244784123802a07e469f926e8243005c015837907e5046e93691410935044e277850e82230c7c96640cb895225ba05fcaf506062a8a052cbbb0b2d02262408ee8804b0224012826c8113418c709839b20cd01a69128c0e804b0e841c98e14803f3a2c00f9065072e418a00fc393073a41ba00ac01f002a1dd401240459e060b7c7cd4025803e00540128bf3022100960128015003e17240228439050e01a404487ed05a215741e08371033d022608b801e80d3046c3709218808b011400a801f022e120c39f4045804a15ec00080e30652486c1e34025803e20540008329002a352c00f84af02be0094927811720a62fcc08881750dfe04dc10b82211a3a155408d80e324361afc83e8fb5210640fc79b905503020fe48cf4025803e005425781170a9a414a00ac01f00020054088801701964acc2f380e317d612d42549157011200a41ba802500d206cc6a5813b008901a600f8015022200048ab92b3095212d42f38beb002e038c01280bb06ea14f429d813b02b20482012c82b100a1f54409843f0fc5005600a80252492042423840258002007c00a81b3019601a4071921b065200941a780a5017e423a012c031049600040718329004a06cc90d8327165212148338123207501a600a80cb00020ca400f853d0a7201a492780e302260d3c0b28187017f2a7c05f83071385044e00a81130aae007c018924f0002032c12580e300d214f429c8329004a0c9c0bc81c106d24b2c1ab906302b6217c285821f201107065a3856f168505e6836904102470da40bc4113803e00549278001019601a429e85390652048c1a78373116208940898187a0ee42141cc8e1e8247038c1948025064e0d4c836811390be02fe2b7898a80d3000429e828e802b032c00f8069002a02fc000832901c60f1c7fa881480d301a400f80310226000443580cb00d2007c0188113024600541a78361017e000419481c120ee414c0e382250a0a387c36686f1073216244c64179968e08ec5384123803e01a40188113000221ac00f80cb00d200c40898015017e00041948123038241b2091c0bf00d2007c00a80250062044c000836920a6071c0918c01077d048e36686f106d208144cf83bf0706048a090c001065205e205fc001003e01a40188113002a02fa089c1db159902fe9688fe1259e2634129898a802b032c00a801f0002038c1948d4b243602941a780251652121484440a5a55e205200ac069003e000406580e3065214ec90d801502360d3c3e48025165212142aa83270576419c1b48b46802b000400f80cb00d2038c29d921b0652172400a811306a2003487b855504be2ca424282bb20fe10945c640158a7613e400e802b00620094052835f002a0eca052c53b07820eca034c0a5017e0d3c034801f004a000408d83590062032c090924f008b0ca4125906b211e011411b83691abd0486000924f0241029605f834f003e0094000832901c6352c5948485014901a600f924f003e02fc08d834f004a061c1ac806900020ca400f80cb0a7e) (q (ReplayFast.packedGroup 6 0x15f617381f486db07d423e88ec85ff2ddc42781f508fa18b442781f5036644cc23e836d109e0c4c456842d062221542be889d05920bfa1b6c1f508fa45920fac00108fa0db45048d5303e90db623e836d0002285a1b6c0010b2d0bfe1b691b905fd165e0d9859714ee094a2cbc4eb00d213b42ed84a3068a0d240a682270b2d18b618988a48c271d7c1a443c1964e150c5918589062e227c1e0899a8beb0e0c2138b44836717d408081b2827f04fc31a85fd82721bfc5f245f78a7a17d20d9c1b30bb517d61a289770692037c2cb45f385ce139a0cfc5f316ee067a2f9c4f914c5074e00a8992833f067c00a81d3055a43920e9c5cd002a0bbc0e945ef853a26ea2ecc5d9040e082c6ce45d99b32084c78945d79e36142c7a245c38b8638141058ffa8b87081c3854027825a00b4013801914f916fe2ac853d1e5d16f62a781c509e516e618281cc879b11bc1e645b7884a318c62f45898b122bb22c7c3210bdd139e4bd800112160c0c47b42f5896a05d469786ff10dd0aee2d584e683cf0aec17a40fd81fa291a067c7530f76079a001c0cf0005139e2dc84e6886f10bc6108436811b02348b442979c3a082c80942539dfa07e451889a5052d07e61788a2b0b1e07e412989f483f30a5c2ad84b1039a0c840fc458f94260fcc226458989de15a438e871f0e421b343358cb28a27158c17844c1980a28b40bd441d93ca232a1bac321239507361ba81cd09822a4a0e6c1cd06ea10744e84375802a23c40008374839b099c0e644c185d2274220ec2e514a107360e6913286eb0bac52841cd94ea120420e844d039a130454686a30c460dd4545441d94ea1204226800113a230d454685130d3a1072289ca75089a10b487184ef15151306226841d991a2a2a0e6c00113a211340e6853b11e107360e68a8a88172f5c6a483951a690b062b482c1234a1622201c9d7145a334a1d8d00b22ba09ba19ac00105e10a6e1738a2884ff09fc201840b216909fe85884052189056e071815b020e0cd41d891cc835717cc2cd41a3867a317a0b1c69d11321a8c31885690bde0b6c28940fd9472017e07e85cd10e9003e08b858f02c6487c00785bf1c31003e2c7858b02c6487c807805f001e414413c80d116563ec439b80a9023e1f2c7be817f0346181c306860f0ca217ec2ff81ab0536130420e8cbe834701ac416880f007a3f94833848d04fd003e0b1921f0b1e0b1c2c5900f1f62003c054921f0b1e3b0c3e58bf514f6093c9398700801f48048ad8fe5049e003c40741638b1616fc2de858b0b1e16fc2db81170346117416d8df104223f64900813d1d5e1f2c0b18f6e8b7f163c2c5812f015116f67d1820b1b9116de807820b1c31163e38a858f0b2f07bc00c80490d5e04e22cac8e505ca241a2c7d1830279162e2c5915d037e3a122c5c47d03f511362c5858f0899162e2c58ab4889b24742268597156a352c2ca899d134a11245984597923a00541728a048b2b0c1c534444d96720ba4177844c8b1f00041738a048b170b94175844d940a005448e4449966e2ccc22684491239113600a844c8aff28cc17389448aef105c2c145758d0e035432f4573890e32a22b3cc2d185617a215dc0fd0575158617288da8abb11ac66841e583ca0bea2a7c54f09e6157400a894c8abb153c1758af08a9f153c2ae8c5505ce25322aec9c30622153a2aac8212485153e0008a408a9b12bc52289691015147613f84b78a3a12da297c037007e3642292c2e705de287221ec93305d2237217cc2f90879148e31685228a43261c1a2451d87460e6c8374459890e13220e4c8d308b20724903896688b325240e489be8713116488941f7803a00c428e81f70a4201dc1c445218bba00740178031223a1ce4484451d8c6a07bc05b915f0179143e22f82dd2499044e2b488990c3a2bb416d81128a13120c61785db0b96150a27dc2e511b913e60e280e289e340241058e1289c715948ff83ea89c314645dd44cd816a0ae225bce15072e385a222c44512090ece098913286cb0d941d94023a172008c1cc839f212912ce2ee84a70dc910e621c8eeb13b5109e25f8426893343ec51d4477897e109423b448b81be4afa1acc6e107ba0e2c1ac8498884f443c6658d2088370e3485e43a588ea12fc3ff83a5193e1c8c3548667084e106c876924d0d3e1b0c2bb889509c2040c642447b897e11de26f88c11ac111ce2108b8288e31ce41f8446d840e4182230c30910e511663bf885a88a7040c49344518b8a43da1d4c475075107360e6859c889b28141828a6886a71ffc39191da868f12fc3c783470821076e2b481db0de6162c10683528897326c22f44498ad2112466b43a986d2318c212868123820ea2224c1db041a46ca04ac09501c1111e3788778888b0da447e41cb8f86233c0e5895a88870004429443f887e19c43db8dce887f083410182111bc910e6181830513dd051e0a38a28886b0da44f8443386d20ef2215cc73145a3482214cb4f19a510661b4846b077d10363a3861e87e710b42358fce87cf209c4ed831311110f461e883d992ce0c1c4ed43d186220c144be43cd884a1e3a1e3c42509be1be42c443c1839e335a1dfc42d0b450ef623a88488667334c36586cd11321bc42b483328767107c89043a588ea0e16216884c86670ccc5764383884a12fc3f54377890245c2116c11924fa) (ReplayFast.packedGroup 6 0xdac07441c383fe079c1738a3b08ce11fc5078a1d06d23184646859d0cd21a0438e86a30406084431183a709fa0d142d0831705c6116c0e189da8573167403f429b8c5e108439486a2838f0b9c50f4057a062080c02b8ff0823f0b9c0e38a210002047a0e3c2ef05ce047c000829b01d612042418a1f1422280c1298ca106d2289c1de8a22823f0bac08f8ad705de2b640ff8ad10a12076c5678ad30752172c8a48ab2823f0bac08f82e713c634340e3411f85de0bac56c811f185e45245598acf038e2b5c1d48ad0838f0bbc1758ad9185e45245598acf225e0ae456884331581047e1758ad105de0bac56c85cb057213bc2da81c705d60b9c56089e305ee1b5c366850305a20da408f8ab280af015c818801108d90ae61758ad2855b02c415c424d94420b9c49b420586220812122c35706ba14d20e6c45311d505be1a28e848237276c17388f8810317cc07e407f8a4a10f203ec24706d23d8a03dc09b0ff101b603682ed00f6000403681c505d21dca03dc06d00f61da417780150e6d01ee174806d80da01ec03e872b06121e0a03ec30f00f601b439383030e5501ee036807b0f8a01f43be801505d61d1203ec06d00f60b943e2407b80da299c03d807d0ea20c0c3a5407d860e0c343c1407b848a046c03e880d00f6020403f8eb902de3b0438a83ba82df020403e807b023605bc1268ed882df046c03d808100fa20349368ec1039a28dc73d83371dae05bc22d8ecd177601ec040852705c23aaa126c337049909160e6811b00fa0cdc03d8081101a28dc73d8ed724da3b04122841506363b32122c08100f60c0203ec337039a046c03e82ad147a01ec03f8bf124da3acc195916904890cae03f807b147a28dc73b8ebb078a184418dc45b02dd0ab608d8a3d24da046c19b831a80fb07346ba835306560ab419b811b00fa01ec3b14353839a35ca19bc1cd09910c6e03d807f1d7a3aec2f58eb286033b64126c5eb1dad07362ee84510bba12a47a4824d039a17742548f49070509363e083010f5d05be3d4831b0f11046e08d85591e3e05bc1ed862701360f041d2807d010229fc25e86430e4609340e18782849b0c0c3c2913d0f0d046e04d811b06da0f04040807b07421a34447824c823705bc04d83c102360d4c3e9411b8952026c03e808106020cdc2128f851ef60cac08d80c1242d0cde04d833708460c6c3c2433780fa01fc7b98261066e3dda180c07d00fe1e943c188c50d1a19dc18043c18f5e073618181cc87430e841d2c7ab06061e2a1d0c6b100fa020453f4383849a0d4e1a9836d8f820c0c3ce435387061e6418187b8849b1e94181878482df05ac0b785c5049a17a413582d507bd0ab66b9867c849b0f6c3a9824d07b645e4040807f187633a4344840f19e501b603689ab074101b61d283c106a61fcc1e083a506a60db4040807d10060ab43f084910d6a199c3508469223e123c1c8806c86db0e941e08353097a200a156c3a507820d4c156836c86a700041ea80eb09021f6c1a987e487ab03ac24083d5060a10621eac3d50d6a1a843b7876d086230643b9441987aa1ad43508787085e30643c943d580fa020424890eb0fb10f061d288110fea1fa4075807d0102124c35a86a1090211346468808874b0e841d280010e490e962e28cb900020f7a1d0c00106db0db43be4383810201ec03f888f1536154a1b6c3050f410b5e5048015124107b616b81ec85ff155c2cd42479c1e12620a3c14713b505460a88d7083f34a4409241b3935e07144d3419183e240d20b1cf9d1d1e0f547cf40ff8cea47fc0c840eb8bb617dc00080eb01fe0bfc0b186530b1228520b1c0ff05fe15a4075838303f2058c2758b770972358438f86670cd60db42ae87cd11b503fe00080eb14720bc407f82ff0856109c1298b77141903fe0758001143503ae07584b70be6091c25b80eb03660bfc1d085f301fe2c9c5b1836909de0af45ae843708ea0c445a985ed135a12cc58240ff874212dc075847d01fe12ac235846f0892091e1b6816281ff12dc07583a10bb6091c59e82ff08fa17d422480ff02c5091e17f80eb096e0e0415e83a108320f041238af7102e20641d28b82878312dc1e080eb08fa424c37084eb0fde429220cc4ef08310e8625b83c101d6176c89985b30f2a1adc26484cb089e0e8472390d1073e42921d0c57d07420e74720457da1420e8c714450d862620e225bc5f70bb512ae5b1846f08d62e0c5bb8b3c81d703ac1e0c5db0c2625da11dc2db096d058e03484ea81d7161417f85db226616cc23e80eb047615a40b184250706113c1e08d6506221a6c35c89a68477176c23e86d082c711f42cb857c81d70bfc0d985db226616cc075823b089e11340b18b5708cb0b2466641638702058c232444f889e0d2408e822704111196235913484770bfc17385b901d613ac25c8d610e3e1c84333866b0c0608ec31683810956143416f859f08c918b61b691ed095a24422dcc56905fd03ae2c282ff08fa165c2b4857c80f301e407583a10736405a2cbc47d0af515f62be8597218242a41ca8e4a8b2f165c84c839b1c59165e1c983a11c7115f61c5838d029600bc06080c7025a0b7c7a18f59073a3d521b6c0ff0bb50bfe23e81f50afa3ba418882ff18aa270217fc1f505fe15f42dc81f508fa0c141b6889f062e0f3453c457d83ea0c142be847d11e5))))) (q (q (q (ReplayFast.packedGroup 6 0x316032803f006a012416f820703fe03145db8f29025e031c41481e0818f031401f820705be1abc79440c580ca00fc01a82df041607fc47081dd021a0ad497480c501ba36ac6c68701007e082c6e582eb05ce36442978169018e36f40bf81d6818f00fc10582df0dfe36aa024c1ff1dda45442fc4035807e0b7c101806505de0b9c0ff80491dda17e4788812f0cfe3e5c16a813301d6031c31a8eef1d4a09cc0b4803510e5031e7778f97183e3a940b4861510e5027e8ef89de809301241948049007e0b6c103806503fe0a5c33f9054809300fc16f820b040e207479480111b5500fe01f8345009100fe02482e7007e031c8168fa52426027a063cbbf0002094a04fc4d509b60944818403f8092000401f83170426019417380fd05e2187c2b186f4809300fc0358bb700ca07fc266832d007e01ac1778297243600fc035852303fe2edc03291ad099a0acc15692b905d60b9c5df809f13c2134412984bf206100fe17582e703fe37d401f80491d0a2efc4f08253097e40c426480c70a4604bc099902f175611a44ef40c79e460942024c03f00921bfc01f8df505de3dc4063812f1f4a3bc419481612026486c22e813303a1031e01f80498652148a01fc0011bea0bac17381ff0c6a3ac402480eb026604d47908fa51de2060407280c902d200fc08240499bea46340ff8df50c6a3ac4173805705de07bc0248fa519263bc40b48872813f07640ef925b0e7501960328001013e01940638b7705de0bac5718a5b24361f1c0ff89930d0a12fc92687230c9630c455782a1060e263a063c2ef05d6027c55f81ff013e264c17782eb15d60fcc57a409f80ca05342da809f0bb6366c897809f021e04fc19481ff03f60a5c0778fe1023e0eb204fc13f029a0194087912f05d607fc2e8809f028e048c1c686e123fe052c79190f1018e08ac16d84f0824707fc032809f028e05342e885af021e01942e4851706e6125a04fc14d0ba201940ff85b505a2003c087912f05d6048c88d809f0dee04bc05b87150f7e0e342ea852908ae2ac423a8ac2813f01940a685b5225e048c2e881ff05a2003c4a8809f071a056203cc07905b600920acc23b036104fe175814d158a01940878ab70b6a07fc2358159090604fa0acc2eb158a2b6c25f87ff0e464b442f8414da25e0bac617814d158a2b6c572842715cd05368998467021e30bc89782eb029a2b745638ab9097e1ffc2168c8d0e461a7481985f0829b043c175814d15620da4564856f080505368998467185e043c08f844d05ee0e0425f86dd0c6218ec39091e708c5047e17b88c91919019617382ef05d601944f389ef225e27a44f081f109de0e0417b81590dae1b7c4a986cd0d3e18142ac8d4f13ba32344ef84810962138c19489c7057e0c844da82e308aa41c2032c06505ce07fc0a6854501d6120c12989a5023e06441788c6f0d9618740bd893a83230b9c032814d03fe151407480eb0906094c08f89a505e20da450484c112ad055e1b38434823f28d408f8a14829b07fc0a689a503c5053689782e705de0f640ff82a50ab229141d88635087d019617382ef03fe01948978e85134a0f62032c1ff03f60bac17381ff029a15640f18eed0b2201944f48f5f032101960ff814d0ab2078c2fc8eed01be07bc024848b0c6a155c17382ef00ae019401a81570a9e28d40fa8961059e04cc620414d85ce0bbc17581ff029a269402b81e303260724857854e832707fc4d281e31dda17e415781ef009218d42e28cb92296055e0ff81f103c63f747588ef10fae3e920a6c9e903e227840528cae828f120c5b686f7068247b209fc00f05a1047e21382f0823b00040f3410f84ce4522074c48101d5015e08f81ff00ae03ac17382ef00fe043c50780e904a612ec3ff87230ca617c2074c1ff00ae03ac03f82e705de043c507846b023e03a44398431027e0404608869d0d4e130c22f8129027a01240a681ee821f2ddc08f805701d60bbc17380e903fe01fc12984bb08de03ac43981470c6a17f431a811d021e07bc05a84dd02ae23320a3c0eb10e601a4607813d0326051c7c740e983fe015c07582ef05ce213c074822d141d03a60ff807f04a6047c25d81c31476328407480fc80af015c241848108ce047c17381c7225e084450a8a1714020da4277842f0b460afc4e64211a25e0b9c12984bb08620b9c1468211146a07c41c091430d5a18c428884f705e10a365038a0905ee47ac8a141c780ae120c17382530902119c08f80810976071c5068a07084a137c20886c1041a1b3460082f0838f015c24082e70906094c040811f097610c423381c71472084660c869d11321a9c28741c7897610c421284df0d86199c22f82dd0799020650d8a150752280202bc2e703fe079c0ff808100fe11fc02b8a0f0387151c51d89a503921672040c467023e07fc129807f090a10c425d81e70102107c4ff84b113b60c241ba913910e5020603f8253197e137c16e844a80af07fc0f38081134a015c0e482e7147603a423f82b9141d03a60ff81e70afe26940e481e3023e01fc25d84c91fe1015e2418c35256a071c02b4081823e02042418c35256a015c3f384cb03b6136202bc1ff03f6015a040c1ff03ce119c04082e71476070c2bf8425143a10c425d8a812312137c20883c70d821b0c106828d05261014366866706c613fc282845f09ea) (ReplayFast.packedGroup 6 0x13c36a85c50b8e31b4956411b8bca178c91780470236159408fd2bd07d5046e10d82270b5216942988d49044e17942e285c70bc617241cb8d6d090a04d463685670a420b2c086c38109e501362f285c70bc62ffc0868bf706e615441f88bf906a20e641bc804d173904361cf8c07044e2e72045c029049e17942e285c70116043406f875f0c6a03dc5fb8bff06aa0e740668217180504361278029020a17142e4810981da2eb2082c08b0bca171c2f180bb17fe0e641cf8bf917ee15441b940bb8b8a151c2c985c9020a17142e48399073e0e8c05d80ed194d02ee06e85e50b8a171c2f18565257a0fac69880a10e5a121400e86d518d9022e6b18c070c6a4aac5eb8087a57a0392014c029049e4642041c18f090900ae2f285c70bc6358c5eb83911a6a0dcc11e8765009a11c2014c5e50bc6022c2e3802906e6154401580830916021c1cc8ceb04b232b2043cbb504b22eb2041c08b0052020c12781088107171c1b98361051617942f185c9033e038c27c82ab031a173c384870f0d3e180c2c6842507e2043427483450a2a131c1974029811617942f1802901061544043802a8107022c12785e50b5216942d685c50b8e17242d5835501060334015856501c613e429091d3051e05dc1a28141062e472c4d940878052022c2f285e307ea020e1c98395049e17942e285c706aa033404182591962085c5d640838bca33bc10b8bb48057329c12c8ce4802f005c2e487488053328c12c8ce0802f02ec0159115002e178c14c822304424aaa00bc017010e00a4041875d182e48ea08cc1c9196104362e3844d223e2d5a084c5c50b920f42082c1e7039232b207bc5e50bc60a7a07ac5c50b92473a079c5c50af62e5c6bb40ed83ce0722072c39f1a69036e5d88bc50a162f6a06ac4ad0241032e2eb8f54818b11bc3c740bd817a0314563801505ca285a062c0c5142e032c18889a8819700d462a892c818b005405ec035125902a655b80a9006a23f400a8f63157a02f455c917109062ac422683ad079902f60548abd006a23f400a846513bd02a605e844d01522ae45588427157502f605e8abf006a0f0c47e40bd9cf200540b240a98152005401a88fc815344bc7b1409f8e2a02f2040c5a9253901b6036857480ff01b435d407980da0352001c06d00050196036873280af01b4100403f80da180201ac03f006a07fc024d15d037d00fe0ff80491d0a0d140ff804905de046c173803f065e06542e98460809300fc01a81ff01d212042c5403f80920b9c032803f01fa28340758483143628e4129842d23760bc201fc04905ce015c0ff82ef007e128c8f68a0f00fe10b41788a3b06d207b4206403f80ca01241738253084a00fc0758467068e020201fc2ef05ce00fa024c2e705de0bac4f7804905ce019417580788093172c6178048807f283c1d48a3a806b01940ff8035013e00fc0748546807f02a404f803f006a01940ff8057094647b42a3403f818a0b9c054803f062e019417882530196286c305836e81970f3447340c78d5e04da062c0c705ce02a4129803f062e00d403281ff0a8e468c04084b3018a1e3a063c09f0152015a062c06505ce02e621288848153000404fc329007d01e64f689e903b6279a01fc03500ca07fc2a3806503fe00d401f84810e9d00fe032834505d600fc5748abd15960fcc579403f868a00fc175807911160c245254079868a01940ff8509007e0bac52b8345007e0bac1d488930612294a024c06505d60b9c4f689df13ce0ea4129403f80ca00d40ff803f186e0d1406282eb05ce01e4124813d009204dc24084830566045c87b89df13c2094c1b289dc80f3019401a81ff007e0d1406282eb05ce18d404f813902e6120424180790dee0a44829820d13da277c4f385b704a5027e08c8117026a277c0548a671ab101e63df85d50096278425f8252809702d440a80cb2465012601f85d905be0b7406d403f807e000401f804b01ca027c02481ff006a01942a185cb00f2179c899813302621bfc09682d102ea02e407b873480f307fc01f804b00ca09c407681f7013e00d42a185cb021e012417580f300f20b44063837301ea091409680b5099a042437b85c3028608ac57340f583fe146443480210dee03d2063c04b007e019404f803503fe150c2e580ed03ee01e41a1804b007e019404f803503fe150c2e581f700f20b4428480e500921f2c12a80f7026607bc31a84dd018d03de17588970b9601940ff812d099a46040848245028501e601f809f021e17240978131022e1a3c166835b00f103ce0ff806505aa04bc21f84cd025903b607288f503b21cea072c1df1785036e6f382131ff1012e0258131007e172401a806503fe43f2025c1ff007e027c03282b305aa1fc40878049009604b406d80c1222a03d2025c1ff007e012c16a40c785d6031c5f384d71121031e16d816708b9027e0628034807f027c094803500ca0bac173803f018b01940ff8546813f0d1403281ff05ce031412982eb13da279c1d489df05de0b9c175914913dd012609482ef05d60b9c07b80ed00920b4c063834513de271c4f08c2f22920c8404f8252818f0b9c0ff803500ca0bac01f816e818b30bc0b7404981da03dc00c802d03fe1c3201fc5d10b9603ac4f689e9138e07c418e82bf064203ca01ac065007e081c16d80350092031414b801120a9)) (q (ReplayFast.packedGroup 6 0x7fc2f285c50bc617246ab805900620d3c1a8815d178a0fc4341826307f64b145da8bd7174214fc28382cb080e05f409690c31746116c5e9404d80722f3400480070b8a17241c88bc517ae14fc28c809c807300a402f8ccf007234b41ca8d41000e17942e285e30b9216ac16f8c4b0aca1bfc6a883eb093e0d240ad40398052017c6678007252a00ac0ff85e50b8a171c2f185c906e608f46b1853f0a0e01346ab805900620d440ae83f10d06098c9618ceb184633b4315803880bf002401581ff0052171c1cf839900be33546628cc906e64af424680f9079e2fb464b8cd904fa161c2a4405f87320e7c004802b03fe001c2e285c9009a330429f850700be33e428c808b1a71017e2f285c70bc617241b9823d1aae0164246803106a205741f8868304c6049c6728c1d19da18ac11f404d805600a40264009805607fc01480070b8a171c6818bb9197a4a54004860722fe0e7c1cc8cfb19fa342c24680f90a7e327468781f28013001c1cf8cfb0b8e0e6467e834f257a004c004402b8b8a00ac02f806b0a8e358a035c5c50a8e330202fc5c500bd00ae2e2802b00bf151c5eb402b8b8a024c2a38d63010e01aa014c0070b8a178c2e4805f005615045f18029196a09bc0764029800e178c2e481b9005100ae003807d00be00ac118407d8372086402f8007045d017e00385c50b9201f402f8bd7179a146c04ecbdb0117161c1a4887480bf017c127808b00fa027428f851b04324a240518d6704fa0cf433640a38b8a17241cc8d4d04fa161c336833110e90276045807d1ac602746bb8527255502760ff85a90b4a157c051852a80bf022c0ff807d013a017c28f85271ac635dc051c0a3198232d2051c58704fa171c1cf8d3506e64af41e78549180d017e04e808b00fa4aac28d82192512017c6a683991acd017e2e3805f1a8210241ca8d2d26120dcc3038609079e193c906875717fe268c6a88d33069a0ee42a58cea80bf17142e4805e813b022c03e85c50b922f5c5e6851b04322f6c5d6805f8b0e0a2402f91ee812717142a392aa8117024c03e851f0a4e358c0458d768127024c28d92aa812716a42d285c52409022e2c38083806a139a03ec0071a16340c5dc851f073233f2035ccb5000e17142f185c904ea03b2026c007045100be0038cfd1a2a320419d8bf88057171429f402987ae078a00ec5c50b8e172400b807c803717142e385c900f9005e1a48007800e171400b801b043a4a6a00dc017009a06bc5eb4017800e00a42e285c90036005c5dd801d1a9200ac14e81b3070216f44dd402b8b8a172408682f8803b001c2e285930a7d005e00d8007009a005c2f285c50b8e00741138bb100560aa416d8bbd12a21c14950402b809a17142e385c9048e3d8c1b48bc1047a013416f82db17461abc5de401d803616a42d285c50b8e1724298917b19aa00bc1a78d350146007414e807c803b01345eb80df056e0b7c1a286af18a1006e02685a90b4a006c035917b17ae0074104401b800e01342e28bbb0a8a35245eb86350055001e02685c50b92001c041854517ae35dc06f81ef0036007438d838b19aa352428581e70a9d020e0268083043a022a041c0070bc6020c1138093014a02ec07940938106089c00380290b8a17246a48d7719aa142c27985bd0bdd020e05d8007009a17942e285e30a9e020c27180da800f17942d285c50bc6001c049821d044e14e404085650176027404140bb8052172407184f9053a44da049c00700d701342e285c90a8e4a440f181090b92078c2e280df091618d407b806a800f01342d485a50a5a43e4049800717ad020e02685c50b8e020a003c0df03de00740034093809a022e10d8bd681070dcc1aa8bc0809b01342f185650bca027404581ff009a15942f285c50b8e178c2e483730126088c10e84e1010634ac05d85070a7e0d6418a815a8107171c1b992870b8a0e7c1aa8d5d019a020c07140bb9a5a328c6628d3901a6323a051c5c50b924a4415580e32201022e02685650bca178c045809d823e1542045c08b0127171c1b980e51ac5022e02685e50b8a171c2f185c90a8e4a440f180bb0aa20dcc035c06b01da2fa2035c0290b8a171c4c88999132a49844cb404d805217142e385c9009a01ac6a08cf907460dcc6a48d45079e151c24285852522164c26a81e31a9a329c08283ff0076024a035c04d005217142e385c907320e546b18d2d0a8e0dcc94883cf03c6041411b8cac809b30fc026821d1992171c67c823d05b6345435782df188901360ff8c3f043a088c01485c50b8e178c1cc839b072a32b46968ccf1aba00ec1b9823d090a0f3c0cb84d5009a268c179809d025a312c03585c70b92321c09b808b0db1027626a85c900d617942e3817d190e13a431990c30117057c09340298b5216942e385c9049e00a40ae81e30022355c111821522f60e2c20540298116046c01482271ac500a608d80290116013412780a3179a35041cd8d631aba087404e411b8052022c026824f0236028c955808b049e00a4026811b043a048c04ec5c70b8a1214233808b049e00a402680dd0bca04bc8ad809d00321d9a097c08b049e00a402680a301ba16a42d285c50b8e172463684b90a421ed47b1824705f214d42168369198616f2091c5e50b8a17244bb84ed00d21f4431e40a381ba17942f18565257a0fac05080a3003a) (ReplayFast.packedGroup 6 0x9940678176801b17748d789870019006e21d8c55003600ac01a8754805710ec00d83730002315453384af09aa093c0af8331009a151c7dd8d37016600a4320863f244648340158ec90192023c02080371fd22ff4715402b9a6e18d401582691c563fa49849058809b01342a68635071d016e6da84891c450166827833f1f59015e57b812b09d9014e02b8acb006a23fc00a89e100a602f42328ac480a700d447f8d4b00a5015e01a88ff002a278415e8053225e3ba40448ac5017a119c05484ef06d2168c1888233130615641898f1f1119014e0e982f8800f001c64a404d800e08d201fc007106900e600385168067001c87b402f800e31f2015c00704d500a600385e8803b129c004401789f2005c2e68e0f002a226a00dc00700f643dc8b38758802f047462a81c5002700044af400b806a487a004c00b0026006c004801714ce2b3c2128ad7083e2aac0468ee513c5005e009801b15a2007456b801b0026005c005801300360f0c0448acf1582062c054401d8026006c5688ac1003a2b4c014800b0026006c29d8377177e02a40c58ace8053006c0098016803b004c00d82c11581004e009801d005200ac5ba8b2d05362d32015c029006a451c49b4029803a00d401480130056451c49a841f006500ae015800b00260f3c014836706e600bc07592b50692428414584cb0b6e2c7a019c0351236062c494402f8056002c0098367006a00a4226893516e2352c14d8bd5017900ae0148013083e10845b840298016299c0044013803a00a4015801300120d1417a837107de05ac3ac40138016002401785991416352c00080eb068a0d240a7809906e206b410e8227052a04c40318007002606d403b82c4805f352c25a80eb0ba209b41a28371182a06b41f48033092900ae00089f3060a297a014c001001603ac0049147134a078c12681cb00520bd48b4813505f900a610289f2803b002c6a98008803700d400d830311dd006e17280150606273a005c00b0036007400a81c523d1007601a82e90002237a00dc0350016041c00a91d68017002c0c44017806a2402005c015006a24f2004c00b006a002400a8901061e20ea005c001001300241828866801321f418989ce800f4a3c00b80070bc6166c00e8009000e00ac014800b02660d2400d8d30805700749548008803b00ac6b6802f005600a4005801c805f005c00385e30b35007600e8d30805700bc0158017000e17142e38d7718a2342c6b18d4904fa0ffc02e858701b20e4469a8373079e32440c092c1007d00ae017802a8053005c014402f805e005c00385e50b8a171c2f185c90dd215941f5859b069200e407183551a5a34e42c388748073001c00d8cfa805f4b1c0178017000e178c2cd85a50bca16a42d685ab1ade341c2728d6b1aba35142c384cb0aca0a3a017c02f258e35b2017c37f0057005c00385e30b3600a600485a50b8a151c10f8080802f157c00385e50b8a171c2e4801706923d8c0148479015612e427440298012005c2f28029026a13b2014c0170bca13a40048017005617940ba85c50b92171c00383491ec600a47428075082e05e2015c5c90b8a001c1a481508053171c2f180d517e614cc35940178b8e171424285c50b8e2ca42e285c9005213e400b82468053157c2e285c90056005c8808009005201cc2e285c70b92006c31e82471ec634c46b2837306f24af443a809b1a8a049c0fc8c270cf20b2c1c0854e8057001c004802900ea178c601802f005609d2017c0071a0e00bc658825d069203d2017c009005747246b64029806a002400385c50b8e178c2e486350376079c13a922b0231002e00485c7250500260148009082600ac0cd925b22290026005800907360e8c6a0402b8016119c09e40098016002400385e3024a166c5e68397073a2f1407c8bc08017002c0178bc500562f041c88bcc8057002c01485c7047a00ac3bd8ba28057001c00485e30056166c2bb80288057002c0158035007100ae28385c7000e2ee400485e30b92014c4d181250b362f341bc8bc90a72146c01583f904ae2ec45d6805703022ea201cc5c70bc60dcc1e7800b000e172401c8d5702ba00c40a24039973a001c5dc80090b0a178c5d682750a9209e413b8bb11a662ed2005c00b005f002400385e3024a13842cd400b801600bc2e383730071002e0058039005f0e541cf8d408017002c6a285c70b8a121400480070bc6166c67e85c70bca04840148c81009a34f41a889a30026355c0708bf9183a4a243828169041e00ba026c029190213546a08009000e178c67e80d10b8e0f3c02d858507560fe488282f30d321a5c1a583c900f20edc68a8487033a06aa005c5c70bc61794090805b0012001c1cc804d05fe01641798d510062100402f800b1959017e0188c87000e340c01480090b0a172412b81e903fe025403687051a35002e64380071a064a5402d802900121614107930900da183c68d85ff0e0a002c04a824b19d5016664380071a0600a42e383511346004c6ab8bff01c2308c656870502d21a2c68d404d8b8e0e646ae85c5090900a60148009000e178c2cd81250bca17142e384e1009a4a845e8404d8bca17142e392a1253100e66938d2d07322f02015c007252a03645dc40298bca119c2729284801300ac01480070452171c01c804d178208f41b98009179a03640148bb10056))) (q (q (ReplayFast.packedGroup 6 0x1dc35e83e90046027c01680cb001602341af8020805b00b402d898107320b7c79d402d873e0e4471784891b6d00ae019834907a6001602e802b096a03c48b4834501320012015c9a500ba00ac29e803500021f7a015cc17068a0d2415792130db601741a28349134a0abc8a3912f03f600040f1802b0bf200243aa8373066204dc08a80a1054e029a015c05d068a451c0758635026a06f460a401d80ba000400489ab04a600b48a3801d1402286c0138a14803b017400089ab04a6007401691470172352c00480eb08ce00ac01789f1014a27e2017c05d000226ac129802b005a352c00480eb08ce00bc5068849147d00be02e89ab0002094c20f805d000226ac129802b005a352c00480eb08ce12fc23d84df01562822016c03500ba00ac004801d01d6119c00088d911ba236c471911f0d46188c016912f161a2392016c05d0012000446d89ab04a6009c273402b803a0004004815713ed007602e802b000226ac129801d001200cc429802712bd00ae015805d0012000417880eb08ce451c5068a1b223228e2015c05d003a02641a28033000212d40029169110d00162ef81f722b2001200ec01d00021ff2012c9ab00b90076012914700ba0004015836901d6119c00e802d0dca0bc48df805e805b0004112401d80ba00044d5825300560da400e8001006a237402e84bb01d6119c691869d0d4e10bc81580b2805700940048001134a0702012c05d000226ac1298025004e01740008009140210940758467068d009e02e842501d6119c1b48ba7088d009602e8001001203ac2338a1b141a10b41b4900705e1001602e86bd2426261c153805f19c60012010d09b09123e02007c093094a0e7c04e400b9bde0b7c6d3400981d20172001c42500a900060208009004e03041c68003001e002c0d3805d005a0024007800b004e03041c6801505860114001802502620b542a185590002028c08786ff025200d4015875524ca16c4010402d80ba003c0058009004e03041c6801505860114001819b021e000401a927300b200ae00a854300e21d52010c00b007200545f3802d1072477c41b400380ba043c0228003047a04b2001c05d001247fc00a8001001e028c024810f008a00d40058039016a03040be819b00960dcc161807100420ac47a4801d07c200fc017802b24f2404470d90ef1f66054c00140718aae160c2cd404b801247fc007800b002a150c161400980ba012408780450dfe000401a800b00720054897800f004e03040cd84cd009601643648373001200fc0aa40098182002202cc001006a002c01c80151f5a0164832906909b6240a025c05d008a009c0cd912f0092043c37f80010072005426680c1006a11143aa8fab007e002600e800923020aea013c027008b0124022805d0072005401a810f0002002c00781370202045c09d80150096208c3d88052809702a40d08836808b002c0224049802a0122020c001065100e6005805d001e00046178483065200d42d7810f002a142401c83730eaa419c70983a320c900be22c8035007e0b5400a800f0002028c1948c531a1a017401783b30ba900fe00a84c3097a24aa007c0150c6a003c82981170dee012c0b9400f802a003c37b825b03dd00b60008329002a04445f380351079003e02e80b7016a003c3df84d300d647b2007c05d007e043c00a800109d600b4020844d006a003c235892a80830004194801500f900b601f8071016a02c409c812d005a29f201fc05d002a18d40008041016a032408785d1026a120c3df803f05a201742418135002a04cc087863500020ca42e087ad005e002c5f385d50c3200d441c8837107a116c8ef400b80020054005403f80ba1efc00a81330ba218d40008041016e02d43cb8565007e1b242e087ad00f20fb40008329002a17540568489006a487c3aa8f7881934a8c02e40bf9e960e647a940bb80ba14dc1c6407f821e017203ec00b09ad018e2d3805c80c30674269405d80fe01f4030806300020172031c0bb00c2315401a830500c502ee163807c80670034019407f8002018603f8015006a01841818062816711d42aa40aba276447a052d11f100e437a051c0350652487c121409f898602f204ecf8d21ae1224865409b91c60b94482408d9f863f042448f6080f702348818075001101ce03a8028802f26ac0c78017002a315403d401796ee063c00089ab006a005c0394095869200a406e82692289024e72681d51b79023e7e28fbf0732372a046c4870795002624d80088117127400440798942002203ac4a9001101ae251800880bf1774004400f802a003a02ec05d01fa269403f405d80ba002403c807f0036094c045805e80bb017403a85dd094e156c014405d8b0a0174035408b897a1c62035cc3d0dde22642c7806a810f03bc0c383ad0c724b42040c31f0f1d005e00b81cc80ff005c21c407d802e0f4203dc017071101e600b83e680eb005c4ff4073802e210a035c01713b5018e00b88f880c3005c486405f802e2a8c00b80bf060a0cd202ec51301f9013641288a6808302dc04f402b8f22100413f400d86920a9401585dd0012057c020809b04c2013402e82fb03ca0dec0068281098a001424483871ad215c41fb83b50c42133c03084db050601fa02ec02b254e0102026d247068901062f085df247e1d4c0bb402b8bc216ec62a88150692) (ReplayFast.packedGroup 6 0x261c838407b80f601ca041c391070201ca03ec253084a28fa03dc46f04a601dc185803f00f31194017407785ca006a039c03d017a018c1998071807a0b9450a406380c600f2037c03500dd018e1728a1a80b7016c00f404580c6008c022878080df139c21280548043008401e405f84f608e2001c00301350176001859480b7000c04340598b7e017202ac0030839014e001921e80a33f4402e404f94ce0172026cee900b9012e00192d0809345c402e404780062562022c56b00b9010e2ed805c8083172c02e403f80062b7201ec00300a500e600180a8806f000c3de4033800623ea018c00315d100be0018ada805b000c4f4402b8006279a014c00315c900960018aee804714ec02e401d8006262200dc00315c1003e240805c800b0004007801b05ca007418f8023000a094a011ca0123461e3a00ec05d001e0b9400e800106ee0c7c01180bd002610ec06282528047017400782e50002008c1298a670025008e02e8003001e0c7c00082e5003a02241bb848100461e3c83f8a1b1e4616042b490d4804711bc34d8a1a803b003c000801b003200740094021806a13ea00ec05d090208b200dc00300ba003c01a800105ca006c18f88dd08d61e3c20e8483185e172c47280210045006e00782e500020094014801b143611ac00e401b801e0b94000831f0052006c23580bd142a0da4214401b8002003c172831f0052006c34d8a348053352c02e401b86d2006a012c05d001e0b94000853d0bb616fc1e1846704a6000c18f878f12b1008e1c090b6803b28e451f8a1b06d2029200dcba70345006601a8560801f000c007801b0032014a007c05d0006006c24080a90906119c00085cb001e45cc20e400f8006014c216800e8037017423e807f000602a4001801d003600040298021216e0e044f482bd004600942c090d4804b000c0118aef00a610b42b68563004a41fc013c003065100962f5832505ba0b6c190902b21a23d3c81486a90dfe066c38085010dfa3e242698ef7208e06dc07381488047000c7918fe120fd00860018bbb0dc20e3486a90d11e462a2200ec00300a611ac03f80a88037000c02e8035000244bc02980191dd2006c237846b083a2ddc054401b8006014c4838381216e47fc03f8445213d006602e800308ce120424180a9085a006456d800f801e12fc2bc4019885a0da488f86a30d3a189486f8003001e2b7200bc59900b90056284805c8027000c3fd401185ca0b5a006c2e5141900160058005006a000446d400580ba001400a83c3090645c400180a905ca28345048a07070233fc2778be08017000c17280a88013000c90880a8800b000c05480012421000e001800906d2001462a80128013001462a80090885000e004800518aa000400181c100220074189805d00160024006800301d6119c00c88c3002e013200cc05d001a000c0758467084a009c45d847b1155005e351869d0c461a9c1c28cd31155004600e80030662001401281ff050d002e8a380058006007401a850d006a0024001801d0022002c01a8003000a017434e842d001603ac233800f8d4e226425f850e8017017401a80091356003400e80eb08ce2504005844d085a110434e8327127d001602e801d01d6119c002400d80ba352c897808300ba352c001801d001200d4006800f004e00461898836801f017401a8d4b000600744d5825e801b01746a58003006a000416c400b802e000c00e8009066211340818850800b447c66d8369107d000e0068349004201440128011000a00d400784e700063ebc02e80eb000204c40f18c1b006a057c127800b14f63ab416f8e7c801f01741a4800d002200840288019006a0d140758a0b053a088c29082950b32042c09885b3001e491c62c400f82be000403a816d0036003c0ae807a8037002419880af0e7a1b1c0478093003602fc7698037123d006e1cc8edf006e00ca006c02b000a008c1a4829d001a0d1400d809502e204dc0cc8c1480370174075802300563ebc09880050042006c1a4829d02be00d40048373066200a2015c05d0692008c151829d068a03ac09a809703dd008e02e8021068a0d240758023008e037c09a8173037a021490980c2804700141a2834900460df2014c4e70eaa000c01540238052001401083450692008c004837300ba14840128d4b03fe057c00e80eb06620a54098802d005e00c401e803305923e52019c241123e06147a840319c8236246ed8da71b8e06140218d1f04b237fc28082df1bdd00be198839f005e1b3c6c68d7d043a03ea017c6170bf600bc6e58d95043a1f72017c1a9231606046d4402d803a0cc4015802d1b0637547148dc30086061426d8d1f034a073c239402d805a00ec01b8e9e805b034c1cc806f0c12183490685fb005a3c147db8e9305be0f740a58163012100b648f92711e8100ae7128fb91e7e0c647f3402980420d141a48023003300641a281150c51008e06e80a10032013c063402180ba00ac2908345182a065425a8177004603ac24a81350182352c1a48009004208740fe80310eca15cc0074023896a017c03983e50115008602e80eb096a0d1460a8495026a06540bb802b1a9603041c680050a4200841f183e5004600a404f81eb0646142c1d7402180ba03ac25a8345182a125409a819502ee00ac6a580c1071a00148c081990a4207fc1a4815f0662)) (q (ReplayFast.packedGroup 4 0x164894400980fe004c01c844d001e000c000800503fe119c004801108ee0032007c041000a008c00b4005800a004c00080030042003c00c8055006a014c40f40058036004c0018001026a18d4697800500aa107c00a401b800200d402f40138002013c0094015806a00ca001c01b0002011401a80210006007c00a804301760e0403f801908d6009c0299070803f00d402e4003a42602dc000801b004200d402280530006007c03f91ff003211ac1b49066803f147495f801e802b006c00a8036806700cc01a82e511b100de000801b006d006600c8038800700d4001403780de0012008c0110071006e0028049009a000400d803709d613b4370807f00d6016c9098060806f00dc01d825300ee0b9403c403b806e1094031838108de12fc02b806500760ce401882db05ba13bc28891eb08c5019690989870835015e7de86e11f8d00ee00f86e109ad006e024804d0002015c00d8083006f01f41728025804a109401f401b8002013402b804906c201ec8ff81ff1f7a035c00d806d20e2060c01b80ff1c6601a4111821d217a3fb481083fd00760a14032406d83fe0134024836100ae47fc000807b1f7a006c4a880378ebe42fa00dd05d067e00dc8608691217a136c01f802f0036334c08986ca806f41741ff861b003600dc26d806d217a) (q (ReplayFast.packedGroup 3 0x2e442128080801b000c233800106d22a1c172807c800f000c2338007001a00940148369150d003625f8477070226c40184007807e019c01740058012003c0018013000a119c003803d001a004401f802f09de0da415e83be802312fc008836900520e043b8863b0e46012c9264011897e44ac188838100b20072006c00308ce0004129802d005612fc65b4007800a01442d78009001e004c000800d06d20c2c1298011063e02cc023830f000e01d443240118006119c00084bf22560c341c0805912c10036004800f0006004c233800105ca094c51a8a15070212fc005d16324821dc2004c07f000a002401c80010016) (ReplayFast.packedGroup 1 0x78009000a000c000807100020da4039400380260014004800f0002001c001830b04a5000e003800308ce12fc0068381001500360018467001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32245 : (runProg 6 (evenMask 217) (s32245,get4 s32245 0) p32245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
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
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h87 h93 h94 h100 h104 h107 h114 h117 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have good : Claims4 f s32245 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4636 u117 117),(R Z7583 u104 104),(R u1 Z5 1)⟩,⟨Z971,(R Z5373 u107 107),Z971,Z971⟩,⟨(R u7 Z1990 7),(R Z6084 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3328,(R Z6827 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4973 u93 93) u114 114),(R Z7788 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5560 u93 93) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2284 76),(R Z6322 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3653,Z6919,Z3653,Z3653⟩⟩,⟨⟨Z440,Z5119,Z440,Z440⟩,⟨(R Z1473 u61 61),(R (R Z5719 u107 107) u114 114),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2583 u52 52) u54 54),Z6512,(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,⟨Z3839,(R Z7189 u80 80),Z3839,Z3839⟩⟩,⟨⟨(R u7 Z710 7),Z5237,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1773 36),(R (R Z5839 u114 114) u117 117),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6718,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R Z4370 u93 93),(R Z7372 u104 104),(R Z4370 u93 93),(R Z4370 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4699,Z7614,(R u65 Z25 65)⟩,⟨Z1008,(R Z5391 u114 114),Z1008,Z1008⟩,⟨(R u36 Z2042 36),Z6148,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3385,Z6856,Z3385,Z3385⟩⟩,⟨⟨Z296,Z5010,(R Z7809 u104 104),Z296⟩,⟨Z1221,(R (R Z5581 u93 93) u117 117),Z1221,Z1221⟩,⟨Z2347,Z6368,Z2347,Z2347⟩,⟨Z3710,Z6952,Z3710,Z3710⟩⟩,⟨⟨Z483,Z5152,Z483,Z483⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5754 u107 107),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2651,Z6592,Z2651,Z2651⟩,⟨Z3884,(R Z7225 u52 52),Z3884,Z3884⟩⟩,⟨⟨Z774,Z5275,Z774,Z774⟩,⟨(R u36 Z1833 36),Z5958,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u57 Z2946 57),Z6756,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4415 u93 93),(R (R Z7418 u80 80) u104 104),(R Z4415 u93 93),(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4917 u117 117),Z7659,(R u1 Z41 1)⟩,⟨Z1046,Z5410,Z1046,Z1046⟩,⟨(R (R Z2159 u46 46) u58 58),Z6200,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3471,(R Z6875 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z331 71),(R Z5047 u117 117),Z7829,(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),(R Z5617 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 Z2409 63),Z6414,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3759,Z7003,Z3759,Z3759⟩⟩,⟨⟨Z599,Z5173,Z599,Z599⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5779 u117 117),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R Z2714 u114 114),(R Z6634 u104 104),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z4178,Z7269,Z4178,Z4178⟩⟩,⟨⟨(R u65 Z853 65),Z5304,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z5998,Z1902,Z1902⟩,⟨(R u121 Z2963 121),(R Z6780 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4459,(R (R Z7474 u80 80) u104 104),Z4459,Z4459⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4941,(R Z7730 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R Z5537 u93 93),Z1105,Z1105⟩,⟨(R Z2213 u59 59),Z6260,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨Z3546,Z6892,Z3546,Z3546⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5081,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u27 Z1358 27),Z5635,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6462,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3801,Z7031,Z3801,Z3801⟩⟩,⟨⟨Z653,Z5203,Z653,Z653⟩,⟨Z1712,(R (R (R Z5803 u107 107) u114 114) u117 117),Z1712,Z1712⟩,⟨Z2826,(R Z6680 u104 104),Z2826,Z2826⟩,⟨Z4248,(R (R Z7302 u80 80) u104 104),Z4248,Z4248⟩⟩,⟨⟨Z911,(R Z5343 u107 107),Z911,Z911⟩,⟨Z1955,Z6032,Z1955,Z1955⟩,⟨(R u126 Z3198 126),Z6805,(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨Z4583,(R Z7520 u52 52),Z4583,Z4583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4651 u114 114),Z7597,(R u1 Z12 1)⟩,⟨Z976,Z5377,Z976,Z976⟩,⟨(R u7 Z1996 7),(R Z6096 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3352,Z6833,Z3352,Z3352⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4977 u93 93),(R Z7792 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5564 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2310,(R (R Z6332 u80 80) u104 104),Z2310,Z2310⟩,⟨Z3663,Z6928,Z3663,Z3663⟩⟩,⟨⟨(R Z464 u12 12),(R Z5123 u117 117),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5725,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2625,Z6524,Z2625,Z2625⟩,⟨Z3859,Z7206,Z3859,Z3859⟩⟩,⟨⟨(R u7 Z719 7),Z5242,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1814 u100 100),Z5844,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6726 u104 104),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4387 u93 93) u107 107),(R Z7388 u104 104),(R (R Z4387 u93 93) u107 107),(R (R Z4387 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4715 u117 117),(R Z7623 u104 104),(R u65 Z29 65)⟩,⟨(R Z1017 u92 92),Z5395,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u36 Z2049 36),Z6160,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3412,Z6860,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z309 7),Z5019,Z7814,(R u7 Z309 7)⟩,⟨Z1225,(R Z5599 u107 107),Z1225,Z1225⟩,⟨(R u126 Z2384 126),Z6376,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3718,Z6963,Z3718,Z3718⟩⟩,⟨⟨Z493,(R Z5157 u107 107),Z493,Z493⟩,⟨(R (R (R (R Z1601 u87 87) u91 91) u93 93) u127 127),(R Z5759 u107 107),(R (R (R (R Z1601 u87 87) u91 91) u93 93) u127 127),(R (R (R (R Z1601 u87 87) u91 91) u93 93) u127 127)⟩,⟨Z2659,Z6604,Z2659,Z2659⟩,⟨Z4070,(R Z7246 u52 52),Z4070,Z4070⟩⟩,⟨⟨Z782,(R Z5280 u107 107),Z782,Z782⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5970 u80 80),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u121 Z2951 121),Z6761,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4435 u107 107),(R Z7440 u80 80),(R Z4435 u107 107),(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4924,(R (R Z7680 u52 52) u104 104),(R u65 Z63 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5510 u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2180,Z6212,Z2180,Z2180⟩,⟨Z3488,(R Z6879 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z336 7),Z5054,(R Z7834 u104 104),(R u7 Z336 7)⟩,⟨(R u30 (R u28 Z1299 28) 30),(R (R Z5621 u107 107) u117 117),(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6422,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3763,(R Z7014 u52 52),Z3763,Z3763⟩⟩,⟨⟨Z615,(R Z5181 u114 114),Z615,Z615⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5786,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2731,(R Z6646 u52 52),Z2731,Z2731⟩,⟨Z4192,Z7275,Z4192,Z4192⟩⟩,⟨⟨Z875,(R Z5329 u93 93),Z875,Z875⟩,⟨(R Z1921 u117 117),Z6006,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6789 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4524,(R (R Z7488 u52 52) u80 80),Z4524,Z4524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4945,Z7773,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R Z5544 u93 93),Z1118,Z1118⟩,⟨Z2243,(R Z6276 u104 104),Z2243,Z2243⟩,⟨Z3574,(R Z6896 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z398 1),Z5085,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R u27 Z1398 27) 28),(R Z5640 u114 114),(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6472,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3823,(R Z7069 u80 80),Z3823,Z3823⟩⟩,⟨⟨Z663,(R Z5222 u93 93),Z663,Z663⟩,⟨(R u36 Z1726 36),(R (R Z5812 u107 107) u117 117),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u63 Z2830 63),(R Z6688 u104 104),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4263,Z7324,Z4263,Z4263⟩⟩,⟨⟨(R Z915 u114 114),Z5347,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1969,Z6046,Z1969,Z1969⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6810,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨(R Z4595 u107 107),(R Z7544 u52 52),(R Z4595 u107 107),(R Z4595 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4667,Z7602,(R u1 Z17 1)⟩,⟨(R u28 Z984 28),(R Z5382 u107 107),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2019 71),(R Z6112 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3372,Z6838,Z3372,Z3372⟩⟩,⟨⟨Z269,Z4984,(R Z7798 u104 104),Z269⟩,⟨Z1197,(R Z5569 u93 93),Z1197,Z1197⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6342 u52 52) u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3674,(R Z6937 u80 80),Z3674,Z3674⟩⟩,⟨⟨Z472,(R Z5139 u107 107),Z472,Z472⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5736,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2637 u52 52) u59 59),Z6532,(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,⟨Z3863,(R Z7213 u52 52),Z3863,Z3863⟩⟩,⟨⟨(R u7 Z725 7),Z5258,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1819 36),(R Z5854 u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2908,(R Z6746 u52 52),Z2908,Z2908⟩,⟨(R Z4396 u93 93),(R Z7393 u52 52),(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4907 u93 93),(R Z7630 u52 52),(R u65 Z33 65)⟩,⟨(R Z1022 u92 92),Z5400,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u57 Z2095 57),Z6172,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3425,(R Z6864 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z318 71),Z5031,Z7820,(R u71 Z318 71)⟩,⟨(R Z1229 u87 87),(R Z5608 u107 107),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u126 Z2391 126),Z6386,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3733,(R Z6969 u52 52),Z3733,Z3733⟩⟩,⟨⟨(R u76 Z576 76),(R Z5162 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1606,(R Z5768 u114 114),Z1606,Z1606⟩,⟨Z2663,Z6614,Z2663,Z2663⟩,⟨Z4103,(R Z7260 u104 104),Z4103,Z4103⟩⟩,⟨⟨(R u1 Z814 1),Z5285,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,Z5978,Z1879,Z1879⟩,⟨(R u121 Z2955 121),Z6765,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4446 u114 114),(R Z7457 u80 80),(R Z4446 u114 114),(R Z4446 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4930,Z7701,(R u65 Z67 65)⟩,⟨Z1077,(R Z5514 u93 93),Z1077,Z1077⟩,⟨Z2187,(R Z6226 u52 52),Z2187,Z2187⟩,⟨Z3498,(R Z6883 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z340 7),(R Z5069 u117 117),(R Z7843 u104 104),(R u7 Z340 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5626 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6432 u104 104),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3780,Z7018,Z3780,Z3780⟩⟩,⟨⟨Z623,(R Z5194 u93 93),Z623,Z623⟩,⟨(R u65 Z1692 65),(R (R Z5792 u107 107) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6654 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4203,(R Z7284 u104 104),Z4203,Z4203⟩⟩,⟨⟨Z885,(R Z5333 u93 93),Z885,Z885⟩,⟨Z1925,Z6014,Z1925,Z1925⟩,⟨Z3105,Z6794,Z3105,Z3105⟩,⟨(R Z4539 u117 117),Z7493,(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4949,Z7778,(R u76 Z178 76)⟩,⟨(R Z1126 u94 94),(R Z5549 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2248,Z6292,Z2248,Z2248⟩,⟨Z3582,Z6900,Z3582,Z3582⟩⟩,⟨⟨(R u65 Z421 65),(R Z5108 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1405 28),Z5645,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u57 Z2512 57),Z6480,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3827,(R Z7105 u52 52),Z3827,Z3827⟩⟩,⟨⟨Z696,(R Z5227 u93 93),Z696,Z696⟩,⟨Z1756,Z5820,Z1756,Z1756⟩,⟨Z2837,(R Z6702 u52 52),Z2837,Z2837⟩,⟨Z4286,(R Z7330 u52 52),Z4286,Z4286⟩⟩,⟨⟨(R u27 Z926 27),Z5363,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R Z1974 u104 104),Z6056,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6814,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R Z4610 u107 107),(R Z7564 u52 52),(R Z4610 u107 107),(R Z4610 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4683 u114 114),Z7606,(R u65 Z21 65)⟩,⟨Z1000,(R (R Z5386 u107 107) u117 117),Z1000,Z1000⟩,⟨(R Z2024 u104 104),Z6136,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3378,Z6852,Z3378,Z3378⟩⟩,⟨⟨Z291,Z4988,Z7802,Z291⟩,⟨Z1206,(R (R Z5575 u93 93) u114 114),Z1206,Z1206⟩,⟨Z2342,Z6352,Z2342,Z2342⟩,⟨Z3690,(R Z6942 u80 80),Z3690,Z3690⟩⟩,⟨⟨(R u76 Z479 76),(R Z5148 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u27 Z1554 27),(R Z5741 u114 114),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2645,Z6580,Z2645,Z2645⟩,⟨Z3880,Z7221,Z3880,Z3880⟩⟩,⟨⟨(R u71 Z748 71),Z5266,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1825 36),Z5866,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2926 u128 128),Z6751,(R Z2926 u128 128),(R Z2926 u128 128)⟩,⟨(R (R Z4407 u93 93) u117 117),(R Z7411 u80 80),(R (R Z4407 u93 93) u117 117),(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4912 u107 107),Z7654,(R u1 Z37 1)⟩,⟨Z1030,(R Z5405 u114 114),Z1030,Z1030⟩,⟨(R u121 Z2126 121),Z6184,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3445,Z6868,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z324 71),(R Z5038 u117 117),(R Z7824 u104 104),(R u71 Z324 71)⟩,⟨(R Z1233 u87 87),Z5612,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2401,Z6400,Z2401,Z2401⟩,⟨Z3739,Z6976,Z3739,Z3739⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z5168 u117 117),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R u28 Z1612 28),Z5772,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2699,Z6626,Z2699,Z2699⟩,⟨(R Z4154 u107 107),Z7264,(R Z4154 u107 107),(R Z4154 u107 107)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5294 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,Z5986,Z1894,Z1894⟩,⟨(R u121 Z2959 121),(R Z6774 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4455 u117 117),(R (R Z7463 u80 80) u104 104),(R Z4455 u117 117),(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4934,(R Z7710 u52 52),(R u65 Z71 65)⟩,⟨Z1082,(R Z5518 u93 93),Z1082,Z1082⟩,⟨Z2196,Z6240,Z2196,Z2196⟩,⟨Z3519,Z6887,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z344 7),Z5077,(R Z7847 u104 104),(R u7 Z344 7)⟩,⟨(R u28 (R u27 Z1344 27) 28),Z5630,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨Z2461,Z6446,Z2461,Z2461⟩,⟨Z3787,Z7026,Z3787,Z3787⟩⟩,⟨⟨(R Z649 u93 93),(R Z5199 u107 107),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1700 65),(R Z5797 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2813 126),(R Z6668 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4234,Z7289,Z4234,Z4234⟩⟩,⟨⟨Z895,(R Z5337 u93 93),Z895,Z895⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6024 u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z3121 u92 92),Z6800,(R Z3121 u92 92),(R Z3121 u92 92)⟩,⟨(R Z4555 u107 107),Z7497,(R Z4555 u107 107),(R Z4555 u107 107)⟩⟩⟩,⟨⟨⟨Z194,(R Z4969 u93 93),Z7783,Z194⟩,⟨(R u7 Z1135 7),(R (R Z5554 u93 93) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2256 36),(R Z6306 u80 80),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3613,Z6909,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z428 65),(R Z5113 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5712,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u121 Z2547 121),Z6500,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3831,(R Z7164 u104 104),Z3831,Z3831⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5231 u93 93) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5829,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2848,(R Z6712 u52 52),Z2848,Z2848⟩,⟨(R Z4299 u117 117),Z7362,(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩,⟨⟨(R Z966 u87 87),Z5368,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u7 Z1981 7),Z6074,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3321,Z6818,Z3321,Z3321⟩,⟨Z4630,Z7579,Z4630,Z4630⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4643,Z7584,(R u1 Z6 1)⟩,⟨(R u28 Z972 28),Z5374,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1992 7),Z6086,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3335,Z6828,Z3335,Z3335⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4974 u93 93),(R (R Z7789 u52 52) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5561 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2287 76),(R Z6324 u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3656,Z6920,Z3656,Z3656⟩⟩,⟨⟨Z459,Z5120,Z459,Z459⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5721 u107 107) u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6514 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3840,(R Z7193 u80 80),Z3840,Z3840⟩⟩,⟨⟨(R u7 Z713 7),(R Z5238 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,(R Z5840 u114 114),Z1791,Z1791⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6723,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z4371 u93 93),(R Z7375 u52 52),(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4703,Z7615,(R u65 Z26 65)⟩,⟨Z1009,Z5392,Z1009,Z1009⟩,⟨Z2044,(R Z6150 u104 104),Z2044,Z2044⟩,⟨Z3386,Z6857,Z3386,Z3386⟩⟩,⟨⟨Z297,Z5014,(R (R Z7810 u52 52) u104 104),Z297⟩,⟨Z1222,(R (R Z5582 u93 93) u117 117),Z1222,Z1222⟩,⟨(R u126 Z2377 126),Z6370,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3712,(R Z6954 u104 104),Z3712,Z3712⟩⟩,⟨⟨Z485,(R Z5153 u117 117),Z485,Z485⟩,⟨(R u63 Z1568 63),(R (R Z5755 u107 107) u114 114),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2655,(R Z6596 u52 52),Z2655,Z2655⟩,⟨Z3885,Z7226,Z3885,Z3885⟩⟩,⟨⟨(R Z779 u12 12),(R Z5277 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1836 36),Z5962,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z6757,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩,⟨(R Z4416 u93 93),(R Z7419 u80 80),(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4919,(R Z7665 u52 52),(R u1 Z42 1)⟩,⟨Z1047,(R Z5412 u117 117),Z1047,Z1047⟩,⟨(R (R Z2161 u46 46) u58 58),Z6204,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3472,(R (R Z6876 u52 52) u104 104),Z3472,Z3472⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5048,(R Z7830 u52 52),(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 Z1271 121),(R Z5618 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2413 63),Z6416,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3760,Z7005,Z3760,Z3760⟩⟩,⟨⟨Z605,(R Z5174 u117 117),Z605,Z605⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5781,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z6636 u104 104),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z4179,Z7271,Z4179,Z4179⟩⟩,⟨⟨(R u65 Z854 65),Z5305,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1908,Z6000,Z1908,Z1908⟩,⟨(R u121 Z2964 121),(R Z6785 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4462,(R (R Z7480 u80 80) u104 104),Z4462,Z4462⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4942,Z7769,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R (R Z5538 u93 93) u117 117),Z1108,Z1108⟩,⟨(R Z2214 u59 59),Z6264,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3547,Z6893,Z3547,Z3547⟩⟩,⟨⟨Z387,(R Z5082 u114 114),Z387,Z387⟩,⟨(R (R u27 Z1367 27) u59 59),Z5636,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2481,Z6464,Z2481,Z2481⟩,⟨Z3803,Z7055,Z3803,Z3803⟩⟩,⟨⟨Z654,(R Z5204 u117 117),Z654,Z654⟩,⟨(R u36 Z1715 36),(R (R Z5804 u107 107) u114 114),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u63 Z2827 63),(R (R Z6682 u52 52) u104 104),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R Z4259 u93 93),(R Z7303 u80 80),(R Z4259 u93 93),(R Z4259 u93 93)⟩⟩,⟨⟨(R Z912 u114 114),Z5344,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1957,Z6036,Z1957,Z1957⟩,⟨(R u126 Z3204 126),Z6806,(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨Z4584,Z7531,Z4584,Z4584⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4654,Z7598,(R u1 Z14 1)⟩,⟨(R u28 Z978 28),(R Z5378 u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1997 7),Z6100,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3353,(R Z6834 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z247,Z4981,Z7793,Z247⟩,⟨Z1182,(R (R Z5566 u93 93) u114 114),Z1182,Z1182⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6334 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3666,Z6929,Z3666,Z3666⟩⟩,⟨⟨(R u76 Z467 76),Z5124,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5728 u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2632,(R Z6526 u52 52),Z2632,Z2632⟩,⟨Z3860,Z7207,Z3860,Z3860⟩⟩,⟨⟨(R u7 Z720 7),(R Z5243 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5847 u117 117),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6728,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4391 u93 93),(R Z7389 u104 104),(R Z4391 u93 93),(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4716 u117 117),(R Z7624 u104 104),(R u65 Z30 65)⟩,⟨(R Z1018 u92 92),(R Z5397 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2054,(R Z6162 u52 52),Z2054,Z2054⟩,⟨Z3413,(R Z6861 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5023 u107 107) u114 114),(R Z7815 u52 52),(R u7 Z314 7)⟩,⟨Z1226,Z5600,Z1226,Z1226⟩,⟨(R u126 Z2386 126),Z6380,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3719,Z6965,Z3719,Z3719⟩⟩,⟨⟨(R Z515 u12 12),(R Z5158 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5761,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2660,Z6606,Z2660,Z2660⟩,⟨Z4071,Z7257,Z4071,Z4071⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5281 u107 107) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1871,(R Z5972 u80 80),Z1871,Z1871⟩,⟨(R u121 Z2952 121),(R Z6762 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4439,(R Z7441 u80 80),Z4439,Z4439⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4927,(R Z7685 u52 52),(R u65 Z64 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5511 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2183,(R Z6214 u104 104),Z2183,Z2183⟩,⟨Z3489,Z6880,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z337 7),Z5057,(R (R Z7835 u52 52) u104 104),(R u7 Z337 7)⟩,⟨(R u30 (R u28 Z1300 28) 30),(R Z5622 u107 107),(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,⟨(R Z2449 u107 107),Z6424,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3775,Z7015,Z3775,Z3775⟩⟩,⟨⟨Z618,(R Z5183 u117 117),Z618,Z618⟩,⟨Z1659,(R Z5789 u107 107),Z1659,Z1659⟩,⟨Z2735,(R Z6648 u52 52),Z2735,Z2735⟩,⟨(R Z4199 u93 93),(R Z7276 u52 52),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩,⟨⟨Z877,(R Z5330 u93 93),Z877,Z877⟩,⟨(R Z1922 u117 117),Z6008,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z3046 121),(R (R Z6791 u52 52) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4528,Z7489,Z4528,Z4528⟩⟩⟩,⟨⟨⟨Z141,(R Z4946 u114 114),(R Z7774 u52 52),Z141⟩,⟨Z1121,(R (R Z5545 u93 93) u114 114),Z1121,Z1121⟩,⟨(R u36 Z2244 36),Z6278,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3575,Z6897,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z405 1),Z5086,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 (R u27 Z1399 27) 28),(R Z5641 u114 114),(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6474 u104 104),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3824,(R Z7073 u80 80),Z3824,Z3824⟩⟩,⟨⟨Z683,(R Z5224 u93 93),Z683,Z683⟩,⟨(R u36 Z1728 36),(R Z5817 u114 114),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u63 Z2833 63),Z6690,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z4271,Z7326,Z4271,Z4271⟩⟩,⟨⟨(R Z916 u114 114),(R Z5348 u117 117),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1971 u104 104),Z6048,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z3231 63),Z6811,(R u63 Z3231 63),(R u63 Z3231 63)⟩,⟨(R Z4603 u107 107),Z7545,(R Z4603 u107 107),(R Z4603 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4668,(R Z7603 u52 52),(R u1 Z18 1)⟩,⟨(R u28 Z987 28),(R Z5383 u107 107),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2021 71),Z6116,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3373,Z6848,Z3373,Z3373⟩⟩,⟨⟨Z270,(R Z4985 u114 114),Z7799,Z270⟩,⟨Z1201,(R Z5570 u93 93),Z1201,Z1201⟩,⟨(R Z2321 u61 61),(R (R Z6344 u52 52) u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3675,(R Z6938 u80 80),Z3675,Z3675⟩⟩,⟨⟨Z476,Z5141,Z476,Z476⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5738 u114 114),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2638 u52 52) u59 59),Z6572,(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,⟨Z3866,Z7216,Z3866,Z3866⟩⟩,⟨⟨(R u71 Z742 71),(R Z5259 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1820 36),(R (R Z5858 u114 114) u117 117),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2911,Z6748,Z2911,Z2911⟩,⟨(R (R Z4399 u93 93) u114 114),(R Z7398 u80 80),(R (R Z4399 u93 93) u114 114),(R (R Z4399 u93 93) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4908,Z7631,(R u65 Z34 65)⟩,⟨Z1023,Z5401,Z1023,Z1023⟩,⟨(R u121 Z2115 121),(R Z6176 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3427,Z6865,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z319 71),(R Z5032 u117 117),(R Z7821 u52 52),(R u71 Z319 71)⟩,⟨(R Z1230 u87 87),Z5609,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u126 Z2393 126),Z6392,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3735,Z6973,Z3735,Z3735⟩⟩,⟨⟨(R u76 Z581 76),(R Z5163 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u30 Z1608 30),Z5769,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2664,Z6620,Z2664,Z2664⟩,⟨Z4116,Z7261,Z4116,Z4116⟩⟩,⟨⟨(R u1 Z817 1),(R Z5286 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,Z5980,Z1885,Z1885⟩,⟨(R u121 Z2956 121),Z6766,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4450,(R Z7458 u80 80),Z4450,Z4450⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4931 u114 114),Z7702,(R u65 Z68 65)⟩,⟨(R u30 Z1078 30),(R (R Z5515 u93 93) u114 114),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2188,(R Z6228 u52 52),Z2188,Z2188⟩,⟨Z3500,Z6884,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z341 7),Z5071,(R (R Z7844 u52 52) u104 104),(R u7 Z341 7)⟩,⟨(R Z1339 u94 94),Z5627,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6440,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3782,(R Z7020 u52 52),Z3782,Z3782⟩⟩,⟨⟨Z625,Z5195,Z625,Z625⟩,⟨(R u65 Z1694 65),(R Z5793 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6656 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4221,(R (R Z7285 u52 52) u104 104),Z4221,Z4221⟩⟩,⟨⟨Z888,(R (R Z5334 u93 93) u114 114),Z888,Z888⟩,⟨Z1928,Z6018,Z1928,Z1928⟩,⟨(R Z3118 u128 128),Z6795,(R Z3118 u128 128),(R Z3118 u128 128)⟩,⟨Z4543,Z7494,Z4543,Z4543⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4950,Z7779,(R u76 Z181 76)⟩,⟨(R Z1127 u94 94),(R (R Z5551 u93 93) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u36 Z2250 36),(R Z6296 u80 80),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3583,(R Z6902 u80 80),Z3583,Z3583⟩⟩,⟨⟨(R u65 Z422 65),(R Z5110 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1407 28),(R Z5647 u117 117),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u57 Z2515 57),Z6484,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3828,Z7115,Z3828,Z3828⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5228 u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5821,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u63 Z2839 63),(R Z6704 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4291 u114 114),(R Z7338 u104 104),(R Z4291 u114 114),(R Z4291 u114 114)⟩⟩,⟨⟨Z940,Z5365,Z940,Z940⟩,⟨Z1975,Z6060,Z1975,Z1975⟩,⟨Z3318,Z6815,Z3318,Z3318⟩,⟨(R Z4615 u107 107),Z7567,(R Z4615 u107 107),(R Z4615 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4688 u114 114),(R Z7607 u104 104),(R u65 Z22 65)⟩,⟨Z1002,(R Z5387 u107 107),Z1002,Z1002⟩,⟨(R u36 Z2035 36),Z6138,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3380,Z6853,Z3380,Z3380⟩⟩,⟨⟨Z293,Z4989,(R Z7803 u104 104),Z293⟩,⟨Z1207,(R (R Z5577 u93 93) u117 117),Z1207,Z1207⟩,⟨Z2344,Z6356,Z2344,Z2344⟩,⟨Z3696,(R (R Z6944 u52 52) u80 80),Z3696,Z3696⟩⟩,⟨⟨(R u76 Z480 76),Z5149,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u63 Z1557 63),(R Z5748 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2646,(R Z6582 u104 104),Z2646,Z2646⟩,⟨Z3881,(R Z7222 u104 104),Z3881,Z3881⟩⟩,⟨⟨(R u71 Z749 71),(R Z5268 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1827 36),(R Z5869 u117 117),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6752,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R (R Z4408 u93 93) u117 117),(R Z7414 u80 80),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4913,Z7656,(R u1 Z38 1)⟩,⟨Z1032,(R Z5406 u114 114),Z1032,Z1032⟩,⟨(R u121 Z2128 121),Z6188,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3446,(R Z6869 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z326 71),(R Z5042 u114 114),(R (R Z7825 u52 52) u104 104),(R u71 Z326 71)⟩,⟨Z1235,(R Z5613 u117 117),Z1235,Z1235⟩,⟨Z2402,Z6404,Z2402,Z2402⟩,⟨Z3754,Z6979,Z3754,Z3754⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5169,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1614,(R (R Z5775 u114 114) u117 117),Z1614,Z1614⟩,⟨Z2701,Z6628,Z2701,Z2701⟩,⟨Z4162,Z7265,Z4162,Z4162⟩⟩,⟨⟨(R u65 Z843 65),(R Z5298 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1895,Z5988,Z1895,Z1895⟩,⟨(R u121 Z2960 121),Z6776,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4456 u117 117),(R (R Z7466 u52 52) u80 80),(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4935,(R Z7713 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 Z1087 30),(R Z5519 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2207,Z6244,Z2207,Z2207⟩,⟨Z3521,Z6888,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z361 71),Z5078,(R Z7849 u52 52),(R u71 Z361 71)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5632 u114 114),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2463,Z6448,Z2463,Z2463⟩,⟨Z3789,(R Z7027 u104 104),Z3789,Z3789⟩⟩,⟨⟨(R Z650 u93 93),Z5200,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1701 65),(R (R Z5798 u107 107) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2818 126),Z6672,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4235,(R Z7292 u52 52),Z4235,Z4235⟩⟩,⟨⟨Z901,(R Z5338 u93 93),Z901,Z901⟩,⟨(R Z1946 u46 46),Z6026,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z6801 u104 104),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,⟨Z4559,Z7498,Z4559,Z4559⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4970 u93 93) u107 107),Z7784,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5556 u93 93) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2259 36),(R Z6308 u80 80),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3644,Z6911,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z430 65),Z5116,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1450 30),Z5715,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u121 Z2548 121),Z6502,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3833,Z7175,Z3833,Z3833⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5232 u93 93),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1763 u114 114),(R Z5832 u117 117),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6713,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z4303,(R Z7365 u104 104),Z4303,Z4303⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5369 u117 117),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u7 Z1984 7),Z6076,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3322,Z6821,Z3322,Z3322⟩,⟨Z4631,Z7580,Z4631,Z4631⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4644,(R Z7586 u52 52),(R u1 Z7 1)⟩,⟨Z973,Z5375,Z973,Z973⟩,⟨(R u7 Z1993 7),Z6092,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3339,Z6831,Z3339,Z3339⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4975 u93 93) u117 117),(R Z7790 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5562 u93 93) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6328 u80 80),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3658,Z6923,Z3658,Z3658⟩⟩,⟨⟨(R Z461 u12 12),(R Z5121 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5722 u107 107),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6516 u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3854,(R Z7194 u80 80),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z714 7),Z5240,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1803,(R Z5841 u114 114),Z1803,Z1803⟩,⟨Z2878,Z6724,Z2878,Z2878⟩,⟨(R Z4379 u93 93),(R Z7383 u104 104),(R Z4379 u93 93),(R Z4379 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4711 u117 117),(R Z7616 u52 52),(R u65 Z27 65)⟩,⟨Z1012,(R Z5393 u117 117),Z1012,Z1012⟩,⟨(R u36 Z2047 36),(R Z6152 u104 104),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3388,(R Z6858 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z304 7),Z5016,Z7812,(R u7 Z304 7)⟩,⟨Z1223,(R Z5584 u93 93),Z1223,Z1223⟩,⟨(R u126 Z2380 126),Z6372,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3713,(R Z6957 u52 52),Z3713,Z3713⟩⟩,⟨⟨Z486,Z5154,Z486,Z486⟩,⟨(R u63 (R u27 Z1572 27) 63),(R (R Z5757 u107 107) u117 117),(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨Z2656,Z6600,Z2656,Z2656⟩,⟨Z4059,Z7232,Z4059,Z4059⟩⟩,⟨⟨(R Z780 u12 12),(R Z5278 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5964,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u121 Z2949 121),Z6758,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4427,(R (R Z7421 u52 52) u80 80),Z4427,Z4427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4921,(R Z7671 u52 52),(R u1 Z44 1)⟩,⟨Z1049,(R Z5413 u117 117),Z1049,Z1049⟩,⟨(R (R Z2162 u46 46) u58 58),Z6206,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3473,(R Z6877 u104 104),Z3473,Z3473⟩⟩,⟨⟨Z334,(R Z5051 u117 117),Z7831,Z334⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z5619 u107 107) u114 114),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2423,Z6418,Z2423,Z2423⟩,⟨Z3761,Z7010,Z3761,Z3761⟩⟩,⟨⟨Z606,Z5176,Z606,Z606⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5783 u117 117),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6638,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z4183,(R Z7273 u104 104),Z4183,Z4183⟩⟩,⟨⟨(R u65 Z856 65),Z5310,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,Z6002,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6786 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4463,(R (R (R Z7481 u52 52) u80 80) u104 104),Z4463,Z4463⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4943 u107 107),(R Z7771 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z5540 u93 93),Z1114,Z1114⟩,⟨(R Z2215 u59 59),Z6268,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨Z3548,Z6894,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z389 1),Z5083,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 (R u27 Z1395 27) 28),(R Z5638 u114 114),(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6466,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3805,Z7059,Z3805,Z3805⟩⟩,⟨⟨(R u30 Z655 30),Z5205,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u36 Z1723 36),(R (R Z5805 u107 107) u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2828,(R (R Z6684 u52 52) u104 104),Z2828,Z2828⟩,⟨(R Z4260 u93 93),Z7307,(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩,⟨⟨(R Z913 u114 114),Z5345,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1960,Z6040,Z1960,Z1960⟩,⟨(R u126 Z3205 126),Z6807,(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨(R Z4591 u107 107),Z7535,(R Z4591 u107 107),(R Z4591 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4655,Z7599,(R u1 Z15 1)⟩,⟨(R u28 Z981 28),Z5379,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2016 71),Z6104,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3355,Z6835,Z3355,Z3355⟩⟩,⟨⟨Z267,(R Z4982 u107 107),Z7795,Z267⟩,⟨Z1189,(R Z5567 u93 93),Z1189,Z1189⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6338 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3671,Z6931,Z3671,Z3671⟩⟩,⟨⟨(R u76 Z469 76),Z5125,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5729,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2634 u52 52) u59 59),(R Z6528 u52 52),(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,⟨Z3861,Z7208,Z3861,Z3861⟩⟩,⟨⟨(R u7 Z722 7),Z5244,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5848 u117 117),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6729 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4392 u93 93),(R (R Z7390 u52 52) u104 104),(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4904,(R (R Z7625 u52 52) u104 104),(R u65 Z31 65)⟩,⟨(R Z1020 u92 92),Z5398,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u57 Z2086 57),(R Z6164 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3415,Z6862,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z316 7),(R Z5024 u107 107),(R Z7817 u52 52),(R u7 Z316 7)⟩,⟨Z1227,Z5601,Z1227,Z1227⟩,⟨(R u126 Z2388 126),(R Z6382 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3721,(R Z6966 u104 104),Z3721,Z3721⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5160 u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R Z5762 u114 114),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨Z2661,(R Z6610 u104 104),Z2661,Z2661⟩,⟨Z4094,Z7258,Z4094,Z4094⟩⟩,⟨⟨(R Z784 u12 12),(R Z5282 u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1876,Z5974,Z1876,Z1876⟩,⟨(R u121 Z2953 121),Z6763,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4440,(R Z7453 u80 80),Z4440,Z4440⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4928 u107 107),Z7686,(R u65 Z65 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5512 u93 93) u107 107),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2185,(R Z6216 u104 104),Z2185,Z2185⟩,⟨Z3493,(R Z6881 u52 52),Z3493,Z3493⟩⟩,⟨⟨(R u7 Z338 7),(R Z5059 u93 93),(R Z7838 u52 52),(R u7 Z338 7)⟩,⟨Z1322,(R Z5623 u107 107),Z1322,Z1322⟩,⟨(R (R Z2450 u107 107) u127 127),Z6428,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3776,Z7016,Z3776,Z3776⟩⟩,⟨⟨Z620,Z5185,Z620,Z620⟩,⟨(R u1 Z1672 1),(R (R Z5790 u107 107) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2738,Z6650,Z2738,Z2738⟩,⟨(R Z4200 u93 93),(R Z7278 u104 104),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨Z879,(R (R Z5331 u93 93) u107 107),Z879,Z879⟩,⟨(R Z1923 u117 117),(R Z6010 u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3071,(R Z6792 u80 80),Z3071,Z3071⟩,⟨(R Z4531 u114 114),Z7490,(R Z4531 u114 114),(R Z4531 u114 114)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4947,Z7775,(R u36 Z160 36)⟩,⟨(R Z1123 u94 94),(R Z5546 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2245,Z6284,Z2245,Z2245⟩,⟨Z3579,Z6898,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z415 65),(R Z5102 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R u27 Z1401 27) 28),(R Z5643 u117 117),(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6476 u104 104),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3825,(R Z7078 u80 80),Z3825,Z3825⟩⟩,⟨⟨Z685,(R Z5225 u93 93),Z685,Z685⟩,⟨Z1729,Z5818,Z1729,Z1729⟩,⟨(R u63 Z2834 63),(R Z6694 u52 52),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z4275,(R Z7327 u104 104),Z4275,Z4275⟩⟩,⟨⟨(R u27 Z919 27),Z5349,(R u27 Z919 27),(R u27 Z919 27)⟩,⟨(R Z1972 u104 104),Z6050,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6812,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨(R (R Z4605 u107 107) u117 117),Z7548,(R (R Z4605 u107 107) u117 117),(R (R Z4605 u107 107) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4675 u114 114),Z7604,(R u65 Z19 65)⟩,⟨Z997,(R (R Z5384 u107 107) u114 114),Z997,Z997⟩,⟨(R u71 Z2022 71),Z6120,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3375,Z6849,Z3375,Z3375⟩⟩,⟨⟨Z289,Z4986,Z7800,Z289⟩,⟨Z1203,(R (R (R Z5573 u93 93) u114 114) u117 117),Z1203,Z1203⟩,⟨Z2334,(R Z6348 u80 80),Z2334,Z2334⟩,⟨Z3677,(R Z6939 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R u76 Z477 76),(R Z5142 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5739 u114 114) u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2640,Z6574,Z2640,Z2640⟩,⟨Z3868,Z7218,Z3868,Z3868⟩⟩,⟨⟨(R u71 Z745 71),(R Z5262 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1822 36),(R Z5860 u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2917,(R Z6749 u80 80),Z2917,Z2917⟩,⟨(R Z4403 u93 93),(R (R Z7406 u80 80) u104 104),(R Z4403 u93 93),(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨Z35,Z4910,(R Z7632 u52 52),Z35⟩,⟨Z1025,(R Z5403 u114 114),Z1025,Z1025⟩,⟨(R u121 Z2117 121),Z6180,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3441,Z6866,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z320 71),Z5034,Z7822,(R u71 Z320 71)⟩,⟨(R Z1231 u87 87),Z5610,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u126 Z2394 126),(R Z6394 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3737,Z6974,Z3737,Z3737⟩⟩,⟨⟨(R u76 Z587 76),Z5165,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u30 Z1609 30),(R Z5770 u117 117),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2665,(R Z6622 u52 52),Z2665,Z2665⟩,⟨Z4138,Z7262,Z4138,Z4138⟩⟩,⟨⟨(R u1 Z823 1),(R Z5288 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,Z5982,Z1888,Z1888⟩,⟨(R u121 Z2957 121),Z6771,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4453 u117 117),(R (R Z7459 u52 52) u80 80),(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4932,(R Z7703 u52 52),(R u65 Z69 65)⟩,⟨Z1079,(R Z5516 u93 93),Z1079,Z1079⟩,⟨Z2193,Z6232,Z2193,Z2193⟩,⟨Z3501,Z6885,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z342 7),(R Z5074 u93 93),(R Z7845 u104 104),(R u7 Z342 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5628 u117 117),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2454,(R Z6442 u52 52),Z2454,Z2454⟩,⟨Z3784,(R Z7022 u104 104),Z3784,Z3784⟩⟩,⟨⟨(R Z646 u93 93),Z5197,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1695 65),(R Z5794 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6658,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4224,(R Z7286 u104 104),Z4224,Z4224⟩⟩,⟨⟨Z890,(R Z5335 u93 93),Z890,Z890⟩,⟨Z1931,Z6020,Z1931,Z1931⟩,⟨(R (R Z3119 u92 92) u128 128),Z6798,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,⟨Z4548,Z7495,Z4548,Z4548⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4966 u93 93),(R Z7780 u52 52),(R u76 Z184 76)⟩,⟨(R Z1128 u94 94),(R (R Z5552 u93 93) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u36 Z2253 36),(R Z6300 u80 80),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3585,Z6903,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5111 u93 93) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1409 28),(R Z5648 u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u57 Z2516 57),(R Z6488 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3829,Z7160,Z3829,Z3829⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5229 u93 93) u114 114),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1760 u100 100),(R Z5825 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u63 Z2840 63),Z6708,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z4294,Z7340,Z4294,Z4294⟩⟩,⟨⟨Z947,Z5366,Z947,Z947⟩,⟨(R Z1976 u104 104),Z6068,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3319,(R Z6816 u52 52),Z3319,Z3319⟩,⟨Z4623,Z7572,Z4623,Z4623⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4695 u117 117),Z7608,(R u65 Z23 65)⟩,⟨Z1003,(R Z5388 u107 107),Z1003,Z1003⟩,⟨Z2038,Z6142,Z2038,Z2038⟩,⟨Z3382,(R Z6854 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z294,Z5007,(R Z7806 u52 52),Z294⟩,⟨Z1219,(R Z5578 u93 93),Z1219,Z1219⟩,⟨Z2345,Z6358,Z2345,Z2345⟩,⟨Z3707,Z6946,Z3707,Z3707⟩⟩,⟨⟨(R u76 Z481 76),Z5150,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u27 Z1558 27),Z5750,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2647,(R Z6584 u104 104),Z2647,Z2647⟩,⟨Z3882,Z7223,Z3882,Z3882⟩⟩,⟨⟨(R u71 Z751 71),Z5270,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1829 36),Z5954,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2930 u104 104) u128 128),Z6753,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩,⟨(R Z4411 u93 93),(R Z7415 u80 80),(R Z4411 u93 93),(R Z4411 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4914,Z7657,(R u1 Z39 1)⟩,⟨Z1038,(R Z5408 u117 117),Z1038,Z1038⟩,⟨Z2136,Z6192,Z2136,Z2136⟩,⟨Z3469,(R Z6872 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5043 u114 114) u117 117),Z7827,(R u71 Z327 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5614,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u63 Z2404 63),Z6406,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3756,Z6981,Z3756,Z3756⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z5170,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u30 (R u28 Z1617 28) 30),(R Z5776 u114 114),(R u30 (R u28 Z1617 28) 30),(R u30 (R u28 Z1617 28) 30)⟩,⟨Z2710,Z6630,Z2710,Z2710⟩,⟨Z4170,Z7266,Z4170,Z4170⟩⟩,⟨⟨(R u65 Z849 65),(R Z5300 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z5994,Z1897,Z1897⟩,⟨(R u121 Z2961 121),(R Z6777 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4457,(R Z7470 u80 80),Z4457,Z4457⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4938 u93 93),Z7714,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5532 u93 93),Z1088,Z1088⟩,⟨(R Z2210 u59 59),Z6248,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3522,Z6889,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z363 71),(R Z5079 u107 107),(R Z7851 u52 52),(R u71 Z363 71)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z5633,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2472,Z6452,Z2472,Z2472⟩,⟨Z3791,(R Z7028 u104 104),Z3791,Z3791⟩⟩,⟨⟨(R Z651 u93 93),Z5201,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1704 65),(R Z5799 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2821 u114 114) u117 117),(R Z6674 u104 104),(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨(R Z4239 u117 117),(R Z7294 u80 80),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨Z904,Z5341,Z904,Z904⟩,⟨(R (R Z1948 u46 46) u54 54),Z6028,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6803,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨Z4562,(R Z7499 u52 52),Z4562,Z4562⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4971 u93 93),(R Z7785 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5557 u93 93) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2280,(R Z6316 u80 80),Z2280,Z2280⟩,⟨Z3645,(R Z6912 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z431 65),Z5117,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1455 30),(R Z5717 u107 107),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6506,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3835,Z7179,Z3835,Z3835⟩⟩,⟨⟨Z705,(R Z5233 u93 93),Z705,Z705⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5833 u117 117),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6714,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨Z4307,Z7366,Z4307,Z4307⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z5370,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u7 Z1986 7),Z6080,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3324,Z6822,Z3324,Z3324⟩,⟨Z4632,Z7581,Z4632,Z4632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4650 u114 114),Z7587,(R u1 Z11 1)⟩,⟨(R u28 Z975 28),(R Z5376 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1995 7),(R Z6094 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3351,Z6832,Z3351,Z3351⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4976 u93 93),Z7791,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5563 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,(R (R Z6330 u80 80) u104 104),Z2295,Z2295⟩,⟨Z3661,Z6926,Z3661,Z3661⟩⟩,⟨⟨(R Z462 u12 12),Z5122,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5723 u107 107),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2613,Z6518,Z2613,Z2613⟩,⟨Z3858,Z7202,Z3858,Z3858⟩⟩,⟨⟨(R u7 Z716 7),(R Z5241 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5843 u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2888,Z6725,Z2888,Z2888⟩,⟨(R Z4383 u93 93),Z7385,(R Z4383 u93 93),(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4713 u117 117),(R Z7621 u52 52),(R u65 Z28 65)⟩,⟨Z1015,Z5394,Z1015,Z1015⟩,⟨(R u36 Z2048 36),Z6154,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3390,Z6859,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z305 7),Z5018,(R Z7813 u52 52),(R u7 Z305 7)⟩,⟨Z1224,Z5598,Z1224,Z1224⟩,⟨(R u126 Z2382 126),Z6374,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3716,Z6959,Z3716,Z3716⟩⟩,⟨⟨Z491,Z5155,Z491,Z491⟩,⟨(R (R (R Z1600 u87 87) u91 91) u93 93),(R Z5758 u107 107),(R (R (R Z1600 u87 87) u91 91) u93 93),(R (R (R Z1600 u87 87) u91 91) u93 93)⟩,⟨Z2658,Z6602,Z2658,Z2658⟩,⟨(R Z4067 u93 93),Z7239,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5279 u107 107) u114 114),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5968,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u121 Z2950 121),(R Z6759 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4434 u107 107),(R Z7422 u80 80),(R Z4434 u107 107),(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4923 u93 93),(R Z7678 u104 104),(R u65 Z62 65)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5415,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2177,Z6208,Z2177,Z2177⟩,⟨Z3475,Z6878,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z335 7),(R Z5052 u117 117),(R Z7832 u52 52),(R u7 Z335 7)⟩,⟨Z1288,(R Z5620 u107 107),Z1288,Z1288⟩,⟨Z2431,Z6420,Z2431,Z2431⟩,⟨Z3762,(R Z7011 u104 104),Z3762,Z3762⟩⟩,⟨⟨Z609,(R Z5180 u114 114),Z609,Z609⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5784 u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6644,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z4191,Z7274,Z4191,Z4191⟩⟩,⟨⟨Z864,(R Z5327 u93 93),Z864,Z864⟩,⟨(R Z1920 u117 117),Z6004,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6788 u80 80) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4464,(R Z7483 u80 80),Z4464,Z4464⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4944,Z7772,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R (R Z5542 u93 93) u107 107),Z1115,Z1115⟩,⟨Z2242,Z6272,Z2242,Z2242⟩,⟨Z3550,Z6895,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z392 1),(R Z5084 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 (R u27 Z1396 27) 28),(R (R Z5639 u114 114) u117 117),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6468,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3808,Z7064,Z3808,Z3808⟩⟩,⟨⟨Z657,Z5206,Z657,Z657⟩,⟨(R u36 Z1724 36),(R (R Z5811 u107 107) u117 117),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2829,(R Z6686 u104 104),Z2829,Z2829⟩,⟨Z4262,Z7320,Z4262,Z4262⟩⟩,⟨⟨(R Z914 u114 114),(R Z5346 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1968,(R Z6044 u80 80),Z1968,Z1968⟩,⟨(R u126 Z3207 126),Z6809,(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨(R Z4594 u107 107),(R Z7541 u104 104),(R Z4594 u107 107),(R Z4594 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4666,Z7601,(R u1 Z16 1)⟩,⟨Z982,Z5380,Z982,Z982⟩,⟨(R u71 Z2018 71),Z6108,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3357,(R Z6837 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z268,Z4983,(R Z7796 u52 52),Z268⟩,⟨Z1195,(R (R Z5568 u93 93) u117 117),Z1195,Z1195⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6340 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3672,(R Z6933 u80 80),Z3672,Z3672⟩⟩,⟨⟨(R u76 Z470 76),Z5138,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5732 u114 114),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2635 u52 52) u59 59),Z6530,(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,⟨Z3862,(R Z7210 u104 104),Z3862,Z3862⟩⟩,⟨⟨(R u7 Z723 7),Z5245,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1817 u107 107),Z5850,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2905,Z6730,Z2905,Z2905⟩,⟨(R Z4393 u93 93),Z7392,(R Z4393 u93 93),(R Z4393 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4905,(R Z7628 u52 52),(R u65 Z32 65)⟩,⟨(R Z1021 u92 92),(R Z5399 u117 117),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u57 Z2089 57),Z6168,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3422,Z6863,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z317 7),(R Z5026 u107 107),(R Z7818 u104 104),(R u7 Z317 7)⟩,⟨Z1228,Z5606,Z1228,Z1228⟩,⟨(R u126 Z2390 126),(R Z6384 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3722,Z6967,Z3722,Z3722⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5161 u107 107) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R (R Z1605 u87 87) u91 91) u93 93) u127 127),Z5765,(R (R (R (R Z1605 u87 87) u91 91) u93 93) u127 127),(R (R (R (R Z1605 u87 87) u91 91) u93 93) u127 127)⟩,⟨Z2662,(R Z6612 u104 104),Z2662,Z2662⟩,⟨Z4102,Z7259,Z4102,Z4102⟩⟩,⟨⟨Z811,(R Z5283 u107 107),Z811,Z811⟩,⟨Z1877,Z5976,Z1877,Z1877⟩,⟨(R u121 Z2954 121),(R Z6764 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4443,(R (R Z7456 u80 80) u104 104),Z4443,Z4443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4929,Z7697,(R u65 Z66 65)⟩,⟨Z1076,(R Z5513 u93 93),Z1076,Z1076⟩,⟨Z2186,Z6224,Z2186,Z2186⟩,⟨Z3495,Z6882,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z339 7),Z5065,(R Z7840 u52 52),(R u7 Z339 7)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5625,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2451 u127 127),(R Z6430 u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3778,(R Z7017 u104 104),Z3778,Z3778⟩⟩,⟨⟨Z621,(R Z5188 u117 117),Z621,Z621⟩,⟨(R u65 Z1689 65),(R Z5791 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6652,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4202,(R Z7283 u104 104),Z4202,Z4202⟩⟩,⟨⟨Z882,(R Z5332 u93 93),Z882,Z882⟩,⟨Z1924,(R Z6012 u104 104),Z1924,Z1924⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),Z6793,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩,⟨Z4535,Z7492,Z4535,Z4535⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4948 u117 117),(R Z7777 u104 104),(R Z162 u12 12)⟩,⟨(R Z1124 u94 94),(R Z5548 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u36 Z2247 36),(R Z6288 u52 52),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3581,(R Z6899 u52 52),Z3581,Z3581⟩⟩,⟨⟨(R u65 Z418 65),(R Z5107 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 (R u27 Z1403 27) 28),Z5644,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R u57 Z2509 57),Z6478,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3826,(R Z7093 u52 52),Z3826,Z3826⟩⟩,⟨⟨Z687,(R (R Z5226 u93 93) u107 107),Z687,Z687⟩,⟨Z1743,(R Z5819 u117 117),Z1743,Z1743⟩,⟨(R u63 Z2836 63),Z6698,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4279 u107 107),Z7328,(R Z4279 u107 107),(R Z4279 u107 107)⟩⟩,⟨⟨(R u27 Z922 27),Z5350,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R Z1973 u104 104),Z6052,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z6813 u104 104),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R (R Z4607 u107 107) u117 117),(R Z7560 u104 104),(R (R Z4607 u107 107) u117 117),(R (R Z4607 u107 107) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4681 u114 114),Z7605,(R u65 Z20 65)⟩,⟨Z999,(R Z5385 u107 107),Z999,Z999⟩,⟨(R u71 Z2023 71),Z6124,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3376,(R Z6851 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z290,(R Z4987 u117 117),(R Z7801 u52 52),Z290⟩,⟨Z1205,(R (R Z5574 u93 93) u114 114),Z1205,Z1205⟩,⟨Z2336,Z6350,Z2336,Z2336⟩,⟨Z3689,(R (R Z6941 u80 80) u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u76 Z478 76),Z5146,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1553,(R Z5740 u114 114),Z1553,Z1553⟩,⟨Z2644,Z6576,Z2644,Z2644⟩,⟨Z3875,Z7220,Z3875,Z3875⟩⟩,⟨⟨(R u71 Z746 71),(R Z5264 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1823 36),(R Z5864 u117 117),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2925 u104 104) u128 128),Z6750,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩,⟨(R (R Z4405 u93 93) u117 117),(R (R Z7409 u52 52) u80 80),(R (R Z4405 u93 93) u117 117),(R (R Z4405 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4911,Z7652,(R u1 Z36 1)⟩,⟨Z1027,(R (R Z5404 u114 114) u117 117),Z1027,Z1027⟩,⟨(R u121 Z2119 121),Z6182,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3443,(R Z6867 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z322 71),(R Z5036 u114 114),(R Z7823 u104 104),(R u71 Z322 71)⟩,⟨(R Z1232 u87 87),(R Z5611 u114 114),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2396,(R Z6396 u52 52),Z2396,Z2396⟩,⟨Z3738,Z6975,Z3738,Z3738⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z5166 u114 114),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u28 Z1611 28),Z5771,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2697,(R Z6624 u52 52),Z2697,Z2697⟩,⟨Z4139,(R Z7263 u52 52),Z4139,Z4139⟩⟩,⟨⟨(R u1 Z830 1),(R Z5292 u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1893,Z5984,Z1893,Z1893⟩,⟨(R u121 Z2958 121),Z6772,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4454 u117 117),(R Z7461 u80 80),(R Z4454 u117 117),(R Z4454 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4933 u117 117),(R Z7707 u104 104),(R u65 Z70 65)⟩,⟨(R u30 Z1081 30),(R (R Z5517 u93 93) u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2194,(R Z6236 u80 80),Z2194,Z2194⟩,⟨Z3505,(R Z6886 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z343 7),Z5075,(R (R Z7846 u52 52) u104 104),(R u7 Z343 7)⟩,⟨(R u28 (R u27 Z1342 27) 28),Z5629,(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨Z2459,(R Z6444 u52 52),Z2459,Z2459⟩,⟨Z3786,Z7024,Z3786,Z3786⟩⟩,⟨⟨Z647,Z5198,Z647,Z647⟩,⟨(R u65 Z1698 65),(R (R Z5796 u107 107) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2812 126),Z6664,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4231 u114 114),(R Z7288 u52 52),(R Z4231 u114 114),(R Z4231 u114 114)⟩⟩,⟨⟨Z892,(R (R Z5336 u93 93) u117 117),Z892,Z892⟩,⟨Z1937,(R Z6022 u52 52),Z1937,Z1937⟩,⟨(R (R Z3120 u92 92) u128 128),Z6799,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,⟨(R Z4554 u107 107),(R Z7496 u104 104),(R Z4554 u107 107),(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4968 u93 93),Z7781,(R Z190 u100 100)⟩,⟨(R u7 Z1132 7),(R (R (R Z5553 u93 93) u107 107) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2254,(R Z6304 u80 80),Z2254,Z2254⟩,⟨Z3589,Z6905,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z427 65),(R Z5112 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1412 28),Z5650,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u57 Z2518 57),Z6492,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3830,(R Z7163 u104 104),Z3830,Z3830⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5230 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5828 u117 117),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u63 Z2843 63),(R Z6710 u52 52),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z4295,(R Z7348 u104 104),Z4295,Z4295⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5367 u114 114),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1977,Z6070,Z1977,Z1977⟩,⟨Z3320,Z6817,Z3320,Z3320⟩,⟨Z4624,(R Z7576 u52 52),Z4624,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4698,(R Z7613 u104 104),(R u65 Z24 65)⟩,⟨Z1006,Z5390,Z1006,Z1006⟩,⟨(R u36 Z2041 36),Z6144,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3384,Z6855,Z3384,Z3384⟩⟩,⟨⟨Z295,(R Z5008 u117 117),(R Z7808 u104 104),Z295⟩,⟨Z1220,(R Z5579 u93 93),Z1220,Z1220⟩,⟨Z2346,Z6360,Z2346,Z2346⟩,⟨Z3708,Z6951,Z3708,Z3708⟩⟩,⟨⟨(R u76 Z482 76),(R Z5151 u114 114),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z5753 u107 107),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2649,Z6588,Z2649,Z2649⟩,⟨Z3883,Z7224,Z3883,Z3883⟩⟩,⟨⟨(R Z754 u80 80),Z5274,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u36 Z1831 36),Z5956,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u57 Z2945 57),Z6755,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4414 u93 93),(R Z7417 u80 80),(R Z4414 u93 93),(R Z4414 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4915 u114 114),(R Z7658 u52 52),(R u1 Z40 1)⟩,⟨Z1044,Z5409,Z1044,Z1044⟩,⟨(R (R Z2157 u46 46) u58 58),Z6198,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3470,(R Z6874 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z329 71),(R Z5044 u114 114),(R Z7828 u52 52),(R u71 Z329 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5615,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u63 Z2407 63),Z6408,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3758,Z7001,Z3758,Z3758⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z5172 u114 114),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u28 Z1623 28),(R Z5777 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6632,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨(R Z4174 u117 117),(R Z7267 u104 104),(R Z4174 u117 117),(R Z4174 u117 117)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5301 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1898,Z5996,Z1898,Z1898⟩,⟨(R u121 Z2962 121),Z6778,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4458,(R (R Z7472 u52 52) u80 80),Z4458,Z4458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4939,(R Z7728 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z5534 u93 93),Z1103,Z1103⟩,⟨(R Z2212 u59 59),Z6252,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3545,Z6890,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z366 71),Z5080,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z5634 u117 117),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6460,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3792,(R (R Z7029 u52 52) u104 104),Z3792,Z3792⟩⟩,⟨⟨Z652,(R Z5202 u114 114),Z652,Z652⟩,⟨Z1706,(R Z5800 u107 107),Z1706,Z1706⟩,⟨Z2825,(R Z6676 u104 104),Z2825,Z2825⟩,⟨(R Z4240 u117 117),(R Z7298 u80 80),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨Z907,Z5342,Z907,Z907⟩,⟨(R (R Z1949 u46 46) u54 54),Z6030,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z3197 126),(R Z6804 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨Z4571,Z7500,Z4571,Z4571⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4972 u93 93),(R Z7787 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5559 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2281 76),(R Z6320 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3647,(R Z6915 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z436,(R Z5118 u107 107),Z436,Z436⟩,⟨Z1461,(R Z5718 u107 107),Z1461,Z1461⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6508,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3837,Z7185,Z3837,Z3837⟩⟩,⟨⟨(R u7 Z707 7),Z5236,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,Z5835,Z1765,Z1765⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6716 u80 80),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z4308,Z7367,Z4308,Z4308⟩⟩,⟨⟨Z970,Z5371,Z970,Z970⟩,⟨(R u7 Z1987 7),(R Z6082 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3326,(R Z6824 u104 104),Z3326,Z3326⟩,⟨(R Z4633 u117 117),Z7582,(R Z4633 u117 117),(R Z4633 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32245 ok32245)
