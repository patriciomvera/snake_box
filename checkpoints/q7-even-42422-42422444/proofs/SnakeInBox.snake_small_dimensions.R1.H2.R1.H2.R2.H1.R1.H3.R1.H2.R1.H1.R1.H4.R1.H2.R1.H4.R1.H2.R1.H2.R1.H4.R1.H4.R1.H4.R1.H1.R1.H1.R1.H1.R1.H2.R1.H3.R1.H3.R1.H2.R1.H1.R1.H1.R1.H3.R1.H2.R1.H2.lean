import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s29735 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981894679258415176) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 9150611981338590085174) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302214727) (lf 855758701360300040) (lf 5302214727) (lf 5302214727)) (lf 2105533)) (node (node (lf 684626317392527492) (lf 774702701744554008) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449468967) (lf 9150566957436944203852) (lf 7449468967) (lf 7449468967)) (node (lf 1843353) (lf 8191093040436098662420) (lf 1843353) (lf 1843353)) (lf 3227943)) (node (node (lf 1543675923) (lf 981879282806915112) (lf 1543675923) (lf 1543675923)) (node (lf 12013887643) (lf 134699570495500) (lf 12013887643) (lf 12013887643)) (node (lf 15369789635) (lf 12349341800) (lf 15369789635) (lf 15369789635)) (lf 3318163)) (node (node (lf 10671579283) (lf 7527172396562072010796) (lf 10671579283) (lf 10671579283)) (node (lf 12027736546106405347334) (lf 666607517010395144) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 7315742797) (lf 981868290979348504))) (node (node (node (lf 1138823) (lf 1035940071326973963) (lf 1138823) (lf 1138823)) (node (lf 57727649128487) (lf 1026937269984591936) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750363153) (lf 5534689831825006821388) (lf 53331750363153) (lf 53331750363153)) (lf 3227907)) (node (node (lf 5167751181) (lf 7822194189957278826520) (lf 5167751181) (lf 5167751181)) (node (lf 35737416572945) (lf 8486529211176512684116) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232909840411) (lf 882786897804951572) (lf 52232909840411) (lf 52232909840411)) (lf 3309873)) (node (node (lf 5704458261) (lf 125351036977192) (lf 5704458261) (lf 5704458261)) (node (lf 175926223028272) (lf 16443179168) (lf 175926223028272) (lf 175926223028272)) (node (lf 134155788370116) (lf 8191237164420267802660) (lf 134155788370116) (lf 134155788370116)) (lf 3342697)) (node (node (lf 10805829787) (lf 8486457131592242069548) (lf 10805829787) (lf 10805829787)) (node (lf 57729259970569) (lf 7305604282303086018568) (lf 57729259970569) (lf 57729259970569)) (lf 17181819056) (lf 109960491499560))) (node (node (node (lf 1409392645) (lf 1117009264881107028) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 7822338331533634011208) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 738678309214519308) (lf 1744981) (lf 1744981)) (lf 3293453)) (node (node (lf 647215) (lf 1116976278525181976) (lf 647215) (lf 647215)) (node (lf 20669939732) (lf 9150612004428334268512) (lf 20669939732) (lf 20669939732)) (node (lf 990912328639266970) (lf 882787997316579350) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522881)) (node (node (lf 10256632915856606773254) (lf 981901273039798312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235375299) (lf 1103512761596231716) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 891803992664358950) (lf 131407143297191) (lf 131407143297191)) (lf 3424633)) (node (node (lf 123156108083344) (lf 918834384642506806) (lf 123156108083344) (lf 123156108083344)) (node (lf 8043708269824413548682) (lf 828752500516749320) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023635) (lf 918828887084204039))) (node (node (node (lf 73735) (lf 1117015862219309152) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 1008916274808094792) (lf 97318390243469) (lf 97318390243469)) (node (lf 2023647) (lf 720660612706942996) (lf 2023647) (lf 2023647)) (lf 3490073)) (node (node (lf 7600842271574581133446) (lf 9150539907251877609496) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651925158) (lf 1103490769484300296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967070927) (lf 882795697656070180) (lf 14967070927) (lf 14967070927)) (lf 3457357)) (node (node (lf 10805780631) (lf 1117019159478976552) (lf 10805780631) (lf 10805780631)) (node (lf 112713432342661) (lf 5534653800828964536328) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731139051561) (lf 12348883024) (lf 57731139051561) (lf 57731139051561)) (lf 3408255)) (node (node (lf 3020234789) (lf 8265060179407863906358) (lf 3020234789) (lf 3020234789)) (node (lf 12249124497688531386380) (lf 7305676339897124077576) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16712130791) (lf 918834384642424843)))) (node (node (node (node (lf 155659) (lf 1035937874518523976) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 981894675969933376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 882780299124572168) (lf 7449731143) (lf 7449731143)) (lf 140753864720572)) (node (node (lf 900803498022609030) (lf 918817891967893528) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12819243183) (lf 1026932872340865100) (lf 12819243183) (lf 12819243183)) (node (lf 15101239497) (lf 747678907372978196) (lf 15101239497) (lf 15101239497)) (lf 3457321)) (node (node (lf 12013707411) (lf 1116987273641295912) (lf 12013707411) (lf 12013707411)) (node (lf 103366039781530) (lf 134702523645972) (lf 103366039781530) (lf 103366039781530)) (node (lf 1035953273856082082) (lf 108862389223494) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3490145)) (node (node (lf 1812111373) (lf 900814490588217388) (lf 1812111373) (lf 1812111373)) (node (lf 15503777987) (lf 720658412878348296) (lf 15503777987) (lf 15503777987)) (lf 7315497005) (lf 1116976279532273688))) (node (node (node (lf 1204363) (lf 1117004865827602443) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 1026940568519524416) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396644407632502259728) (lf 6124985642184786214924) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3449251)) (node (node (lf 112711552868493) (lf 7379517368183718068248) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 9150621005030519259220) (lf 11879686289) (lf 11879686289)) (node (lf 1558295504352788506) (lf 8191264177221939052564) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473717)) (node (node (lf 117108257235091) (lf 918844280247222312) (lf 117108257235091) (lf 117108257235091)) (node (lf 4765294659) (lf 16442982480) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 765703203097755686) (lf 1892455) (lf 1892455)) (lf 3457387)) (node (node (lf 10671579287) (lf 8412697176895033917484) (lf 10671579287) (lf 10671579287)) (node (lf 13490495625) (lf 738678308946083848) (lf 13490495625) (lf 13490495625)) (lf 974947) (lf 119856096297000))) (node (node (node (lf 4630814725) (lf 1026940568519524363) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 9150503904843137646664) (lf 59926403964941) (lf 59926403964941)) (node (lf 1531270608053633044) (lf 855771899526365196) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244303)) (node (node (lf 1302673) (lf 8265042148516679974936) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 9150621013826612281444) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853197) (lf 765699907918315546) (lf 14832853197) (lf 14832853197)) (lf 3195205)) (node (node (lf 12282175639) (lf 116555346772008) (lf 12282175639) (lf 12282175639)) (node (lf 55530505183301) (lf 134703329247300) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071983720075411622) (lf 891817192172601406) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539321)) (node (node (lf 2886000675) (lf 100062672191542) (lf 2886000675) (lf 2886000675)) (node (lf 981897982089117834) (lf 738665112659066888) (lf 981897982089117834) (lf 981897982089117834)) (lf 1728691) (lf 1035922479140667403))) (node (node (node (lf 1122439) (lf 125353654567012) (lf 1122439) (lf 1122439)) (node (lf 846773498580123788) (lf 9150611991234194735176) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 2023575) (lf 765699907515662356) (lf 2023575) (lf 2023575)) (lf 3277083)) (node (node (lf 5435957261) (lf 8412724187497681911832) (lf 5435957261) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 1103463281961631756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 23623114846) (lf 101166211137574) (lf 23623114846) (lf 23623114846)) (lf 3244369)) (node (node (lf 88520954912905) (lf 7527091331768779194412) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111747289221) (lf 7010393326728413020168) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196222757367775272) (lf 891820483728162884) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3539327)) (node (node (lf 6778363941) (lf 8043735279319965663286) (lf 6778363941) (lf 6778363941)) (node (lf 121509793849485) (lf 828759097586614280) (lf 121509793849485) (lf 121509793849485)) (lf 16577781943) (lf 109960223064128)))) (node (node (node (node (lf 548883) (lf 109958276907019) (lf 548883) (lf 548883)) (node (lf 1035923583015338118) (lf 1117002666804314176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 891787498379329544) (lf 16040714443) (lf 16040714443)) (lf 210014640521278)) (node (node (lf 352267) (lf 1026904284635398168) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 1117004865827848268) (lf 16040452267) (lf 16040452267)) (node (lf 14295834777) (lf 891813891221798932) (lf 14295834777) (lf 14295834777)) (lf 3309867)) (node (node (lf 14161207443) (lf 954863182198259752) (lf 14161207443) (lf 14161207443)) (node (lf 4362592311) (lf 134702523662358) (lf 4362592311) (lf 4362592311)) (node (lf 57731139018789) (lf 1071978767843180638) (lf 57731139018789) (lf 57731139018789)) (lf 3391845)) (node (node (lf 19059081228) (lf 8265060173910305767468) (lf 19059081228) (lf 19059081228)) (node (lf 44535120453701) (lf 7453160220494521352200) (lf 44535120453701) (lf 44535120453701)) (lf 7449960527) (lf 100059182333963))) (node (node (node (lf 1597587) (lf 1026937272333533268) (lf 1597587) (lf 1597587)) (node (lf 58827026571307) (lf 123152416636992) (lf 58827026571307) (lf 58827026571307)) (node (lf 14698586323) (lf 7010429357724455305228) (lf 14698586323) (lf 14698586323)) (lf 3211529)) (node (node (lf 7527046280383705464964) (lf 8412535036313332006936) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 417827) (lf 9150593986731289870426) (lf 417827) (lf 417827)) (node (lf 121510733373595) (lf 8191048005539336503318) (lf 121510733373595) (lf 121510733373595)) (lf 3408183)) (node (node (lf 116558434312338) (lf 1035937872303685672) (lf 116558434312338) (lf 116558434312338)) (node (lf 13356277955) (lf 1103475378200330276) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 882806693175001126) (lf 61029808136231) (lf 61029808136231)) (lf 3309935)) (node (node (lf 14966579351) (lf 1008900881645305900) (lf 14966579351) (lf 14966579351)) (node (lf 58829040083011) (lf 101165808287752) (lf 58829040083011) (lf 58829040083011)) (lf 811059) (lf 126453166161960))) (node (node (node (lf 13221568645) (lf 119853881704459) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 8486457146985404858440) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832804037) (lf 828755799320117260) (lf 14832804037) (lf 14832804037)) (lf 3162391)) (node (node (lf 1433739) (lf 9150485864056349065240) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 1103463281693196296) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008927827197329612) (lf 828753601236353050) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3227975)) (node (node (lf 6715326495144419672198) (lf 119853881704488) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97926681079912863791333380) (lf 16443179112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 107764488208452) (lf 66527500755045) (lf 66527500755045)) (lf 3391869)) (node (node (lf 15235063971) (lf 8043681236124437119030) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 828753600028393480) (lf 42336231399437) (lf 42336231399437)) (lf 2007253) (lf 1116987273641295883))) (node (node (node (lf 1122313) (lf 126450951569419) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 8265096220299510841420) (lf 3288719403) (lf 3288719403)) (node (lf 14966907031) (lf 891800697082265620) (lf 14966907031) (lf 14966907031)) (lf 3440925)) (node (node (lf 9731940489) (lf 9150611964845915668504) (lf 9731940489) (lf 9731940489)) (node (lf 136351858475160) (lf 1103473177566429196) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321377) (lf 93469226631210) (lf 15101321377) (lf 15101321377)) (lf 3424597)) (node (node (lf 12416393365) (lf 9150404810258172526636) (lf 12416393365) (lf 12416393365)) (node (lf 7822338331541218279556) (lf 5682263782215928414216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076604459) (lf 1071964470836527172) (lf 61030076604459) (lf 61030076604459)) (lf 774702708119928856)) (node (node (lf 94569074278532) (lf 9150539923744552026166) (lf 94569074278532) (lf 94569074278532)) (node (lf 120960038027404) (lf 882806691161735176) (lf 120960038027404) (lf 120960038027404)) (lf 206716307161192) (lf 125353386082368)))) (node (node (node (node (lf 1138821) (lf 954875280248963148) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 112157300195392) (lf 26940786663461) (lf 26940786663461)) (node (lf 1071978770998051014) (lf 909801898499457032) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2105569)) (node (node (lf 1400971) (lf 6715389545532692463640) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 8412724220483030745172) (lf 1450033) (lf 1450033)) (node (lf 16711950489) (lf 1071957876316946452) (lf 16711950489) (lf 16711950489)) (lf 3522861)) (node (node (lf 1220629) (lf 1116992771199516712) (lf 1220629) (lf 1220629)) (node (lf 11732417495893667069982) (lf 1103489671180615706) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13134550210374361710628) (lf 8781397866791225835556) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3539301)) (node (node (lf 6375596059) (lf 9150503889449974857772) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 720660611901636616) (lf 44535120453641) (lf 44535120453641)) (lf 16040911023) (lf 9328656424))) (node (node (node (lf 872488965) (lf 116557293109332) (lf 872488965) (lf 872488965)) (node (lf 10994736874783047434250) (lf 1117018059967332416) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728707) (lf 666609716033650700) (lf 1728707) (lf 1728707)) (lf 3326217)) (node (node (lf 647185) (lf 954846689523925016) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 9150621008329054142554) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 87970997403670) (lf 120410684874907) (lf 120410684874907)) (lf 3408193)) (node (node (lf 1237015) (lf 1026932871938015272) (lf 1237015) (lf 1237015)) (node (lf 13624729795) (lf 1103492970386636836) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 999900283486847014) (lf 131407143526567) (lf 131407143526567)) (lf 3424627)) (node (node (lf 1008894837821472912) (lf 1035922479409578028) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99740291233317385788735498) (lf 999887087334047752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2007267) (lf 136348770959400))) (node (node (node (lf 11074183301) (lf 1117012563684425818) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 981894677043822664) (lf 97318390292645) (lf 97318390292645)) (node (lf 1827027) (lf 909828289194442764) (lf 1827027) (lf 1827027)) (lf 3293463)) (node (node (lf 1695879) (lf 8043735262827291246616) (lf 1695879) (lf 1695879)) (node (lf 105015642841255) (lf 1103473177297993736) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338079) (lf 8191210137324945391642) (lf 6510338079) (lf 6510338079)) (lf 3162443)) (node (node (lf 153933305790472) (lf 1035953265466703912) (lf 153933305790472) (lf 153933305790472)) (node (lf 125907840311491) (lf 134703462809670) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500754985) (lf 108864000032838) (lf 66527500754985) (lf 66527500754985)) (lf 3506557)) (node (node (lf 12013887651) (lf 900819988146356278) (lf 12013887651) (lf 12013887651)) (node (lf 59928820162573) (lf 747672311913824264) (lf 59928820162573) (lf 59928820162573)) (lf 8121147447) (lf 900819985864507399))) (node (node (node (lf 79791760605864921497911300) (lf 1117019160754192486) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 9150539935839179931724) (lf 3154468903) (lf 3154468903)) (node (lf 2040021) (lf 87970863185940) (lf 2040021) (lf 2040021)) (lf 3195173)) (node (node (lf 11879456905) (lf 94562295316520) (lf 11879456905) (lf 11879456905)) (node (lf 12819341483) (lf 1103490769752735756) (lf 12819341483) (lf 12819341483)) (node (lf 6913040483) (lf 108864000491590) (lf 6913040483) (lf 6913040483)) (lf 3391835)) (node (node (lf 12416393353) (lf 981879282807078956) (lf 12416393353) (lf 12416393353)) (node (lf 8412670172896167501956) (lf 7010429355525432049672) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 13355938164705535279146) (lf 900803497686532120)) (node (node (lf 1026915284114751620) (lf 8412724203990356328502) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465227) (lf 999900281473581064) (lf 5436465227) (lf 5436465227)) (lf 1153058410315284664) (lf 136348770959424))))) (node (node (node (node (node (lf 155653) (lf 1026930672914726919) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 9150620988537844842550) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989323) (lf 8191210127429340741640) (lf 6375989323) (lf 6375989323)) (lf 2007261)) (node (node (lf 7379382255801213173892) (lf 819738698689347608) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449600047) (lf 8412724216084984234060) (lf 7449600047) (lf 7449600047)) (node (lf 2040009) (lf 738671709728833556) (lf 2040009) (lf 2040009)) (lf 3260711)) (node (node (lf 1812127763) (lf 1008900880973791272) (lf 1812127763) (lf 1812127763)) (node (lf 104466222563498) (lf 1103512759985618956) (lf 104466222563498) (lf 104466222563498)) (node (lf 15369789603) (lf 130854233047150) (lf 15369789603) (lf 15369789603)) (lf 3375457)) (node (node (lf 14698143899) (lf 7822320301741961707564) (lf 14698143899) (lf 14698143899)) (node (lf 12027736546106338197510) (lf 8191020976244990836744) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7315742765) (lf 1026904287253135384))) (node (node (node (lf 1204359) (lf 1035940073810214988) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 1035944469373550656) (lf 57727112241161) (lf 57727112241161)) (node (lf 101553310987325458780586000) (lf 5682263784414951669772) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3252619)) (node (node (lf 81000834017446539126980612) (lf 8412490000317058220056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215841098488869093392) (lf 1026937270387376212) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1558297154224275530) (lf 891794095449096212) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375413)) (node (node (lf 5704458261) (lf 126450682822696) (lf 5704458261) (lf 5704458261)) (node (lf 21475369022) (lf 134702926397502) (lf 21475369022) (lf 21475369022)) (node (lf 134155788370084) (lf 891802893152731172) (lf 134155788370084) (lf 134155788370084)) (lf 3359083)) (node (node (lf 10805829783) (lf 954857686116761644) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874249) (lf 7453178234893030866952) (lf 57729796874249) (lf 57729796874249)) (lf 1949872) (lf 112159514787880))) (node (node (node (lf 2483134469) (lf 1117009263874179083) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 8412634141893413404744) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 747685508469276684) (lf 46734814781461) (lf 46734814781461)) (lf 3326221)) (node (node (lf 81605370723245044590002182) (lf 7527172385566955733016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328146415636) (lf 1035951066711900256) (lf 169328146415636) (lf 169328146415636)) (node (lf 999919527894007962) (lf 82470352060438) (lf 999919527894007962) (lf 999919527894007962)) (lf 3547567)) (node (node (lf 87421443301523) (lf 1008922871206674472) (lf 87421443301523) (lf 87421443301523)) (node (lf 1613893) (lf 134702523793446) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 1071947978162110502) (lf 135805189808295) (lf 135805189808295)) (lf 3449251)) (node (node (lf 1335331) (lf 954863182198341686) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 7305649318299359805448) (lf 927853687049044106) (lf 927853687049044106)) (lf 2023603) (lf 954857684640038923))) (node (node (node (lf 188423) (lf 1035953265466703883) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 9150593976835685220424) (lf 103915728511117) (lf 103915728511117)) (node (lf 1826967) (lf 7453178241490100633620) (lf 1826967) (lf 1826967)) (lf 3522841)) (node (node (lf 1187857) (lf 8412697165899917639704) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 134699301863432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967070879) (lf 90170691747876) (lf 14967070879) (lf 14967070879)) (lf 3490125)) (node (node (lf 101715094462601) (lf 136347495776296) (lf 101715094462601) (lf 101715094462601)) (node (lf 125908377215173) (lf 5682227753418909384712) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500509225) (lf 130854232637544) (lf 66527500509225) (lf 66527500509225)) (lf 3441023)) (node (node (lf 55528357437477) (lf 8412634131997808754742) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124496039062568972) (lf 7453250292487068925960) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2040055) (lf 954863182198259719)))) (node (node (node (node (lf 286731) (lf 1035937872303685643) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 1026930672914726976) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 882780300735184904) (lf 7449862223) (lf 7449862223)) (lf 7449862207)) (node (node (lf 1138699) (lf 954846689523728408) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 9150611993433217990732) (lf 16040468655) (lf 16040468655)) (node (lf 16711950549) (lf 8191120062033862934548) (lf 16711950549) (lf 16711950549)) (lf 3162411)) (node (node (lf 14161191059) (lf 100059853537320) (lf 14161191059) (lf 14161191059)) (node (lf 104465551409306) (lf 1103489670777962516) (lf 104465551409306) (lf 104465551409306)) (node (lf 1876069) (lf 108862389420102) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 19059130388) (lf 9150485875051465343020) (lf 19059130388) (lf 19059130388)) (node (lf 15503843527) (lf 6272568599774962565128) (lf 15503843527) (lf 15503843527)) (lf 13429720636300764741676) (lf 1116976279800709144))) (node (node (node (lf 1335435) (lf 1117004867103031372) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 119853881704512) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 6272559594774731063308) (lf 1728595) (lf 1728595)) (lf 3514795)) (node (node (lf 112711552835717) (lf 7527091320773662916632) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318457409680) (lf 1117009263874359380) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610379350227) (lf 909808495569223700) (lf 122610379350227) (lf 122610379350227)) (lf 3506485)) (node (node (lf 117108257235077) (lf 954873077803057192) (lf 117108257235077) (lf 117108257235077)) (node (lf 5033730115) (lf 134705073881182) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 828759099599880230) (lf 61029942616135) (lf 61029942616135)) (lf 3539307)) (node (node (lf 12819095707) (lf 981879283881033772) (lf 12819095707) (lf 12819095707)) (node (lf 110514207752328) (lf 747685508200841224) (lf 110514207752328) (lf 110514207752328)) (lf 974931) (lf 125351036780555))) (node (node (node (lf 9463472261) (lf 1026940571136852058) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 8043735289215570313288) (lf 26941055082509) (lf 26941055082509)) (node (lf 186922681532436) (lf 909815095054909452) (lf 186922681532436) (lf 186922681532436)) (lf 3260687)) (node (node (lf 1433745) (lf 8412616101106624823320) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 1117018059967381604) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305045) (lf 101165808435226) (lf 15101305045) (lf 15101305045)) (lf 3227973)) (node (node (lf 10671546515) (lf 1117009263874179112) (lf 10671546515) (lf 10671546515)) (node (lf 55531042054213) (lf 134703731900490) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108012517094375590) (lf 104465953521726) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3187075)) (node (node (lf 11208532131) (lf 1116992771199598646) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 8781388844198808289288) (lf 1679437) (lf 1679437)) (lf 1108019663920054450) (lf 1035922481624170540))) (node (node (node (lf 1237127) (lf 1117018060974129252) (lf 1237127) (lf 1237127)) (node (lf 846771849111306380) (lf 1035937872572366920) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14967005383) (lf 101165808386068) (lf 14967005383) (lf 14967005383)) (lf 3293467)) (node (node (lf 3288473609) (lf 9150593950447406153752) (lf 3288473609) (lf 3288473609)) (node (lf 136901614297241) (lf 1103464381473275916) (lf 136901614297241) (lf 136901614297241)) (node (lf 193520556818512) (lf 999890387479543846) (lf 193520556818512) (lf 193520556818512)) (lf 3342673)) (node (node (lf 101715631349909) (lf 7822239236948668891180) (lf 101715631349909) (lf 101715631349909)) (node (lf 125907840311429) (lf 7305541231908302716936) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196222757233557544) (lf 891820485338775620) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 83565568262155)) (node (node (lf 88255274378863047984037892) (lf 8265096208204882935862) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121509793800333) (lf 7305703361494888349704) (lf 121509793800333) (lf 121509793800333)) (lf 2023607) (lf 109955995140107)))) (node (node (node (node (lf 548899) (lf 1117002666804314119) (lf 548899) (lf 548899)) (node (lf 1035927981061849222) (lf 954875276826345536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 8191246156226359771144) (lf 14966972615) (lf 14966972615)) (lf 210014103650366)) (node (node (lf 614411) (lf 1035911484024356888) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 8412697198885266473044) (lf 12819226791) (lf 12819226791)) (node (lf 16711852185) (lf 909828289731313684) (lf 16711852185) (lf 16711852185)) (lf 3375405)) (node (node (lf 12013756563) (lf 1026920777309929512) (lf 12013756563) (lf 12013756563)) (node (lf 4362592303) (lf 134700241387542) (lf 4362592303) (lf 4362592303)) (node (lf 59930162274341) (lf 6494001601647080685604) (lf 59930162274341) (lf 59930162274341)) (lf 3424613)) (node (node (lf 1302559) (lf 8412634126500250615852) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 675614716265152520) (lf 57729259987013) (lf 57729259987013)) (lf 7449960495) (lf 100064886702120))) (node (node (node (lf 1597603) (lf 1026937269984591883) (lf 1597603) (lf 1597603)) (node (lf 58826892337187) (lf 1117015860944044096) (lf 58826892337187) (lf 58826892337187)) (node (lf 14295916739) (lf 7231790286609372577804) (lf 14295916739) (lf 14295916739)) (lf 3227913)) (node (node (lf 918828891447050372) (lf 819738702179123224) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 417811) (lf 8486529214475047567450) (lf 417811) (lf 417811)) (node (lf 122610245066955) (lf 747685509140365334) (lf 122610245066955) (lf 122610245066955)) (lf 3309887)) (node (node (lf 954846693886673028) (lf 109958276907048) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13624713411) (lf 134702523777060) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 891813892429758502) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342703)) (node (node (lf 14966841503) (lf 9150593961442522431532) (lf 14966841503) (lf 14966841503)) (node (lf 58829979623499) (lf 882793497022201864) (lf 58829979623499) (lf 58829979623499)) (lf 679987) (lf 9329000488))) (node (node (node (lf 10000375941) (lf 119856096428122) (lf 10000375941) (lf 10000375941)) (node (lf 11068262641749675245580) (lf 954873079279550536) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14832803989) (lf 8191120057635816423436) (lf 14832803989) (lf 14832803989)) (lf 3211543)) (node (node (lf 1695883) (lf 7822338305145354944536) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 1103464381204840456) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 8191120065332397817882) (lf 1826911) (lf 1826911)) (lf 3260743)) (node (node (lf 1253401) (lf 1117012562409111592) (lf 1253401) (lf 1253401)) (node (lf 112713432342723) (lf 134703328395332) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273498697) (lf 999906881764573252) (lf 57731273498697) (lf 57731273498697)) (lf 3416479)) (node (node (lf 11476983971) (lf 8265042165009354391606) (lf 11476983971) (lf 11476983971)) (node (lf 59928551710733) (lf 7305658325498614562824) (lf 59928551710733) (lf 59928551710733)) (lf 2023543) (lf 1116987274916986924))) (node (node (node (lf 40134926082057) (lf 126453166194790) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719399) (lf 8412670172889455689804) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568218308758) (lf 909815095591780372) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3473693)) (node (node (lf 10805715085) (lf 9150620972045170425880) (lf 10805715085) (lf 10805715085)) (node (lf 136351858475160) (lf 134702523580428) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101304993) (lf 96767761514544) (lf 15101304993) (lf 15101304993)) (lf 3490133)) (node (node (lf 101715631349897) (lf 900814488306450476) (lf 101715631349897) (lf 101715631349897)) (node (lf 8412634141899923931268) (lf 720657313366704136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 58830516477995) (lf 108858631127110) (lf 58830516477995) (lf 58830516477995)) (lf 83567178874891)) (node (node (lf 125355869642914) (lf 8412697182392592056374) (lf 125355869642914) (lf 125355869642914)) (node (lf 990904631520952460) (lf 891813890416492552) (lf 990904631520952460) (lf 990904631520952460)) (lf 25233924214) (lf 125353654517824)))) (node (node (node (node (lf 1204357) (lf 981896878281670732) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 1117004865827602496) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412365) (lf 74773770665992) (lf 53331750412365) (lf 53331750412365)) (lf 3162371)) (node (node (lf 1663115) (lf 774702703086764056) (lf 1663115) (lf 1663115)) (node (lf 35737416622121) (lf 8486511196778003169364) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711753881) (lf 7305793440084505690132) (lf 16711753881) (lf 16711753881)) (lf 3178801)) (node (node (lf 1677893651) (lf 109955995140136) (lf 1677893651) (lf 1677893651)) (node (lf 12819292335) (lf 134701181567012) (lf 12819292335) (lf 12819292335)) (node (lf 13134568224772871192612) (lf 828759099465662500) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3408231)) (node (node (lf 4228112407) (lf 8043735273822407524396) (lf 4228112407) (lf 4228112407)) (node (lf 57729259986953) (lf 6125012661583527231496) (lf 57729259986953) (lf 57729259986953)) (lf 131407076245678) (lf 109955994943495))) (node (node (node (lf 1409359877) (lf 116555346771979) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 126450951569472) (lf 11745468587) (lf 11745468587)) (node (lf 1728659) (lf 8191020978444014092300) (lf 1728659) (lf 1728659)) (lf 3178765)) (node (node (lf 385035) (lf 981868287690801176) (lf 385035) (lf 385035)) (node (lf 1466531) (lf 1117012562409242714) (lf 1466531) (lf 1466531)) (node (lf 999920078253867210) (lf 828753600967917590) (lf 999920078253867210) (lf 999920078253867210)) (lf 3440961)) (node (node (lf 30238650343447) (lf 1035940071326973992) (lf 30238650343447) (lf 30238650343447)) (node (lf 14161600707) (lf 134701180911652) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 101166210678822) (lf 127008828350631) (lf 127008828350631)) (lf 3252619)) (node (node (lf 123156108132504) (lf 9150620983040286703660) (lf 123156108132504) (lf 123156108132504)) (node (lf 113813212455107) (lf 87970057879560) (lf 113813212455107) (lf 113813212455107)) (lf 2007251) (lf 819749693805658123))) (node (node (node (lf 13221666949) (lf 1035951066443415563) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 9150566955237920948296) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728711) (lf 101164465651724) (lf 1728711) (lf 1728711)) (lf 3326231)) (node (node (lf 1433759) (lf 8265096191712208519192) (lf 1433759) (lf 1433759)) (node (lf 100617327796375) (lf 1103475376321282056) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321435) (lf 747687708834709540) (lf 15101321435) (lf 15101321435)) (lf 3195211)) (node (node (lf 153933305774088) (lf 125351439925288) (lf 153933305774088) (lf 153933305774088)) (node (lf 125908377182403) (lf 134703731048522) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273269289) (lf 1071965575314260038) (lf 57731273269289) (lf 57731273269289)) (lf 3539325)) (node (node (lf 15235113123) (lf 9150485880549023481910) (lf 15235113123) (lf 15235113123)) (node (lf 59928551661581) (lf 8781397851398063046664) (lf 59928551661581) (lf 59928551661581)) (lf 974951) (lf 900819990092513334))) (node (node (node (lf 79791760605869319544422404) (lf 136348502524010) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228243499) (lf 8265123241897275113548) (lf 4228243499) (lf 4228243499)) (node (lf 1745049) (lf 1071944682177413140) (lf 1745049) (lf 1745049)) (lf 3309861)) (node (node (lf 11879587985) (lf 900814488306286632) (lf 11879587985) (lf 11879587985)) (node (lf 12684976283) (lf 1103492968776024076) (lf 12684976283) (lf 12684976283)) (node (lf 7181475939) (lf 111063023747146) (lf 7181475939) (lf 7181475939)) (lf 3440987)) (node (node (lf 6789122479188201341064) (lf 1026915279751872556) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1630279) (lf 7231790284410349322248) (lf 1630279) (lf 1630279)) (lf 13355929156955920744490) (lf 918817896196046872)) (node (node (lf 125355869642884) (lf 1008906379203444790) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465223) (lf 101164197412872) (lf 5436465223) (lf 5436465223)) (lf 3113068) (lf 918844284475113544))))) (node (node (node (node (node (lf 286725) (lf 1026930675263766600) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 1116992771199942710) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731147) (lf 7305793433487435923464) (lf 7449731147) (lf 7449731147)) (lf 2007229)) (node (node (lf 900799099506311300) (lf 83567179005976) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 1008918473831350348) (lf 11879702699) (lf 11879702699)) (node (lf 1646745) (lf 6494001592850987663380) (lf 1646745) (lf 1646745)) (lf 3309863)) (node (node (lf 10134659219) (lf 1026915279751708712) (lf 10134659219) (lf 10134659219)) (node (lf 104466222563482) (lf 134700913033236) (lf 104466222563482) (lf 104466222563482)) (node (lf 15504007363) (lf 891820489096872004) (lf 15504007363) (lf 15504007363)) (lf 3408225)) (node (node (lf 14698111123) (lf 8412616112101741101100) (lf 14698111123) (lf 14698111123)) (node (lf 127007486189767) (lf 666607518621007880) (lf 127007486189767) (lf 127007486189767)) (lf 7315693645) (lf 1035911484024225803))) (node (node (node (lf 1335431) (lf 112157300195335) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 116555346772032) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396576851988690042896) (lf 720657313635139596) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3293443)) (node (node (lf 95117487743109) (lf 9150359763266782461976) (lf 95117487743109) (lf 95117487743109)) (node (lf 11215908654132681310224) (lf 9150611997831264501844) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1558297154224275482) (lf 891794097059708948) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391797)) (node (node (lf 172037) (lf 7114063912) (lf 172037) (lf 172037)) (node (lf 175926223028272) (lf 134703329050692) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099004218327990436) (lf 1071946878650482724) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391851)) (node (node (lf 12819112095) (lf 9150539918246993887276) (lf 12819112095) (lf 12819112095)) (node (lf 13490512069) (lf 693629114774667272) (lf 13490512069) (lf 13490512069)) (lf 17181819056) (lf 116553870016523))) (node (node (node (lf 4630618117) (lf 1117009265149542484) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 8486421118188385828936) (lf 26941055131661) (lf 26941055131661)) (node (lf 186922681647172) (lf 765699906978791436) (lf 186922681647172) (lf 186922681647172)) (lf 3162383)) (node (node (lf 1187979) (lf 7822320290746845429784) (lf 1187979) (lf 1187979)) (node (lf 20669825044) (lf 9150621011627589025888) (lf 20669825044) (lf 20669825044)) (node (lf 15101305051) (lf 738678310154043418) (lf 15101305051) (lf 15101305051)) (lf 3359043)) (node (node (lf 100615582834835) (lf 1026937269984591912) (lf 100615582834835) (lf 100615582834835)) (node (lf 55530505150531) (lf 134702523826218) (lf 55530505150531) (lf 55530505150531)) (node (lf 1108016365720846534) (lf 101166479114282) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3473785)) (node (node (lf 2617548835) (lf 981884780365217846) (lf 2617548835) (lf 2617548835)) (node (lf 981897982156300426) (lf 7453223270889304653832) (lf 981897982156300426) (lf 981897982156300426)) (lf 1859795) (lf 1026915279751708679))) (node (node (node (lf 319495) (lf 1035953267949748324) (lf 319495) (lf 319495)) (node (lf 846773498580123812) (lf 8486529204579442917448) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 2023623) (lf 738678309751390228) (lf 2023623) (lf 2023623)) (lf 3195163)) (node (node (lf 1140957193) (lf 981868288764755992) (lf 1140957193) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 1103503963624030216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926708908190) (lf 765703206855852070) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178833)) (node (node (lf 10268893321) (lf 819749694476828716) (lf 10268893321) (lf 10268893321)) (node (lf 125907571875973) (lf 720652915320127496) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196222757368004680) (lf 8191246185913173721150) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3473791)) (node (node (lf 6778331173) (lf 918834386655871030) (lf 6778331173) (lf 6778331173)) (node (lf 12249124497688531337228) (lf 8191120055436793167880) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 16712130743) (lf 954863182198259723)))) (node (node (node (node (lf 548875) (lf 1035937874786959432) (lf 548875) (lf 548875)) (node (lf 127005875364007) (lf 1035937872303685696) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 8781532959386884407304) (lf 13893198023) (lf 13893198023)) (lf 210014640652382)) (node (node (lf 106507) (lf 981868287690604568) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 1035940071595622476) (lf 11745452199) (lf 11745452199)) (node (lf 15101239449) (lf 792714903646765076) (lf 15101239449) (lf 15101239449)) (lf 3195179)) (node (node (lf 10403111059) (lf 900819985864507432) (lf 10403111059) (lf 10403111059)) (node (lf 1548461) (lf 134700107169812) (lf 1548461) (lf 1548461)) (node (lf 59930430971973) (lf 10738270288) (lf 59930430971973) (lf 59930430971973)) (lf 3539297)) (node (node (lf 19059130380) (lf 7822338316140471222316) (lf 19059130380) (lf 19059130380)) (node (lf 8486430125394151096454) (lf 7010438362724686807048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1957999) (lf 94560953106443))) (node (node (node (lf 1597579) (lf 981901276328181844) (lf 1597579) (lf 1597579)) (node (lf 10920688686960707141640) (lf 1117012562409111616) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 6107603027) (lf 6493920523659648335884) (lf 6107603027) (lf 6107603027)) (lf 3383707)) (node (node (lf 774698310208405636) (lf 7822239225953552613400) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 8412724223781565628506) (lf 1466419) (lf 1466419)) (node (lf 122610379350219) (lf 81370840432660) (lf 122610379350219) (lf 122610379350219)) (lf 3522869)) (node (node (lf 83572884127876) (lf 1008916274136809512) (lf 83572884127876) (lf 83572884127876)) (node (lf 5033746499) (lf 16442982504) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 792724800862027814) (lf 61029942616103) (lf 61029942616103)) (lf 3342701)) (node (node (lf 14966579355) (lf 9150566939844758159404) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 765699906710355976) (lf 1663051) (lf 1663051)) (lf 974899) (lf 125353654517800))) (node (node (node (lf 10000343173) (lf 1035947767908483083) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416805) (lf 8265096218100487585864) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916741) (lf 87970326118412) (lf 14295916741) (lf 14295916741)) (lf 3293455)) (node (node (lf 1695889) (lf 8486403077401597247512) (lf 1695889) (lf 1695889)) (node (lf 101717107957927) (lf 1117019159479009382) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305037) (lf 855771900465889306) (lf 15101305037) (lf 15101305037)) (lf 3162439)) (node (node (lf 12282159251) (lf 1008926169741606952) (lf 12282159251) (lf 12282159251)) (node (lf 55531042086981) (lf 16443179088) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720617126) (lf 891820490707484740) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3219847)) (node (node (lf 11476967587) (lf 7527172402059630149686) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 6272640657369000624136) (lf 44535388921925) (lf 44535388921925)) (lf 2040053) (lf 94565113888775))) (node (node (node (lf 1368199) (lf 1117018059967332363) (lf 1368199) (lf 1368199)) (node (lf 846773498580074636) (lf 9150620998433449492552) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14161600663) (lf 855771900063236116) (lf 14161600663) (lf 14161600663)) (lf 3375389)) (node (node (lf 5435957257) (lf 8486529178191163850776) (lf 5435957257) (lf 5435957257)) (node (lf 12416630936) (lf 134700912967692) (lf 12416630936) (lf 12416630936)) (node (lf 23623114832) (lf 91270203375654) (lf 23623114832) (lf 23623114832)) (lf 3375445)) (node (node (lf 10805780629) (lf 8412535047308448284716) (lf 10805780629) (lf 10805780629)) (node (lf 125908377182341) (lf 7453115184498247565320) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030211084363) (lf 107759119499332) (lf 61030211084363) (lf 61030211084363)) (lf 83572212170776)) (node (node (lf 125905692565667) (lf 8412670160794827784246) (lf 125905692565667) (lf 125905692565667)) (node (lf 120960038027460) (lf 792708308187611144) (lf 120960038027460) (lf 120960038027460)) (lf 2039929) (lf 116553870213131)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117002667811340360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 1026932871938015296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 891787499989942280) (lf 16040714439) (lf 16040714439)) (lf 2105593)) (node (node (lf 1155211) (lf 83569997578264) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 981901274113589332) (lf 16040452263) (lf 16040452263)) (node (lf 16711950537) (lf 999900282278887444) (lf 16711950537) (lf 16711950537)) (lf 3457325)) (node (node (lf 14161240211) (lf 1035927976698888232) (lf 14161240211) (lf 14161240211)) (node (lf 4362592287) (lf 1103472078994309146) (lf 4362592287) (lf 4362592287)) (node (lf 13134568226422340206660) (lf 828753601907441700) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3457381)) (node (node (lf 2080595991) (lf 8486421102795223040044) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 8191029983444245594120) (lf 40136939708425) (lf 40136939708425)) (lf 13503516619794991923246) (lf 9060220968))) (node (node (node (lf 7158066364012550996100) (lf 1035944469373550603) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994466657705893576714) (lf 1035953265466703936) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14295916691) (lf 7305577262904345001996) (lf 14295916691) (lf 14295916691)) (lf 3260681)) (node (node (lf 139275) (lf 9150404799263056248856) (lf 139275) (lf 139275)) (node (lf 1499315) (lf 1026940568922259546) (lf 1499315) (lf 1499315)) (node (lf 122610245066907) (lf 101165808402454) (lf 122610245066907) (lf 122610245066907)) (lf 3350935)) (node (node (lf 116558232961156) (lf 1117002666804314152) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161584323) (lf 1103489671851704356) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 909828290939273254) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3482023)) (node (node (lf 8191210140627843104918) (lf 1026915280154820652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99739700883462732043010058) (lf 891800696276959240) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1666396739890462770) (lf 136348502523944))) (node (node (node (lf 11074117765) (lf 1117012562409111559) (lf 11074117765) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 9150539933640156676168) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295802005) (lf 882806691430170636) (lf 14295802005) (lf 14295802005)) (lf 3227927)) (node (node (lf 1302663) (lf 8412634115505134338072) (lf 1302663) (lf 1302663)) (node (lf 101717107859607) (lf 134700912934920) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338139) (lf 882806692369694746) (lf 6510338139) (lf 6510338139)) (lf 3293511)) (node (node (lf 13745439023113) (lf 1026943867054456872) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907571876035) (lf 134703328591940) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498665) (lf 107764488405060) (lf 57731273498665) (lf 57731273498665)) (lf 3441021)) (node (node (lf 12013854883) (lf 8412616117599299239990) (lf 12013854883) (lf 12013854883)) (node (lf 59928820162629) (lf 7453232278088559411208) (lf 59928820162629) (lf 59928820162629)) (lf 991351) (lf 100064618348598))) (node (node (node (lf 79790579942186610048679940) (lf 1117019159478976519) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228259887) (lf 8486457149184428113996) (lf 4228259887) (lf 4228259887)) (node (lf 1843413) (lf 87970862989332) (lf 1843413) (lf 1843413)) (lf 3490077)) (node (node (lf 11879456909) (lf 1116976278525526040) (lf 11879456909) (lf 11879456909)) (node (lf 136351858475160) (lf 1103486371706159116) (lf 136351858475160) (lf 136351858475160)) (node (lf 1153045214564941984) (lf 104465953980478) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3539285)) (node (node (lf 10805780617) (lf 918828887084367916) (lf 10805780617) (lf 10805780617)) (node (lf 8412670170696942895236) (lf 6272559592575707807752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13355938164705535475786) (lf 122052770775120) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 900803493189844999)) (node (node (lf 1026915284114751620) (lf 981884781439172662) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120960037978252) (lf 909828288926007304) (lf 120960037978252) (lf 120960037978252)) (lf 25233924200) (lf 126452897726528)))) (node (node (node (node (lf 1335429) (lf 1008918473160097803) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 981901273039798336) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750395977) (lf 999873891047030792) (lf 53331750395977) (lf 53331750395977)) (lf 3187075)) (node (node (lf 1155085) (lf 7379472332187444281368) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 1008922871877861460) (lf 35737416605737) (lf 35737416605737)) (node (lf 1117015867118911640) (lf 882786896194338836) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3211569)) (node (node (lf 172051) (lf 116553870213160) (lf 172051) (lf 172051)) (node (lf 12819292319) (lf 134701315784742) (lf 12819292319) (lf 12819292319)) (node (lf 13134568226422339960868) (lf 792723701350400036) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3457383)) (node (node (lf 6375596055) (lf 8265096202707324796972) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874309) (lf 6272586614173472079880) (lf 57729796874309) (lf 57729796874309)) (lf 17248936113) (lf 109960223064104))) (node (node (node (lf 2483101701) (lf 116557561544788) (lf 2483101701) (lf 2483101701)) (node (lf 11611234467) (lf 1117019159478976576) (lf 11611234467) (lf 11611234467)) (node (lf 14698569923) (lf 666609717644263436) (lf 14698569923) (lf 14698569923)) (lf 3195149)) (node (node (lf 385031) (lf 1008889885857677336) (lf 385031) (lf 385031)) (node (lf 1466515) (lf 8486529217773582450784) (lf 1466515) (lf 1466515)) (node (lf 999920078253867162) (lf 101165136936982) (lf 999920078253867162) (lf 999920078253867162)) (lf 3473729)) (node (node (lf 84022336846697872777953286) (lf 112157300195368) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235342531) (lf 1103503965503078436) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 1071957877524906022) (lf 135805726941383) (lf 135805726941383)) (lf 3375481)) (node (node (lf 123156108132496) (lf 1116987273641803820) (lf 123156108132496) (lf 123156108132496)) (node (lf 120410416455883) (lf 6125057697579801018376) (lf 120410416455883) (lf 120410416455883)) (lf 2007219) (lf 94562295316491))) (node (node (node (lf 13221798021) (lf 123152416636939) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 8412724213885960978504) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728663) (lf 101164465848332) (lf 1728663) (lf 1728663)) (lf 3408153)) (node (node (lf 1695903) (lf 8412670144302153367576) (lf 1695903) (lf 1695903)) (node (lf 105015642742935) (lf 134702523547656) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321423) (lf 101166076919844) (lf 15101321423) (lf 15101321423)) (lf 3244363)) (node (node (lf 88520954929289) (lf 1117018059967332392) (lf 88520954929289) (lf 88520954929289)) (node (lf 117111747322053) (lf 16442523728) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500738633) (lf 111063023091786) (lf 66527500738633) (lf 66527500738633)) (lf 3359103)) (node (node (lf 8338730055520019054755) (lf 7822338321638029361206) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531386436) (lf 828755799051681800) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 974903) (lf 900819985864507403))) (node (node (node (lf 79791760605869320014209030) (lf 136347495776267) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449468971) (lf 8412697194487219961932) (lf 7449468971) (lf 7449468971)) (node (lf 1843401) (lf 6493992585651732906004) (lf 1843401) (lf 1843401)) (lf 3162407)) (node (node (lf 792721505079361672) (lf 918828887084204072) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12819259563) (lf 134699570298892) (lf 12819259563) (lf 12819259563)) (node (lf 7181492323) (lf 12349341776) (lf 7181492323) (lf 7181492323)) (lf 3490139)) (node (node (lf 1269787) (lf 94565114052652) (lf 1269787) (lf 1269787)) (node (lf 12027628456416746422278) (lf 7305577260705321746440) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 13355938164155175485482) (lf 954846692946640920)) (node (node (lf 1368103) (lf 9150593966940080570422) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 7231979435594699227144) (lf 6376005711) (lf 6376005711)) (lf 2105589) (lf 954873081225707592))))) (node (node (node (node (node (lf 548869) (lf 1026930672914726923) (lf 548869) (lf 548869)) (node (lf 88859811120682653817520134) (lf 954873077803057216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6375989319) (lf 7453367386077380771848) (lf 6375989319) (lf 6375989319)) (lf 1810621)) (node (node (lf 900803497552822404) (lf 900803493189976088) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879702695) (lf 9150593979034708475980) (lf 11879702695) (lf 11879702695)) (node (lf 2039961) (lf 828753600833699860) (lf 2039961) (lf 2039961)) (lf 3326247)) (node (node (lf 10403094675) (lf 94565113888808) (lf 10403094675) (lf 10403094675)) (node (lf 104466222497946) (lf 1103472078591655956) (lf 104466222497946) (lf 104466222497946)) (node (lf 15504007331) (lf 107762877792324) (lf 15504007331) (lf 15504007331)) (lf 3440993)) (node (node (lf 981871590588432522) (lf 8486403088396713525292) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15503794375) (lf 5682272789415183171592) (lf 15503794375) (lf 15503794375)) (lf 7315693613) (lf 83572212711448))) (node (node (node (lf 1597575) (lf 112157300195339) (lf 1597575) (lf 1597575)) (node (lf 57727649128485) (lf 1117009263874179136) (lf 57727649128485) (lf 57727649128485)) (node (lf 12396644407632502292496) (lf 6051198665889813790732) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3318163)) (node (node (lf 112709673787525) (lf 819738699360550936) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702701) (lf 1035944469642133588) (lf 11879702701) (lf 11879702701)) (node (lf 1558297154224209946) (lf 909808493958610964) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3424565)) (node (node (lf 696341) (lf 136347495432232) (lf 696341) (lf 696341)) (node (lf 21475369008) (lf 134703731703882) (lf 21475369008) (lf 21475369008)) (node (lf 134155788124324) (lf 828755801064947750) (lf 134155788124324) (lf 134155788124324)) (lf 3441003)) (node (node (lf 14966595743) (lf 8265123224305089069100) (lf 14966595743) (lf 14966595743)) (node (lf 13490512009) (lf 8191047997842755108872) (lf 13490512009) (lf 13490512009)) (lf 2097328) (lf 116557561364520))) (node (node (node (lf 2483200005) (lf 1008926169741606923) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 918844282260521032) (lf 24741897609229) (lf 24741897609229)) (node (lf 186922681647124) (lf 101165808320524) (lf 186922681647124) (lf 186922681647124)) (lf 3211535)) (node (node (lf 1187975) (lf 8043681219631762702360) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 1117015860944126048) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 747685509408800794) (lf 14832853205) (lf 14832853205)) (lf 3178821)) (node (node (lf 10268893331) (lf 1035944469373550632) (lf 10268893331) (lf 10268893331)) (node (lf 46734412161093) (lf 134702926594110) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720846502) (lf 101166881767472) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506553)) (node (node (lf 2885984291) (lf 1026920777310011446) (lf 2885984291) (lf 2885984291)) (node (lf 981896882577490058) (lf 8191093033839028895752) (lf 981896882577490058) (lf 981896882577490058)) (lf 1859763) (lf 1026915282369413164))) (node (node (node (lf 581639) (lf 125351439925259) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 1026930673317609544) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1630359) (lf 747685509006147604) (lf 1630359) (lf 1630359)) (lf 3244315)) (node (node (lf 3288473613) (lf 9150566928849641881624) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 134699302060040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 792724804620124198) (lf 1843297) (lf 1843297)) (lf 3211601)) (node (node (lf 12416393367) (lf 7379517379178834346028) (lf 12416393367) (lf 12416393367)) (node (lf 125908377247941) (lf 828739306377019400) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282128667113555558440) (lf 8781650082664010203198) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506559)) (node (node (lf 3020201989) (lf 9150503894947532996662) (lf 3020201989) (lf 3020201989)) (node (lf 112713566560397) (lf 765686710423339016) (lf 112713566560397) (lf 112713566560397)) (lf 2023655) (lf 1116992772475125814)))) (node (node (node (node (lf 286739) (lf 109960223342664) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 109958276907072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 7453376393276635529224) (lf 14966972619) (lf 14966972619)) (lf 210014640652350)) (node (node (lf 221195) (lf 1008889885857480728) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 9150621000632472748108) (lf 12819226795) (lf 12819226795)) (node (lf 16711852233) (lf 855785094202769428) (lf 16711852233) (lf 16711852233)) (lf 3244331)) (node (node (lf 12013723795) (lf 918834384642424872) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 134700913049622) (lf 1564735) (lf 1564735)) (node (lf 59930430971941) (lf 122056528953438) (lf 59930430971941) (lf 59930430971941)) (lf 3375461)) (node (node (lf 156132396138508) (lf 8043699245025388494892) (lf 156132396138508) (lf 156132396138508)) (node (lf 1646665) (lf 7231799291609604079624) (lf 1646665) (lf 1646665)) (lf 7449960551) (lf 94567328481320))) (node (node (node (lf 1335443) (lf 1008922874092453972) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1026943867054456896) (lf 1400875) (lf 1400875)) (node (lf 1745107) (lf 828743704692031500) (lf 1745107) (lf 1745107)) (lf 3178761)) (node (node (lf 918813498284261508) (lf 8043600154838469885976) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 450611) (lf 1008926170412744794) (lf 450611) (lf 450611)) (node (lf 121510733439179) (lf 7010456384819777716246) (lf 121510733439179) (lf 121510733439179)) (lf 3359031)) (node (node (lf 954846693886673028) (lf 1026930672914726952) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97322144410151951708749891) (lf 1103473179177041956) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731273252903) (lf 855785095410728998) (lf 57731273252903) (lf 57731273252903)) (lf 3285391)) (node (node (lf 12819095703) (lf 8412724198492798189612) (lf 12819095703) (lf 12819095703)) (node (lf 58829174317131) (lf 792721504474628104) (lf 58829174317131) (lf 58829174317131)) (lf 811091) (lf 126452897726504))) (node (node (node (lf 11074084997) (lf 1035947770391609434) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416781) (lf 8412670170690432434248) (lf 59926672416781) (lf 59926672416781)) (node (lf 117112149942421) (lf 828753600296828940) (lf 117112149942421) (lf 117112149942421)) (lf 3326223)) (node (node (lf 1302667) (lf 900803495471939608) (lf 1302667) (lf 1302667)) (node (lf 101717107957911) (lf 1103458883646619656) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832804045) (lf 909815095994433562) (lf 14832804045) (lf 14832804045)) (lf 3211591)) (node (node (lf 12282224791) (lf 1026940568519524392) (lf 12282224791) (lf 12282224791)) (node (lf 97926090784102505085681668) (lf 134705074077790) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 909834889216999492) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375485)) (node (node (lf 12013838499) (lf 7822320307239519846454) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 6494001586253917896712) (lf 44535388921869) (lf 44535388921869)) (lf 2007269) (lf 94567328989228))) (node (node (node (lf 1630343) (lf 1117018061242564708) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 1117002666804592712) (lf 1433647) (lf 1433647)) (node (lf 16577716423) (lf 882793497827508244) (lf 16577716423) (lf 16577716423)) (lf 3391773)) (node (node (lf 5436219409) (lf 1026904285038542872) (lf 5436219409) (lf 5436219409)) (node (lf 16644513974) (lf 1103472078054785036) (lf 16644513974) (lf 16644513974)) (node (lf 15101321437) (lf 1071947981517602854) (lf 15101321437) (lf 15101321437)) (lf 3391829)) (node (node (lf 101715094446217) (lf 819749697295401004) (lf 101715094446217) (lf 101715094446217)) (node (lf 8412670172896167502018) (lf 8190984947447971807240) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930564976683) (lf 999906876395864132) (lf 59930564976683) (lf 59930564976683)) (lf 774702701744422923)) (node (node (lf 125905692565637) (lf 954863183674900534) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713499443340) (lf 855785093397463048) (lf 112713499443340) (lf 112713499443340)) (lf 206716307161192) (lf 116557561364544)))) (node (node (node (node (lf 1106053) (lf 1117002668079775816) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 1035940071326974016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 8191264170624869285896) (lf 16040845519) (lf 16040845519)) (lf 17249018081)) (node (node (lf 1269899) (lf 1116976278524985368) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 9150566961834990714964) (lf 16040583343) (lf 16040583343)) (node (lf 15101141145) (lf 101165002719252) (lf 15101141145) (lf 15101141145)) (lf 3506477)) (node (node (lf 7748434236364146507923) (lf 100062672109608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309039) (lf 134702523695130) (lf 4228309039) (lf 4228309039)) (node (lf 13134568226422340206628) (lf 747687705076613156) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3506533)) (node (node (lf 4228112411) (lf 918828889097732140) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874311) (lf 675614717875765256) (lf 57729796874311) (lf 57729796874311)) (lf 16040911055) (lf 4295294987))) (node (node (node (lf 1089541) (lf 1035944471856726100) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 125351439925312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794259) (lf 7453151215494289850380) (lf 1794259) (lf 1794259)) (lf 3293449)) (node (node (lf 253969) (lf 900803493190172696) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 9150612001129799385178) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 87970997207062) (lf 122610245001371) (lf 122610245001371)) (lf 3375425)) (node (node (lf 116558434312324) (lf 954875276826345512) (lf 116558434312324) (lf 116558434312324)) (node (lf 15235326147) (lf 1103490771363348516) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526599) (lf 101166210482214) (lf 131407143526599) (lf 131407143526599)) (lf 3359091)) (node (node (lf 88521290481808) (lf 9150611975841031946284) (lf 88521290481808) (lf 88521290481808)) (node (lf 99740291179273090748661770) (lf 87970057682952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023669) (lf 136347495235595))) (node (node (node (lf 13221601413) (lf 1117012562409111563) (lf 13221601413) (lf 13221601413)) (node (lf 11068532859376786243596) (lf 8412697192288196706376) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9003002017000365523092) (lf 891813890684928012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277079)) (node (node (lf 1433735) (lf 9150503878454858579992) (lf 1433735) (lf 1433735)) (node (lf 135802102669479) (lf 1103472077786349576) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510338127) (lf 101165405372442) (lf 6510338127) (lf 6510338127)) (lf 3342663)) (node (node (lf 153933305790484) (lf 1117015860944044072) (lf 153933305790484) (lf 153933305790484)) (node (lf 117111747289283) (lf 134703462613062) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755017) (lf 108863999836230) (lf 66527500755017) (lf 66527500755017)) (lf 3473789)) (node (node (lf 15235080355) (lf 8486403093894271664182) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 8191102041038283653128) (lf 44535388872717) (lf 44535388872717)) (lf 8121147495) (lf 100059853537291))) (node (node (node (lf 79791760533807327459983364) (lf 1117019159478976523) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 954875278302806092) (lf 7449485359) (lf 7449485359)) (node (lf 1745097) (lf 999887088139354132) (lf 1745097) (lf 1745097)) (lf 3522845)) (node (node (lf 10805715081) (lf 819749693805658152) (lf 10805715081) (lf 10805715081)) (node (lf 16644513944) (lf 1103489670241091596) (lf 16644513944) (lf 16644513944)) (node (lf 1859683) (lf 107764488863812) (lf 1859683) (lf 1859683)) (lf 3359067)) (node (node (lf 12416458905) (lf 954857684640202796) (lf 12416458905) (lf 12416458905)) (node (lf 8412670172895966150788) (lf 828743704423596040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13355938164705535475754) (lf 900803493189845003)) (node (node (lf 125355399856260) (lf 9150566945342316298294) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695823) (lf 101164197216264) (lf 1695823) (lf 1695823)) (lf 17249018041) (lf 136348502523968)))) (node (node (node (node (lf 1597573) (lf 1026932871938015243) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 1008922871206674496) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750395921) (lf 1071931485487693832) (lf 53331750395921) (lf 53331750395921)) (lf 3195139)) (node (node (lf 5167489029) (lf 7527046284777389129752) (lf 5167489029) (lf 5167489029)) (node (lf 35737416605713) (lf 9150593983432754987092) (lf 35737416605713) (lf 35737416605713)) (node (lf 1794139) (lf 8191237155624174780436) (lf 1794139) (lf 1794139)) (lf 3244337)) (node (node (lf 204821) (lf 119852807749672) (lf 204821) (lf 204821)) (node (lf 105015575691422) (lf 134701584220202) (lf 105015575691422) (lf 105015575691422)) (node (lf 125909316706469) (lf 101166076461092) (lf 125909316706469) (lf 125909316706469)) (lf 3309929)) (node (node (lf 6375858207) (lf 8412670155297269645356) (lf 6375858207) (lf 6375858207)) (node (lf 44535120437257) (lf 7010456377123196321800) (lf 44535120437257) (lf 44535120437257)) (lf 2097390) (lf 109955994943499))) (node (node (node (lf 4630585349) (lf 1117009263874179079) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 136347495776320) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569875) (lf 8781316788803793485836) (lf 14698569875) (lf 14698569875)) (lf 3244301)) (node (node (lf 647199) (lf 1026904284635594776) (lf 647199) (lf 647199)) (node (lf 20669939748) (lf 1026943867457142880) (lf 20669939748) (lf 20669939748)) (node (lf 999920078253801626) (lf 8191210135125922136086) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506497)) (node (node (lf 10256524826167014998022) (lf 1117004865827602472) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 14161633475) (lf 134701181108260) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 882796793409601574) (lf 135805726941351) (lf 135805726941351)) (lf 3408249)) (node (node (lf 1008894837821472912) (lf 900819985864589366) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 120410282221763) (lf 6493992579054663139336) (lf 120410282221763) (lf 120410282221763)) (lf 2023651) (lf 900814492802809900))) (node (node (node (lf 7231862348606289805445) (lf 1117015860944044043) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915728511141) (lf 8486511190180933402696) (lf 103915728511141) (lf 103915728511141)) (node (lf 1827015) (lf 891789699013197836) (lf 1827015) (lf 1827015)) (lf 3424537)) (node (node (lf 1695919) (lf 954846691000483864) (lf 1695919) (lf 1695919)) (node (lf 7010591510958326464662) (lf 1103489669972656136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321375) (lf 855774099891798052) (lf 15101321375) (lf 15101321375)) (lf 3391821)) (node (node (lf 101715631349911) (lf 126450951569448) (lf 101715631349911) (lf 101715631349911)) (node (lf 125907840344261) (lf 5460866824533992112136) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738601) (lf 111063023288394) (lf 66527500738601) (lf 66527500738601)) (lf 3383707)) (node (node (lf 1351717) (lf 8043699250522946633782) (lf 1351717) (lf 1351717)) (node (lf 12248998395249496195084) (lf 7231889363602151653384) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 7986798647) (lf 918834384642424839))) (node (node (node (lf 110510650499205) (lf 136348770959466) (lf 110510650499205) (lf 110510650499205)) (node (lf 4228243495) (lf 981896876067078220) (lf 4228243495) (lf 4228243495)) (node (lf 2040033) (lf 738671708118220820) (lf 2040033) (lf 2040033)) (lf 3211559)) (node (node (lf 1204243) (lf 954857684640038952) (lf 1204243) (lf 1204243)) (node (lf 12819194011) (lf 1103503963892465676) (lf 12819194011) (lf 12819194011)) (node (lf 15504023779) (lf 122058140024926) (lf 15504023779) (lf 15504023779)) (lf 3539291)) (node (node (lf 10404368998033136959498) (lf 1116987273641459756) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 98531217785703672605851654) (lf 7453151213295266594824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315742821) (lf 954846693215076376)) (node (node (lf 56628540153895) (lf 1026920777712959542) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747535) (lf 7453340364479616499720) (lf 7449747535) (lf 7449747535)) (lf 2105565) (lf 981894675969933319))))))
set_option maxRecDepth 524288 in
private def p29735 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x84e0368212842301b4108421580da085211fc099047d0e36037838c82a301ac0a8408380d2020a044c069011102be04a80ae815b025405645218b9e1482293c5cf0a4d14962e7852488af174422b408580d202122fcc5cd0bf135fe04b8d7e830f025c0c34d99809e36626cfc0511b3d35de0368d769d7b01ac0d1815f02a13aee5bf818916d93ae60d181b698e701ac0d1815d02a1312e625818918e5020603581a302ba020275bc4e51d6b10dc26046b38e021aca6e4c04f1b913ace01883769d6301b40d182d502a13abe0d180e09d5b072c0fb4eab828a045a725c3971c953aa6148859a8c9701a402780848187192c0614da1809e368271bce37014502060a8801b01013a9e20a84729d4b02446c84e838d9a18ba322c0c31d061912751c6c30d820c9a750c6650d9d385e13c8e168db71d3436d4e9f81320a1407043c581360f1274ec0fb036d3a6e03080c30c8a1d2c3178079000a07ea74cc2a901c13a5e07d81b89d2b118c17243c981360f22749c06d050e0382748c39f08453a3e06680df05553a363b0860c8d0b0b243424e8b87961092744c03901453a161fc8061065a3a12743c0611d0b0e641bf46498c92030a741c74b0dca1092740c0f50b4d39fe0308399070139f6148854b0b351926324863300f1193e32780c29cf7032406d82aa9cf3054c0dd4e778c661ba2311c0610c4539d632280c283f707ec1024e7382e204b2721c061043600f403a4e2180c200fc1d080768d0b018472187010d0a080c00780051c41390e03086370cb2390a713c0150186389c30f46918e021a42738c28b0b351b2e39d86ca82d701640b546d78d6a1b5a71bce37018539be02a825d1cdb07340f846478c8e030a735c28b0b3d39a672e83268e5f072c3974e678c6618fa707c06d1c1d08d604882349ccb0a741934e638dd61ad43214e6180b204b2320c6910e02190272fc0f504c20aaa711c09501ea09847114e5d8e821aea72dc11f024e237a72cc287041d17c62f88e578bf61cfc3a987508d131cd43444e0f850e383a72ac70709d1394e2ea85f08df31d4c37c4e51853216342d047418e861d02326c64d01851bbe3a986ee8ebb1d7c3ae8dfe810303dc0ae80809c9f105c272462781e2189a71ec1cb03e1384e06480cf1c251a360618e270d191a2e3a5868a8d031cec34046338e7618ca09fc063027d36460318e3c8e6f0afc6fe85f08d3b1a3434e82a28c7b1d3431e469b8d360a8a2dac5b50bf6364439b462d8c5a37fa726c67f1c8f1d343464e3b80ca391a71bc6450e9618ea33ec0e704960a8a313c0951c6d187633e86850c3a189c31786d51c751b4632480c28c47030c32286490c3a188c31786d11c7738ec03c4e4b81860dfc3248e498e761b42723c1c90409391619683829c8701d4001813c9c8318f434ec74d0d3938fe71f80c28cab1cec32a4e3f8c9636ec09e4e3d81861924311865502811a8631386a09c77001c1bf4e39812a384a328c74b0ca138de02580ac9c6b01d470ac0c31c2a18ba397c29300da0b4410746698e5e19a270ece1d0cf938ce0ca813c9c630a4c1724e2f8e9619f2716c069010119963a686648d9b1d2c3664e2b8186192431186d106f938a606186651c4f1d343234e25818619243118655027d388e02a80ac8caf195c39786829c4304f403a8e1f8ca238763a5862e9b5f026c6d74e1b8c4e1a1270cc7610e4b1d4c39241fb8d0a030c313864c83e707cc00e81fa9c2f0724101469b81861a6c70ac74b0c89384e02980ac9c2301b41498e0f8396083a043c069010d38366c185ee9c17007c704c03303e1381e2ed8e058c1e18b63ae862d0e9f1d3c2fd4d878baa361a0eac1d503ae172a701c14905c938062eb85570bdd37fe2ea86109bfb1cfc352c7530d4918a63a086290d760c826fdc299064137be2fd84eb1bde1d426fcc6bf064537de6d880348c5718ac38484e89beb073402a81f49be717743084df18d6e1abe3af86ae9bdf1d4c38246a78d4e0c8c31486ba9bdb1d743af86a29bd70b046d9c5fb1b661a9a39cc7390b6937a633886f18e861bc237bc6f70ebe19b26f3c15b0cc318ac3304de58ebe1bda6f1c0fb055537861828307057608fa6efc7430d4d377601780310a11376e0ed8291047d3766146823e9baf133c1b383ec8e0f1d043a187069bab177418882ca9ba7006c01883709ba3073c0e683089b9f0c141848dcd81320734147823e9b9711c423581169b9301a407c80809b8f04240964dc58136103419c83c89b8704b401781f69b830a8c33e874b0d3536fe18683089b7b1b4c6ddc72f0cad36e604c83089b6f034c06c80348a3b14746dac5fb0e2636ce3a187549b63073c0e885ca9b5f103c1e4416b82d604b26d6c15d036d36ae2cf85a7051636a620b80e09b4f13341f84da589aa13aa6d1c0f7034605740dc4da181ee01a40b980809b3f03dc03481750752020a6cec16d0939070626683f48377070406481ba9b37036c0de4d9980d203e40424d978bf60c843a887530d7136561d985810946364e2fd86f71b231d7c3a74d8f8be2145c39f87118ea61c4234ac5fb0d2a1cd43ab4d8d899a18226c5c3b3095136262a08d769b0f17c46c2c60f1b071cf46c0c75f0eb935fe08a81869afb17142e0854b0a8a0a5410745f58ac617d26bdc5d90be535e62198435006935de0e9828d042d) (ReplayFast.packedGroup 6 0x3e9e0e582109f4b14c41c04fa387860f247d0c4c91e6d3e7e1158d3a9f3b09fc0cf86d09f37176c3074f9981f63e5e0d280e09f2b03ec0d380e09d8303dc760451d8aa614723aec75d0e790cf621c846f067a172a7c9c4fb0a353e3e7c782f49f23395c6bd4f8f834a11fc0df4f8d81e630e2782cf0507013e2e163817705d91a762b8869c9f1301640994f879cee10927c2c7090ea13e0e04c828f01c13e06149820e9eff04040818c229c4b018c7124f7d80ba00d27bdc1c7048e08d27bcc0f702ea020a7bbc5051eeb17a42e54f73815209a27b8c4090a560dfa7a2c40d1e893dbe2bb830f045e0c0a7b6cddf0d7521de15a830290b702bc13448359b0218323b3c4e90e121d9a405c4cb0c111e162f281378c2a17e2098c137003604c21efcf6d106a0f7c43b878508fe216a3c2c08f011a3cac33b870d0ce21bc432f83df10ee13b424384830f0a202c090844b073e056a7b6c3df08f221da7b5c66f0e093da6147831e9e8b0ce41c64f338cee063a1bcc7130e4d0dbe1b7801f06f13c9e30a860890e30ccc1b84863855e1ab415f484d8de61d42410c4d509d10f7e1ef873f1e810f7e1ef88630e4a21c43e4c57f1e3d0f7e1ef885b0c323d0439f86f907be216c79385cf0c123d0439f830d0f921c2a36fc43108ad0f7e7a0873f0df23d1436f83df106a19bc047808d1e550f7e0478093011a3ccc7a6884d098e115c1a1836306ce202c410841d07bd3d9e1b384569ecb160c2bcc74f0d6a15e27b1c1491ec317ac2394f5f8bd60b8a7aec6c50e4615ea7adc5c50a46148402e833506e11a4e35a86929eb30d9c2924f578bd605241714f55861e0c127a9c6750ea13d4628180349e9f18042cf4f4d89aa129a799c08f012610ac2188f329e971bcc3a385f29e9310b437d8f478de2111a7a2c119011e02347a08f438e7e19bc0c74f418baa17ca79fc73f0be53cf63a084470b5617ca79dc5030a0200d279cc43109753cde21b84bc9d330a9c74c4f35861a1822799c4a910993cc672e83229e5f1cac796c67703193cae093818e9e531c8c3624f27811e024c26284cb109a3c4c41a4f25861e0c8a3e4c7c90b0621c2791c6771e313c860e6823e9e3f024c0488f149e3b395c2f94f1b9e2e19c278cc08f011a063278bc7410be53c5627d857a9e2710b42544f1180ca1b547248e1b0da2002c1024f0f812a03cc0704f0d803607c2785c60707d9336626484c0997f015c0574cb1878a0f2419981c0995f32bc0ca8cbe995f32c4657819d19b132c60cd8197033e32c265fc199032e32fa784c32d07363c1e1bf8f059d0601e2781c0630e8636f40a04f018b9e07da77fc03f01d608ac1d080789dfb00fc1ca837f1d0601da77dc04b015d31ce0868c729aff138421b84ba896b12d46bf4ef98a56165277bc5cb1b6200d428081f89deb10dc26284db09753bce074804507ae028a34ec2430d3914f629b853d0b953bc628485ca9d6303ec7584eef81b606da19dc33d0676172a776c6d706f9387670e82049dd736e41b84ee9885a128a773c1c51c8638741014e3981ea38e2772c28905553b260268ec89dc70a2c1554eaf80d63aba770c4cf0c113b7e18f82b5061136a60d98da89dbb0ca41be4edb80ba0dc276ccdb906e93b5e139852d0b2936a614b8da89dab0ea40434ed39b6207da768c33106e13b3e01983729d9b001c1be4ecb8c02169a764c16f1c591a3e347819502060b9a763cdb103f13b1670e8e169d871054198838c9d83013c7164eb182a606da748c32906fd3a260ca8103027d3a1e14b8e75882a0382722cdb50a3538de19883748d3b09c40e3869d046d370e2fd86c1064536e619b83350b951d7e14b831e8eb71abc35147598dc61d42341c6831b7605023abc5eb05d11d562f582e085cf19540a042df85be170c1734753820605023a6c08d1c6d07ee03281fa8c3b019c30e474b81da3a423a1c4031c891cee04b8db88e7301646e1473587f63a1a399c08d1d1101e6030807880eb018403a407b80c201ea03bc06100ed01f6030807c8407019410140a3811a028a11bc091046d05fe047817e86ff019c1bf43b781260eda1bec06706f90e0e03383828703019c1c0420780ca081a104c0650411081603282048283018c0a0413d80c604f21dac093076908e604882388773024c1dc472d82be3ac2394c7430e71197e3a1865e8e271d0c389470b8ea61cb236fc7530dbd19be3a9866e8c431cec31046d98e9639d230dc74b0c351b0e3a586d88d831b0c36046ad8d861ab234cc6c30d3119de36186768cc71b0c33147098e161c2237ec70b0df91bce38586f28dc71c2c37146758e1619d2391c7350e511c7639a871c8dc31cd437047158e6a1c52197c75f065d1ad63af87228b171ad42c547318d6a1cca390c6b50e411bae35a86ea8e031c04398471f8e021c7a33dc7010cf5187e3a6861e8d931d3436446798e9a19e22fdc75b0bf51d463ac85fa8e5b1d442fd46c58eae17ea312c7550bf5162e396858a865f1b1419740158c4a0052310c6210029187e30f80148c37186c00a4319832e09ec18c4e1780ca385a719c10300c638ca75fc0f1009638b272cc06d1cb1376e04c8dda9bb302646ec4dc780b2371a1e0c09b078102ce04a80b28163025405845238b9e148a6c4c06d1b11083e036820e8787026c1e143c781360f1a10bc06d042d)) (q (ReplayFast.packedGroup 6 0xfec779863f1c920df228ac5850a2940762eb84f9203a17ba822c531208942a626784569ad710b42224c9b8dde1c142764b7b993635ac17b8c9b08f2407c5bd50a78c1a360e6c185f2a143071485750738c52394a7c2cf8509d9326e64d8d6b02ee01a45db8c9b1ad605dc83950798b6e11ca83bc1f10a49326e64d8d6b02ee0e641cd8d0c9ad701a46b5907917ed419e33d81ea9ad7326c1cd83991ac104fe080813e994b067409f4c9b994a01bc64d8d590746355a64dcc9b20cd35a66b4839f074235ca6b4cd69074635aa833cca500de342c1d18d08a0cb13241f84e7380de005c0128f01166d3296034806f17e62ed464dc1771923035406381b6970b171422b4b7b80de01a46488c9b20ee419c8328069170a2dec6528bb2970b01a40118017072639cc5c25095893a424e267842f08ad419e64d8c9100de01a48538bf2a0cb42545be4c09872e3022652c17120c9326e64d83a120ce3244037909300de425465250838bce11ca6a6c24b0145326e0378c9120ce353484a8c9aa0cf3244037909319220e541cd906702e23282833cc91072a0e6c8418ca09923324401180172152419a84fc6c10641419e8509067213e01a45c050a1a0ce01a41cc83971709419e03790672141109e1e58426a17b07141015067a0ce3242847c06f00d617142df8472992f1ab41624c9180de01a46488455192e2dda648c0691922423c5fb839b1ac1423e64880690732423c5bb4c9180de423c64850bb8b8611ca6fec5ef1bfa0b0203ac0eb043e09cc36c8e250c5e000c03a50b9839207ea85bc2791ef538ee13c8e3a9dcf086c77350b5858e0c7a859c75d1ca542c61e883b4a15f086482750ab804e005c2e885cf06e941de8559076a15b33f41cc8cf8a0cf115483350ab88ea423a833c17120cd42a622a8171025d429e5fd839317e142962d682c0a1471cfc3528fe4a0ef41dc03790a180d22df465183a3194941de83b8399213f0e6c656507780d241dc5c04c098726302284ece490705426e27d857f0a2d426627f852297db2fb45ec509782e20bda84ac17121051a1613f86848a9b1a9416245498a9a16fc2a44c9799220e6c64b5093a1260e841ca8d58a12735341cd8d54a1230e546a8508f8046005c09a508d8b9e18227b3c42f099e3d9a845c5e720ad42262c690878baa1832842ce551ca5420e01180170259420619683b4a0ff1cfc83ec6a5057d2e665b98b6503122e62835c0d5018e054c835507ba0de2fca83cc06f00d22fcc1cb8bfaa0ef01bc0348b85072e2df2783c013000a3c1a83ac3991a1541ce037806917760e5c5da4ff78c2a3fda838c3510d9218c2835c1b920d541be1cc839f1a99390e091844a8403390c31782010db13bf61948efca0db3fa415f506b80d641a40348bb0a0d331ac0aa8cb48d071a0c10450678046005c099506581aa031c0df4835906a1c0a831c06d00d6179415a82e4a0c30c446f9905f86421da6360876897db08645f64bbf84422efa5d7cbab04422eba673c2230456339a675cceb1772088c687505d84b20aaa80fc11f203d3f7e03680691fbd416e10f821b1a3541660098382a0af01bc036905589fe152a7e8c6051fa1414e716801d041d414631a86d307320df40038076a09f09cc0fd461d8c3a0812826c23f20970ad4824c30d0609411e0e2904585020812821c04b01e2020a76ac0511da91b2e36586dca08336dc1c6503f882a0e32679ccf3043e33b281ec1d5041d40ee250817e8ea706543a9503980c60674326503781e602b281ac4390682172a819c01d025940c613c8208a05f066c0a0502d89920ef46bf502b81e20212814cf311ca5409e208902586820f0a811c6c50e4615d2810c11f024e237280fc1270ef9407639f87110a291bde37b818ca03710bc80cc5eb0b95405e0268086a02b13ec28a5013829217ac24290109fbb16ac2d68fdca02310dc25d8f4508e5403e0d28f82888716bc221851aa01b13fc29048718dc61c5a370c5230a42017443843e58b12028436286e107c9128e26a84a2a0171c3c35a8574a0130d541b280349d67006c759500786220c8a802cbd11a620e5469950039a4e34d42b88d3ca00307fc69d4fff89fe3ff61c3854a9ff704641614ff98c4a377c15f4e1d9c3a01e27fbc5e30bf13fd6015820e9fe70a6412b4ff19f0a13a2664c4cd19913fbe16086ad1fdb1d242f94feb812a006404c802b03ee09aa7f4c7150d513f9e157811f05813f9615782c09e673ccc2fd4fe383c207a43d64cc9813602541f84c4581323324622818918d1311604a809918893cf63a886250de63cf27f0c42d088d3f5e04d8097098e3f5a3bfc11f024e1dfa7efcc6716e6088c63c4fdd888e3f6e1608fd98d5a1bd27ebc43109813f5600c802b03e13f4e04b8cc69fa33c041354fcf8d8a1c5428a4cc98132025c6644fcd8e4615da784c4011e113f2e27f85ca9f9309ac7e3c019005607da666cf290aed31266248ccc9f8b10b426a8d94989331b40c48c489f8713542524fc18136025c75a4e67807201dc73387329f7f1ca43b14fbd885a3eee7a386249f7321342224fb78052033c0b381509f6b0a340e982109f670e841148511125d387e70f813c9f630a1c7d34937928a24dc1a4892a9f5f1a9438582510589381e2c1858f1c0d3eb60ec81db0b953eae2e581db06113ea604882710c99) (ReplayFast.packedGroup 6 0x44948898aa11082251480089ec98db31b466f830f22920c8435c86a50dde44ac2d9908ea257049c2244cdf847a08ec82682ef224a337a84fc42b088a427c37a4e7d8b8a16fc73e906199020c7a73ec2bd209204342394c81887605347b04105a092041418f4c6da2962892082c9c7021604147b049c7829a1ade21d8116860307944b141b5906208bc04d83ad07960f240138031003e0cfc1a08333026a0c040da829904b60aa412c8e991962149489585ff0c0639f4636830f05fa0c7480785cb05de174c35b89c72226449483046b799020c8435b8d810c1e44462c6859e87d30fa45634c6d83260f24018801f026a0ccc19f8027047a08ec6e2822f01360eb4120904d041e450488889c7222631b48305141847a08ec826820f03260f24199833f004e371404d8241190244446368cdea0c32a64549906113d9447e7f28f6d064d31b60938c6d18ca31bc6128c7718ea31c4633804901d20ff4033911ea27b444c514812709aa31da830c4d520c139f61e4833f0682371473e82fd0b961784754859e9cfb08f411d9049209a170c1078e7d0b3d44ae1e4833304b60fd20dac83107920ccc1a08521047a20c41e4801f03ee06d2888c23b225603821f4c4d5157506d61d688311b8a0f24013833f0062007c09a8301061a41e413683e9013608ec05480e1227a06d2688cd811be5327e26a858f1a21271e8a281272226271c8518a38990328945188a371456049c26a91111902144c64f513d861a186489f8609201e44f20dac30d04da02a40da912ba01e068c85d9048836b08bc8a081b5061e0c741779125225645265558a95153a2a8c8a48948a29b03bc322514989aa157c8595141847a08ec11781af209a0bbc892914519be44ae8898a991526135467f4cdf93de2a8c4a4831103ca337a83cc6150b4d0c0641883c900620ccc1a0833f075a05f41808187034241e412d8259196244ac2928299045e0fd430185cb229245048a2911315322a4c19386b90df23d328a0c5d30062007c09a9140a293174c14c8031003e04d48a48aab144a2a8c4a4855f1cbb0c9c72e85eea29728c451b8a2b124a135409381e5190145262e99141824e37a40c58c6518f214448a0512b87920d0419f85cd225545165129113144141e641883c906660d0411e830d20f209b42909144a28f44342bf8a2ea28b450c1e44f278b9a3c9a8a1c01f03ed41e641883c90062061c0d4830106820cfc1868dc507d241e28a0c6710cda1d046f28f130be62ada89fc61909e941e683c85fd0b96168c2f38ea8a0f341e4304513d8b7a4122383c70709d920c626488311e6d1d763ae85f28afb13f42c7857ca27707342924841908244ec55250a3a14635ea89dd13b00693cc67988d7aa2770dac64cc1ef0a4932561af83aa991f323c64c860b192944e622584811cb544de2d882c0a26b377c1605133834206da898c1a101c144be0ef82c4a21b444c3128f5d1532377c2d8908f824e0b02418d08f10624432896c5d51b1d44ae2f185caa2532a8c4a48aab03ca157c67151279cb631aa88ec1271fb120c626483f5077a0efc117809b030a08f48948831224e4472894c4c907ea0d0c0be8de89fb3112c7ec82c4a24f0dac01a87fd96f61ff2418c09b075a0d7c1b080351072444c418511d8c02026c1ba801700ba447488d4de9824e062c6f4844a9ed7049c2768f6b031544960938c6aa247041c09a5121850a169a88fc27f0e99443684784b909920ef41df809b061a061411e8609221a446c01a83f500ba4476154826ca21b16dc886508f877e0f9c055908ea23708ec0c180e0a11f097488d822f01360eb40c2823d006a20e48898831211e1492889c57f2225446e04e817d024e3cac33891199bbe1bc488bc447222b16cc160511389f63d72799c1271e65444651f910f8baa3c72886c06b00de11ca72bce571ca5442e14885a2a21306840de5051835211ca80ec551203933ce076905099cf339c67950018ab24002152c0ef05493e760328f9c9e0706747814ef988123be26edc5c71bb5441e07d81bca1bb15fc86e4d4d80863532829c28720a530261cd8c08a077066481d501b8ba2406a7d2c4091f493e661448f98a20b18642d3510384f608d23a1c0670e85432e0d690caa18303d48604f938afe3e4a6f9c3111be540ae0d9875e8e670394399404b809640aa25ac1ad096943d6057805721e93c7e881808d012220ec3e18f1f1065440e3e181e9106502c687990fd016144061e283c3086243fe1998456a1fb007400f90fb847e037c1e14f299e5213f42bd50f98a621872254c5af095143de25e85c9061102ce05990f5803e014c36f83c6a1e7032c066823f00660f0a878c41705220382796cf2d0bf543be08c82c4a1db1d042f750eb8396083a78fc2550d263c7a874c2b505c1439e1438214a1cb00bc00d81f69bb70c14185830d1bb53c1e0e58212840f3c1c10350e38b8e152a870c0eb0c3b3c1c30e5031839240c286fc059026943761a68f92a1b70e646b450d98bd213fc2a24dcf861209646e750d7824e293a77dc34d069624a2078c0f11df5435621884bca1a703a41ff874ca1a3172c6dc90cf8a0e00d2706c5d51c1a18326ecc1d31bb14336024839d0a220d42865c40f096e1392864c01f0259431e2f38544a18b06bc18f50c3850e0842860c25b217f015c05650af8652))) (q (q (ReplayFast.packedGroup 6 0x2a440938c9b1e6a12bc51f812710f641442d38299223e28146408f612392473e0a4849c9937173c8dc8ac710f617fc8d991c914de0d1c20e8c9b089547360938fdd1cd1472e0938fdd2315472604d90090a42149c1a081ef0069471e0ef82bea38717548dd85a6a28f3c742f9873f0e8e19bc384818d07b213b23b2cc710b9e04148a38f3509621d941d6822f238546f68e09099006209648db83c28ecb08f411d83ad237a0a6412c9099045e1d9450d8a8f0afa4716751872a8ecb1d9450b904d8baa39a23b2c127045e175c2c7857d0e4e1c8c6ef87651fca183c187904d1cd227028a3c22f075a451c8e1c5812297049c7ae85af2295451e11e85ff2366470411783ad228e2a3c093857d0e5619dc8dfd1bf0315470627f85230a4207bc1998db70785451e09385d5228e46fe0be8f36a37b46dc8af83c2a3770a6473451b98c32131479a51b7882216928d9c43f030a12f28d3c09d04d931c6117810520a20eb463891b3222629dc2c287510dc6443c555848308fe294c54e8349234d46ce5398aa31e5216045508f5d0af213dc2d4858d211e3c745524c71845e04141d691b318e146d688a8448a367444c8d6848308fe0dbc24381310376396c8d9834d0b0a21328d9ca47069631ba8d6d113235a46c61a68585235f049c42651ada3562a42638c22f020a41441d6875f090611fc1b78487026206ec8108c711e8e299c1a38c6e98e306ec5218c6f18e20e4c63c475fa35a1d7c8d58aca8ebf16047ae87510b5e1bcc3af51ad951646ae09391509e5316047944f478b023d1a426c84d089545467ee9150a353049c7dd51a7883a0f728d2c41d1f0946762ea85851e3942ee15a8f76a0a30ce420683c28ebf049c22344b98822166a082c1050972371418690bb20a20414186919d06120ad43af831f054e168a8d1ce230a4d4146082830d0972371418183070b920af482881869dbf061c76f51a18afe1c2a85dc0dd07920cfc828d0bb20a1467e15a831d060542ee0d581af21760c22828c303060e170c828519d861a041425c8dc5030e00c415e83c90606037c8304f738356061a25cc10509920c3487b818309723dcc035806f01ae46741818f61063d467618684c921ee01bc03584b921753dce04d8105077a132418690f7030606141df8e991ee6465c13281cf06060a5c2d1519b89f615fc8cccdb50a2d41fe157907ea32f3a6401a80ab04d1465627d857f20453dce74c8f7301c1464e2ea9146a32313fc8c7c5e70b95460e0649182a31b12340db913e92b3158c2ab8958a31715342f95179847a026c8b191891af2133c11d917aa2e708f404d917322c646246bc9178a1ff026c01a812d21fd46160948eaaa2f345cc8bc84cf047608f48c4917ba2c6371423d918522f546262678369230f02ac1fa517b825a45ea8c2cdc500620af464083c92092037418f517b8136115c1998035057a045c64090c520911c0e51f8abb158e456426a84e90e0a1c0c37c8d81094616ac3085179847a45cc8b1809b22f235e48b982ff099e17441868609047a08ec30c917b034206f48c1c187019a00c41e45181847a133c04d836708ae041c01a83410a4145ee2678f2722f245ec22b810722ff11ec096517ba2f2458c6e2809b0796090419983e7079200d42088107021a11cc7b085e708f60bc410b917aa2fb047c635517b98d633a467a8cfd1a06311c67f812500ca09fc0cf90d2a2f3006c00f9177830e03741e4516f899e0d748b7810708ad45ce21884cf097a0ef41df822f01360eb40c282ff223610c400b916f08f201b403584cf22e60d9c22b812d02e20b7c3f4917516f63cc43ed517596f620523f4cb7b0fd13cc61888f30a2e745c48898b7b100945c65bd880ea2df133c1ae8457092204b288dc185047a133c88d803501520da41fa514b8c4a3d746ef86f109ee452a8b6c031003e04ca8b1c02722c5185e2e686170c1145ae14c83269cd339a42f94f158afe3c528b4d113156d459e17b8b32a2cb1774188860ea2c703641e4516186820f2238bc6f30e2d12a63a78f5d1bca12a28afc341066614828aec1db039a148a8adc4110b3d45661878311209a28128abc3130e9945561af900ca2a706a40868186a2a317cc8a7c73f0d4a1bbc88b514b8b620b0c22481df068614928a4d07f1ca5451e78d818aa28b1a9c7f24f479eba18942d78f46a2831c2c312873f1bbe42942f7513d82fa062a81ac411206a0f22895c4ff211d3d267a48cdea253121c0984d939b26337a847c5e10a8906d624381b49cfb377c1624831861e41220dac33f006217342f18473206a0ad40a84105906206d420881051a1f17fc2cf454d8a9a1cfa66fc42d094531b601a82bd108310ec2e5410588220eec06e80cd01b2041489f8481036d04162d1825b07ea09641868f270476371411783ad037a21046368cdf0686444c0828a991526135467f8c8105dd31b60de825b07ea096411d8c6d19bf39f42914c6d868609641868f27047644a4082c2bd1bd205f4082484184b60fd41a1825905320c34793823d04763714117809b075a00d40c3836b00b60d842cf85fd18da210417e831f19be444c5528a991526251452784d50ac6343a66fccdf0bd60c3c84785490a8a0b7484fc5c508e5423e284909f0b95337e89e9146908308f411d822f01360eb4824904d0b86171c10782ef0a8a) (ReplayFast.packedGroup 6 0x12040c181b6a3cb03ec2d351e3856a17a417251e18cbe056a8e2c66f0315404e15a90129def0d7c1fa85210c4e171c64a806f1ded404e2e7849d086e404c7e5c5eb1f953bde2e7835f07ea148429385c50b7e015477b4eef81f63bbc15551bf87ea0a6404e8256a0ff41fc6bd47078b3e169c2c682990e0d1a4e27d857f1f260d0c1fa859f0b4e02742c682990aea1a4c12b516b81ea168a4dac9b512b644660f08e6521f73db416250f78162049c88c84c90ce246fa812c55d1cad402e1d68c9a9fe745ac2d04a758b1a402a438c3e310e2146a4cbc0a103211c1e8e285748163265c82883d50162268c53b85890e0e37ec1e1841121fa3ca45538aab0bae3c72383c3d5132e02c44d18a7701422a8c0f485890bf61a6412b8299221e41e455540b1932e02c482883d5075a3fcc6fd83c3082243f481285830bf61b1433b87231eca29d40508706a04b26348ae89a08e0f43cc38390f69fe7265c1ea91df075a0de436287231eca478438587610bf61a6487d81e9232a163481280a11fe540968288a7514f2423c2579024a1f741445528aa11442173425783c3067e0d0485d908f21f627b28f0c3ad133e26948ca86152221477e1bc910ea3bb0a642d1515d8b02475a87dc58d22c9325e15782be932f02c41ea90fb132e37ec1e184111e5246ac54889bd0b1245724cbc3d5016243ec1d68f15024e265c64b80a10bf61d4479986ad0dc605f47f283e3069a27fc15a83090c0e3cda64bcf15151207a4638cc970bf5265e78a8127132e31c44da50fb816241441ea90fb1bf60f0c2088f2921fa0eb48d591d90b021b14391915d23b73d944dd51d993322a3c2c191d78d8a1c8c7b2515d81423ccc0be859f21ef17fc30090f6a1fb42642a485a321b2383a87dc3d521f512be06684aea1f7049c83083798afe0de26fdc033003e37ea879c0df019a0bea7f9cff30b453d9627e858f0ae93ca630a859e8e0f05f40c640b181620f5487d8707045e3d946ec822f20a20eb47944f65934629dc5518f1503d24572794d11314e6267c7948f65154216342a4486390c617ea7a3c2990b4d3c5678a85870b0a265a78ac9b50b122a221bcc5830b02264a058c3d521e643ec383822f075a46ac0588a1b147e28e44bf858109f60d3478a81e906f2146a058c3d5235643cc87d90fd026a1c1c11780b11e8d43ce8798615095e0f0c0199121a24208fa7a3c9bd1522475c56544af8c2a037c17dc2ab236d02c611783ad01620bec262910c85f7049c11783ad095e3c9c17d8f36895f444c7a38a8a81630eb41179113024e02c430184af23b23d1c8898993228a160c4f18f5d056a179427b85caa3b343b44db8a8b0bf6028433b81908163139c1d6822f2226049c05890f31e6e0bec8848f27184a26dc0508a8aa3af07a48e9c58922bb028434a8254a21b2a0c88650fb805e00c487d507781421d4437183e28e0f43f438380331bf70d0419990768e0f0f0c8ae8db68963015405743d5861a041438383d51e4e12c418383090b8e0aec15a91d31bf60c7a8e9c0c901ba0f0c00f8333015e09ac8e3c52103ed3fb615791c687ab0f543838fed155628948e8c5d50be6474c3a44fed820a0f543838fed14f2475c5134fed9fda3dac5094fed9fda47448ebc58123ab17ec8e9c6ad0d820c341928327055a0a6441c82bea3a33cc44ee4fed856a17541928feca39b0c446e151c983ca249a8dec29904c944e63558e018cea064243dc58123490f56383810507aa21ec7008105143228c48dc85cf146e16141a687510de644e2700c30d237a18648dc85bd0b9e0c0c187812722a22b2c54885851c0146f68d58ac6a36316042bf8a14a22f17ec33b818aa0c317ec3a886ad0de6445a7b5c5d51bd3160478e43d5820a1c1c43d83d5235628fa1ead0611522049c8a28a05056a36fc192817d0bf637a41ea8f6a9bf7032c06f82a7078609a400f80ae90f71c1c43d81051bf646ac50d8581024e17ec3a886ad0de6112c22383430b660b0c88fc1df0a4d37ee1869061024e447c2c08dfb0bf5447e0939145223e279a8a2c3112289447e09382b51b7e0c940be86f50316111c33885b322690c9633b86c1061a36fc181817d061e0634192809d053209a279ec5b308912a0e2c0857f150521ee3838105061a21ec79e8acb23622a4279ecf3d146e46c450c4c71869a213243dc707020a0eb463890ed061a447c51c887b1435447e876830d0bf6049c6fdc6c10cee062c0c8817d013a0c1c134830f1bf543b62c0857f151521ee3a886c5069a1b8c38a83e310f63e4a638c707020a41840938c70a0c30c3479ed1cd053220e48e54e018bf6169c3608dfa993744448ca4c7198e228542bf8f3c98e3160479e487b83be0274135483983be099240cc5e908e60b742a4476586821c9c1e1801d03a20334057826a8e4f0d04284470798e2173c11e810510f61d943838f35237a12c43938aab144a175455385a705320c9c4a486bb0ab243b2393c23d237a21ec11d822f20a21c9c01882bd0786412406e90608e0f041411e8c7110f61d942e791b9045e17fc8d991c10e4e2aac53b8a9d10722a9c8e48a53083a1c1c7004727875a1c9c53c8f2915511c9e1d687270b023d742d48f1c8e4f0eb453a88190afa47243938a410e82380243dc6150b4e096429190270b3d1d9663885cf237208f408287652356)) (q (ReplayFast.packedGroup 6 0x6d4551908f15560a7c4d1508f820a153a703cc9f10c627ba2a7c0b1058606d453b83c706660d0419f83c50822153c2908aa28a9f28942c2910f1556185464f85a513de0a641888d96836b02c42a781b519be06d42a782c30162371425783c900660cfc1a08c9f1c0e1784847854b0b32083a703c4af07920cfc1a08c9f075a3ca42c68e06a027160c805c29d1b2d381e8ca8a21154227b44cf83111c0d06d608281b49c33163c7b28e191f3506d605883c50a9e03741e38dc50369364e2c0857f14e5327e2e682b50bca172a4d0cd93047d18a631485ee8a9f02c42a789a10c32327a4d0c0b10586153c7b583ad1b06268454b8a9f1552135408290130b0626926c1cdc509fe43f4290841106b20f224d0c2c30162041434985d5133a26844cd84d51b061c0a7b5d15f078d153e2a7861920160b0c552910f058616042c18f6b14e5153e16180b10a9e43cc8f48a26a1e713ec2bf8dc5075a47a454b8a9f09aa404c7ae91950ea21d3c554822f0b1a1bf46c08f4d094637cc0be842b13e22064829c2b5061540de04d80df01ba0eec01a831f057a0c0a2a7c0b10586153c552910f0b063dae082899e8a9f37141d683c5078e037c2088033067e0d047b5857f20a6287450f84d52026288c81b85e70a9d414e7b5859f0afe17f48f48a97153e1354809874f1552360485d8df313e13dae5528f6b14e5327e64f8ab2a06f17a42a250139eca38643814fbd8b0e1c2a47cc1e903ca23e27ddcdb520293d2638086d48a9f083c2a74ef78246111a6c9c503227515e635685789a4314342878d2099bf37ec1e484111e51327e2e78619061a3cd426683c5078e037c06e91b700620d041998ea304b2149264dc05d06e926d62c1875090ef0c3c43b47038b1e176c30645798b5a0afa268c12322a10b0e05882c309a215e46fd83c908223ca41d690f30c32049c8d58abb1e922b1a2bcc2c30162134464d8127075a15e438189b5146d15e625785790789326e09391ab137a2b2c55d85871f791c0e38189ab1e9226c2381c1e90b0e31c2268c2c301620eb41868105078a0f1c06f80dd006600c41a08333030e3a8c381852504b246dc30c91ab09a11c0e058830d020a0f1c01883c501be037475182c3030e00cc6e283ad1936134430c91b7053206d45488acb147e16148ac8d9689a31344793870299370eb405882c3020a0f142088127061a0f1c01880df01ba3a8c1178f510bda46b455a8f49157d2ace6fd90f3079115e62668ab3227d0b0e2bc8105016237141d691ab058637ec1e480cd01ba104425790f321fa18640de8c9b0b061d3c6f286b51eca2b1466f8ab8993726ec4d98c9f13590b0e8d58579020a049c05883ad05861864266913f1566326c4db8fbb156d2ace257875f87923bdc65842c3824e0eb41618c9b1b8a0eb46c984af07920d043af85830c4a1d3c6ef86b51eca2acc2c691370ae92ace8478ab31e922af2161c1270c0218546c9857f222618943a78751045e377c6f28675202607a416182ad227a0c22809c9ad19be26ca6c9cac1136e2adc2c18d929f7710b42c18fba9fe70ad4184919f030d3f162c1897a8ebf26a47a489ae8af302c41e283c701be00cc0188579047e037406680df05f73a8c30082fa8af302c41e38333068200c41e280dd01be37141d6830d1d4608bc3af8fc5236e0a6412c8525036a444c8768a8b14722adc2bc842d1b2a182c6cb4fc5824e0eb430c86151f8a452c2c08a811e922a1a7e2d11315162adc7e2910c8ebf0f141e3803101ba037c1868ea306660d043af4f518c32167a3afc3ad0a4217b411791130ebd3c7e73584b89def007c81b4edf8b86171c2a24ea3830e3b7c1834e018b1a168a53ac29d0e311ff607c90528e0f3f6c22543d59c021d42118c12720c102c605884c923ce43dc05884c90462026c1ea91b31dee1c1c1de83bf01361ff438786150b9e132479485a71cd6388c2cd83f50bc20dac01a84371b611c1e87b83d50e0e289c512869312ed1c1e05884c9046243dc04d83d523663bdc3838a751556160c2fd86c11cca252a53ac3d50162132404d91b31dee1c1c3498f31202627ba38ccea30bf51c3e293852306d63d42383c9a51e62404c4b546938b06443a118d0f7016213241ea83ad046218643498f2709321c1c4bb8a210e1e2892383cf270e0e1c640f4870f1cb60b1435286b923d51c3e0f4870e8e33408488c89448e0f267c38389a28e1f160c53a46938c320eb43498977144207a45128619075a160c8f646938d26470c55546939e3e160c8e18aa503d213ec349870f0e321ad436085750b1a3fca8dfc6c1237d3c7e4cf87078afe13ec3834231a1ee02c426483d5075a08c430a8f271e3e289451089770b0e07a48f6c6c50e2a1a4a53ac4fb0d2629d47a74f1f9e3e268c55185870bf61b048f5ce6512913c7e78f85830bf61b0430a91bf9e8e0c9a78fc99f232a16347a74231875a0f5405890f7046247ac51384c9075a28942c185fb0d8a1a6438a8a2103d2466c2af8583128a07a48ca8f930b1a0d0c8df85a284630f2c8f5823115462aac14fc587221d08c68f585831e3e1d4436287090e2a443c552883f153e07a4889919509d2466c7c982310b223e1426c860b073a191414f8d96a3d7267c4d189a523d315fc8874e6b9cd6169a738ce710b4d3bde2648ef6a3cf44fc30c91e51e6e) (ReplayFast.packedGroup 6 0x2c47b99173142e268418684cf08ae04647a18ff3147245145004ff3861a133c4d084571e860fd48c49163234609947e2c1ed206e0f24018917e93430d9c4d04f75816246248b1918122f13dce058875f004e0b0c55b8ac1136e13542c18ff09ecb01cc0ad4f559bb20c0a7a1c2b51fe6041c1844f3f86120c14796c28f047d3c6e2ea81e92315343e1868ea292eb343c4ba4f178aba246a50bc5c9086a285c7b98dbe8beb133c2e885f49cab160c4d44db7805e0aec86883031acb17a418f4ab39d4608bc7ae45f58c323cd42fa475fa3d21d7a50bc5c9086610d48bb830a92eb18946ef84570232429478e475f804e458c058875f078a0f1c018833f003e00cc2088d0f12e9278e2d78d9492eb11ec87f42fb878e00cc1e280df047e00c406e80cd05f51d7e058875f10ef45cc43b89a10baa3cfc217897493430c3419983e7079209ac06f80dd21ca3a8a4bac6a50cde133c1fa8457013a0464160818f055a05f46df4877899e4624186916301360d9c1fa809d234609940ef81ed1af2115c08c913905891d7e05885f5058617548878583135226bc26a8e550be5190615a901a8beb133c89f875f01ba17d2161c4cf15660d9c6fd860107ea0f2406f80cd01ba2684056801b1d4502ce02d8372804f02c421884c7097a05f48d980b3004e25d450b8641075a0b0c50d858113c50b0e320830d075a0b0c339866d0cee1c8c6c085fb0b022a3c2c7857d22ca3e6c117887713cd285e82883ad1bf60f0c20890fd23b216043a8874f0cea1ad48ed80a10319278e8eb8a3c92eb02c405984c706ce21c62188457236620661fa805322fd1f1678e86250b5a44d2013c0b10862131c25e802701660d9c22b811902fa464a013c0b3004e443a392c1ed0e491f0638586b90f8237ec1e1841113c51f063a88675098e10c41614725847a09aa013c0b1098e46cc1d685810b06009c4ba830d0c8217542f98a170b1e10c426384bd030646cc39f873d0e4a36042be8f9b045e0c3c18185c3056a11dc23d81512021009e2c18581016210c426391b3097a060c013817d0f8a1f0455389908f8b02c426391b30baa10c426384bd02fa3c6c1614641a13207b48e042c38316046422b910106da0ccc6db80d98a0607b429140b3816203643e28f1701660eb42638431097a060c6b283cb02fa19044d981e90afe131c21886251bbe1c4c16146418afe18943a8919522261c4c33a827d031a062c08c812508ae0d0c7c28f9301d207a47bd8641014502ce0588431098e46cc25e8183004e3c5c27d857f01b21f141d68819143625fc05081e910e20d0c1a480b308ae3cb45084819816210c426391b3097a060c0138f1709f615fc06c87c5075a20644d98a8703d202844388343069202cc22b8a631e5b12440dd812d036a310240cc431098e12f40be88189e2f02c406c87c5136e160c21884c7097a05f43a88675031637e608f87649b0702847964d6783c22552161cf9305860b126b2c619150744fc24691e5036d1f1606c80b115061f148878cdf8afe3f123e2d10f079610c426384bd02fa15fc2c187c50baa2a9c4d7848d0be6228c39f811f23892a9e2ea85f30e7e1d1c3a4866f0e121b040c5818d09d213b4191812507fa13640749156950703648ef49e3a3ba0c9a435c35d22de115c02983f4804f17d41e18033004e007c24690fe8beb03348c642c38686046422b40d98bea03641de83bf0162131c21884bd030605f48d9809b075a45cc4358a390fee0b0a435c09b10d615fc8ea486b861a21ac74c919704d20aec04e8303031a0c3c33a8df88beb03641de83bf0162131c21884bd030646cc8b991d1061a17d404d83ad232a16342c785a305523a64749806f0a921fd23f8c2b506360c0a2fac17d01361fc474c919704d2007404e83e722de115c4908a0b02323d0c2fa454f855e4522161ce991c02465206cc0b1098e17448dc8431097a05f48d983ad01b243b41618a3909f63d743129195045e377c389858f239228f47c9854f0686272c22b82af1ff50b0e876830d075a0b0c40c8ac113fa444c4318311045e077c8de8d96903343b438586b90ea21c2433a818b023e13a43b291950c160c8a3b2c47b11e10b0e2e890ed0bf610c41d682b5058608bc192454f856a0c3426384310ba217a485d85cb0786141c066854f1b6d0b0e3a786b5222615f47ae8ac909ee3dd206cc0b101b20b0c8d8910e8e4f10442d142c38162131c2e891b9086212f40be91e905862a0c88742c38baa3cc48a389e281b3036426391b305860ad4828830d08620eb48ca91130b1a08bc18188190ec90b0e8d882b5098e1744186843101360eb43f8874f0d6a3d9451a85e92176172c1e184f70a0e03347ae803521ea08bc16140d9898e46cc2ea82b5098e1744186843101361c9c2f490bb0b960f0c28380d9019a00d487a81b5237609b2393c2b5061a1c9c3b2c76520351c9e15a823d0e4e406a2a7d0f5058709ac0dac4c70862041602e805908ad02c605882c3036a0414847854f19be2aaa2a7c2c3036a02c42a781051b062a9c2eb908f1bf60f2420880dd01be2a546e283ad144a2acc3008619153a135478b89ef063e0c448598d650a56359a78bc2b50ec73c5c37dc4d50df61d8c7a68e079bfe05f47aa41058a9e0b0c0da80b1154643cc08289a303d2161c25783c9067e0d0470350f38586)))) (q (q (q (ReplayFast.packedGroup 6 0xa4c2a44729855e1774394508f8b0e15fc4de506d89aa239a82fc0ef08492a160f48a848d871b0c31d4577845e16342bb503d8b0e15fc4d14f55856a3d5487447678ece184281bc2bd1e7d409630a85e1203b0bac2fc45ab8b56129280ac12320c140460918c708a370d0c28d4835906a13a26f6cded192d3eae7d58f3e9ad70d2c6b54fcd8d8a13ec7e64ffd858a1a9432e4ffb83fe14d273ac06f1ce91c5e224871720293f6e0f0892e9e2b03dc044437986f23c526dacdb521b93f2e14a903c9f8b148402e81f09b0b36142f94fc38872172a7bacde509493dce0918fdb1fc13dbe80485209c13017470483709ed737647b4c2d106053d0e1848f6906093c6e3858e8c9c27103c1e14d2189fe34826dbc1231fc1363e2f38ffc9b170a541074d83855e37aa43bc1cd10ed186e30d86c706a134861c390c69a2334442c485811345344653b858313191d5e0a48756958710b46c54abf803a00cc1b84aa78b9e3f2a542c5fb0d5a0afc2d68f1c950710b47e14991950616042c1899095072a142c489b0946328c42ab8559125528c65288563128d285e15785d9059527ee14e832093cb25d418149e3860a0c1c04c89749343025c04c830692eb0aec15e803490ef0a1411f48718e9e37946c5486b86660f0a41cc5cf0576140c2e5482589fa163c7b78f9a903320642c08583133120664de858915211f3682f860e8f83078415f47638a0613fc82047259b6207c22fac1270315174e0f08c968a9b1ae4193451d84960b1228ac333078d0c067298d8f0e7e16c483e42fb8b5a41b2161c0b10a3a458c2fa851d0586009c058854d05f611e41e3834115962a442c286251bbe19045028301192d0bee2a6851d05860f1420882fb078e0ccc19f802701621c94013851d078a10441e38333067e02c428a8ab50ba629fa28ac51d078a10441e38333067e009c05883ad003e00cc4ba85151432161451b451589aa0c340fb85151a421d8a28ac4d51ca642cc39f874106221c4435286f90df6128c15682b50b5e0afc4ff89e50a261452392cabf150a174e2c289748a9b14741618f6a895f153472942fb8586147417d42c3804e02c428e84af099e0b0c18691890ba61c9451f91731342115c08c8f43228a2812392c0b10a3a21dc1614629861e18a2161c2c3004e02c428e84af0e4a2aec56389bd159613542c38ff08e4b1c942ea910f0be61d1c38487c10b0e20844d547c190422ad2392c5d50e491d8e2ea8ab5146e1d8c26a82b50be627fc688873c8ec717543b18ab48e4b26c455f85871e390b0e28e80b1099e0d9c1fa916305860c348c491a30ba63dd422b82651e863f122e9d1630136285c11e8d788a3b02c4263851d0c3210c425e8183150514764f18027016214742638431097a05f48d985d30e4a1f045658a91158e16143a886750316047c47a84911f0a107453747c1898e10c425e87c104821f3451b919d14311f360be85d5228e209455347c1950a467455f47258162009c26391b3086212f40be851d0ba63c543928a911b0626f2392c0b1004e10c426384bd02fa14748d985d31e2a443a2e9c4c701362064199836306da0f0c8b88035019a43d42e9830d0e49174e40c836322e20ccc04d836d006a140c21885d10576172c2e983430f822a4456389bd107229ba3e0c7c10f9a28644be8a0f107310741f247cda28e1f323e0ca31150a26c42c487c0903310c4263845722fe06d4293451d804e02c421884c7097a21ac8b883bd077e0f2c8d9809b103220e4438836907ce00d415d89fb0686131c21884bd02fa174428e8db715862b2c4de8a050b0e384a28ecac3159626f45378acd0b0e07a428e4ac39ff61f362ea910f0be61cfc3a4866f0d820634193824f0f9a2a9a4fdc183061a3a6488d826890e302c42638870907310c4263886b22e20ef41df809b14622b1c55f8a610baa15742f7873f0d4a27ec22b8119107127ee2ea85ef0e7e1c441de83bf0862174404d834306d20f9c01a82bb1e362b0c6db8f3113f53c6e27c901d0a32161c0ef8f73136120e60c18f1b058a0c3474c911b1071206621884c706ce206422b4ffb946e25f4507858720493c6e5638abf1e3626c27b9c30d223609aa681ccf51567340c3058cfe93c711e405844afa2c6174426784af079200cc018801f067e124c87f44af8c2a3cd42574027816211e4013490383d20794481475f823e451221ac2870b41009e058802722c610d42fac4cb091a17d41e380330062007c19f90fe886b009c21a83c51ee60c341e3803101ba037c3af83ad1d4608bc7fd911321da45a45458ac1156613544f14ffb804e10d41e284111ee603741e3803101be0c34751818706660d0419f801f006602c429282590b4a17fc8bd4f73804e10d417d4e3993ee0c445164e1383d2218a6dbc5e90a0e172a21ac0b1099e1d7c0138f730afe10d48b98a171342115c1fa8119013a0f5221ac3ad232a444c2c6822f1b6e10cc21a83c901be033406e8ea30c020aac2d24db7875a444c11791950b1a15fc36287230c4a1c4c8b185d1013638e4709834306d20ccc7c983c903d2037c06e8f4f23b636dc81b4e13899e026c22b83f500a6384c05680cb230603d418f85a50c02378271cc3ad222608bc8ca858d0afe18943898e3906863e4c7f9c1e903ca242271cc4cf08ae3d0c30083f51c7216927b9c0270ebe) (ReplayFast.packedGroup 6 0x15542a984830f414a5e068801900564a5c3d6529f90de4a762aa87b8a4db00b400c882b06ee0ecc7eb8858982700b400c8cc924da0eaa5d0c86f01a6033c04d802d0032025c5d08eb709ca13247eb882b06ee21141a68c049743025c5d0809b1826216494dc43709854a663d880d1003200ac94bc21117a6087494ac1f717854a4e71185a6a523157c0f284ae970b133c1b38b851eb14a3e2c0870a85f7157c17d528d861a4a2411e89e4a51705e476a5289806a06144f14c9986da3262943c26b01ea02ba942c50303da3d62941c2b3023a0b025accae716b22d72940c5d1024e22b293fc6031d6e025c0704b5987322d626b3c2ef16a126be1f38cbe9207240c6b389aea4fb16c415f527b824e2382741ce83245d49e636686c6a4ef066c09f4fcf89f23f3a93ac0ed243149ce0e6923aa4e317342e8812714a949be16184ba9f7715fc7dd52178b9e174471b51f1824e2aa2873cd170b3d3fee2ef8ffa86030c0487385a0a2f734ec65e82c91a950cfe19f84b307913b3e7d6823e9a5b007476742d985b2083a17dc1e505f534768bd80349a2f105c90b4bed835a47c25e4cd1717da2f2268bcd17043e086c68e4d179a2e0894696526d86ee12241b9526b85620b022fbc5f705ed49a6113821917b1461621882b5030a4612880c5d50b0e4402933c5d1098e1822932c4d5210d498e30382688d970cac1db86cb06a1332e6658c469b83092c0738dc09a9335242978d2ea1f3102487c5071807e0cac1e8907124c3039403c525f8c1a347c6a382191a7518363068227043a34aa306cd1b044234522d5c4d51b0237942d5860ca4bb1da48034ccb8312332a92dc1e503c225b27facff501c14966115807ca4af00f403b5255842a084416b81d49827304c2508c0ea4a70cb4200837ea4a300e403b524f803600c41b951c7809e471a926c1d3051a083a925c04d0265492607b81bea08f14b482386870e42159a923c00d002607ea922c5830b293d2691f84c1097a14944cac3331c2516a629583831e921652180c29504290bee18085a905f523f64ca88fca3bf0fe42124995a3be26642ac855f0ac626544c989811c7b0e1c2f384ff201a38f484c51df91fa11e424191de9c7b0d9471e854aa3bf26042ad8561132a477c4c9475b8eb6325a921c5050712152a920c5d70b1e183291fc5c5097a13041a08e129f7f3efc30851bfa37e1bd291ec40f078148ee02e91d4a2af01c488c9156a47301ac4f1810d006948de298852d1ab1438613990e0a46b2b2c2c28a908c93018432450cd879a4332919c19d027d48c604c828d01c148be200832d06f948b60ce8140a1ab131c86a522b81d601e2914c5e30fed489e0778326a44b049c7f24fef855e3fba6b6c3951ad9488e036806b2443171c2df82e4a43f16243854f259e4a0ba290ec6010b3a09b290dc54122dd33ce1fd8cf2854b09dc152435d899e0d726a6c0e71a9947de26291f6840301941004e3f80c638fa90cc39f007e01da7d7c04f1bed147628e824f849e3ebc2a6451d8e16189435c8ddf0a3a0c9a7f7c11f1fdd485e1458f949ce339c42cf521580a2021a909c09501360fca908cf4507d9483e0a682e4a2f745dc8bd520d8b923d7a905c597218d48262cc85a2a40f17042e18116a40b14041ad8520a407149c291850106e1283e506858f141d480629f85caa3ff10b422451fd8bd2152a82dc5e91af2416a8fdc5030a4547e615a8e029f8717ac7e144a589aa12928fbc4db1e6d41a68348bb0a3eb0d9c1fa484189ca11ca3acc5e71081107618789fa87bb10743ac83dc8f7f458c2d147718ee21e3c03987bea3ab026c8ea51f389ca432c8f8c1b3060947be30085a0a2e7036c06e917282df05bc17b51ed818a034415551eb85c21d5c17b51e7a2ee406621b9018a3cb3adc25f51dfa01a382484c51dba2c616828ecc05d0a413b8e8b18ee29f8b171c0e78fc4a3af06a408681509e1b00bc78651d5866600d28e8c3c70a020ccc29251c9928607fc54d51c5867e0f0270cc5811c31470e14e89528d4f1a9c15f51c185c2059c17451bd8292380c7af91b7852608428d8c2970b3546b6209838ca15b42b45d8519fa07e168a8cbc5c320ae25d25f4cb7b17d21e728c9c5eb1e85463649a8957083a24fa8c4c5e920b745dc2e54be997d22f0482d8d14a3070e5c1d18bf2a30311846d8517b8bd621028bbc2b722ed0b3e16785caa2f311a422e85caa2c7032c066859a97d3458c5f45177857200d28b9c59b0b4545be14a82109b0b17546c250a78baa429a03ac06500e945a620e84eca2c7089410c8bd0a2b32fec8abcd47043e34ea8a5c5eb08760ae42e54f9b8c263e6c55c84d51589380e2f58e02a2933d8c24e4be99a56416c5f4514780b604ca89fc14f1ec1042e084810b0b9544ee20b8415190144e615c82e0a2334464695822317d144de3fb91358f2a15643fa4ded9bda45926eac1ff1ba9446e26f814f08e54466110822b17a10eee6d38cb1077636ba886c42d1ee944060f48300a1ff032c064831ea1fb0bdc17250f785120c7a879c34d21e543d617685f89eeb3dd43a750f38696292217dc2fb0a2d43762f385cb219f1414867435d86ba0fb2703c35708ad1c4e2c38712894b1cfc39e86f91b02381c252475d8baa1d72389c1e90c4a146e3898ddf058a0afc08c85b10a36115a852c31f052e)) (q (ReplayFast.packedGroup 6 0x34406780290132343a3adc0d30e771864738459d807215ac93087210c7108b60ef826682d70e6c6b4402182d616740108689045a00842f286010e7617e23a1cc41198a0624632473b8772026404b873b05a2414a116c021019e031404a802900321e6411682eb0eda0ee409681b70f1e047c28e8c24845b17942fc86010d11008606880cf1fee00843cc879305da08b418f8311012a025c0bb8c48845b05c4176402184463fdc01080cf01a603140688ff5012a0bb40b8817704591cee06880c5003200ac15581f10d7b088c11582291a2516760b587b9045208ac11180d1018a006404c802b012e167482983b9055607c468982d11a3516760b587b901a603440678021018a3fd4177915705562dac5f042d98c7e3924917416b85b205ac2ce85de8d130ad439d45df81a6026404b9053056a46c48f783088773026404b83b88b3b0b6406880c50957026404b82ab07730ad46df422d9fa6319c0fcc189188505ae0b5909903be0b6427f91fd07720a640fc81fd0132025c25587b90ff208b434486bd06420c3c82944aba1b2167480684ff23fa17a4294809b012a022c01480190132025c2fc82eb05a20b34553844d02661dfc5bc8b5f16ea2df45bf8b711702065c13d8401065a2db21dcc019012a026401590990b4e180413481f083f31d0c43f80c5003202148aa882b0b0207e216cc3b905b247b416c875b0bbe18542558095012e17e4176817102ee2e623add1ed018a00640428e2d0936177e04a80990fce21e43dc85df03fe0abc5f0830d061e09ac16581df0eb52da604a809916d10b6616c8b6b81a221be067831e85b30b640b5887f0fce026404b830b17c2171c3e985230b06077c43142d982d6034c06882d90b3618542d042d981a213fc2f0854b21d642620b5c16b05b221ba5b4c30d04d121be3a1886f253a21e41dcc0d301a2033c01080c50132025c7fa83b916c3170c8714873812a02646158c27048630b2432cc270a2230ca16cc16b05b21d0e0628019010a126c71642d990de21fc2bf81f997de1fe418787b90132025c15a8dbf20161f4a0b5c2d902d62dac0688019013200ac04b82b51b7e07e43a1852f10ca1f1c7f18211177921965b5852f003200ac0fc816b0aaa034401582110f1e07a45de4743803200ac04c8097056a36fc0fc80d1018a21943e581e904221ec415585a9977e2ef216cc16b16d60b6429788790b52170606880d30b350b6606880d30b360344015821701362f5404c82d917b614ac43945a98a5e026c01680190132120c23c880d06ea0e4c5ef8c07181a09e4200832d0ae216a2255c5c301a2033c04c809707730c7c18542d9979a15c45ed416b81a2033c0b58d6505b21d0c1dc8139213e152c0b58bc3026e0b643a1886f10b21ee42b088171826218426a8bf885b3026c04b929b02d6170406980d1019e0084062809b012e3adc93f86070956179c16c85c70e750b66068802b0a960b642e545c18136025c26284c10b8217142a58bc3182618642fc886f0f72158440b43b98a522dac1dc84630e863f5c24f809b17220cb4200809516c200b400c8097086e0e0c66c86cf06ee1b6c8588b8e8e872dac06980cf005a0064272874308ea11f41ba8c09102d0ee60b5809b0132025c1dc8b9d17c62e2c5f284a116dd0ee61dc816b019e2da4852809b05a62fd25b4c16b16d62da45b7c0cf214a026c04b85e905a60b748fe85c5098604dc42c4b69865a100429480d1019e025c1c186d51c360c7c16382dd20622e6c2508bd687732dac1dc8b9496c711541ba43b981362e441968097170e101c250809516c214a45b483b9076a0f2c1e88b6324da2e3a5b4c407213a1b725b1c09b172202545b0802d00320f2c1e88b8f06e6123c1bb416b8a522dac04d80950116026404b8beb17de303c7db8b6916c632bc0b58b6117162e545c8827b080e0cb45c98b6d80ce03a47254b638e86034c01680cf0042026c00c809716c63adc30389e296c7026c04c8097098a13042e4830a8e87034c067847f09c905ae5f78c0f1f6e2da429480950052026404b874316de2e9c5f2827b16c61b3c7238f7b178e06245dc816b17052d8e04d8c17065a10041c147438a52026c01680190132101c3a18be304f62d8c1c1838106520e3c603847906e92d8e04b809b1746040c04c8be3012a2db436786d31c8e36ec7bd8ca5178a3aec0a987388e8714a404a80970e861b3c3328b9f171a2d8c081903a973f026404b8b9d02062f4a5c6c5290e863924203819b00ce022c04b827b17421b440748ba496d314a404d809717fe2e7c5b48b8d1742300a5b4c09b17fe02545b4802d0032300424a848b06ea30245fe83ef07a21fea600c09b17fe02545b480d3005a033c00c80971d6e13942648fd709060ddc6008c09079e1fea5d0c1031741303e2f0813697d72fac5f7c0970132414a5f5c2ef0132025c82987e70ff20c445f74be18132025c186830697a7026404b8b9d17ca2e863a18ea120752dae94b8b6b174221fa5e1c0d1019e0b4418f4ba18136303c4378ba11992304c415926d102e0d246024b6b8bc204dc04a80cf003202640158bd305d607dc5e18b6b04ce3a745da4b6b812a2dac04c8be1048e47b43c7822717d52f4e29480d10056083c5e98019252a02645f0821d216e393471d50b781322f8404a90b716d54a5e94c929f252e) (ReplayFast.packedGroup 6 0x345c572819d027a194c31e86791de62b3c12d8adb0122071c30f81eb06520874570921b15b1213e2e682ef15b9212e716880c905b173c872884b007a20b2425c0ed0b9e439442786390dd6212c595484f908a2cb2425c3fd0062006c2e785d1084a0f2c057837715da0f5c59248458b9a01dc03c81530452459a41ec023005216f42fe85bb1b5606c40d68116906f16f42dd87cb0346068408b48239cc610923f9c3cf164d1f2e0db849703791eb62fe859f0b9e174415490ab06de0aac3e58375006600c41998f01026a485c0168033079617f42cf87c70b9a0aa415388231d320fdc2cb82110f5a1fcc3dc80ed084a1ba4319925700ee20b601d8b068f5b17445738ae115a22b6429787ac9047180c1f8825b0b7a18143d447f38ba22d7459d8b0d04521f9e093892a8f9717442e7836f2156180c2de860505520a9c00c80ab07e210443f347c785520e3c3e387cb0fe62d745a98b5707360aac57148178b9e18142e8826b0ff2326a3f9c81700421f2c3e3838f0c06173c2fe85d105520a9c2cf8b5306de1f3c3f983f090370bdc7af48178f8e2d723e5c5cd0f960e8440b82f702ee2cb240bc7cb07422d423e5c7c70f962b8a406c5cd05ee2b72400c5cd1acd1fe6019801f1fa11f2e1c787c70bbe2d323e3c38f0f8e0e741cf8ae70bbe2d423e3c38f0f8e012c3e587cf16aa0e8c56f47cf80ae485a3e5cb59072e0e8c57047c78bfa167c1c786030b9e16f430285d105521f2c1b787c707e209ac85584110f9e3a7a3f9c5bd0c0a01bc20a87e781c21f3e5f682c28f970e3c5aa83a315be177c5a447c78c06173c2e8836f00ba0fc419983748f73054c0db87b385ee2c823d8c7b11a3e34ec10d8bfa8f631ec4111821d17811ec668a822917a11eb60938a508f5336fc0d583028f4f44648ac47a399ce2ebc5dd47a19f8a07ca3ccc21d04462f2a3c9c79319b6088c5d44793845208745d5478f89ca15cc0704787890e0bb235ec6150bc617e423c8171026116a65e487870d7a16a23c5c8f912411e1e5e48227045208745e747838b0a26023adc5e5203918361cc83911815177e07c817901110f8607c82ab80a20212124c1271e7a37aa010c02b0032031406880210bda09243ad824105560f843d882110bbe07c4177860c87c31d6c1f082410957006401584aa8eb71d6c06880cf07720c7c5f0475b803200ac0f8875a8dc7203437188228f0316044384249804215641f087b30492155c3d086e30f4615be1d9915c87c710bc8c743e180420f842af83e30f1e2a142bf85870f9d0f8e04a8019013200ac0fb835c87c3026443487ad012e1fcc1f083b920a61f1c187901287c300843d68019005607dc2f680d1018a025404c820f05de497c155835d861a09aa124c0290032092409a80211fae1e047eb824902320d7440d88530b020f840ef8c7087c33f5c01090990a4e213c1b1856e8493033c062824907c20f8c0de4771819e03140de435d8042026c3b8835d1096157440043e187c2092406780c508ea06f21f0c021235620b2124c3e1004209243c0c84b0abe1ea2124c3e1049211ec4298781105915be2ab880087c315bc1f04781824e1e2a2b7c56f00423f5c8d580210f4e156441b456f804217b400c802b2132077c2b781f1012a025c3c58ccb07720bba2b7c0211fae472c41e43e187c21ee462280210ade15c404d80970e161d8421b84c309a6421a3bdc09b0132025c183830b0c0e1724260458b824e37aa1f0c02110d2157c3d9424987c2008404d802900321e647eb812d0f7209243bd877106ba1e0c2ae87788493047c0108019005204b41f087b9188a031404a87810f8a309412483d30f0e162c32187331c5a2dca3c3c0190056142c28781f718c91e0608f879300411dee3c0877b07661e1a3dcc09b012a025c6258cce8f171e2c62280d301a215c42b78c7b0c4a377c16281df2132166a3ccc02107c21dfc3cc915110791e6600c802902661dfc3c9c78b188a15bc3e2478b8136025404b8c4b18c51dc6267836724251d6e010878f0abe15643e390990f9512ae0f8909887c3033c06281b684cf16047dc412fa4ba37ca010c021025e099c255885884cf04bc13383e1019e03140dc80210eb61e2c0148019012e04b408f8c608eb71e2c06780c503721d6c0148019094204b408f845f18ed1d6e04d80950052006404b8ccf025a312a133c47b04cd1b8e04d809506be0fba133c12f00420f8425582668ae7034c067809b012e4792255c45f0136025c94d426790fe218406980cf10b21394422842d09aa099c2558845013600a400c8099012e1a241838309026a1f9c18782ad024e17747df8573195112ae04a80290032026404b8cd318a6062409a8c8a84cf10b404d80950c0e36541f8882a825f00840168029003200ac0978483208104be24384790bc204dc06280d105da12ac097424784f638fa097c2ed07c20064014812f0efe1e4c37180c50106033c0de80210136025404c802b012e091c0f881f724c63ad422d8aa7055a0b343ad8b73044608ac64242478032031404180950132099c5b98771048e21ca3c9c0cf018a06f4622475b8eda1e9c7b987a88dc70e1c0104247848e091463e43e188fe0f821f1c09723ed0f863ad87930fa63324415887f0042025c1c391f7102e21641d98581014226d437183e1073a0f8a3c9c09723ee))) (q (q (ReplayFast.packedGroup 6 0x23523d4c585113d1b9e23286e68d1f1a3c88146e788b6172a346c483090a0bda342c30d0f51180e0588e7a86ef049c5134169a2ee3d7a0aec11f024e22820a1cccb18d502c60588143101a2b540bb80b115ba050e30185cf0b9a050c1778b2102ea367c3fe8ec11d7e1f3c434883d10022d0c5a683f50a2208741eb893882870ddc0a186030b9e17445908b0902ba2ccc0ba8d9f1d7e21a441e8b51169a0fd428883d714e6048c46a415d8b6e16f46e4804f084a05741724143828617441548ec9249605a45904427870a482a212c5cf1d590dde2e6817905ed05b60808e3e816310942e682ef0d0a0b4421382c705ee054c058825b02da00f458f8b1d0436385c717862f06ed1a1621385cd084a0bbc16382f702a605b401e816702e22c8c5828b0f0336040409e8dbb0c6a1f1c42c44278b9a10940bb82f6848f02441234425816205b40a185d105522c844308427106e3ae458881bb02aa2d340768424884f2c840b085d1028602c4590886104b62d140b682a9084d190e00e80ae884f2c2458881c70122054c0308241169a213c21281bd0326069c0d28b4f168e0ff413d868d2205109627384f1169e0ff4321862f0dca109c2124643969e0674328813e884b173c2e8925724320e3c1b78b4886ef1f1c03d40b181622bcc434817715d902c61bb80ed0f8e05b401e842500ee18c431e82411cce3bcc1e583cf0d0a0aa421287c704820ddc076816d007a01dc318863d1de6399c32183cb0ba205dc3f980b116491a162e88b49169602c619980b08c8717342e882f7026220dc0c48b2122662c5a212c2a90b9a054c17b85d10f7204c441b81551642068c58843778f8e17342e882a910960bdc1bb8131106d0dde5798b5103121f9c5908b1703421f2a0b6c7c7102e03b437387ad04b21fe42e78fc70f660a9c321886902a621140b68af7243218e4375842507ee0ff41fd8aff1ce63e520b6c6430bfa167c37387ad0b9e01740fb81cb15e2205c30185d104b21fe41bb83f1004a21a40a980ed1f8e1ecc15482a708222c04757816d1f32088c57581930d0a2bd2422c5cf0ba20f2c422805d06ed21161e5815301da2bdc1e6921915f618bc422887188220f0a422c6cd160641441ff8edd15f1190e40b86e70f5a09643fc85cf1f8e1ecc0a185d105520a9c12088710c860f5c41e90df1616062458c8b552212125c3f3483d8b9a2112321c0ed0b9a1744733873302a6190c17b8f89107921c607685cf0b9a174402e83770796399c39981530c860bdc8a3883d906e1bac0aa842516220fdc75748178dce1eb412c87f90b9e17441208871107a205c02e838f06ee0f2c57e80e51ccd20f63e386e715fa21c412080e5107a399a438c5cd02a60bdc5a6483d8dce20f457e48698b9a0bdc579483d87961b9c3d682590ff220f45ad83d116a5211617b8b48907b1744058ce1301611eb659d86e715de00e43e380e50f9e054c03b86390dd6090473383cb0f66173c2e882a9079e0f5c59c8b3506661eb41bb8b3700b60fec58384290312139c8848b148f9f17348b347ad874a1eb2373c26110e221a4373838f073e1f3c59a46e790d201bc438883d04c2096c5988091012a1ecc03081430ba20a9c4308b0700762a1400e80ab00ae2cd437384151a2e486c59f8f0f167a2cbc422819307fa09e470a46e796622d0482883ff16720cac3734a8584c20aa40578b3f10d201bc438883d04c202543d981430bfa2a142cf83fd1a2e2cf2434c871107a098403881430ba20aa459b8399167e2b3c1d588690fcf173c2e8927121ae157c3f34acf87320fec1308057197e2a162e883cb084a04d43748b070c6600ec42246e7879a214c2b886e70db60eda4dac2c3083121c61308b3a907b09840768b3a8f670a9c3d980e51636397c57647b38f8e20f44388b1b164a09643fc85cf0b9a1744120805d06ee0f2c57687b31ccd21ce02d813490e3098458d483d854e090441e4869960e2186029813490a70f348ef483d807e173458d8b291cbe0e7c5768ef30c7e18cc03b87b382a61eca416c28104463a6a0b6c5cf0c0a0aa474c8e9f012a3f220a1c5cd0286425c0a18b2102da1744098461f82a604c20a1c023005200bc2db85bd0b9a16ec15482a702860bdc41b882d107a045c588861f01c206ac1718b47041e4a041648b428c3f20b430f85cd02860bdc2e790e516662d34076803100361744429837516923ecc5a8483d8b9a050c17b8b210346050c15481b6905b187c2e6814305ee20dc154815516223ae459041438b9e43942de85bb107a050c08b81a11636187c01e882c90b301ec1148b2c905b00bc41e85bd0b76050c08b81ab0b6e173430f8071034205ec17782e9058e06b40c9815301fe180c2fe85d1109e13d442c9149071e20b403b8e1f1625216690d859e905b20f42de85bb0286045c30f81a1035a0aa41c7882c907b051c2dd802300523a642db85fd055220f4753859e90a7187c01e83f700e200c400d85cf0bfa17441c7885300ee18e4375842507960ddc1d54853882a167a427c0ed10972ca40bb8b4c906f173417b8b088cf3049c445461f8552006c425861f00361214042461f95c617442e7861f003600c41ba8ad50552212c0b688368c3f2b54154801b1096213c0a28ad300c60b1c2e790e515ae054c07f8023005200bc2fe824115be0124573859f0a22) (ReplayFast.packedGroup 6 0x1a7a075c0eb0fe730940248b5e84872a14121427b913e30c2121c24310c230fa121cc2101b609ec10782c702e62d7c61281a1034e06947bf8c3b1862090c916427b819200744258b5f184a1fcc0e58c27007a074c615809115a2064c61281a5186209ec61e8c39074603b41fe86488487194c32d8e470dae2bcc0e181cb03a6309c61591030482090c6f18c2c95e7084490d8529186a30f4203839b07012b4606480db15a2308457a8af315ee083c00e816382c638b257bcad115ad2bd65688c210192036c0a98af516be38b400e89fb041d2bd65688c2101b630bc56982d521d52b4606d8af5058e05cc5af8af310c201cc61f8c2515a606840d381cb1f4e3dfc61d921b0a5230d4916840715a12bd606480db041e00740e58af502a638b45698b5e95eb05cc579484b909638b2579cc3d16be064c06d8ae915e608a461d8c27185e43ac16a82d1059a0b1c16b8c21186230940d08c231efe38cc3298665207605fc3058c37093e40d461f4af3834e3092569cc27045230f2568c65b0dae0e02542c1a3184921962338c3490c330940d28c31034e1f9e3058c3a801b003461583830a523ed239ad24d012230aa398c2c7041d1a3e037802101c23e0c1498289185630a4616809103922bcc075904f0e620e8c61c45658502088c1fb8413081a30ec61c8c37074603b43f3862c848f2bb46164071858e01c403383fb01da091c31786330d9a38bc34781671842081c61482d11f6a30c42b28c2a840f0e6c111852f040d091e1cc80ed02a6496403e9257185a088c6138c290396383c16a824718411a3e1fd8b5f0a5239fa123c0ed050e0e5c010806d02a60fec16382d105ae0b341088c310a52066c77e8c33048e309c92b862f0d9a194439a80110279091e0cd8ae915b201740f880ff04b2091c615456583362b6a0b9cc25009301246178173186a30f46d08c270aca30e20b9c0f7185e05cc1d38088810330a461e80f7010230fc3478c2d15a237240448e2d184e0e3c028821d10ca411a040cc29010230b4347cc3d0442012661e80f702ea02247608c39074e309c0248c34810330a404082c700d230f4010828b01ee378c1208c3915a630d420a88611f322b747578c2b1862068461081c90d1d02060348c3d00420a2c0408c211bc6090461c8ad3186a10544308f9915ba30ac61881a103920b24347c68f184501260248a8495bf0e3c1d0838d066230ca430c41501ee01a404c900f052230c40708eaf04fe06846108c2305921d4c32c8e1b10c2071456f820295e70084297852d186a3a1c61f486190c2309a578cc3f0c16205a104c19b00c60b2434186d11b221a0400782088d07002400586828caf09bc1438289185230c40e482c90412195c3a94aef98420b746184aed81f63092575c151184108d6138824304690a8e0ce81991842308c6128c7305462d7a573c6cd113e36246bb8c350a522b961c08ae3873630f2570cc2f0e5e309a56fc21d18792b7603480f901c12b6e048827b0da12b666dc8f7c95af30bc16a8c2091430e446198051071e212c04346a18a5e30f2151cacf185a03bc112803d00f218bc36682a31852211456b42a3959e30b40778225007a01e431b86a10c5e1b34450852905462b5e61f8411245e30da151cc2d044a03bc13b8fb50546090c61548a19d0a30dc20888a1187d1c7e07b8f8d16be2b3c112803d15a9159e0d28e9c8973006c7bc404986522b3c1fd837d0a22012419486cf0d92433425c8c368acb08a41138b5f15a630b225cc6d70c721b5438f8acf15aa2d7c2b28ad3082230b425c856695ab03b403c44b98a5630fc2978c29052a01b436b86391c9200841fd806701de3bfc25c8b5f01ee03840c981a50da209d46184ad39b3e30cc0ba8dc9184e159403480211a2e0ca456783fb06fa1b3c36490cd058630da2b2cd9f18660ca40ba8acf187e0a942958f71185a1b546e4871f10ca15942f682f7185d2b460b98c2e885303bc2144acf87320e445af8a859b3e30ca25cc529012630dc0488c2b054a30fc14884b893f70b5461748a1873210241c0433f881e0cfa44fc2d1185d21a604890b890c336846174859844230f2427c2a51879212e0bc8c2e908b03bc140821f073243e241bcc250fe7069c61d4731816e14b41108e3b0d0e1cc441b85710fe630da41bced7105b10242058c35102f117c61d41fb8a5a08840fd880d8122023c400cc2b05fe308a0fdc27300ca07ec34d81c3039209047968c2a8d3f14b434f882c8fe708843f947fd9f1a30923f9cc39054a30d46e287fd0fe630c23fec19f032e30ec25b8c228fe730e41528c350fe6308c0ca81990ff330842388c3a8fe714b405f84b718760bfc6158e3b0d0e1bac3f3c4d908511a7e000800b1c3918b604983f91d350dfe0af8c2e854b1a7c1bf862d05490dfe1bf862d8456089c5af8569985e309c6d08c2486ff1a7c295839704ee03bc1fd8067054618b41bf86d51c921c7c38086e90ace15a477c924508523ef43a787610d6a1f24368831509b237fa316c27701de1a7c151852b072e0fec033800d07021b54724871f0e021ba43688569248a10a418a84d90c591a7e295839707f61a7c72483808f9f059c617415f984a3af40af810d1846065c61890ff1f1d058e0b18c2e8f9714c4194840907051f1e4fd8f6d0f811ee630785d51f351ece45187ad8b12)) (q (ReplayFast.packedGroup 6 0x9ea05ac4e70845003601780b5185200341498731001a0194610819d0186308c05d80ff0f9636440488112801b30c405c8c3501fe01946108163245a196c36b8655016a30a40ce806301761f2c6c88adb0019058e05a8c29058e019405c84d30186308c08a802f2106084a05acc25017230d40b18c3f0a62019461080c3184602ec0bf8091016a30ac10482ff186105fe3e5817f185a0194610819d017603fc0408eb11c49058e0bf8c2d00ca30840ce80bb01fe02043e581631c4a0b9e0a9828f9d3a30920b1c0c3184600c40498163186d05fe3f980eb00ca30840ce80b9186a02ec10f810f8d42043a0b1c411030a0f22087cf11248e0e0a061c0c302c630fc011802901020a2c3e5840302c630fc0328c21032a023c05c8c3500c602ec1fb84110c9e30dc61c86d7065a22841be40c380ca30840618c2902fe0b2461882c7185a043c326417f985a043c05c8c35004600a4040840b185a03ac173410f81d6058c61f80c3185201946108195017230d405d80ff0062037c14b8291186230ac164810f02fe0b9a0b1c0c3185201946108195011e02e461a80bb0a6210240b18657185a03ac2b4831916be0b241478c308caf058c05c8c35018630a4298806518420a1432b8c2a82c71f2c0328c21018630a418c82c91862058c326c081063d0c6605c864d1869058e05c8c35081201946108195011e02ec07f82c70f963642061c02f0186058c07590c31859058e0be80c302c600bc18c82e682c702e461a8065005e102461f829502c6085a326c40905cf0194610808f032a03fc05d8d90818705f405c8c3500ca008c014808105ce0a54061840b87ee0fec57140c380ca02e40be82e7052a1f2c6108195011e018c05d80c31b76102c3a942e7a40e3b7c2a285c5022d0a3e144828f185a30ac075821f10d102e605c8c2f1f163092089c2ff185502e60328c21017603fc05c83f70826103461d8c371872067404988611b2102e661c881710c200c405c838d0a5210ec0328c21017603fc574819d07fa36440478683184630a40898542817319346dd8635074e2d7c05c8c2905ce30b41d28471822230ca173c02f05ce0a1c23840b9874e2d7c3268dbb0c6a196470d838f017619a43338c2d01720b9a333c38f01762a1433380788cd3087c41b8667800a080a326c06518421934332c19d102d19360328c2101fe0502173c0651842018c05d80ff0c9a0a241428c311856066c04882e70f961b42326c02300520204201462395da3a4a238c82d187e1504108440b805e1cc2201caed01c10dfe05d80ff005e364418cc2c70425058e15c86b6828f2d7c088ceff1879043e33586b30d22199c34081c90592440c101829d0631019605d80ff00620434611808f028e188c0878c3f05160a546168c2901d601940888c3508e230ec5798c372076100c7144111828e043c61f8295185204441488c2b039202ec00d80cb051630b40b186a10409058e10f816316bd04460a3810f187e0a546148065021a308c1458c2d01d6188c06f808f017603fc018867f0d0219940bf86d0821f051c0888c2d021a0a24142810f06150446088810f005e2ba42058c2906fe30d42a1814d04250dfe2058c2901d619345af8669185e0434611810f022202ec01782d506fe084a334c22b187919360a380cb0036058a205c85901d6118c61d840b0c9915a60758531214215a2326c62300ca0434611808f01761b44724864d1c36119c61a853120b24112311c10d18460664141453d959e43e45af41478102051c618814d063d08861108c3c8507118c61d4147821a308c07f814715fa19a4141841708222bfc61d428395fa19a40a387cb021a308c1878283185204440878029005e2ba458085290a7a30d461e82210c46065c05d80ff006221a40bfc17f0802127c1e48c36844302041108223185a2b745af4b018b36051a57fd03b186d12f61e483c3099212f257ec7cb021a308c0cb82831852019404780bb018627ec61d8afd07f611c461a4afd821a308c0cb808f01760a0c61480650f96030c014802301020fdc571c7fd01c127ee1fe8c38828f051c3e5c8611871188e3118c2a828f30fc0868c23032e0a0c6148065011e02ec4fd86d11c92051c2338c350f963e94619838f242a2b8c5af49fb821e043420584091876372c61a4623a09208fa141c9fb0505150e29d85430b950dfe5748af5187e1024294808f187a0e6c1bf862295ef00bc1084283805e083a05dc0bb04de00bc10780bb15ee30fc141827a95f705046de922e91430e644508b5e95f33c0c6104af7805209bc01180bb0062006c0178ae912ea10ec1088af58a72480205ed0491bb20c2a05dc26f004600a40178081185209cc13c8c2d185602ec74c823e817730a41408c3f082230dc20a8c35065a105c61d8279185609cc616827f186202f405d826f01fe00bc11f825905fe309c61181c52076199c310803d0fe52bce2088fa282bf067c0af82d31861159629682810446081434386eb0ac92b462b88c2a906f087c915472d82a606fa34fc72d185d02063f980811872090e1d18c3c810330e404083fd106d064e22f8c348103309461c88610d3e090c6148193010206840d28b5f184630c4047827f1d362a161118c3c90c303b43f9469f8fe614a41218c290326037406d8c3d0d3e166c61f484b87223b7234fc2230502) (ReplayFast.packedGroup 6 0x57c00480071842066c02487fd05320b1c0038c21009205cc5af839f01fa0444328813d02a6051c31c86eb0852139c0dd414782e6051a088c17316be18bc088415f800e30840cd804901c605cc5af80610db218bc0b180c302be11c461641638ffa01220afc0071842066c0b98b5f0092038c06380c5001a2ba40618c2d185e0b3416b80eb184e00f411282430c9103ae0e58ad881872bb40244081800e07f42f582b505d1001e0248aed10ca001c31780eb18521a8423180c31875001e0068081000e1f3c0a84007985a03ac61482c7050609cc0b98b5f043e01242038c251f1a2b3c05c8669000e3bb4343410f8092038c08740eb801a0dfa061c4070d9a01240b98b5f07020e643fe404982c630d407580490826057c61d4049842e30c407581eb02c630d4037817316be01240618c29043e02040bf8c21032a06746118c3b012e36a41048c3e842f03ac0b18217186903ae11c8c2b0132058c61a806f010203ac7c180e118620a4457840eb8092030c614827301d605cc5af806103d6058c61a840d186e024c10f869b0482037c11c8c2b15d2116c2328ece847330e40f58163186a01240618c2904e605cc5af821f01d6018404881c910d23ea436885290d2218cc01f8c33066209fc7a2903f186e30fc2b8823884ff05cc5af8049018630a410f8c390c6600fc6198163074a30d201fc03f073e2b5210bc19b033e1fe2104c68f187907ae0f589fb187507ae0b1819282ff058c432413b858e0034040815302762baa0b1cc390092030c614827302e62d7c10f80eb07320fec350861c8187030c14a91dd0091030e0618c3882bf057c61740c380da012414c817316be020461e802104560e8c07081eb02c630d41528c3f02fe105c2088217187630dc16380c315ae2bec91780030dae18e405c41eb987a012414c81eb186a15042d141eb8a520fdc0b98b5f074601240758081054a30fc2088c371d0a392436b86e90c7210a492c84e70e5a3092024cc2d009230f20afc15f033a30820ccc28520b902ee9268e0f04d502e61cc8ad480e3086c0e2803d15aa07ac33d8636809305cc5af802100e214a41518199185202e47d887cb184e00f405d8c350a560e6c61f8079082218bc0248c3681770a1c05d419980e20084040852d0a5e30fc61a828b1ce901c60b98b5f033201b461482230f5e0664104807101020a3a038c5e900de01b45b0806b05ca30d40b98b5f00e230e2104c1990412035c326420982e62d7c0368c29044601bc61a87cb186209fc167820787f630e20ccc02102e62d7c006808115d2081c0cc8223045230a46138c2f1d26383c0e582d70e5e0fdc16687cb15b230cc1048c3505ce3bf2104cc31187e104c3f34199840e30fc010808105f20824614854903323a7c0708c2b0f960a240488e3b18621a0422f882d1f3a30ea104c2f9040e00840408e93071630d476f8c3902e62d7c1cd8021001a2ba44308319184e383c0e585e915b230cc104803f0dae18e456a42f980420be461480b9050e3ec461387cb063202ec61a437f8d3e309219cc1d504210c660b98b5f073600f41fb8f0485f3081c61f817316be020414081991d3e30ac3e58e3b1c5e18bc17c8c3508120b3a17cc17316be2b7c0b98b5f00f200fc6198331074a0e320ccc28102e62d7c1fb87cb059e30d4209840d187230ec61b83a30c5a15940cc819f0392308c0898c30859f0e6c30e4207804205cc5af8081051630e4070886107ee10542088417186a30dc61d8e8501261b547248e1b040e0a8c784803d184e3ec46148f9d1c7630c461582f905fe0bf46e742a382e62d7c111822918523ec461342078102008461c817316be104461b8415186a3a1436b86390daa386c7248093082e30ec1fb83a310c20a2c1038c290a7e0a8c1738076854705cc5af800d15d2000c01f803d1866309c70781cb15b20b1c16d8af8840f05cc5af80811f3a081c85a8c30851b0144716427b86620ce46198c37073a214a104c3fb07223a420bfc299187e104461b841718762284196809300ce21841fb81cb03a6309c61582711c56030c1514163985a03ac20a840d187e30dc10881cb03a6309c61582270d39030e0ce819f15dd02ee574845b24aa30ba05cc0810c4501960b3815108ba11a416740498d9a48ba006c031017230d40618c23001a0fdc2038401187630dc25b83c8801b008c0148081001a30ec03280bb187e105c07087fd184a02e461a816318522b3c0148023017630fc0068c3b1a2e30b40bf804916be1a84870417f817630fc0b18c29001a30ec0118029184a012468b8b5f043e30b205dcc25041201940068c3b004605fc6168c3902c630a405d80b9186a14c401480491f2a2b3c5af840f1d1e3e9410d8c370daa309c380825915a21652104cc39017230d40b18c290f9602ec61280490a7905fe05c8c3502c630a4612804916be211461c406582c630a405c8c3500ca308405d87cb02fe30fc298820918620a24616884f187105fe0b18c2900ca308405d80ff052e0a446188c2b03360b247524163984a01245af817f0a520194610806302c60a1c61680eb01760a346158091052630c40cd86d11c9202e45728c3482ff058c1438c2d01d6019461082931862066c1468c2b01220dfa0b1cc39017230d40328c2101fe00bc0b98b5f07322bdc29483810da636ec10782c7205e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25223fcc5d70ab217ba397c0e90e5d1fce04e818c8fcf1bbc38288208f9f1d1c38488208f5f1ebc29041358062007c09a47cb8f96157c2b18a0a8f973c5c49047af9e7607bc293479981b23dba3c9c5ed05dd1cde06891770e6d1d8e6e988728e6f17ac71881688e6b047c09388d88e6310146c8469f823e1a7a397c3cf07f21d32396c6ef1fc11c7e0ad807312a51c5e7a985f48e03047c93d42f188f60bc2372c30f05c51b6624390f48dab171c14946d1953215fc54e46b7a08648541fa46b39446163c51246a1a356284a34fc12711711a768d589c28d2b06ec635469188f60bda347d24f08ad1a2e17b829287b70f6c0c8412ba3562a8a094c129025600d2341c9a11bc1095e2ed82568c1b0e5c30643e38ba20f8a340c22524d119fe1ff905e8cf7087c7cf466b88024202334c3fb1095199e12e8df48ccb133c703465b81ca494232cc03924c1195e2f392428c9f01b4918464d898e3ce2324c0691f5d18de1c890ae8c5b103c8f946238b0a36d230ec5eb2235165628087628ad315744ac456581ba06f229fc0f3197d14f602c8df68a37015c19983e706e5146625b8dae85230a447904471a0f6355a234c9490abe2a8a232c2111f6247ea14ac5e12256415484c829521d5000e130800288533ed418141dd8416077220ac23d0611102e27f8f58881313e47fd413d8ba204f2201c619099a13d21bfc58d214d0d061b3900c867342242d14319824e112a17cc75502a10b9e2bf858712f9095e27e858f0a690286050869504ad0b5e1af852085a3439c2d3421788aa085a167c05b16c50b2e1ff914c85931154098429385c60b941498338854b06ac18f42a39be20b2a147c1e505071b142fd87150d5a0a0a145c58703d21c443528283a4fa145a13fc06300c2056213dc4310a3509c63c382ee84130e74104424787520dba121cd8722e908e62e382b9056e3dba11ac0c10a123774819422186be149a102c5510bae1cda0fdc1fb040a24e210bc05b22da0dd2104c3d70a22290a103c02f00662afc3878374840b24dc0fd8347125d080602d8ed883f73bec49b41eb80ae3b620e2c3f509920f241f741c3869a1c5a0c9cea923620c0a057c0f300a602ba0bfc4d51069031e0f280c7058905ce027808682c70d041e3415f899e3c9a0a3c6191b1904f630c880a827715fc7e641138226350c692821b183d044e3cc8bdb04523462088c79319c62eec10d8cec821f0da485440eb8bfe0fd2063cfe90a31030e23382e4818300c486440b98342492203ec06d01d501e62c4907680eb36cc2e94049861e361201fcfed2131003e2ff83ec801b171c2df82e080170ff40cf86d880130a5c7cb400782a604c48344005820e061a001c3ef1b8a13241fa4001984a000402480fb185a09d46188271185609dc61f8273185203040b98b5f00062b9c3174003809203ec6168003186a000413a8c3104e630a438f8ae08007000413a8c3104e230ac13b8c3f04e630a444f8d88800301240008207186a30947c683fd102d000600080051852000c44f817316be38445694003800a30a4000800302a630bc16882ec8007000c007862f0d16001c6108195184600040028c29018630b417f8c2b15c2071c11a400380020014614880d000e308402480e302e62d7c0308e35000600f471f8c27058e04f2002c17316be001461381c50092038c0008009001618bc7178203001a1a2c0618c2d046a30ac10280071842203417f8201032a308a006c005184e0714004800b0c5e38bc10180010092038c0b98b5f00c204ec40686d880170014613817316be00f4004804901c601e461282431f1900160048049018e05cc5af800d184a3e3403a862f007e30cc00286871c361b5c0058091012630ac9398c36801705cc5af8049000e30846128f8d01c640e461d845f186a0e6476680b8800b0024024817316be002c6128f8d00ea18bc01f8c3300ba001437280fb185a00040718205040614a409d810f187a30d40fd827b074a40fc61f400582e62d7c01f8c330092031c062800d0386001401a80b9066230d203ac00102e62d7c0038c210016002402480e300c238bc40686d90276065470b88008017030c61680090002001c610804902e62d7c406800b032a06746118c3b184a3e34007862f1c5e01d461a8845187e40ac1638e17022501d600386651841003e0248007184230947c6819d1876038c0b98b5f00fa2b3c0c9400b818630b40038c2102e601d45af40098092033406580c5044100060248247000205cc5af8009044a087c0888c27039630a2004c04901c605cc5af8061000e3084618819b00121b443408655001630a41648147001e40ba005c00102e62d7c005803d184e04f60e580490103032c107400b8002001c6108c31033605cc5af80610092038c00486d90c5e032c6128f8d21d604f46134009800230c40038c210092032c063800d0122024c0058c2b186e002461381cd247630cc08880810c5e38bc0a390eb1851051e164820282230124065817316be087c1078c28810301240b98b5f007e1ff2004c001000e3084618817316be08940048c2905921e42004c735000330c402480811852057c0888c330ffa00340488c2b03a6024c61b8049018e48ec613800900020b1c0038c21018630b409e862f0ca240ba09ec17316be089402480e3048601e2088c049048e) (ReplayFast.packedGroup 6 0x14ec2c685ed08f60bdc16f453b83f611ec7a087490d8207ec23a853b1dbe117c2f682f70f9606ec55983228a7717b417b85e90a76134c3ae84630dc914ee0fd8475161e10bc2f4853b08e60b740dd8d028a77174429d86e683f707ec269837f0f9617548dd85a288d31df42d141fb856a151c2c681fb0bda20f42a09149086e3d0439e8d810e7e1c2c8d584690da215fc9328a92907b151c2c681fb0bd217b48e7804905d1151e0fd85e90bda12740a485471622151422d8ad1056a150a2a3c1fb0bda12740a487cb0bd23d043a486c10a8e3c920fdcf510b1a07ec26990a683f712042f682f71ea216342f48b130a8207ec2398049241907ee7a884810bda0bdc58985990b2e1864010814f08ba0b6c07081fb0b4e03ec20141fb86de2c340fd883d15e92c4e2c682df8bd2361418782df05c2119c5b04b118b8a14ec2394b0f8bd215242a380c2961b157c2b188cb09a2293a585c41f0b02290a584c14d02592c1e2ff85a0960b22fc2ae88b69607171423691fc870b165c1c28548960316240504aff841647f257ec5d51e8239a43a3822b1bcd2a868d58aa095f710e456c4af99e62282a57bc2691b6224da0d8c2b5036206b405e82e895e7454c1744205855e0812578c9850b06299a577c55914c92bb60658d9a95d72bac57683cf079a3152576cd4f07ae3162575cc5b1aba0f446a84ae983d223ea573c7e905c92b96264844f886e49ba00bc017089d2b4e00b8ad2913f005c44f49fb802e27ea21ec01708792b3e00b8ace9073005c41c453d802e14f2094c01702511ebe00b87ae8e6f005c39b4859802e21623ccc0170f310b4600b82d08473005c11c4207802e081a571c017219d2b6600b90dc93cb005c56c49e3802e48ea004c017001105a600b816892eb005c9464931802e4622430c0172511205600b8f3a8f1f005c3c7480f802e31b2404c01713c9201600b8d168fef005c8ea47f5802e479a3f4c01722ed1f6e00b89748fab005c4f1470f802e1c3a3dac01721a11e7600b90088f2b005c74f4793802e3e523c4c0171f051e0e00b8f988efb005c74c46df802e3c3a35dc0171b511a0600b8daa81c3005c0704035802e00d2314c0171af1175e00b8d7c8a63161c2984535869a230a298c1e911b1126e2c38782883f16142bf8a46869f1cfc121c6a5244904ce2c3857f1311035e8d58a6e81ab157c2a8893080d729548798a6880d30ca41a74025883e389a011c4c70dbd005e0358025002e035406b8e9d00d2008c7ef82f708f2407a011c025002e008c7c4806d88f20bda034c06d00d2044206bc06b00da01a43d18025192101be1fd837c80d72dec3ce806b09061ed2035c0170bda0bdc012c485002e01bc1758b7b22ea1e7406b8b7b03ca20140ef802500da01ac03486810a4642642e385bf10120ba42ac85d70c51035e00b806f05d645d45bd879d01ae20242ac87f90bae1cfc3a286a50e3a0afc2d882ad048614cc09985348487163c407413396f62024036853104860c3c3ab40d796f617a482b880522e2157c8cd406f96f6035c0378487102902de05b807681af005c24d82ee80df1e4c00bc01701ae01bc35d877c80df121403740d780de035c2428441203d035e06b806f002e12148a88788802f054c0378023002e1aec099847d20d51aee23b806f81ae45d40128b7b00de1e543ed406f80da01ac16f9223061e2dec037806d06461aec3a091fd0be6175c40447959af61d24360907f064e077c14c879481af418c06b479580da01a45f440d78906035c06a831f004a01bc0368b7b0fb60c4430a8ae30bf217846a48808804b1f543fa8795002e009484581f68f2b1fa403680690f621e523eac5290fee17b489b87e90faa01bc03688608fab01ac3f4806d15ce0c3c16f87d515ca1fda573c58d15ce361c3fb4ae78a5244d43fb4ae5a0021e52571c06d00d645ea3fbc7f70c2a1fa491485f88fd31a343f445538aa62b8c564856114d92b8e2ad855514d1154e49a895d0aa62582306c60d183635b46b94ae18b8e170c2e4854b1f963b7a306d0db0c1a305241cc5cf107231b2227c5d10216113c29e4adf8a06072c2914add879e1cca56bd1ab14412b462fe859e93f7025c898443f956e13545604425a1320dd2040c069009e072c212843f010a020406280cb1f4e27ec29d8ad1066234724fdc069009e072c212843f0102021406280cb1f4e27ec29c81f715a22b5c2f48add056a3baa56ec069009e072c212843f0102021406280cb1f4e27ec29c81f715a20d6468e4ad786b6416a4fdc04f087e02140658fa7039627ec04044b38966103c8e24ad5861a0c0a569cd7908ad2b3e7e18d1c887f0ea40e58ad103962b3a21ec43f087a00d2568c04f03ee13fc8e34acfa1862a168b785a293f7072c86c81f692b3437c4398524926f01540fb423782e20b220e4c1c904f208da46cc12718e122860c2843f022d227e04c90f090d31744770486585861932040c081010921866b192371a7521664ba8f42909f186426685a707e203d442547af8f5e036480445478b86171c2a3484b87e242fc1f64845908a2a2c2c489b6908b161c2c28998906f423c4db8583159520d6300909904be169a416c2b91d55205e224880d8686149a151c2a306451f9e3f38fe0845b0274116467d832209d46a68e410cf9202e17b8c6a900303dc32547fd8afe)) (q (ReplayFast.packedGroup 6 0x27fa2c5c58b2132077c3248003104a3d042b1873f0d4a1d52324c58b2132077c80683430baa3d04324873f0b6641f2412d07f12211a6e84c900d00ba13fc2e785e70d351efe21b8ad88eab325c4e7469b9b72203a2c5c58b0d231f2c79880031226158c4ea458b800615742af890d125624cc157857f0b151876001890d0aba244a131cfb504c514ee16b835f0a0214ea00bc35b002d099e1a382668a8f10f425d44e5856a20921bfc03306fd12c62968892886b147c567437f8062007c21a426384220a1c132401789fe0db41bf4003800611f40018475002d051649485591489046e5358583130d0126385928f0b0623f200bc11b000618642728263002e169c154804903be12c412f81451ba6423473884c501ba061c2ea85ed09020bdc74e8ccb23150516272811b0006186402481ef0b3e17b4131801701b209840108521028a44ec40a40498006186408d859f09ca098c00b85270a46374c8138e7101ba163477a81870092376a0a2c0210a4216fc40a91b1227223b40a282f6802f046c7ad861909fe005c2d3811b201a0cc486c8597004218743be42638c32173c7a885a70a8e3c7c6d38263028d151e2e78835028d139600186190236167c2728ee30b4d14f617b875489cb426470590990c32169c711900d00ba17ac27f84e50b9e008400b87f51962213a142c23f050a442a21ac02103a31e7440a85208007000c23b81d084c308448b7843483a3151c29e85ed0236000c1308021047217ac17b81d1029a1ebc34d81df0d211a6e010852723f61e72348d1cb1a22443a345c0f50f7d19267a584448a8f14f408d8003201a426401082390bda151a29ec485000514ee1f781c51d1e1c9a226c0ad1c461efa130c48505ae16fc2e2822122aa008411c85cf0d160b5c28085bf0b8a173c0a684670c92325200bc5211db6148a001c5ed00061a44001853b04c2248408d8937037648142e780210bd610bc00b814d136a14f46d88035036a01548a98142802f48140108641089a41a400b852084c311ec001c5ed0d360bdc34d853b000609822f4ce13058516ee8d5894684c3046c7ad85ed0bd617a454285c70a02140c130914909a61d7418785bb0ead2a162f6811b1eb6148455f805d06e207c4198830d2292134c3ae830f04fd17a62f685eb02363d6c2e785230b8e1404130914909a61d74853830f0b1a17a43ab469b8bda127408d853b056a1a6a51ac7e9203523b62e388ec8c83171c32049b58042149c291836d102911362e785270a4611342e385bf05250b8e2e382e2926f05cc90a8526924324842ac8563119924864438557112523b628182e922de3ec42d046418b7e07422b4c3590a410b8e7e285228007000c29d85ed0236173c010849d06ce10bc7b385eb0a4e148402c8dc7102a053434541d185ca15a41714129804248141b38f670a42140c094400388f6008408d800306b20dac3f4853b0bd6173c320851f1e821d24360883d15be47041878d8503a20c8c507483d8fd22b3a34dd1bd15be380a320c53b0042046c001835906d61fa42f681490bd6173c29182070b8a46f4130914909a61d74853830f0b1a0ba42f4c5a3050e4952130cf410e921b0408d85cf233e0e3414c80df24aa47041878d8503a20c8450741d18ac6155c19189228007046c29080210bd2205428085c70b8a149c0e8853b029217b48de81f102e2045c001914909a6432c85383ef07da16341308b068007000c8cf45e9823614842e385c50a4e074429d81490bd601542dd91c1061e1d742698f611e8a0fba2ddcfb1150915a656f91b68acb03342b2453b8bda046c27f853b0c82127229dc47b023614ec806909900ba173c1b88f5b2175151e27f85e90b9e0084553914b00fa2c0c87e453b8042403484c805d06b21fa427f85e90b9e00848a586e700fa415226ccddd2295135e727859e885317cc3a486c10e8e1c243a084e909da39a419183fd01de067c13a869b0c8a0a6e2c4862483f710f4261411b83f620f408d86290baa39a414c910484ff0ad42144159898a182208dc1fb0b760b1c41e85470a7618a413f855907be3d043a486c10e8e1c2433084e9064e2bf426c84d704560a6c150811b1b22056213fc1fb107a14ec2dd85470c5215a43d58f410e8e198413f87490d821c242ea84e91e3a13b4734832309b2135c07783130c8a162434d442988521d5a19cc70b0e321d8414c8338907b07ec372c55f0aa2443c2bf895e8c5328d42ac89208b7707ec24280d48a7714ec4aa4547912215644764545885e11ca29dc559157903562b480d50ad22bbc49744e58b2e0e2c2a2445d8afe241a20fc0c9019a1392105c88d02fe223a0fdc20b08ee07ea1bfc5d10c5224c2105c1fb090a082c26981fb070e107c1bf8ede883f082c23184d30bd217b417b82e3061e1d72105c41f041607ea106c5fd0b4d082e1c3820b0b2e26d2105c2b5070e32042f485ed00420bdc29d820d0416151c29c845d05ba0c7423980e10b7610dc567807f0756015c8a381bb030e050a22ec2b50bd23d7c22e8af50bfa18142d380b11ea9151e1c385e90042431c2e28b11227e0b747a785a30efa3d5229dc5ed05ee17a42a482e10b1a012220fc47d03f50b7e585841f14cd0b6e132893704d107ae1f681eb07e107ee0fd842f0ba217a429d858d214e134c16f854108e60b6c57a42df83f6) (ReplayFast.packedGroup 6 0x25222a7d1ab08f6268a1a2c5d9000e16bc2f787490d821cfc337854f03be0d142c583231cba0c3c14c830d04da0274055818d02fa41243ea85c706b214922c5c027055e176426080070bde37f439f86a508f6049c2c543458b5e001c013854f03be17642f7873f0d4a17b41a285d7244a39748fd909905320bbc4a4821324bd0d1601385d9000e17bc39f86a509823e442dd858508f60d122ddc027000e17642f7873f0d4a2a242b4893c868b48945514025868a00922d7c027098246ac23d8a248aa716bc224434f970a0d9c94281ef15a500fe04c809504d5009e79884c10902154c260847b0bb2001c01385ef0e7e1cf43528d81069e287450f803f24c9009e2a985bb000e13042ec847b0bde1cfc39e86a51b02132421b860f004e421a307d225007f00fc359402789a6009c25d45538bae001c2ec85ef0be21cfc2bf86a50aa517ce24084c08b773cc42dd45d788f613022ddc5d90982001c2f8858108f61a822a9d225144113060038553098222cc48b85f31391162e55189490ad3079464b4553800e13042b488a71106394c3a486c10aa6399444c4553800e13042b48e530e7e17b417a928f1156162c45885cf235622b426781990aa5162e2dd88828ad3001c2c584c10ad2175c2f9ce530e921b043a386610e7e1a941938225823e089416245d7800e23dc2c18e568b1715a426080071216259408f81e1095d15a62c580070ad2394c3a486c10e8e198426084d112220c9c08f85f28b17175c2c545f3895e0896112815a8ad31304003869d0bae15a22ddc4fb0afe079489644c1800e3cc426045999b5e0b0a260c5bb0bb217bc39f86a5098216622ddc5691e6217642f7873f0d4a16ec2ebc30d027916ee34f8fe48983174c26045999fce22122c5c0070ad317b42b1c2f50aa706ec68044c19fca047c44d44b18b0616044b444658b061c2a0d8c31d036111762df8b10886718642d240d581aa154a103c02b040d109e38783858a0215a2165c4330cc9070e2c281c284ef09dc1654363868e0f72179c28708c9081e00e8206842b1dec430420f934248e2105c9a11011066630c8f34830302ac02d83f481df0d2c1a488d281773f043df407f8252362c69040798c020992024c3630a4d001e003847700f1001e03f8007019a032c024807901920aa42d1859b00060c7c765820d220a00842f3838715c20c0c926823d0cae175c4ba9239108101fe003804900f20aa488280a500fe03f424281ba800f000c0c080df009201e400380dd063e02ec110835f05ae171c56a819904ba1c9c1f740bb81de000c0c080df00f20e141078507084d001e001804900f206040038299017617542f987490d82443c19382f2800f01e4024802108ba1ebc00d803101b2000c0c080df017608542ea80dd063e17b488285a71d96168c2b285ff0b1a105c17791b32472121471687a7000e082a22ec04900f2060400180ef0177037c2cb83850b463d3c107864301750ebe0c183af097e17245f643af83061302179c6a10b0224942ac8a3a830301241868079000617b401083af0f5e036400d85630baa084c39d845d02620bcc71681bb057a052c3be8f430f4e475c0c28007041612c4674414b857a10ec0a58181022d158e06c812922aa493472c885a875f012403c845d01de000c18683870ac60ebc2afc5bd15c10ebe2f38bed0d0a08f42eb8473035e475c18240ef8baa0ebc00185f30e7a3604357855f0ab2154407789128abf2a842af85ba8ac700843be80e10b32431c2a48507249a0b6a22ec48500f107e663381f9198d05168d58144875f18a42a8855f124503be18891650a5a285a024c0ef0baa012407780790006117437283af0c51155e0c28f3e8a77061481b40a1857a2282024d10f01421564024893d0b12241a22ec53b0442113602a844c814302840248a8c875f3cc48878339867225b42bf896e8673160c2c389fe85cf0b9c66f8a36828b40f44cf8583154503be03c8e3d01dd04a62f38ffe81df01e488780ef025217640a2855f23563fbc4cf84911145051622e890481df160c2c380ef12b6078483f4129800625b42af88f681df000c4ff855f122d02862c48581137101e61d7833900f203bc09481450aae1604050455780f224cc2ac8a6a81433e4405041298252248405083e58bb23fba1d8cf9113a90ebe19c807901aa0ebc2ab85630006257c48a893b0bb237a21d7c5570ac6000c7b38119214624520e0c61906ce169c8d181c0809317cc024873e867301e48d58a308467049c38340ef80f20352050c003121a15644eb407980f202842c580210d35028632480030b1601e405085d91e3a2be4287907e81430c3409e89d513b2274c2bf89bf0672134c26a886513a101e6324858b0c3a0d0484c81df201a0d0c03c87cb10c501e600187cb13b2259c3ec87dd137e273402485d50bf60f9403c91d301421d8435680ef07620ebc2b882330c1e0b14941831515b6049431047cb8f9626042c089888f97160c2c48a468c3b19243aa861d239a1f2a30ec00313aa157c30e475582662bc2348c70922d11926324858b00421a4434dc4ff01b2481464c91970d3505ae0b58c09180a0e746084693a3062fdc1cd8d568d23157434846498c92162c806836d240a13fc01085e7085e20e2324c0030aba192434985d91fde3cc4582469388f6162a324c96d0d26))) (q (q (ReplayFast.packedGroup 6 0x12b60bd84b112750c2e185895b21960b0a185c8090a46202425686010c0e0c2c79b4809a2be17147098809097912ce22586ef0e0a13b41ec884c895b457c290805d0fa90c2e25b84b3095a3d242cf908d04be0a4412f830a92b718642cf90270a420ccc438430b8f420c2a4acca6d0b1e29ba1d5d051075523e630a8e70843309cc10c90bc8f1723e43c581e112f51f6634487d890730794574436da07e167a1a6c95907260e845da4249869a09221adc42f06b60db441c446f8b9e3632235c46f08d636c23a5c0071a010fe61fc83cd0e952566682839b176516ee00d85ba928f3afc43b8088847f08fc0c38f3e927b31d45db8155196d24ee8be88d0927301840338bf2841333746238cf7041233f2491c3670a4d00365c2800c9243132c27a44079a66101c69c49158006361a487c98b12170a74580473786ca0d5439b879c920f3ed48db830280bf017c292490581b200d40f78426827317ac3f4813900691cde0a687f30e6e08423f9c5eb0fe523f6056801b00aa109a476c2b9138d20363a886f32022390c0ef880c8ecf3c3473047258bb61d9a0dac4310ba206d439248d58a42148c02e8ace82cb013c0b28ae691a7135452b405f80be205245ec35906d61fa2459c127155522c6093894a915b049c4d248ab83ca466a221c34b0885229e444834d1115228608f88a48fe70ae490740c181820b2a31ecfad0c791f6615a819e80d349e403447b381b603742cd47a98066450a350c5870fb1190619382771b4914d601380030a8e1a8429a8a150baa397415a864113260a7449c4535a21e14d4013854706f2001c15a86408a6b1ea42a386a1000e28dc2c0847b0a6a22fa3d4c54715ae1a868878027056a467400185470afe0de450c8641861a175472990291cba1cfc18782990cde4124136817d0fe5095609382c50a2646d20f1c1e304a918ae00185851cad14d608f9140868f235446e8347119503be07785348813155420441dd8a0e0772314c4ff0c8108160f28204897f025c04d84be8c1f1ecc31487a88be711c42f94547a13200320abc7f70a8d04e60a68292801b009c350847b0a46140c00385cf0c560c341318e530e8e198423a85eb0bda228417b8139106a003418790b32052183c08f81568c57009c00385230d4211d42f585cf0bda11ec450862b106b118c432462b914e395c315899109aa20d2453ce570c5626442c0858909aa26aa450c2f70da91a8645386a123f6228418682630bda0bdc01385eb056a0ee4172814d0f5e1272350c8a1061a47ec13180071cae1a842e7830d109e186401385eb000e0ad442d830f20e60a642d2858d1b0d229e0038e57000e22843508027114e0c3c81448a7861a09fa350c6a10b02226451248a18a4e0d0c0038e530e7e1bbc72b83191a211b562e286d4856f17fc25d42a186da0d6c150410b821625620eec2b703b9226e32085229133049c7ee914f0bdd21de07c826c90c3179c4074469832611a242dcaf32091213e30c815890833ed47b44835931e160c53f482583ae20540688210901317fc91f462b9ca6395c3a3862b13211fee8e189ac8fcb163409d41c99c2e39340e447e395162adc1d98aca8d0b1a140c347e19b623bc23efd0ed24691f7615385a48fb3078c8cc47bf8532469a31dc0c5010501ae31d806a8f5b0ecc254468f885e11dc347477b937a3eec4db47599a5a36e4284473b87ea014c05683ed019a4582393c09b018a212a387c0031cad1c1e7288e048dcb16142fd464da2c610ca19ecf450c9a0cf48d64665942247344ed423f81b608fc332469d94de29241d98a5a8d37475c7a181af06091a4e181831f0ccb0c0c0d583088c9336642d34535918a14d44654647a3ae118c86a461d9762187467b44438d8a21347dc87150885190e32185850b0e263224dc49b148616244c2463da50e099231dc63b0c7a2a92321c99f0b1229ca31ec34706962a2a31dc349069629e2314c5870f5912f6261915b097918761ca8cf8895f12bc5d8460f9176135445e460d830e3d0a0e1c42d038511b623682e48be7026c04a8aeb0ff50e261c4855e83f307e45cc45d9a0ea34322d7c5af172d175e3ac8afb00690e2e1c584188b7700c41ba41f98e86086c0fc45af99860e7c660452d8b5e2f421b9c05d06e514ae295852d0a5e356a295cd330a5634f22d7cd33073234da257c4af19f9162e12c88768ae300ec01c800082d705ac306454f98322f9c2b88c1e89631a4c2a7447188e212c48488bf68a9f2fec6b083991ab1130649f83b312a512c6837839117e112be1cf8cf68843356c69e852f1ac50d168db82e48543205451a419f9eee2b8c4984027833e009c26091ab08f627ba0cfc5f30bae009c0cf91ab13d5067e2eb8007033e395c0138583235625aa0cfc007004e0a842eb84c123561a7472987490d821d1c384873f0cde09041e587e30fca121419184e9139e13b41938275033e134c1fe84210c8e18f41a281250e9a06340be8fa1104227a2150c007004e0a8472b858123562772150c007004e0a842588e568543090400380271cae394c2c0873f0e8e1d244e089e10fc21f7c33787090d8213a4191832709da134c1fe890f033e09d4150800b0c760d14092874d031a05f486a882113bd0d16729873f0cde12bc6a68190804f130401383450bb2001c2f7873f0d4a153c2e985d7244a) (ReplayFast.packedGroup 6 0x5d405f8d331a6e03a41eb866907f60e440c48e4919a21ba405a80b8817f002c044c0e30111002e04e80091a6203ec5e880e50016117c69c80111b7618d47108d3a80172f440048d3100d2321c07d8d33200a15c431786cd0ca23b7405f8407027e052a004c00b0012313a125ce8300ed03de22f8d39002301a464380fb08ce0a32005c0e3135d00260348c8701f60024125845f08ce34e465d819d027e36ec31a865b0015002669b800900170ca45e8400980d2321c67480f7066634cc1a780e901f601a4643804100ee18e437583fb0c5e1b341be8011074e32ec0d484631a72019c046809b01c60e0420880e1001209bc0058d2e870334cc1fd80fb00d2321c02080e900ee18bc36683810a5634ea1d3c0fb19e636ec1fd8e89194a334469c8e8b12f50d3e29683299b3e33a2125c45f1a720ca4828838f081a038c1f38d37189e03a41fe834f19760aac125434f811a01a464380fb01c604040ce8e2504de27ec674432988be0ccc2068fa2851b48cc65d4089874e05d40444245a4ea39dc1fc406980d21204122424b88ce14b210fcbd101f601ec32d824a80d301a4242821e8497313c3d38e230f61087e10f813080d301a410f912880d3087c6ce8ce8808b19a402283d700d1087e23d81bb19d103ee69b8ce902a6038c10f81b701f6054c75f8ce9034632ec0a98bd102aa321c122c4750261087e73c8ce881f7091410f8cbb01f634c45e88155190e115430f424581f634c40a980e30519087e67481a302a6038c0db40fb82a6038c07d838f073e02245e840fb989e33a40a980fb043e033c74e421f99d20ffc1eb80e9043e09044118ef2843f054c7778ce881f703ec5e88d2b189e092c1eb863f0dd21ccc6a6867f0482091468a821f1a79092e69583eb17a103ee627834f009e345469d851101f6092c1d38d3281f7054c07d424b87ae0114194835104961b1a1a7c153069d111e32e815a87ff0ffc1fe8d3d100a34e21a7c0e31c590b6675f8c4e81f7038c04440f783123342071c34f088e313c69b80fb1a660fec07b80cd019603145e88ce90f2634ac16c80e287d718cc23742d9879603dc2238c4f1a6e0f3c69a83d7132a34c2125c6cd0cd103ee22f80f79a6e033406480cb1a720ff467480f70dbe03ec5e88c4f1a56092c071c3eb1a6e038c7c3846e8497092c69980c90196033469b8ce90dbe313c1e583cf20a234d2125c0c90196033469c8ce90dbe313c16c8d350b22032406580cd19d21b7c62780fb1a56092c06480cb019a34dc67486df189e03dc5e883fd07d6038c411873285b334dc67480fb1a56032406580cd0dbe313c07b8bd107d619ec16c8adc8cf7032c125c2410496091468a8f211a4d164669b80cd07960f5c4358d3088df19ec32c444781e633a21f5cd371a760e8c5e8834f81ee33a2148c3a11a75087e1488d268297118c65d4135824e047c4624071861a149c2e79099026a248c038877f084e04c429185bf0b8e17141c2814b06da0aa43408c810d3611ca0e0c11f111501c6186909901b209844918131126e0904285846f0376319463a8c6716e631e41d18070826b18241f5826c813f28f44d1809f155247c409a81c082b3412c1878dc2826b027c8f88a3d13460d3c554830d159a1604547896102b2077c0f782c50d561a9433a86b90322062c1938323013a05f414c830f04d2412c82487d51f6a0bbc2e38135224a321c16b8801043e2dda0acc09f23e228f40ac8ac513462aa418684910dea1c347f0844709d22ae421584d3099249ba248c6c10cee0c9c3df8190869f2b24566809f23e228f455489a30afe07066e18d830e2e0c3c50180e782fa412a04fc0e708ee027c2678367242229b44d1809f06ce070443c84cf069e11ec0dd82f7202e18720e0c1c1013d039e56489b9147a268c04f83cb048221d438585fb1b86473435c8677061e0c4c18a8a03064e412c15a817d159a0c940c5818d09f608bc02080e7199a16443a6409f9346090451e8875151e05645628491159216142fd8dc3239a19dc1878313062a280c82582b502fa0c94566818d045e027c889813b0e5e182c6f7449182b22a3c43d81df132617ec35689bf058a29b408f849111e526fe8d28ac49327264c547487b82b22b145478049159a21ec536415982b2268a4ddc1770375268e4dd8a3d134647c44dac51d032219c433a8f53049b377c35f82c5049a0c9a4d1c961137628f473289bb03c21ae435282c5023e11ec4794159947a18644da830f13461634186813d15520c4450182b520962b34181817d045e26fc547858102761d3c5648de50b9e2b0c0ac8ab8937f051c058820c936b26d45648a3d220a0a646cb89b98afe2b324dad105053226d42668a8f147a264c6cb49b58c32173c79a49a3861a28f421982990162051c5478719132716045664991847609a21eac11f07a9154e37985528783104481383c10a421ea24c6c1271495260609389f092f712dc91e41178b8a171c08b45d98bb225ec1cd8397176d25ee68483a3176925d67f9896f92ba07844db496da0ca369c20f4389805a0e242eb45798bf615e42f849658d4a1bbc4b249698dde1a9412a870a92cb0b042d98ef692bf0ad456a495b80064402438c11f21f60c9a31dc00722590f1e00c863a8617457c1e3915f061621c42d1480983de07b401a45718ae201da2ecc5d91775)) (q (ReplayFast.packedGroup 6 0x15cc832830d075e02a411d8d7f01c1026e1868cd90b92105421e407995ca0c3426484b7077a045404d80790c11026e18685bd01622fb482483090f1202a40814079877a2b9404d807909c61df203cc115077e2b9425b809b09920c3403c8dd1006a278c8c34079861a09b403c80ab047a00d208acae5067e0efc1de84b7013613241868f27005e006c15e821517da0c243c4877d015209b41fa81290bfa216408a87f50bd6053447680fd0a3e1f840b7808123c5045615e8bed0036216430c81bb022a20b2094c4c9211a439208ac2bd17da006c2fe8859037646143fa85eb0a3e12141004103861a09a413683f5047a278a07dd22709d903e61d68dd681a705f4187904a818b07fc00540c38b8a147c22b40b989a2232a03fc4cd0c2d01ee061807b133a02e454c807f018a17942e6882f056a0c340698a9b1082036407c830f20960c0c17488d5153a08bc08684f70a022414538858f0b02333207cc07f0c2a034c54d8a1f0bb62a742c78f470f99034e03d899d018a0ad405c8a99105e2a9c8069099066a034c4048259022a36fa061c07f0f0a031205cc0c31286031403f8a4d0ac218543ad80b911b503de0b9894681b7403484c829500ba3b42062c9eb1286031454c81e50da2218a062c0db03be031403f80e38c2a178436c40db80fe18544f5909923920c04138800a81a741e403f40c5943e2a6c4a189eb055e325c35186af1ba9030e241807e817306ec098811f18f101fe03f80b7856a01ec4ce830d153a2a7c0018e531cae1d14368871d016e2a6c2c78257122a07f418785eb04fe0bdc17040b78b9e0ad403d899d105e426427f808983da235203dc07b143d01fe0138a9e80f72a742c18a75128501de18887cc8073133429a40379fe2255a009c077025201a401d84830b9e0e3c16387f3001601fc01c801300060dfc04f852f0172030c05b8c5116ce315c70b80891c5e00d4317803700b201ec23b80010246252a061c01300ee002c24181290006027c297807f007617ac1118bf30472030a05cc0770fe601a403f801306fe20242f58dcd21d102de03b803b0026000c00582c70a160e3c05b8bdd1c2e1a1c390856a816f004c001850b071e1672044c5eb039e11b46d84013807201dc00582c700760e3c5fd80890026317405b8d44807301dc034807f0fe617ac2e78055102a1e6470587e922f20b92009c08900762fec03b812900d201fc00582c70a160e3c0e68e6f0e6e31746aa80390cb2162c838862f0c62351c6af8e2f0d9209cc101801306a20f2c1d540898112053c0a4807700761e9c03f87f304720be42b38d00811301dc03f85eb04720b9203fc07700160b1c01d80970132022c04a809b004231745fd8d451abe335c072827900fe022465e8d63032a040c39840b79d8a196203fc38f00ee04a403f800b0112119c033408981a6034403b81290b3501fe04d80211abe025462e86e3079e358203bc06900760e3c0e580770a520e1c03f82c71272022404b8099012a026c0108c5d17f635146af8d5919ae039492984010da639246dd8753197a0b746a5819715b502262e7807709fe01a40e5807f22961e74806407780d23c1c7d380d103961cdc290806903963ec42e3916f23de241a034c03b0a4e148c84c836500d201dc34687b1113605344124077807601a429185032132084c3d8848305dd01a624182210a8e01244a58963127e16044068485112d00ee01d83a90a4d00ee01d80810252458c0278068807700ec0278077102a1e640e88033039a168c7a780f91dca082a03bc04f018a01a62428e2c80cf48dc210403b875200ea023cd491a9500ee24280810d1a1fcc0188129009e120c75f8e2d019a07141e18ebf004e027c0448aeb127e07fc4f34011819e06b408b80348017002c1c7808917a2011c0048d3501f60e9469b8d3101da49d431c86eb10a5002e0448bd1001634c414880671a7201a4643808917a200ec02380111b7618d410f400b9a6e011c00584671975002e07d808917a234ec1d18069190e00ec07680770c5e19443198021008e0cc467480e3027e3a240ce8cd11a72104c8d6800b13f50226023808919d1011e0238d3319d2002469a8069190e03ec69b80b71b462f44296803b01da092a05bcce9008e068c07184e71b5a34dc0048d351a6610045e8852d19d2002469a8069190e03ec01d80ed048a01dc69886390dd6108c1e583cf0a7e313a023c0b7017232ec0048d351a66036c91780470ca61b6c335849f00ce34e42508cd119d206841c784b9030d02fe20b91b080cf33a40d380e309e206f2023c0091a6a34cc65d80b901b648bc1c7832d080202dc0348c870202019c04980fb01c6329474492771a723344697864b1a2a011c05f83b70dba18840e382ff1a4d02fe07180970d76002405f40db80d2321c08080091a6a0cb420080fb01c61b3c36986db1b760edc6528e8924ee34e46688d2f012e1aec05fc2ff200502de65d8d33001234d40348c8701f62f4401d852d245e1b4c36b8dbb0c7202dc09f40b99a6e0f2c0048d3519d20f3c1e68c4f0a7e34c205ac6c30769002667480091a6d002e06d8d3717a203b403080e3001634bc0cd920907fe1e5456d8d2680170a5c3c185a28013002469880fb016a18bc93a8bd102ea002a05ac0091a621b34328866901ee34ca005c2d9001234c40348c870016) (ReplayFast.packedGroup 6 0x1be437786a50cde200c403817d08ea293c78990d725063cac162926b236a0f4c021832b0c3507b600190291415076e12c85a683b3226403d41d3861e257a0e8c29d1f7a15320e5c30d054e26420e3c05b0a4d05562d78155195a0e7c65041c5870a24120dbc1a312d21cfa0d1c0031ca5066e8d5807a832b0bdc1a241899a16341c1ca8bba82df3d642a3414b8012166209fc4cd1e69040e116818c80f30c34272403788623d6a015c02b00f2186401b40ad94de292434e8e18805711fc081847d015a186409f814b0d3a00ac806852102d614041b6402b815a04fc30c80790056052c24084f509961c04303847d02060d0c6e98abf032a05bc53c911d0466077c156823f2132098c0c484c0832b2aac88e823303be0ab411f909904c6258c0c4c2f70f6105be1d98581109a2a5a0a5c0ad0c32167c0c4848100f200ac09f84f509961c04098858d08fa040c0b78a49029629ba0c4d1d10a2a0f020b7ccab194e0e8c5bf414b8b021c0409880ad02960b0435487230aea13dc37082f71925052e2c085b1204504fe240807905ee1d2a094d1d90a45040e23e802b015a01e430c86490a46149c280805112420dc204dc2b510b500ae26e802b01361864738900d213202b423e84751c11026e26e84df0c321df42d3402b8b9e1864015830d09de1822015c0ad08fe00640158097095607c42a388791056026c43f40ad899a173c30c860900f2100c08190990c321334186814b025204fc20780ad003e00dc1e4412980f2186420180370775040e03c8403020600241dd41038c324a4a03cc6191cd6169c27980791bc6097c8464079890201e204dc58f09fa176c2c0856f1c0a33341878e39045e414a03cc6190b3e01e484c87b31d3901e630c85a1213219343d981b6806f131426d84f4801f1c1c6cb400980f2026c300800f0012007415a8f3f0206132401b83ec814f17ac8f540098136185403c8619006e13242b98601001e029c00483af07e606f447e805503290026264809b0c3200dc00780a7003e007430a802700f218041de82c309a6146479f85c7001207cc0948aed0311029e05383f482531e3c0d98682801340340048524801f00dc04d819b001d02ee48c8311124d00de264809b0c3215cc01b836906ae01e43008431038e1f6c2fe819b0176068a01bc09b068601e430a8601006e0dec0e2816f003a007c1b0805720ca0b0c14285191e7e0c1c15a855f061e009c06a812882df05bc0e585c50a0e066c0d1c0790992212c25d91630345072e0e2816f00660dd401b837b00f213240e58aff03364194345884a8397066c15d8079013618042649065109603d406580cd0b461a4c0c981d31b1d05be03c809b0c02071c0e2803706f6132430c85730c2a00d43fb81f506a60cdc0e582b50abe05ba0e5c4c90136180403c85fd10960a1406590190d25071e017853a838b01e404d8619099215cc300835f06b20dac3ed81c5040e155c21341c581360dac1ac80790c02147c736820b033601e426481c51095066e04d86190c0217f403c819a838b026c30c84c90ae617f43fa90fe806f026c30c8079099218042fe80370c4e01441f8819b858613242b9819a806f01e404d86150c022b942698037003a007c1b5805d06c2015c0e381cb120e46b406a81c51a8230546918c5f05de0bdc4ba878b01ca0b1c0a990b306263b9a0e5c43700f2026c30085fd0bce3eac25b9064838f0ad417781c508be157a0e2d1ad01aa356201bc0790136185430c8ae509a613242b985fd038a171c15a82bb0fb61e84177838904261ec401b41c58992026c30c857300f2180457284370bfa066c66c8185017640b40c981a3015a0fc20d1d16b12d9066e21b84e3077e14643ed91931f5504a641b8dc30251026e264844f013601e426481f3211a066c785805d03e207cc2e784372301066e04d8079077a0cfc0d14009804e3c1c01b82ef013e066c0ff8008834707cc3d08e710343173c8c8419b804e272c5028971032f0a74232854c806f009c4b189090b0600da033c0670015026e04d902d213239c208ad25b11ee07a4489409b80f2045404d802712ea02a62f186d8813702a404d82c3077e146403c878b09a6414c18785a70b3e0a642c683210ed2184a08ac4c901360b0c1df851900f2065c08a83f505a2337411b8742822b01e404d819b0586065c08a80f50d010456054809b09920b0c1df8519022a3b2c304419b8136138c161419789921c9a0cac02703130bbc4ba8cdc82df0bbc06a802712ea347a0a5c3f1109604fe07a91da825328fc7dd8a38822b18142de8308820712dc16140a980f2026c1df82c32242076c6ec83bd0b4e39c46c781db03b2007426484e30f2a03d41f1842507e9026e832807909923a04425407989920c345728079075e026c30480b1020609b413280a9113e1692081c07909920c3404d8609211a2b94081825d20c9040e05885bd061a3fac1348ad501521aec2d2409b89920c3403c83af0c3215cc83280ab0136061408181150efa09940948385101104a618681030bfa01e426486190ae641941d78ae5022a1df413280ab013612d409485e715ed030623d80c0825313241868f270c32040c2fe80790ae6419405483af15ca04543c787f1004e027c3be826501560bbc0fb8f070016073c235819300cd045626480791afd040e03c84c90c32)))) (q (q (q (ReplayFast.packedGroup 6 0x53415c830d040e00bc476847b08f20bdc17f8f5e805f00bc16d402989ba104c20b80cd01be134c110843b0572006c014802f0aca08b423d84871ba616ec10181a1010a0ae401782110eae0c3c2ec80890226256400190b2845b3ca4103801b0442020c0a682f7095a000c680422188ee081c241847d090a0bdc0dd8d010006087e3808c6a832b053415c802f0bd6065440d421d9b86249a103c2070591085621d82b90a861fca103c237057200bc01480310876006c24282cf0b9e068409c42038b9e22f421a41cf89f2155435041cd839e07343428dd0840306ec0e9c5d900e1065e0cb821d04362f9a0cbcd2904522f32072c0e501da03a45b240e5976e0394626417f8bf63914356927c818f0e143d44077824e079416280c70aa61aaa00bc8cf02fe18548888077002e22dc007857f02761c2c2fd822f0ec2459445482b5064901de0fe88b7032e227200bc17f03fa005c44e858308f2231431281e1024e39f200bc17f01b21de403b8c0f2132403417681df0686447400b88c480ef23342ed817f01b2185413081fd116e24dc01581bb0f46044414c81db00ee1f340e988a882ff234445b80071ca61cfc94788c30e921b043a387090e7a36043bb87750012231c887857f001e00ac464832302fe49920e0c121038107f610081fd08f219e20fec203031222440fe88890b0a1f1423c88968407062444881fd1112161444588a7109907f60fe8201912e009c00182011cad07f60c4889103fa2204298820283fb17340c488910c2a07f44428dc3239a0c3c441904b1e6a05f426787171115080e23c888a8403062444881fd8afe22520c4c02b03fa1854241893700e2080480685210a020db40c44201911e07f430a848300e2178c100888b0eda0d0c10185c50a0213fc28f889306da225410384450dda360438184d309aa11cc44684bd021a109c1338888840f0d0c100888b0b6608ca101c52303be080488e888a840311e40fec89703fa223c7a0873d1b0208042a3840b1126225492084d500122232100c8971e821cfc0ef86a503fa0b1408c820111124a3c44a420186ce11dc84a41fd912e46ac445418983760d340c4414b829617a2022c391008907c609087e682bf16fc0af41ed8ba20cf2084c10921bd009620d802483cf0a5c3ee415f8b721b520abc4bf02ad04a608f818a81af13fc2e780d9025221842eb82b5071101c606b890d03e2079c044848708f2221c0dd892b024204c480a815f18f207b4287800f00e2149a06bc0d7123607d680382430d7107c623f808883db07b447d41e783ce035a0f6c5831265079e0ef812702be24348a2891a82bf049c16286a50d721aac33a891b0316064419188d902fa093c187904b11f5035e04484791255022649a8089125a035c49a8007126a394c39f8089125a0c34015800f12d204f449540d791f600ac14f800e8113139c49a85d5125a246c3cd879f085101c618683b900e202240af858101ae294a0afca4923562902044c02b1ba62afc3b182b50686173c2f28eeb13ca015c0289099120e1e1417581bb026a00040448581022224a2044ca53148e12cc530407187720d0c00480710112057c0f3407186d60d642e787850c2a0364175883d0a3e01c2044c02b061a0ad41a181e70006068c2ea873f0d4a1bbc044909903da37f48da85b3149a129452541ed8e7a360409a898d04fe0c3c3dc8dff0b1e135452f408987720ad42e7851f0111079e1868a5514b6049c8ff86f50d5a284416281df0921057e8d58a52817317fc2d34043801e02e4021861502be22a401589d3023e0b1435586ad0cea1c242fd818b032205f441084ed09d227441ec84d31f4227320afc937121a077c84c830105da1ec205cc4870087009c4ed400f9416010c527800f130a057c4ea81f10796002405c8a5703da29a42ea8003034617c4706873f0b061a9437786f91dd2435c20282c5236a079c36541ed801e2614497829d090e232c19386b90d4a07b20f8c00f130a126c38586b91cca24ba0f6c00f130a010c52781231fb60b1205cc043149e00244698a5d08fe120405c8a6882bf010c86b91448087010c4ea8a0b02be2974246875f1195057e0f68009008627540af8a0a83db07b423c8a6883db003c24d83b10087282c0078985008629a4497829d0926232c0f088708087282c40188070baa000c729873d0e8e1d246c087090d82010c1e5800914ae11d452e926511a618440bfc3150c81010e7298741001e261414d8a42801f282c021800f004e29a2007c17f05be185402189d506221774007417f80862754186800900fe29740afc8d3025d010e50582b5061a057c53285db008605fc533858f09fa38141878303045e33320bfc15f14ca0c340bf8a5d00fe0b7a0bfc5db14ce0b7c2c7800902fe295a0afc30d00863c9c81288cb03da0b7c00484cd02be295c86b8a5d0fce293a0f6d01508f2293a021ca690baa000c2f781ed0e7e1cf418786f91b02412c0be80430c3229743878a6705be002452b88d3094e15b4932404383da0c3c825817d0baa000c2f7873f0df20c3438782df008600244348a5d14ae2a0c52740438006395c0f8813d000617542f7873f0d4a010c52b800921ae44bc29a41f1861a1d52021c2b503e2010c18241f1800617542f787490d820c3c6c383210b1a0a6421940438006395c2ea85ef0e7e) (ReplayFast.packedGroup 6 0x1bc041802b0101020e047809310a23c4c23a883a8103023c04987c910923c4c245883280df0114047808d0dfe1bf433b802b00de1f240c7848b09324082037c0450b9a219c3a8830d0b0a051c413406d80a2022c047809301223c64339866d0e4637947a68851222615f442480d707bd015633a8f1880a30144186804500aa209c79384c510ba3c6433b870d090645a44084055861a01142e6805500de1604036406fa3722072036c045011e023479384c5098e3ccc03d4055808a1854186808b0126024402a85810afe207c78c867301ae1c8c2be83de80ab10dc0228093012201543e4857d0af60f7c27b8483193e499c06d881f001e0d8c41940559e461caa028c30d008a13247934045808a217c78c866d1bca014402a885680a33c6433b8009105221f42c085fa808b00ac436806d10ae131402288430ba221f402881990fa10116036804510ad01b6047808d0dee023c0498f1308ea210a031cddf0ba61e5a02ac08f01263d32028c7c90e561a642bf87b7011a02440f14045811e023479980091052160443e40298a1607ca011c0cd000a0bbc011802908ee0014028800f008a009c2c2866480a311dc623824119fa014467c863719ee11ec10b405199fa014467b839d1a01014619880b2808b009c524402380520014120847508f606ec17a8c6b188e010402a8cf9004633ec200832d008a127c67e80e9079e02d40514045800a11d423d82f5037631ac0148c4700aa33e40118cfb065a100402082410882011467e80e9079e028c31f8e4900de0e0c1cb80270fbe3f3c3f14045808a311a011c00508ee11d4011847b03760bd4014805519f2311c220851519ee01160228cfc80470eb423a847b05ea06ec263864700461a3c1a18d2d0fee278c028853520d224ec3b288eb11ae16141ee405588ea11ec0dd80050482119c22f9051006733ec65a8cff033a31ac0808063188e01040a18cfd01d21cbc1e7826f014618fc32a8141062e0a9467a402f93b604bc508402981e211dc002802f023202bc0198455095e009c0144033800a0bc2017c00505e211d423b800508f603c40dd802f095e009c49d402f837603c404a924f1a5a015c65f803501920cc40a89069215a005a014ca11228a276a00ec005004d004e177809f15d624fc06289e6800b11dc0024011815a027a002c5d1085e17ac15a8013000a00443d487e0802311ec002801308f20ad4217901b0022007423a805d00b2013c08785eb23d60bdc0dd830f2442119c30e82df0e1e020a00ec42f0ba2004c2f58ed30009004621782b50ba23ddc00280130022133c1b9842f0bd6004c002847b056a174480d80110e722bd40198db103ee0154265847b037611e417b84c7000a02042f5801d0a8a0b748a98ccb191d00762318086802317442f58005085e36c4009810503ed001623d8477002611e400284750022424c0dd85350fbe080c17b8cf71a02144466e401188a20c3401f801d056a004c2f5842f0ba200441368057005e1ed2008c30d007e17440968609003a096c0ee80130a36015c07a9043056a001423a84790bd610bc2e8901b1eee1ed40a68089005201b4008845f1d261522036c2b520361174036402980520e2a044c5370a720222096c42f000a0c3400e82b508f217441ae901b1eee18240a5921d00da150c17b8ed5055212c400b812d1ebe053c23184190c9d04b616e856720d101b62a4846700d9020e6e18751146628443488a1a803f17ac0a688ed05fe0ba200ec00508ea004c23c82b50bd60c3421785d1003a043c1658083203613642848fad03ae007c044c2f70f62080200fc1ed071a037c06e8ea2803b001400984790112007400f800e8113004c15a85eb0ba21d6480d401f804614d4537869d12b2465200ec013056a17ac186842f0ba2406c3ac801f0676007200fc2b52036004c2f5830d085e17440b58083003e0072019c33b03aa150c2844005800a004c029805b08ea11e422983f501110016002830d007e020c22a8033025a114c2f5842f056a174480d801303aa14242a1845d006a11d423c82f7037600bc0b482a903663a4c680816b029613840018cfb07da1a72096c2b52036001423c82f7244102965f38bd90a9e0722042cd6f1aea0e7c60e4033856a406c002830d0ba2114c304803300db17dc9104033861a0ad480d85050066098a002c00500bf016c104400588ea053c186801308f220d40028b0900a60134136904b1d2e0c3c169805f0a6a1f7c6e184af1421017e2678180802711ec0368013056a406c2808503085e068423c85eb061a174414991bd029a04b426584cf098e058c0e381390542202413180f700be014c042405f861a0ad480d8503085e06848de84790a0217442f58293029a04b426584cf038e04e407b88090542053c006846700be02940dc861d1275071e00c83c7007e165428f85f2825b17442f582b5085e0684149814d20360c340968457018600fc150412d8ba217ac15a842f03420a4c0a6901b0a0646f40968059038d0826103812c803b14243f0801d0c79080e0078ac1234a2a2a066c47508f606ea044c1bb05ee08246804083a08621dc041408788e241a400b40858a6a06ec17b800b19ee33745d88cfb188e086c1e8893e805f11dc23c801b005e11ec0438475037643942e8819505ee085467b861d1a023374288800e805f)) (q (ReplayFast.packedGroup 6 0x13fc483801303de147c404813901fe32040a682e9061e0c6c00d8153090e12140bb8171021e467c1b6903f071a007c72f83f701d600c40388033000e036c10e4033814a343404285ae806300c46788ce504462eb2018cceb01ca00c40198cb31972088c5c44033833a0252018c27904fa33ba00dc1950bee120c1b6401381b20c342e7800b056a0ee446a84ff120e14042e2802b000a0b0c034852700260aa405680310036015c1b5805b0a8e00cc7b1913f037e044405681d2806701a4015836d071a17fc30a80dd097606f40c381f901d100c60058069061a0ee42e780d9056a235429384ff120e14042e285eb000a0b0c40a813924063204096836d0136081c2ff86150bee0c3c47683f102fa0274078800701d9004e29384ff0a0209b48cf805719022052005c30d01b2002c7c082131342035a005c02705860c3406c82410016426403485230a4e00fc2e285c70b7e140401882a9054e02b4349825b0026006c0198473218a1a6c2438167013e1ec405d804680670db41c685ff01ba35fc30640138a0216fc2e385c500562054009847306da0e3430a80dd05de3d0c8848107006500c6186826504da467c11d805708e6004e862820e8017009c0328b6901ae002c06580df0396004c28080c7197e1482009cb6903de0c343ed81930b45002e013806516d2035c0ef82c30172076c12e85ff0c2a00c4005851f07ea004a005c02705de148400582d700761e9c48c80db10c5002e177800b004e027c8cf923700ce05448b182ab0f4d00c61778027013e07bc01580310a02481406384390f5e148476884bb00ce437c0a787b322c606f40a140b996d207bc18680d90b9e1a4c0aa85c90b86171c15e9205018e14843d78ed1017211cc0a090c522a60c1a032c1ef03be0c3406c85cf0a160a9c12c86930b92170c2e3852102ae05541aa8331015a11cc862830700ca475c2438161013e002c91b8151215a031402141558d26171c2e18155101d055e186865701ae0556437820a82a324646f68926829f00c48b98186828346cc0ab412d830a07ea087c17902c904360d686808217160483041018b4a0b0c15b40f5801218b416140f1861e0c34416817d05fe099414c80ed1ca61cfc3379073031e049c03a40ed831a19c433a86f10d7e0c8c03a83771fc228b2074c9571296254c45887e681b724fc2c08962819b000c2bc40a98c2a02a2047c1e9011d01d606d8a27019a01ec03a8a2301d2135450e891d0ff21cfc0048a13251e2892074c0db144e01d4511891d0ab21acc70640db923a03a451081e501b503a648e80cd00ea288c3598483090e281c45c89370ab601cc60f91630f6606fc5dd40db80ea288c06d85551239036e8cd8a24819b24740158a2103ca11fc51380db1386068c39f87110056288403a8a230aa2033206dc47f144e00ac5108075040a288a066d09b144901d651280cd12ee160c03a910f144d033606d80e9144213ec03a80cd01d901d603a891c81db18ec51340e98fde035a06dc7ef0afe035c51040cd83ca247203acc0f019a25dc0f0858318e201d434f82eb138503362418a070fde035c5108561115502d62aa88aa8167001c2ad809e815f39ec2d34013804e004a056cd9907c2149a022c5cf0215009602280248147011413b4095808a3892049c0450c8900560228014812341a40bd8050810b01141d1839f01da021469f8d7102aa32840ce828102d9023e2c38282811b1c64516408b83ca247a044d1ab1529021e091896480cb06a408680648107179c82a408180561f7a028c051118101b61e5802280a323d402888f10afe021c31286f100da020c46b406d80da186404088e711ea0144478857f0c4a1bc404380891fc20c3443488e0811311d4380406d91ea0144478857f010223ac8368ff080a300ac03688d700de00ac0dd84cf06ce3d9c1a08477202e005c908805080db23d404088e7076600ac2c085fb0d820f2c0dd806d05ee0c3c1858cfa810f23d44528583010d01be17b806e8103002446b8081114a1624043c5fb0d82399444b40818012235c04088f50b0217ec360802b200e0bdc45a800500dd020600488d711e2161404088a50c4a1bc4041c24900462382040c8f10012235c0f48081058a07a42c287010536131c13d40818012235c6ef829a80df04c40dd821e80db0c8c4604045808a009c0d1873f0cde3c62031c2cd1ed501566fd814a80a30bdc30e404580aa01443b9811f00aa018c3f6879700a21dcc022808f011a063c338865f091e3d943f5406380aa011403184830fd5018e02a808f011a01443b98121031e19c432f8f650f2d014602a805108f601b2028c05500de1f5c02887bd00c619c2037c04505d61e14022405580aa014478c86710cea377c32f86bf00de1dbc19382250f1901be0288055008a1854037875b0f7501be02880551e3219c46ef8045244a124c3e14055811e02340c686711bbe01bc02a8791008a48947f387a509261daa037c08f011a063433a86bf1cc9015602a81df008a0144048861500de1e1401590990a46149c17581bb0a0608dc76a912104c2065c0c4811f18d101be02a81e903c21eaa02ac055008a0a6483c4055811a024412980550d2d01b6047808d1e561fb2028c06d00de0144040807b08f20112040c847011e024c0468f130dfe19dc795406f811e0234797804500a2) (ReplayFast.packedGroup 6 0x15fc2fd86ad008e22ec02180750eb60062023c033002228a4515857f023e022c6384043892600ca01fc487006700cc51691ab00ea009c51581a30e7e11940028978806700cc558819b004e2abc0d1873f251e29ec01d8aad0afe0bec4a64033807e005c55d800b135a160c019403f802e2adc55d857f1b86023413a82990ff615fc6e1830f0e161c142fd86ad0cee13ec42a8241008608bc66691131c720c54305815909d605f488b818d024a1cba019d1c30119005e019800b00aa00fc01d8017011100fe01381a30e7e005c4d5921f14fd00ee00580551bad005e285802703461cfc8d584651336375c00b4033804e068c39f870b007e00cc01d403f804e011c2bf803e808f009c8d580051525011655b857f1575010e1868ad5060e0ab40be8103057d00fe0028088807726ac4ad8ab4806f003c09f4033a3d23952018d1ab13d100be0ef8513092217ea012c57f00f1005e0038e570b02263c0058a7c801f083400780b10c06173417785cf03e62ccc3c5811521ee0c445a3400f8b6e16f42e6800f05120a1c8f5400f8162378c2e781f30532173458d8975209a1e2a006c00d08fe003c23c800c801f00c403d800d005e0094019800f204a005c0918a610afe4182018c033006e00c452584d5001e294c2bf8ff0806300cc007803700761ffc504807114b207942bf803080770094017800d204a07c400b4025804a005c243800c806f00bc006803b05d600fc008800f03e620e401b403f801a00bc01d82eb00e217340088615061a182407b89bb026204d42648b7318f20b7c1148c70804b01c40128a5f14a228340918fdd010e197435c870502b60c9c1918e6509d208ac4c3860b007d00ee0068011005e0094006800f0076294450689690a62049c35c898706460c3c21b830d193e09fc11a86948077303c006402f801a038c01740318e16370c7c28ff10c461ae4382831506260ff407d8092805f00944eb8a0d0066003c038802d855e0c44018402580e200b4294800d00760abc01786b10e3637545078409004900be016803b001a1a942b48024805b176c017800d0022003c0388555005a00fe00680710022003c30a828f11560b7c186800900fe21a452c8a6114a613544b48e8c805b0034008800f00e2155430a802f0b1e0a3c16f830d001201fc4348a5914c200b4529403b93b202d40214037837604c409a8c64805b07c4016402f801a0044007803700e2073c2aa800d03ca07cc35e86150076259c0178017023e320a01dc5db03fe0abc18882a2806f25cc019800f039e01c2019c011001900be3ad800c805b1d6c00b40258022003a006c025005e00b4007803303461cfc39e86a50e1636043e580370b0646ac4c1834102361c0c2698865001900de0078989235601c452981e121de3d9a019c027004900be016800b001d00b6012802703461cfc3a08625026615fc4b4800514a50096012802b001e00b44c5858703d214c46388a55023e1234028402d805a296c012830d027a2954216802b001e29bc2bf91a8804b00bc508802d14b6204c53180250016003c26a8a6f0afe05646e185fb0ea21d3c6f7817d062a1b0437e85ab1e9a0c9c1d980a2804b262c5088a63005a296c40984d5004a003c03881e11cca243c35c8a490d4a1be43e082c50b66049c25180f914a900962c381e91f7a370c6f78c711ff21ae418a8313024a04742d885ad05620c9c7228f1b004a028a017c9db055e00bc0078a11062201c4018c1e50d4d00be0158a63005a296c26a802e805b2844016898b00e207844858009149100b6537800b001e002452485810c4a1bc4124802314a9007e09382552281006e451858311dd006691289c4802b419c00a401382ea3c52006cf6708f61d9c205816f099e00341b3873a8023004400586150026033c06480188027006c0048012803702a430a848300160b8c057907900263a3c01b8aa711f100662d38e7b0d01004e00886150056135a008c00b20f2185474791ed015217943c282e3002239c42e784ff0dce152a008c5cf05aa0bcc56f845d11a9002e06c802b0b9e0c3400c80110016170c2e382b5057a148417687af06b604dc24e400b81b20c342e7800b0032035c5f68013082e3ca400584170826036418685cf0032035c483801105ee019c04f80270bd63a52009c30d08d1004600580130022173c06c830d0032006c2e384ff120d006e18680d90a46035c7da82110fe23c1a00cc099003200b4068868902a9004e0158771034e00ac009841f0379004e0d3802b09c21df40de85a301ae458a008c00b0022121c22f848502f2020c8fc8027013e019c2e087b322c6105c070804b03950046243800b0026118422f846308b2121423d8083003605c417783b9056a06c43ab80bf0022149c2d4811305521df42708031003e07140c38cbf03f1007e15a8757003e0d7404e80f08063001c05989588023173c06c82b507722354280814b0636002c05f830f09a600ac28f880911da028420f810d02d6168c2ff8e5f07e21d74008401b861a1ec43d3817b03de04248918dce8027121c00584d30056118422f846308f6020c00d804502e218a40138919124e0c44009401b8016118c0bd800b08be020c243800b09a60c3401582ef04fe0c3c3ae8013813e1c944ab400b861a03642e782410586002c16383b9056a17ac46a85c50a02))) (q (q (ReplayFast.packedGroup 6 0x39e001898081cb000c45840518006014204fc003013d038e001897481bf000c8c640db800622b206cc0031165035e0018ff281a7000c3ef40d180061dea035c00300d5033e0018836819b000c42240cb80061c02064c00306ed031e00183e8818b000c40c40c3800628ca05fc00314f102ee00189e68173000c4cc40b780062a4205ac003143502ce0018a868163000c51f40af80062aaa056c003140902a60018ac6814b000c4e540a3800627c2050c0031349026e00189b28133000c4bf4071800626f2027c0030fa5011e00189fc8087000c4b8403b800624fa01cc003121100a60018926804f000c4a5401f800620fa00ec00311b22aaa00dc00312c5001e15a8042800746ac001802703461d1c38480070036002401d8017104201ea00dc027056a000c005910f03461cfc35285471a22077c162811920363c342df8503018606d4303823e800f00ac001c039003a001c0018e570052007c023811f08f6006a023c01d0072001c729873f0d4a0b1423a8902803f007c00b4029803a001c0148e568073001c72b8145003b000c01c8047003a2a8a023c039000611040954039808e18640038e530e7e1a941868069006e04f401c81df004e033416281271b25011e0238027000e00140ec4047800e394c39e8d810e8217541868027056a011c00b92650df615b42f84047804e011c0048535000e394c39f8003210a134c21b804f061e40a49478a14809f0ad456a858b0201011e01382b5061a001c729873d1b0216346c39265061e005c023804f056a09fc29c8756809f0ad4003858d1b0e0c3c56a8017001214d4333858b047608f4825818503060ee418685ed0376013c0708597120e14f2027c0fd22c6013c21e8070803f1f3c7a04003804e028401381b70006068c39f87110132077c84d801f0c5629da04cc535003f007c2f6802703461cfc3a386ef0e120264006830d0136019c00480171ad6208405b40a1800a007a04dc01d003d0266242801f012a11dc2f6802700060bdc72b81bb026215fc893401f803e009c0d187490d821cf46c0873f0006142c14f91a112fa26c419190850c16499472b8017005300241bc401f88ea026400b802703461cfc377801f0a1600a438586431b6e183a014c099002e0f2c01381a30e7e007c7de802703461d24360873f0d4a19bc0ae872d00ea0b140f280290645026601382b5003e011c8fb84f702fa11d4004802703461cfc33787110006142c29a81df0a2e190c3078121031500a633e8326803f120423d80290a6a009c0d187470e12007c274809b09aa007e0d1873f0dde1a9400185ed003e02da049c2510321023651c808d154a049c04989b7228a14745008191014202a2046c093136e029400b808d01461c2c04c408d811a024e052801701262b0421f812f1402001455281270fcd024e0528017012a024c54540a99b863d4c187818b032205f428e904b136d0296052831114020c3c0548aa5015a00243ef40ad8e2e23640be904b12e902a60528311140200144db80091516487c04cc6b90131029619186b90cde1a943778dc300122a2c4228023014a2a941ed91b4814b049c6fc8aa481472b044db87651472047c12781910cee1c3441040a18ce219d4126409b8012005a04cce6512b90256186806681270f2c04986b90646127c186830f0622280415a904b06062b2c3f1808102fa08bc2544093a51e2b2a046c95d12de023435c86a5058a047c09388f1091a2a92046ce65136d022e54180748113354c6a784a119a9021608b88148107070433c400f801e1f6203fc00f11a901f6007884e80f3003c0f54071801e067a034c00f0331019e007814680cb003c03e405b801e24c2023c00f203101160078f348087003c2e5403f8992005a018c00f020a3b1a017c56100b5006615783110d4d005e00c802b0062005c0178499156d00be00c8031002e00bc24c8952805f00bc0f2803f0062005c00c848d092e2a5c221800c807f005c017803f008900c600b8031003211fc028403386960032018c019006200342448047003200cc0214047808600c400684d1023e4a4423b8940808700c40068019092a003c00c8043099a0664023404b9b86034c88b4047807e2adc018800d135a11dc2988a9680870064021802b156d010e5408a2d023e1d7c4fb86e50b0a19dc6e1804303160c3c07389ac8087265c540403f80560062018c03108ea0062019c02b006500c60a98735005e00c454b80870cba1c7a018c00f02a61cd400c85d51e82462c39f81df007200c42ae8969051606644cd403187ca00c2019c4d1152500c600c8031000622640158a92805f11fc00cc033007e004400c88e303fa07940238c710afe239200cc03300860064008811f005e2ab44a682b503ca0b1435586a50cea1ae41918e65061e269c89e9048805f047c01980430032012c032800d00ce00bc4a8857f0bf63e1433183a302b500be01980430032047c0258065001a019c0478901061a01a40178fbb12a101a68cd895080cf047c0f28ffd1ec9019624180328097047c008894f056a012c7b2805b89060032025c11f0cba1984337870b0d7e04a40c8824f064605f441889a88087010c01f8033009622bc23c89e9202a15fc4fa404b807e00640199145008f11e439a4043807e0064019801111c61d7c4f94019806618540088a291456) (ReplayFast.packedGroup 6 0x5e001801b0afe1d4438485fb0cee13ec0048027239a13a47c284d3002e007a013c0750192418200bc2c30bea05f400b401f8bf619dc3608241003e028c15a904b00960c9c6e18ad502fa049413a8315045e06343978f5c80470224034401d804e007401140278046002401382b515aa08bc0058003003615fc014817d061a019c09d85930ea21c242fd86770e9e37941e58241005600d400f807b222e01f40c683150082434c6d240358012009c15a8ad5045e002c001801b0afe00a40be813b221a182c6e1402b8116030a011c009004e0ad456a822f005205f40058003003615fc01585fb0cee01b4011818a805715fc3d64027805205f40058003003615fc1868005004e00ac03380470bf6135435691151ee900ae27d857f0bf6189435691150f0202ea014c0050016000c00d857f0012412c1868305055a17ec35682c1004f039c8e680c8800f0014003802701ce02944da8042804f0014157802701b6032418887c701c9009e7f286a50d72009c0148d82804f401c04c4007806a00ec002802b00de012402682c50d521aac38e86750e12121401380072132027c00d858309fa00e404d84ed0bb6163c05781911fb218dc2994027814226d403a4007806a00ec002802b0092001c27f851f00360154062844d0b060fcc050804f007d001e7ea8f0d006a013416286a50d721aac379803b056a17ac00280070a4210ac1a180650892029c01380a1083a01d2026c0350076447c1a180350076077c84c8005018e00ac03781490092112c37a8677009a001c0408093009f1f9c04d404d82be05c400d80c50b060dac027913d0109012600287511bd631c437985b303be205c063403b81c6033c6384035800a036c06580e5006a000c0478485015900d615a800501b603240728035061e029c0658f5700c602f4300809715be098427f807e806b402c014c5830035008e09380be800b11e401184cf0052000c23b8005015a10bc389801d0071008e23c84770052001401180350006038c06040358076000a002c47908f611d4002856280632e0465680b1194500a60148479006100a623b8479000a11ec22a802b05ea06ec67b8d0101560bd40dd8cfc800b00a40088029000a11d423d80510062013402981bb009200d403882f701be01cc5d84049805200140188059009100d60dd8034806311ec23a8030806b0bdc67e400588f6014408f847b000a11d40dd880a806306ec028811f10150016014800522fe081c01884ff1e1a1492018d17f08f60652014c4790052133c00280cd006205f43a8867508f604a40284031800a038c01484cf000a03340018607006202e4069817e8063033415a830506120c3c11791d300d500a623c847508ee00d4002842f01a211ec02f80290bd600c400181bb01ae3382014c00508f6014400180290172033c1ea809d07e90346001842f0e2500d62178479006a11e4002842f08ae0d0c23b847b00a203a406a80cf01a2189405a91e081ab001423a809b019e3e12069c477005102ee39480ba808f030c8e68046807700a4056803a808b01141a340c78142078401340c1803613ec2bf8e44800f17ac003400d8732003205bc39f001902d61d1800c81630e6c006407380e60032057c55b001902b62b0800c81570e7400640a987260032048c3a10019005e2618016811b061400b4089898a005a040c437002d0156005805480e3133c8fa40458a1603ba01ac713000500a61a4800c8013002400e802900130c34022803504ca0a64004830f0016034c040403580120c3c0ef801b0016034c001806b0c4601f2004c071061a002c7f5800921ca1ea40e6814b006a02ac02e83ee80e3006c005800309f615fc1868009002e0114187826504d60a6404e807d085a01c404482ad1b2e16d42ee80a481130a9c186869280e30c3c15a83090bf6365c0be86770192063a022c089061a01c412d804505fa03d41f885ff0036002c001822f0fca167a044c00b01a601c414c830f010301ac00186251b2e1bc4124802300e901f66e1807480d7370c05a4045a20a0c3403e8017027a186401b802b008a020406e831d035e06ac0d982ef011a01ac0448eb310e6091c048406b88fa01aa046c30d00fa186401b83c481030aa430c81e7063e0ee4070830d00fa005c30c80370056000c09e8081005618642cf859708fa0352040c081003501160d2808d008a441a040c08103ca00ec01380e5038502060408282811b44140d2830d037a03cc1348071845e006c005800309f615fc7008ccc808b1864279804480db0074014c00b00450076005830d1fd6006c001857f0bf61b1438a872300520074060814a805319dc04e8029212604640c84029815611dc006830d06860d5c7c98fbb0fb6077c2b0806d21820c94014406d89f615fc2d1857704c9007626783f0803701c4005806d016e01c400d8475003a0014056406d80e201b400d4071816201c400d89b5023e11ec028401d816204bc00480c68037023400b801b003a0024062401d8016006c04680170012034a00dc0af0bf61ab400d92250159006e00d807101620364025401b803a078400d408d811a02a405780d90fcd023604680eb0056033a075c08d00e200ac00181e900390236186808d00ce0202046c0af085a46a2001c003011901be001806e8103000c04040e980062282048c0030121)) (q (ReplayFast.packedGroup 5 0x600280070022049c0018025003a04c4009800f099a00040148061016e0034119844b223a16c42d982ad05620acc376803d00f20eb41978015004e0082014c00900430254451400f800a000c00e8131000e004401481bb001e23a40138954801f00840938c79237e1f9c18c803f01221adc5b94003800a001c0088029001e07d4093906113f20ce43f3830d007e000a003c0050022007c019802b005a049c00391ae805b3eec0938233055e00b400e8916805b00140988c788053001403a8029005a002c015c033005500b6014800500ea24942bf8230805702b403b40298052006c45f4029804200a40158037000a28bc03a812302a6007c0438705001604c42768009016a31e2015c00500ea048c17390608053001451b80750246042c50a402780e60022011c09118f10076013801c803f007400789ba8027004c01189b48027008c03a801303fa002c0f082c50d561bcc00f8017117d004e00781bb0262008c005807518f2002405a801280471a7c72d858314ea020a00fc033063100760118021003d004e00d801d0025000e7938002804f0bac00140258bca000a011c5e30005008630a8002803f17e400140078a1e001a009c00309060006656801f002600046468021193a02442ef8b808043000c0098001191a005c1f08b810042017463f822908fe121c23381fd037624f2010c0051c6d004e00f8ca3006202a49458c9c800347740008c7f0026327402e83310042007c761853708b6016c1384013803e02445c0817902e500060008c9d01222e040098c748003089c8ee81df1d8600942a08057191200041398dc1004500961988ec3000a1092011c003003e08641638786803f000c243800319fa11fc0dd401d800a04c200cc00f0375004600c8011002e01d400e89ed00361d7c46e401d8006120c30a875b11ba04c4039847f000601d48108483037626d45b9899f061a03da008c019000600444a240198006006423f807a8037121c001401980ea139c00d801d03ca074400c896b0006142c0f9861509061d6c05681bb19c50076001801b0c2a01d400e88ff136a1d6c041401d803601d481e801e8037006c00e87fd00ea007e8e68910803b000c00d861500ea25243ad857f0106012a00dc00300ea139c016801d0036120c2bf80ad051d006e001861509060c343ad81bb026203dc46f8e5b00350076001802f115627ba00dc07316e5005e0088002801f11fc001400b8906000a004c123010e111a003c50d1fb1000e003801d0102002c001801b0afe007401186250de21d3c35a8d81000a00241868017008e01ec8258025049246bc046809f01660d0c007803f230d) (q (ReplayFast.packedGroup 1 0x41b78131002200cc0028011024e00646374003800a006c0989021000200440018005003604c4810800106de007c6374003800a0114004801f0045) (ReplayFast.packedGroup 0 0x16005c00d80050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29735 : (runProg 6 (evenMask 217) (s29735,get4 s29735 0) p29735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h46 h63 h64 h78 h84 h90 h93 h96 h104 h107 h108 h116 h117 h118 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29735 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4484,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z935,Z5497,Z935,Z935⟩,⟨(R u7 Z1990 7),(R Z6851 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z188 u84 84),(R Z4751 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1148 7),Z5730,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z7092,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3501⟩,⟨⟨(R u1 Z389 1),(R Z5065 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1490 93),(R Z6094 u116 116),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2541 121),(R (R (R Z7451 u16 16) u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756⟩,⟨⟨(R u93 Z637 93),Z5247,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1790 u43 43),(R Z6743 u104 104),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u62 Z2780 62),Z4020⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4535,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z977,(R Z5611 u96 96),Z977,Z977⟩,⟨Z2048,Z6884,Z2048,Z2048⟩,Z3321⟩,⟨⟨(R u14 Z267 14),Z4774,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1199,Z5774,Z1199,Z1199⟩,⟨Z2310,(R Z7150 u116 116),Z2310,Z2310⟩,Z3550⟩,⟨⟨(R u14 Z453 14),(R (R Z5121 u84 84) u96 96),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6310 u16 16) u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2607 u116 116) u118 118),Z7543,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3800⟩,⟨⟨(R u71 Z733 71),Z5272,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1834,Z6772,Z1834,Z1834⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4582,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,Z5653,Z1076,Z1076⟩,⟨Z2136,(R Z6932 u16 16),Z2136,Z2136⟩,Z3378⟩,⟨⟨(R u7 Z316 7),(R Z4836 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5841,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2346 u125 125),(R Z7270 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3619⟩,⟨⟨(R Z519 u43 43),(R Z5149 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1704 65),Z6398,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R Z7616 u116 116),Z2658,Z2658⟩,Z3860⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5432 u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1919,(R Z6796 u28 28),Z1919,Z1919⟩,(R u121 Z2956 121),Z4209⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4668,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R Z5689 u117 117),Z1114,Z1114⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z7053 u16 16),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3437⟩,⟨⟨(R u71 Z333 71),Z4866,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1389,Z6002,Z1389,Z1389⟩,⟨(R u107 Z2438 107),(R Z7403 u16 16),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3675⟩,⟨⟨(R u108 Z579 108),(R Z5185 u84 84),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1751,Z6714,Z1751,Z1751⟩,⟨Z2682,(R (R (R Z7761 u28 28) u104 104) u116 116),Z2682,Z2682⟩,Z3882⟩,⟨⟨(R u26 Z875 26),Z5457,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1948 u46 46),Z6822,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z3046 121),Z4327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4494,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,(R Z5590 u96 96),Z943,Z943⟩,⟨(R u7 Z1996 7),(R Z6858 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R Z192 u84 84),(R Z4757 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1163 71),(R Z5739 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2279 108),(R Z7102 u104 104),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3512⟩,⟨⟨(R u65 Z421 65),(R Z5071 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z6130 u28 28),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2556 u117 117),(R (R Z7469 u16 16) u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3762⟩,⟨⟨(R u14 Z657 14),(R Z5254 u117 117),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u107 Z1805 107),(R Z6749 u16 16),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u62 Z2792 62),Z4042⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4547,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,(R Z5626 u96 96),Z986,Z986⟩,⟨(R Z2055 u56 56),Z6888,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3333⟩,⟨⟨Z289,Z4801,Z289,Z289⟩,⟨(R u120 Z1224 120),Z5781,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7160,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3568⟩,⟨⟨Z470,(R Z5127 u84 84),Z470,Z470⟩,⟨(R u1 Z1663 1),(R (R Z6330 u16 16) u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z7576 u116 116),Z2613,Z2613⟩,Z3806⟩,⟨⟨(R u71 Z742 71),Z5286,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u108 Z1859 108),(R Z6779 u16 16),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2939 57),(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4627,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1086,Z5661,Z1086,Z1086⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6937 u16 16),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3385⟩,⟨⟨(R u71 Z320 71),Z4842,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,Z5855,Z1358,Z1358⟩,⟨(R u126 Z2382 126),(R Z7295 u16 16),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3633⟩,⟨⟨(R u107 Z529 107),(R (R Z5153 u84 84) u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1724,(R Z6538 u28 28),Z1724,Z1724⟩,⟨(R Z2662 u116 116),(R Z7734 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3864⟩,⟨⟨(R u1 Z823 1),(R (R Z5439 u96 96) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1923 u117 117),(R Z6804 u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z2963 121),Z4235⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4680 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u118 118),Z5696,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7070 u16 16),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3446⟩,⟨⟨(R u7 Z338 7),Z4883,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1393,Z6030,Z1393,Z1393⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R Z7413 u16 16) u28 28),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,Z3691⟩,⟨⟨Z583,Z5211,Z583,Z583⟩,⟨Z1756,Z6722,Z1756,Z1756⟩,⟨(R Z2691 u56 56),(R Z7798 u104 104),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3886⟩,⟨⟨(R u26 Z882 26),Z5465,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1959,(R Z6829 u28 28),Z1959,Z1959⟩,(R u121 Z3059 121),(R Z4422 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4499 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z966 u84 84),(R Z5596 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),(R Z6864 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4762 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5748 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2283 108),(R Z7130 u28 28),(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3524⟩,⟨⟨(R u65 Z428 65),(R Z5092 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1560 63),(R Z6194 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2576,(R Z7487 u16 16),Z2576,Z2576⟩,Z3776⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),Z5261,(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨Z1819,Z6758,Z1819,Z1819⟩,(R u63 Z2839 63),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1027,(R (R Z5634 u96 96) u117 117),Z1027,Z1027⟩,⟨(R u121 Z2115 121),Z6892,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3352⟩,⟨⟨Z296,Z4807,Z296,Z296⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5821,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2330,Z7185,Z2330,Z2330⟩,Z3574⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5133 u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u65 Z1689 65),Z6354,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z7589 u28 28),Z2632,Z2632⟩,Z3824⟩,⟨⟨(R u71 Z749 71),(R Z5294 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1877,(R (R Z6783 u16 16) u28 28),Z1877,Z1877⟩,(R u57 Z2946 57),(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4635 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z5667,Z1095,Z1095⟩,⟨(R u108 Z2173 108),(R Z6972 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3422⟩,⟨⟨(R u71 Z325 71),Z4847,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,Z5958,Z1372,Z1372⟩,⟨(R Z2396 u78 78),(R Z7322 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3645⟩,⟨⟨Z540,(R (R Z5168 u84 84) u117 117),Z540,Z540⟩,⟨Z1735,(R (R Z6562 u28 28) u116 116),Z1735,Z1735⟩,⟨Z2668,(R (R Z7743 u28 28) u104 104),Z2668,Z2668⟩,Z3874⟩,⟨⟨(R u65 Z847 65),Z5446,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R Z6808 u28 28),Z1931,Z1931⟩,(R u126 (R u121 Z2997 121) 126),Z4247⟩⟩,⟨⟨⟨Z141,(R Z4695 u117 117),Z141,Z141⟩,⟨(R u7 Z1132 7),Z5710,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2233 107),(R Z7075 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3454⟩,⟨⟨(R u71 Z361 71),Z4892,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1443 u90 90) u96 96),Z6050,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u108 Z2487 108),(R (R Z7432 u16 16) u116 116),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3710⟩,⟨⟨(R u108 Z588 108),Z5220,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1760,Z6732,Z1760,Z1760⟩,⟨Z2735,(R Z7817 u116 116),Z2735,Z2735⟩,Z3984⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5471,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6840 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4446 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4514,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,(R (R Z5604 u96 96) u117 117),Z971,Z971⟩,⟨(R Z2024 u104 104),(R Z6872 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4769,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,Z5768,Z1182,Z1182⟩,⟨(R u108 Z2287 108),(R Z7136 u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3534⟩,⟨⟨Z440,(R Z5100 u84 84),Z440,Z440⟩,⟨(R Z1574 u29 29),Z6262,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2584 u58 58),Z7500,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3783⟩,⟨⟨(R u7 Z720 7),Z5266,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,(R Z6764 u16 16),Z1825,Z1825⟩,(R u120 Z2858 120),(R (R Z4140 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4574 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1049 u29 29),(R Z5641 u96 96),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6896 u104 104),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3359⟩,⟨⟨(R u7 Z306 7),(R Z4828 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),Z5830,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2339,(R (R Z7200 u16 16) u116 116),Z2339,Z2339⟩,Z3615⟩,⟨⟨Z493,(R Z5142 u84 84),Z493,Z493⟩,⟨(R u65 Z1698 65),Z6378,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,(R Z7594 u28 28),Z2652,Z2652⟩,Z3837⟩,⟨⟨(R Z806 u78 78),(R Z5303 u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1897,(R Z6790 u16 16),Z1897,Z1897⟩,(R u121 Z2951 121),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4644,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R Z5683 u117 117),Z1103,Z1103⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6995 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3428⟩,⟨⟨(R u71 Z329 71),Z4860,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1378,Z5978,Z1378,Z1378⟩,⟨(R u63 Z2411 63),Z7367,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3661⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z5178 u84 84),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1744,(R Z6646 u116 116),Z1744,Z1744⟩,⟨Z2675,(R (R Z7752 u28 28) u116 116),Z2675,Z2675⟩,Z3878⟩,⟨⟨(R u65 Z854 65),(R Z5450 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1940,(R Z6816 u116 116),Z1940,Z1940⟩,(R u57 Z3022 57),Z4321⟩⟩,⟨⟨⟨Z164,Z4704,Z164,Z164⟩,⟨(R u7 Z1141 7),Z5715,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R Z7080 u16 16) u116 116),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3489⟩,⟨⟨(R u71 Z366 71),(R (R Z5060 u84 84) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1475 93),Z6074,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u57 Z2509 57),(R (R Z7446 u16 16) u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3735⟩,⟨⟨(R u108 Z592 108),(R Z5239 u96 96),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1764,Z6739,Z1764,Z1764⟩,(R Z2743 u61 61),Z4004⟩,⟨⟨(R Z915 u90 90),Z5488,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1981 7),(R Z6845 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z3119 u116 116),(R Z4464 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4489,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z938,Z5501,Z938,Z938⟩,⟨(R u7 Z1992 7),Z6853,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3205 126)⟩,⟨⟨Z189,(R Z4753 u84 84),Z189,Z189⟩,⟨(R u7 Z1149 7),Z5732,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z7093 u116 116),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3503⟩,⟨⟨(R u1 Z398 1),(R Z5066 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6098,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u121 Z2542 121),(R (R Z7452 u16 16) u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3758⟩,⟨⟨(R u93 Z641 93),Z5248,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1791 u43 43),Z6745,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u62 Z2781 62),Z4028⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4536,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R Z5612 u96 96),Z980,Z980⟩,⟨Z2052,Z6885,Z2052,Z2052⟩,Z3322⟩,⟨⟨Z270,Z4778,Z270,Z270⟩,⟨(R Z1205 u56 56),(R Z5775 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7153 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3563⟩,⟨⟨(R u26 Z456 26),(R (R Z5122 u84 84) u96 96),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6314 u16 16),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7550 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3801⟩,⟨⟨(R u71 Z736 71),(R Z5273 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1837,Z6773,Z1837,Z1837⟩,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4583,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,Z5657,Z1077,Z1077⟩,⟨Z2145,(R Z6933 u16 16),Z2145,Z2145⟩,Z3380⟩,⟨⟨(R u7 Z317 7),Z4838,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5843 u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2347 u125 125),(R (R Z7285 u104 104) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3620⟩,⟨⟨Z520,(R Z5150 u84 84),Z520,Z520⟩,⟨Z1712,(R Z6410 u28 28),Z1712,Z1712⟩,⟨Z2659,(R Z7632 u116 116),Z2659,Z2659⟩,Z3861⟩,⟨⟨Z811,(R Z5433 u96 96),Z811,Z811⟩,⟨(R Z1920 u117 117),Z6799,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2957 121),Z4215⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4675,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1116,Z5691,Z1116,Z1116⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7062,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3439⟩,⟨⟨Z334,Z4877,Z334,Z334⟩,⟨Z1390,(R Z6010 u104 104),Z1390,Z1390⟩,⟨(R u107 Z2440 107),(R (R Z7409 u16 16) u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3677⟩,⟨⟨Z580,(R (R Z5188 u84 84) u117 117),Z580,Z580⟩,⟨Z1752,Z6715,Z1752,Z1752⟩,⟨Z2686,(R (R Z7768 u28 28) u116 116),Z2686,Z2686⟩,Z3883⟩,⟨⟨Z877,Z5458,Z877,Z877⟩,⟨(R Z1949 u46 46),Z6823,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 (R u107 Z3047 107) 121),Z4329⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4495,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,(R Z5592 u96 96),Z958,Z958⟩,⟨(R u7 Z1997 7),(R Z6861 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 Z3231 63)⟩,⟨⟨Z194,(R Z4758 u84 84),Z194,Z194⟩,⟨(R u71 Z1165 71),Z5741,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2280 108),Z7115,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3517⟩,⟨⟨(R u65 Z422 65),(R (R Z5089 u84 84) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6138,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2560,(R (R Z7472 u16 16) u116 116),Z2560,Z2560⟩,Z3763⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),Z5256,(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨(R u107 Z1808 107),Z6752,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R Z2795 u56 56),Z4044⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4548,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,(R (R Z5628 u96 96) u117 117),Z989,Z989⟩,⟨Z2083,Z6889,Z2083,Z2083⟩,Z3337⟩,⟨⟨Z292,Z4802,Z292,Z292⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5784 u117 117),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2322,(R Z7161 u116 116),Z2322,Z2322⟩,Z3569⟩,⟨⟨Z481,(R Z5128 u84 84),Z481,Z481⟩,⟨(R u1 Z1666 1),(R Z6338 u16 16),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,(R Z7578 u28 28),Z2619,Z2619⟩,Z3809⟩,⟨⟨(R u71 Z745 71),(R Z5288 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6780 u16 16),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u57 Z2940 57),(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4628,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,Z5664,Z1088,Z1088⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6940 u16 16),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3386⟩,⟨⟨(R u71 Z321 71),Z4843,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R Z5858 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2386 126),(R (R Z7297 u16 16) u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3635⟩,⟨⟨(R u107 Z532 107),(R Z5155 u84 84),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1726,(R Z6546 u28 28),Z1726,Z1726⟩,⟨(R Z2663 u116 116),(R (R Z7739 u28 28) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3866⟩,⟨⟨(R u65 Z840 65),(R Z5441 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z6805,Z1924,Z1924⟩,(R (R u121 Z2964 121) u125 125),Z4236⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4686,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5698 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u107 Z2226 107),(R (R Z7072 u16 16) u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3447⟩,⟨⟨(R u7 Z340 7),Z4887,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1430,Z6034,Z1430,Z1430⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z7420 u16 16),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3696⟩,⟨⟨Z584,Z5212,Z584,Z584⟩,⟨Z1757,Z6724,Z1757,Z1757⟩,⟨(R Z2692 u56 56),(R Z7801 u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩,(R Z3979 u84 84)⟩,⟨⟨Z887,Z5466,Z887,Z887⟩,⟨Z1968,Z6832,Z1968,Z1968⟩,(R u121 (R u107 Z3060 107) 121),(R Z4423 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4505,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z967 u84 84),(R Z5598 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2021 71),Z6866,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4763 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z5762,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2284 108),(R Z7131 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3527⟩,⟨⟨(R u65 Z430 65),(R Z5096 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1562 63),(R Z6214 u104 104),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2579,Z7490,Z2579,Z2579⟩,Z3778⟩,⟨⟨Z705,Z5262,Z705,Z705⟩,⟨Z1821,(R Z6759 u104 104),Z1821,Z1821⟩,(R u63 Z2840 63),(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4567,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1030,(R Z5636 u96 96),Z1030,Z1030⟩,⟨(R u121 Z2117 121),Z6893,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3353⟩,⟨⟨(R Z298 u78 78),(R Z4809 u117 117),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5823,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2332,(R Z7189 u16 16),Z2332,Z2332⟩,Z3611⟩,⟨⟨(R Z490 u90 90),(R (R Z5134 u84 84) u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1692 65),(R Z6362 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R Z7590 u28 28),Z2634,Z2634⟩,Z3825⟩,⟨⟨(R u71 Z751 71),Z5296,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1879,(R Z6785 u16 16),Z1879,Z1879⟩,(R u57 Z2947 57),(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4636 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1097 u30 30),(R Z5668 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u108 Z2175 108),Z6979,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3424⟩,⟨⟨(R u71 Z326 71),Z4849,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,Z5962,Z1373,Z1373⟩,⟨Z2401,Z7340,Z2401,Z2401⟩,Z3647⟩,⟨⟨Z546,(R Z5170 u84 84),Z546,Z546⟩,⟨Z1739,(R Z6610 u104 104),Z1739,Z1739⟩,⟨Z2669,(R Z7745 u28 28),Z2669,Z2669⟩,Z3875⟩,⟨⟨(R u65 Z849 65),Z5447,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1934,Z6811,Z1934,Z1934⟩,Z3018,Z4248⟩⟩,⟨⟨⟨Z161,(R Z4696 u117 117),Z161,Z161⟩,⟨(R u7 Z1135 7),Z5711,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2241 107),(R Z7076 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3455⟩,⟨⟨(R u71 Z362 71),Z4896,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z6062 u28 28),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 Z2493 108),(R (R Z7442 u16 16) u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3713⟩,⟨⟨Z589,(R Z5235 u96 96),Z589,Z589⟩,⟨Z1761,(R Z6733 u16 16),Z1761,Z1761⟩,⟨Z2738,(R (R Z7825 u104 104) u116 116),Z2738,Z2738⟩,(R Z3999 u96 96)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5482,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1975 u118 118),(R Z6841 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4448 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,(R Z5606 u96 96),Z973,Z973⟩,⟨Z2032,(R (R Z6876 u104 104) u116 116),Z2032,Z2032⟩,Z3317⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4771 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1187,Z5769,Z1187,Z1187⟩,⟨(R u108 Z2288 108),Z7145,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3545⟩,⟨⟨(R u14 Z441 14),(R (R Z5115 u84 84) u96 96),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨(R u93 Z1590 93),(R Z6294 u16 16),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2585 u58 58),(R Z7512 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3786⟩,⟨⟨(R u7 Z722 7),Z5269,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1828,Z6766,Z1828,Z1828⟩,(R (R Z2877 u117 117) u127 127),(R Z4141 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4575 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1051 93),(R (R Z5643 u96 96) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6898,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3372⟩,⟨⟨(R u7 Z309 7),(R Z4830 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5833 u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2342 u125 125),(R Z7217 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3616⟩,⟨⟨Z499,(R Z5143 u84 84),Z499,Z499⟩,⟨(R u65 Z1700 65),(R Z6382 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,(R (R Z7595 u28 28) u116 116),Z2655,Z2655⟩,Z3854⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z5305,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1898,(R (R Z6791 u16 16) u116 116),Z1898,Z1898⟩,(R u121 Z2952 121),Z4195⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4655,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,Z5685,Z1105,Z1105⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R Z6996 u28 28) u104 104),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3430⟩,⟨⟨(R u71 Z330 71),Z4861,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1381,Z5982,Z1381,Z1381⟩,⟨(R u107 Z2428 107),(R Z7398 u16 16),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3663⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z5179 u84 84) u117 117),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1746,(R Z6654 u104 104),Z1746,Z1746⟩,⟨Z2676,(R Z7753 u28 28),Z2676,Z2676⟩,Z3879⟩,⟨⟨(R u65 Z856 65),Z5452,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1943,Z6817,Z1943,Z1943⟩,(R u63 (R u57 Z3029 57) 63),Z4322⟩⟩,⟨⟨⟨Z165,(R Z4714 u117 117),Z165,Z165⟩,⟨(R u7 Z1143 7),Z5725,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z7081 u16 16),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3495⟩,⟨⟨(R u71 Z368 71),(R Z5061 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1481 93),Z6078,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u57 Z2512 57),(R (R Z7447 u16 16) u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3737⟩,⟨⟨Z593,(R Z5241 u96 96),Z593,Z593⟩,⟨Z1765,Z6740,Z1765,Z1765⟩,(R Z2744 u61 61),Z4008⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5490 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),Z4472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4490,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z940,(R Z5504 u117 117),Z940,Z940⟩,⟨(R u7 Z1993 7),Z6856,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3206 126)⟩,⟨⟨(R Z190 u84 84),(R (R Z4755 u84 84) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1158 71),(R Z5734 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z7096,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3505⟩,⟨⟨(R u65 Z415 65),(R Z5067 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z6110 u16 16),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u121 Z2547 121),(R Z7461 u16 16),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3759⟩,⟨⟨(R u93 Z644 93),Z5252,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1797,(R Z6746 u116 116),Z1797,Z1797⟩,(R u62 Z2789 62),Z4031⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4537 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,(R (R Z5613 u96 96) u117 117),Z982,Z982⟩,⟨(R Z2053 u56 56),(R Z6886 u16 16),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3325⟩,⟨⟨Z285,Z4782,Z285,Z285⟩,⟨(R Z1207 u56 56),Z5777,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7156 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3564⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R (R (R Z5123 u84 84) u96 96) u117 117),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z6318 u16 16),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),(R Z7566 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3803⟩,⟨⟨(R u71 Z739 71),Z5275,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u108 Z1846 108),(R Z6774 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4584,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,Z5658,Z1079,Z1079⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6934 u16 16),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3382⟩,⟨⟨(R u71 Z318 71),Z4839,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5845,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2377 126),(R Z7293 u16 16),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3621⟩,⟨⟨Z522,(R Z5151 u84 84),Z522,Z522⟩,⟨Z1718,(R Z6454 u28 28),Z1718,Z1718⟩,⟨(R Z2660 u116 116),(R (R Z7650 u28 28) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3862⟩,⟨⟨(R u1 Z814 1),(R Z5435 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1921 u117 117),Z6800,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z2961 121),Z4229⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4676,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u118 118),Z5693,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7068 u16 16),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3443⟩,⟨⟨(R u7 Z335 7),(R Z4879 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1391,Z6018,Z1391,Z1391⟩,⟨(R Z2451 u127 127),(R Z7411 u16 16),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3689⟩,⟨⟨(R u108 Z581 108),(R Z5209 u96 96),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1754,(R Z6716 u16 16),Z1754,Z1754⟩,⟨(R Z2687 u56 56),Z7779,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3884⟩,⟨⟨(R u26 Z879 26),(R Z5460 u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1950 u46 46),Z6826,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u121 Z3048 121),Z4331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4496,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z961,(R Z5593 u96 96),Z961,Z961⟩,⟨(R u71 Z2016 71),Z6862,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4760 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5743 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2281 108),(R Z7123 u104 104),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3519⟩,⟨⟨(R u65 Z424 65),(R Z5090 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6150 u104 104),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2572,(R (R (R Z7481 u16 16) u104 104) u116 116),Z2572,Z2572⟩,Z3764⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),Z5258,(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨Z1814,Z6755,Z1814,Z1814⟩,Z2825,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4560,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z991 u28 28),(R Z5630 u96 96),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u57 Z2089 57),Z6890,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3341⟩,⟨⟨(R Z294 u78 78),Z4803,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1235,Z5817,Z1235,Z1235⟩,⟨Z2323,(R (R Z7165 u104 104) u116 116),Z2323,Z2323⟩,Z3570⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5131 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u1 Z1672 1),(R (R Z6342 u16 16) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,(R Z7586 u116 116),Z2620,Z2620⟩,Z3817⟩,⟨⟨(R u71 Z746 71),Z5290,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R Z6781 u16 16),Z1871,Z1871⟩,(R u57 Z2941 57),(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4631,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1089,Z5665,Z1089,Z1089⟩,⟨(R u108 Z2164 108),(R (R Z6941 u16 16) u104 104),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3388⟩,⟨⟨(R u71 Z322 71),Z4844,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1369,(R Z5864 u117 117),Z1369,Z1369⟩,⟨(R u126 Z2388 126),(R Z7298 u16 16),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3642⟩,⟨⟨(R u107 Z535 107),(R Z5165 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1729,(R (R Z6550 u28 28) u104 104),Z1729,Z1729⟩,⟨(R Z2664 u116 116),(R Z7741 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3868⟩,⟨⟨(R u65 Z843 65),Z5443,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z6806,Z1925,Z1925⟩,(R u126 (R u121 Z2992 121) 126),(R Z4237 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4687,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u118 118),Z5700,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u107 Z2230 107),(R Z7073 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3451⟩,⟨⟨(R u7 Z341 7),Z4889,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z6042 u16 16),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R Z7421 u16 16) u116 116),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,Z3707⟩,⟨⟨(R u108 Z585 108),Z5216,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1758,Z6725,Z1758,Z1758⟩,⟨Z2722,(R (R Z7810 u104 104) u116 116),Z2722,Z2722⟩,(R Z3980 u84 84)⟩,⟨⟨Z897,Z5467,Z897,Z897⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6837 u116 116),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3071,(R Z4431 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4506,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z968 u84 84),(R Z5602 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),(R Z6867 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4764 u84 84) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5764 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2285 108),(R Z7134 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3531⟩,⟨⟨(R u65 Z431 65),(R Z5097 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1563 63),Z6238,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2581 u58 58),(R Z7491 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3780⟩,⟨⟨(R u7 Z716 7),Z5263,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,Z6761,Z1822,Z1822⟩,(R Z2848 u56 56),(R (R Z4138 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4571,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1044 u29 29),(R Z5638 u96 96),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2119 121),Z6894,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3355⟩,⟨⟨(R u7 Z302 7),Z4811,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5824 u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2334,(R (R Z7192 u16 16) u28 28),Z2334,Z2334⟩,Z3613⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5136 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1694 65),Z6370,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R Z7591 u28 28),Z2635,Z2635⟩,Z3830⟩,⟨⟨Z754,(R Z5299 u117 117),Z754,Z754⟩,⟨Z1893,(R Z6786 u16 16),Z1893,Z1893⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4641,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1101 u30 30),Z5670,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 Z2177 108),(R Z6993 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3425⟩,⟨⟨(R u71 Z327 71),Z4853,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1375,(R Z5970 u16 16),Z1375,Z1375⟩,⟨(R u63 Z2404 63),(R Z7354 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3649⟩,⟨⟨Z548,(R Z5172 u84 84),Z548,Z548⟩,⟨Z1741,(R Z6622 u116 116),Z1741,Z1741⟩,⟨Z2670,(R (R Z7746 u28 28) u116 116),Z2670,Z2670⟩,Z3876⟩,⟨⟨(R u65 Z851 65),Z5448,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1936,Z6812,Z1936,Z1936⟩,(R u63 (R u57 Z3019 57) 63),(R Z4318 u96 96)⟩⟩,⟨⟨⟨Z162,Z4701,Z162,Z162⟩,⟨(R u7 Z1137 7),Z5712,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z7077 u16 16) u104 104),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3456⟩,⟨⟨(R u71 Z363 71),(R Z4899 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1445 u84 84) u96 96),Z6066,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R Z2504 u104 104),(R (R Z7444 u16 16) u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3715⟩,⟨⟨(R u108 Z590 108),(R Z5236 u96 96),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1762,Z6736,Z1762,Z1762⟩,⟨(R Z2740 u61 61),(R (R Z7846 u104 104) u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z4001⟩,⟨⟨(R Z913 u84 84),(R Z5484 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6842 u28 28),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4450 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4527,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z974,(R Z5609 u96 96),Z974,Z974⟩,⟨Z2041,(R Z6881 u116 116),Z2041,Z2041⟩,Z3318⟩,⟨⟨Z247,Z4772,Z247,Z247⟩,⟨Z1193,(R Z5770 u117 117),Z1193,Z1193⟩,⟨(R u108 Z2294 108),(R Z7147 u104 104),(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3546⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R Z5117 u84 84) u96 96),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R u93 Z1591 93),(R Z6298 u16 16),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2586 u58 58),(R Z7520 u116 116),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3789⟩,⟨⟨(R u7 Z723 7),Z5270,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1830,Z6767,Z1830,Z1830⟩,(R u120 Z2913 120),(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4576 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1054 93),(R Z5645 u96 96),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2126 121),(R Z6899 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3373⟩,⟨⟨(R u7 Z312 7),(R Z4831 u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5838,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2344 u125 125),(R (R Z7255 u28 28) u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3617⟩,⟨⟨Z514,(R (R Z5144 u84 84) u117 117),Z514,Z514⟩,⟨(R u65 Z1701 65),Z6390,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,(R Z7596 u28 28),Z2656,Z2656⟩,Z3858⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5308 u117 117),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1899,Z6793,Z1899,Z1899⟩,(R u121 Z2953 121),(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4659 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z5687,Z1108,Z1108⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z6999 u28 28) u116 116),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3433⟩,⟨⟨(R u71 Z331 71),Z4862,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1384,(R Z5990 u28 28),Z1384,Z1384⟩,⟨(R u107 Z2432 107),(R (R Z7401 u16 16) u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3665⟩,⟨⟨Z577,(R Z5181 u84 84),Z577,Z577⟩,⟨Z1749,(R (R Z6682 u104 104) u116 116),Z1749,Z1749⟩,⟨Z2680,(R (R Z7754 u28 28) u104 104),Z2680,Z2680⟩,Z3880⟩,⟨⟨Z859,Z5454,Z859,Z859⟩,⟨(R Z1945 u46 46),(R Z6819 u28 28),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u63 (R u57 Z3031 57) 63),Z4323⟩⟩,⟨⟨⟨Z166,(R Z4715 u117 117),Z166,Z166⟩,⟨(R u7 Z1145 7),Z5726,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z7084,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3498⟩,⟨⟨(R Z386 u104 104),(R Z5062 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u93 Z1484 93),(R Z6082 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u57 Z2518 57),(R (R (R Z7448 u16 16) u28 28) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3739⟩,⟨⟨Z599,(R (R Z5243 u96 96) u117 117),Z599,Z599⟩,⟨(R Z1787 u43 43),Z6741,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R Z2745 u61 61),Z4010⟩,⟨⟨Z917,Z5492,Z917,Z917⟩,⟨(R u7 Z1986 7),Z6848,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3200 126),Z4474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4491,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z941,(R Z5588 u96 96),Z941,Z941⟩,⟨(R u7 Z1995 7),Z6857,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z191 u84 84),(R Z4756 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1161 71),Z5736,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z7097 u28 28),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3506⟩,⟨⟨(R u65 Z418 65),(R (R Z5069 u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6114,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u121 Z2548 121),(R (R Z7466 u16 16) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3760⟩,⟨⟨(R Z647 u78 78),Z5253,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u107 Z1799 107),Z6748,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u62 Z2790 62),(R Z4036 u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4539 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z983,(R Z5615 u96 96),Z983,Z983⟩,⟨(R Z2054 u56 56),Z6887,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3326⟩,⟨⟨Z286,(R Z4800 u96 96),Z286,Z286⟩,⟨(R u120 Z1212 120),(R Z5779 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7158 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3566⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R Z5125 u84 84) u96 96),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6326 u16 16),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7568 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3805⟩,⟨⟨(R u71 Z740 71),Z5285,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u108 Z1853 108),Z6776,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4623,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,(R Z5659 u117 117),Z1082,Z1082⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z6936 u16 16) u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3384⟩,⟨⟨(R u71 Z319 71),Z4841,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1341,(R Z5848 u117 117),Z1341,Z1341⟩,⟨(R u126 Z2380 126),(R Z7294 u16 16),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3632⟩,⟨⟨(R u107 Z523 107),(R Z5152 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1723,(R Z6534 u28 28),Z1723,Z1723⟩,⟨(R Z2661 u116 116),(R (R Z7695 u28 28) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3863⟩,⟨⟨(R u1 Z817 1),(R Z5437 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1922 u117 117),Z6803,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u121 Z2962 121),Z4232⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4679 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5694 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z7069 u16 16),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3445⟩,⟨⟨(R u7 Z337 7),Z4881,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1392,(R Z6022 u116 116),Z1392,Z1392⟩,⟨Z2454,(R Z7412 u16 16),Z2454,Z2454⟩,Z3690⟩,⟨⟨(R u108 Z582 108),Z5210,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1755,(R Z6721 u28 28),Z1755,Z1755⟩,⟨(R Z2689 u56 56),Z7795,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3885⟩,⟨⟨(R u26 Z881 26),Z5462,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1957,(R Z6827 u116 116),Z1957,Z1957⟩,(R u121 (R u107 Z3058 107) 121),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4498 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),(R (R Z5594 u96 96) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),Z6863,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4761 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z5745,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2282 108),(R Z7128 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3521⟩,⟨⟨(R u65 Z427 65),(R Z5091 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,(R Z6174 u16 16),Z1553,Z1553⟩,⟨Z2573,(R (R Z7486 u16 16) u116 116),Z2573,Z2573⟩,Z3775⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z5260,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1818,Z6756,Z1818,Z1818⟩,(R u63 Z2836 63),(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z5632 u96 96),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6891 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3351⟩,⟨⟨(R Z295 u78 78),Z4805,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5819 u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2326,Z7179,Z2326,Z2326⟩,Z3572⟩,⟨⟨(R Z488 u78 78),(R Z5132 u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1680,Z6350,Z1680,Z1680⟩,⟨Z2623,(R Z7588 u28 28),Z2623,Z2623⟩,Z3823⟩,⟨⟨(R u71 Z748 71),Z5292,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1874,(R Z6782 u16 16),Z1874,Z1874⟩,(R u57 Z2945 57),(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4632,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1092,Z5666,Z1092,Z1092⟩,⟨Z2171,(R Z6961 u28 28),Z2171,Z2171⟩,Z3390⟩,⟨⟨(R u71 Z324 71),(R Z4845 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1370,Z5954,Z1370,Z1370⟩,⟨(R u126 Z2391 126),(R Z7301 u16 16),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3644⟩,⟨⟨(R u107 Z538 107),(R Z5166 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1734,(R Z6558 u28 28),Z1734,Z1734⟩,⟨Z2665,(R Z7742 u28 28),Z2665,Z2665⟩,Z3873⟩,⟨⟨(R u65 Z845 65),Z5444,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,Z6807,Z1928,Z1928⟩,(R u126 (R u121 Z2996 121) 126),(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4688,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5703 u117 117),Z1129,Z1129⟩,⟨(R u107 Z2232 107),(R Z7074 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3452⟩,⟨⟨(R u7 Z344 7),(R Z4890 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z6046,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u108 Z2481 108),(R Z7422 u16 16),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3708⟩,⟨⟨Z586,(R Z5218 u117 117),Z586,Z586⟩,⟨Z1759,Z6728,Z1759,Z1759⟩,⟨Z2729,(R Z7815 u116 116),Z2729,Z2729⟩,Z3983⟩,⟨⟨Z909,(R Z5469 u117 117),Z909,Z909⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6839 u28 28),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4432 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4508,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,(R Z5603 u96 96),Z969,Z969⟩,⟨(R u71 Z2023 71),Z6871,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4766 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),Z5766,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2286 108),(R (R Z7135 u28 28) u116 116),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3533⟩,⟨⟨Z436,(R (R Z5098 u84 84) u117 117),Z436,Z436⟩,⟨(R u63 Z1571 63),(R Z6254 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2582 u58 58),(R Z7499 u116 116),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3782⟩,⟨⟨(R u7 Z719 7),(R Z5264 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1824,(R Z6762 u116 116),Z1824,Z1824⟩,(R u120 Z2857 120),(R (R Z4139 u84 84) u96 96)⟩⟩,⟨⟨⟨Z35,Z4572,Z35,Z35⟩,⟨Z1046,(R (R Z5639 u96 96) u117 117),Z1046,Z1046⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6895,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3357⟩,⟨⟨(R u7 Z304 7),(R Z4826 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),Z5826,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,(R (R Z7197 u16 16) u104 104),Z2336,Z2336⟩,Z3614⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5138 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u65 Z1695 65),Z6374,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2651,(R (R Z7592 u28 28) u104 104),Z2651,Z2651⟩,Z3833⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5301,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1894,(R (R Z6788 u16 16) u104 104),Z1894,Z1894⟩,(R u121 Z2949 121),(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4643,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1102 u30 30),Z5681,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2187,(R Z6994 u28 28),Z2187,Z2187⟩,Z3427⟩,⟨⟨(R u71 Z328 71),Z4857,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1376,Z5974,Z1376,Z1376⟩,⟨(R u63 Z2409 63),(R (R Z7360 u28 28) u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3651⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z5176 u84 84),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1743,(R Z6634 u104 104),Z1743,Z1743⟩,⟨Z2674,(R (R Z7749 u28 28) u104 104),Z2674,Z2674⟩,Z3877⟩,⟨⟨(R u65 Z853 65),Z5449,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,Z6815,Z1937,Z1937⟩,(R u57 Z3020 57),(R Z4319 u96 96)⟩⟩,⟨⟨⟨Z163,Z4703,Z163,Z163⟩,⟨(R u7 Z1139 7),(R Z5713 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z7079 u16 16),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3458⟩,⟨⟨(R u71 Z365 71),(R Z5058 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z6070,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2507,(R (R Z7445 u16 16) u28 28),Z2507,Z2507⟩,Z3733⟩,⟨⟨(R u108 Z591 108),(R Z5237 u96 96),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1763,(R Z6738 u28 28),Z1763,Z1763⟩,(R Z2741 u61 61),Z4003⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5486,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1977,(R (R Z6843 u28 28) u104 104),Z1977,Z1977⟩,(R u108 Z3116 108),(R Z4462 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4531,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,(R Z5610 u96 96),Z976,Z976⟩,⟨Z2045,(R Z6883 u116 116),Z2045,Z2045⟩,Z3319⟩,⟨⟨(R u14 Z265 14),Z4773,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1196,Z5772,Z1196,Z1196⟩,⟨Z2295,Z7149,Z2295,Z2295⟩,Z3547⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R Z5119 u84 84) u96 96),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6302 u16 16),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2596,(R (R Z7529 u28 28) u116 116),Z2596,Z2596⟩,Z3799⟩,⟨⟨(R u7 Z725 7),Z5271,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1831,Z6770,Z1831,Z1831⟩,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R Z4143 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4581,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R (R Z5648 u96 96) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2128 121),Z6900,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3375⟩,⟨⟨(R u7 Z315 7),(R Z4832 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5839 u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u125 125),Z7262,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3618⟩,⟨⟨(R Z515 u43 43),(R Z5146 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1703 65),(R Z6394 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,(R Z7610 u116 116),Z2657,Z2657⟩,Z3859⟩,⟨⟨(R Z809 u96 96),(R Z5431 u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1902,Z6795,Z1902,Z1902⟩,(R u121 Z2955 121),Z4208⟩⟩,⟨⟨⟨Z87,Z4667,Z87,Z87⟩,⟨Z1113,Z5688,Z1113,Z1113⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7020 u116 116),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3434⟩,⟨⟨(R u71 Z332 71),(R Z4864 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1388,Z5998,Z1388,Z1388⟩,⟨(R u107 Z2434 107),(R Z7402 u16 16),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3672⟩,⟨⟨Z578,(R (R Z5183 u84 84) u117 117),Z578,Z578⟩,⟨Z1750,Z6713,Z1750,Z1750⟩,⟨Z2681,(R (R Z7757 u28 28) u116 116),Z2681,Z2681⟩,Z3881⟩,⟨⟨Z864,Z5456,Z864,Z864⟩,⟨(R Z1946 u46 46),Z6821,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u57 Z3033 57),Z4325⟩⟩,⟨⟨⟨Z180,(R Z4716 u117 117),Z180,Z180⟩,⟨(R u7 Z1146 7),(R Z5728 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z7090 u104 104),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3500⟩,⟨⟨Z387,(R Z5063 u84 84),Z387,Z387⟩,⟨(R u93 Z1487 93),Z6090,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2535 121),(R (R Z7450 u16 16) u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3741⟩,⟨⟨(R Z625 u29 29),(R Z5245 u96 96),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1788,Z6742,Z1788,Z1788⟩,(R u62 Z2777 62),Z4012⟩,⟨⟨Z926,(R Z5495 u117 117),Z926,Z926⟩,⟨(R u7 Z1987 7),Z6850,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3202 126),Z4481⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29735 ok29735)
