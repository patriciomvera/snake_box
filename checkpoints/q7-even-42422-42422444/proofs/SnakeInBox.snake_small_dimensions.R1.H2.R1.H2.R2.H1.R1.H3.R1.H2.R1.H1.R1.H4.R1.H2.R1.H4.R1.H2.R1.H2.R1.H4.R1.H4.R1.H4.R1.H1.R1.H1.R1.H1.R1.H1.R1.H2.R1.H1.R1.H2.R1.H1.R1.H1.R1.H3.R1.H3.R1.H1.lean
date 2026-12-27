import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s18188 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 891813891221798932) (lf 155653) (lf 155653)) (lf 12819226791) (lf 9003074083391570215076) (lf 119860189937736)) (node (node (lf 401425) (lf 972878686393663536) (lf 401425) (lf 401425)) (lf 106115691389105) (lf 909361) (lf 1130500272888872972)) (node (lf 1302559) (lf 128107668906181) (lf 17249067257) (lf 1130514568553513002)) (node (lf 126455515504802) (lf 8120967257) (lf 94568469331996) (lf 1044931877552914440))) (node (node (node (lf 2483101701) (lf 8560181045397803286550) (lf 2483101701) (lf 2483101701)) (lf 105564995960976) (lf 131407143297191) (lf 9371810782835944980538)) (node (node (lf 14161240211) (lf 1071984267011932264) (lf 14161240211) (lf 14161240211)) (lf 13624713411) (lf 1859763) (lf 1130496975025029142)) (node (lf 1564831) (lf 119860459299010) (lf 3244301) (lf 1130512371275055172)) (node (lf 102816082665643) (lf 15101305051) (lf 1785946) (lf 1071984262045827080))) (node (node (node (lf 9887797121270329483268) (lf 7305703376888051138596) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 34088820293658) (lf 860233) (lf 9371927886321861476428)) (node (lf 1269787) (lf 112713432342661) (lf 141303956300009) (lf 1130534358689366042)) (node (lf 1008911880453079184) (lf 8707854107422429315212) (lf 3211553) (lf 101165002031112)) (node (lf 97318390292645) (lf 139653010800798) (lf 139653412798566) (lf 6051225687487578062860))) (node (node (node (lf 1433745) (lf 8560081975002093977638) (lf 1433745) (lf 1433745)) (lf 140200686117051) (lf 1040495) (lf 138000520839176)) (node (lf 981886983818403986) (lf 4899528773) (lf 2056413) (lf 1130512369127571492)) (node (lf 368677) (lf 630857) (lf 3162439) (lf 882795691481792520)) (node (lf 3288719399) (lf 15369789635) (lf 9150566939844758159404) (lf 6125012668180596998164)))) (node (node (node (node (lf 548883) (lf 8560172037099036901396) (lf 548883) (lf 548883)) (lf 4362477615) (lf 61029942616103) (lf 136353133035596)) (node (node (lf 96767761850508) (lf 8560181059691454447664) (lf 96767761850508) (lf 96767761850508)) (lf 106115288670369) (lf 7919648818) (lf 1130534357749841932)) (node (lf 2080595991) (lf 1663051) (lf 17249018049) (lf 1130512369932877872)) (node (lf 3288653861) (lf 16644833497) (lf 125354795368476) (lf 118759604551688))) (node (node (node (lf 4630618117) (lf 828753601236353050) (lf 4630618117) (lf 4630618117)) (lf 12550824099) (lf 9076843046387410583718) (lf 9371927876426256826426)) (node (node (lf 85771907383428) (lf 8560262135479863541828) (lf 85771907383428) (lf 85771907383428)) (lf 14161600707) (lf 2007269) (lf 1130514567211335702)) (node (lf 10625756950164884652048) (lf 5167996941) (lf 3244303) (lf 1130534361642156102)) (node (lf 95669055742114) (lf 15101304989) (lf 2031736) (lf 6051198665889813790732))) (node (node (node (lf 112710479093893) (lf 882806693040783396) (lf 112710479093893) (lf 112710479093893)) (lf 102816351084699) (lf 128108541542600) (lf 9371972933313251541088)) (node (lf 10404224882845128286226) (lf 1026930679425286276) (lf 141303956185305) (lf 1130500274231050272)) (node (lf 2886000675) (lf 647239) (lf 3227943) (lf 1044916484389896200)) (node (lf 130303739125925) (lf 6510280736) (lf 119858310889516) (lf 6125039685380314759180))) (node (node (node (lf 1695919) (lf 909828290939273254) (lf 1695919) (lf 1695919)) (lf 140200551866527) (lf 8523735143) (lf 138001997414408)) (node (lf 18143888236557) (lf 4899528713) (lf 1153058959936815324) (lf 1130500274633703462)) (node (lf 6778363941) (lf 14698569923) (lf 3162443) (lf 1071946878649925640)) (node (lf 4228243499) (lf 1876069) (lf 9372062976718496792620) (lf 828750302298767380)))) (node (node (node (node (lf 1335429) (lf 6125057705276382412822) (lf 1335429) (lf 1335429)) (lf 401453) (lf 128108608643271) (lf 139652607492186)) (node (node (lf 1812127763) (lf 909834889216999492) (lf 1812127763) (lf 1812127763)) (lf 1153027620231119008) (lf 2056439) (lf 1130496974890811412)) (node (lf 10805829783) (lf 6107521091) (lf 3350935) (lf 138001461477438)) (node (lf 7046832167) (lf 745498) (lf 109962706092076) (lf 972881979022753800))) (node (node (node (lf 13221601413) (lf 6494001601647080685604) (lf 13221601413) (lf 13221601413)) (lf 409620) (lf 7047274597) (lf 8486484164185122619456)) (node (lf 85771907383428) (lf 1613893) (lf 8523800679) (lf 1130494776270176282)) (node (lf 106113677893777) (lf 121509793849485) (lf 3162391) (lf 693631310173929480)) (node (lf 1417261) (lf 15101288607) (lf 123158724870216) (lf 828743704692031500))) (node (node (node (lf 918820095555379332) (lf 8560172045895129923620) (lf 918820095555379332) (lf 918820095555379332)) (lf 1126002723126591642) (lf 7449698347) (lf 137998104625160)) (node (lf 102815008792731) (lf 6912811079) (lf 9445854497302812229816) (lf 1130512368859136032)) (node (lf 15235063971) (lf 7449731143) (lf 3309867) (lf 101165136265224)) (node (lf 130303739076749) (lf 15101272225) (lf 139649520484396) (lf 828755799320117260))) (node (node (node (lf 2214731789) (lf 7969876236634862157862) (lf 2214731789) (lf 2214731789)) (lf 9371810785588751483038) (lf 140203773452463) (lf 138004682096648)) (node (lf 88521223397517) (lf 4899512329) (lf 8523792446) (lf 1130511269750145062)) (node (lf 125355869642914) (lf 720964) (lf 3211601) (lf 891803990382395400)) (node (lf 7449600047) (lf 128108474425541) (lf 126456320278586) (lf 7305649324896429572116)))) (node (node (node (node (lf 1597603) (lf 828759098526138390) (lf 1597603) (lf 1597603)) (lf 106114751766673) (lf 135805324288167) (lf 136354743648356)) (node (node (lf 14161191059) (lf 1044943977549987910) (lf 14161191059) (lf 14161191059)) (lf 4765294659) (lf 2056419) (lf 1130534358286712852)) (node (lf 12819095707) (lf 120410282221763) (lf 3260681) (lf 1130511271360757822)) (node (lf 7046733833) (lf 14698569883) (lf 1523770) (lf 972886377069330440))) (node (node (node (lf 1188989885118226436) (lf 8560036937906308562980) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 2031801) (lf 7047258185) (lf 8486421118188385828936)) (node (lf 10604437650) (lf 97926681079912863791333380) (lf 16712130791) (lf 1130507970409906202)) (node (lf 864779649745649808) (lf 1062970472097464516) (lf 3195163) (lf 720657306387382280)) (node (lf 26941055082509) (lf 139653010899150) (lf 126457528238156) (lf 7453151215494289850380))) (node (node (node (lf 647199) (lf 828755801064947750) (lf 647199) (lf 647199)) (lf 11732417495893935505438) (lf 15906676909) (lf 137999446966280)) (node (lf 102815008776339) (lf 126457260597442) (lf 2056411) (lf 1130496975964553252)) (node (lf 12013887651) (lf 1695943) (lf 3350935) (lf 1044923081459761160)) (node (lf 1062944631225090188) (lf 6913040483) (lf 8486367059599694495788) (lf 7969885229540465754124))) (node (node (node (lf 3288473609) (lf 828759099868315690) (lf 3288473609) (lf 3288473609)) (lf 35738356162593) (lf 139654017433774) (lf 1130491476795719692)) (node (lf 990879889489084564) (lf 7047028745) (lf 17249067199) (lf 1130500274902138922)) (node (lf 125355869642884) (lf 1777753) (lf 3285391) (lf 101166881308680)) (node (lf 16040468655) (lf 128108474179749) (lf 119859653066816) (lf 8560036929110215540756))))) (node (node (node (node (node (lf 286725) (lf 1044936278552674324) (lf 286725) (lf 286725)) (lf 16040452263) (lf 9003074085041038983332) (lf 139651399532616)) (node (node (lf 10805715085) (lf 1044936280431722544) (lf 10805715085) (lf 10805715085)) (lf 106115691389089) (lf 860209) (lf 138001058463756)) (node (lf 2214846491) (lf 118760746303684) (lf 17249067233) (lf 1130534359763107882)) (node (lf 15436406946) (lf 8120967257) (lf 1277980) (lf 104465953177608))) (node (node (node (lf 4630585349) (lf 6051252716781923729434) (lf 4630585349) (lf 4630585349)) (lf 105564995944592) (lf 9076870068535266394310) (lf 8486421110491804434490)) (node (node (lf 1220629) (lf 7969885257028256448574) (lf 1220629) (lf 1220629)) (lf 14161584323) (lf 1728691) (lf 1130500273559961622)) (node (lf 1318945) (lf 119860593516738) (lf 3260685) (lf 1130534361507938372)) (node (lf 102815948431523) (lf 14832853197) (lf 1835104) (lf 5534689831825006821388))) (node (node (node (lf 95118293082253) (lf 7969786163542802956324) (lf 95118293082253) (lf 95118293082253)) (lf 105015911276715) (lf 136904835916005) (lf 9371954907919625748556)) (node (lf 50029725442067) (lf 125907840311429) (lf 136905775456473) (lf 1130493677161185312)) (node (lf 1008911880453062800) (lf 1062970472097415308) (lf 3244321) (lf 882786895388639240)) (node (lf 97318390292621) (lf 139652608147614) (lf 9371954881531346681884) (lf 6125012663782550487052))) (node (node (node (lf 1695889) (lf 855785095410728998) (lf 1695889) (lf 1695889)) (lf 140200686117039) (lf 909391) (lf 16845832200)) (node (lf 981886983952621714) (lf 40136939708425) (lf 2105589) (lf 1130514568150859812)) (node (lf 6778363941) (lf 794701) (lf 3211591) (lf 891802890870751240)) (node (lf 4228259887) (lf 15369789603) (lf 9150593961442522431532) (lf 828747003763834900)))) (node (node (node (node (lf 548899) (lf 8560181044298291658772) (lf 548899) (lf 548899)) (lf 401455) (lf 57731273252903) (lf 139651667968076)) (node (node (lf 1204243) (lf 891817192172601406) (lf 1204243) (lf 1204243)) (lf 141300197695665) (lf 2056437) (lf 1130485979774369812)) (node (lf 4228112411) (lf 50032947060803) (lf 17248821441) (lf 1130514568956166192)) (node (lf 2617548809) (lf 16644776136) (lf 126454307012636) (lf 127555697704968))) (node (node (node (lf 4630683653) (lf 828753601639006240) (lf 4630683653) (lf 4630683653)) (lf 12550824083) (lf 9076870068535266164902) (lf 9371981919621785370682)) (node (node (lf 85771907383428) (lf 8560262136579375169606) (lf 85771907383428) (lf 85771907383428)) (lf 15235342531) (lf 2023543) (lf 1130534358420930582)) (node (lf 10625756967207516225552) (lf 5167947789) (lf 3260687) (lf 1130534361910591562)) (node (lf 102266259734699) (lf 14832738461) (lf 2080894) (lf 6124985642184786214924))) (node (node (node (lf 112711552835717) (lf 891813892295540772) (lf 112711552835717) (lf 112711552835717)) (lf 1126004372998078634) (lf 136355080093896) (lf 9371981940512506298464)) (node (lf 10404368998033204142098) (lf 1026932878448541828) (lf 136904835801273) (lf 138001058627616)) (node (lf 11208532131) (lf 909391) (lf 3260711) (lf 738672804676943880)) (node (lf 97318390243469) (lf 15101305049) (lf 123156845821996) (lf 828750301761896460))) (node (node (node (lf 113261375897744) (lf 972878685722574886) (lf 113261375897744) (lf 113261375897744)) (lf 864796144299262110) (lf 8523735119) (lf 138002265882632)) (node (lf 15944730714125) (lf 57729259986953) (lf 69826975227967) (lf 134702523793446)) (node (lf 125905692565667) (lf 14698569875) (lf 3195211) (lf 792724797103849480)) (node (lf 7449468971) (lf 57181383442500) (lf 109963645616186) (lf 6125057704176870785044)))) (node (node (node (node (lf 1597573) (lf 6493992586751244533782) (lf 1597573) (lf 1597573)) (lf 4362477613) (lf 131407277777095) (lf 125359358771296)) (node (node (lf 10134659219) (lf 972885284000301124) (lf 10134659219) (lf 10134659219)) (lf 1153027620231053472) (lf 2023651) (lf 1130500273425743892)) (node (lf 12819112095) (lf 12175256455500821782594) (lf 3178761) (lf 138001998348358)) (node (lf 7046750217) (lf 6107512858) (lf 112161729380396) (lf 891820483057057800))) (node (node (node (lf 11074183301) (lf 828753601907441700) (lf 11074183301) (lf 11074183301)) (lf 3355738132) (lf 7047274569) (lf 9371954901322555981888)) (node (lf 10470203524) (lf 5167980613) (lf 1040503) (lf 1130496975293464602)) (node (lf 123705863938193) (lf 130305886871693) (lf 3227927) (lf 720652908340805640)) (node (lf 26941055131685) (lf 17114603727) (lf 139651399532616) (lf 7010429357724455305228))) (node (node (node (lf 918828891648401540) (lf 7969885242734605287460) (lf 918828891648401540) (lf 918828891648401540)) (lf 1564735) (lf 7382777930) (lf 137998641561608)) (node (lf 102814874558611) (lf 12027736546106405347394) (lf 9187586568371679461560) (lf 1130514567882424352)) (node (lf 11476983971) (lf 13893198023) (lf 3162431) (lf 720660604922314760)) (node (lf 792728653582860428) (lf 17248821409) (lf 7084387488397454164012) (lf 828759097855049740))) (node (node (node (lf 3288473613) (lf 7969885243834116915238) (lf 3288473613) (lf 3288473613)) (lf 1144019871287591070) (lf 139654017630414) (lf 1103463281961631756)) (node (lf 86322065875085) (lf 57729259970569) (lf 17249067255) (lf 1130512369261789222)) (node (lf 1026915284114751620) (lf 720916) (lf 3244369) (lf 972868784883023880)) (node (lf 11879702699) (lf 130307497681093) (lf 139650460008506) (lf 7969732111551181389844)))) (node (node (node (node (lf 106663500726404) (lf 855785094336987158) (lf 106663500726404) (lf 106663500726404)) (lf 864788446912544912) (lf 128108608413863) (lf 139653278580836)) (node (node (lf 10403111059) (lf 1071965575314260038) (lf 10403111059) (lf 10403111059)) (lf 5033730115) (lf 2056403) (lf 1130488178931875862)) (node (lf 1302683) (lf 981897982156300482) (lf 3326217) (lf 1130512370872401982)) (node (lf 7046832137) (lf 14698504347) (lf 1572928) (lf 1044943972181000200))) (node (node (node (lf 1155085) (lf 8781397866791225835556) (lf 1155085) (lf 1155085)) (lf 1531963) (lf 860261) (lf 9371927884122838220872)) (node (lf 10604437650) (lf 112713432342723) (lf 17114783975) (lf 1130511268944838682)) (node (lf 1008894837821505680) (lf 990904631520952460) (lf 3244315) (lf 738671705165299720)) (node (lf 26391299309604) (lf 123159933730974) (lf 136354072559706) (lf 7969660049559096819724))) (node (node (node (lf 647215) (lf 828759099599880230) (lf 647215) (lf 647215)) (lf 11732696719070832476190) (lf 15906480301) (lf 137999715434504)) (node (lf 837756402579759250) (lf 126457663258823) (lf 2056379) (lf 1130500274499485732)) (node (lf 15235113123) (lf 16040714439) (lf 3178821) (lf 747687700647411720)) (node (lf 1062946280693858444) (lf 827491) (lf 9371810775139363586092) (lf 8560181039900245147660))) (node (node (node (lf 139273) (lf 855785096081817648) (lf 139273) (lf 139273)) (lf 4362584112) (lf 1144045712428351662) (lf 1130493675819008012)) (node (lf 990879889489084556) (lf 119310502125765) (lf 17114783983) (lf 138001058709546)) (node (lf 1324114368627269666) (lf 794713) (lf 3252619) (lf 882802288551657480)) (node (lf 11745452199) (lf 9003074085041039229124) (lf 126456722931776) (lf 7969786154746709934100))))) (node (node (node (node (node (lf 548869) (lf 7453367392674450538516) (lf 548869) (lf 548869)) (lf 16040583343) (lf 1892455) (lf 119860458373196)) (node (node (lf 11879456909) (lf 1071957878195994672) (lf 11879456909) (lf 11879456909)) (lf 106115691323553) (lf 7382827056) (lf 1130507969470382092)) (node (lf 2214846487) (lf 127557845983430) (lf 17249067201) (lf 1130507971886301232)) (node (lf 15436464295) (lf 136904298930377) (lf 109961632350236) (lf 107764488110088))) (node (node (node (lf 1409392645) (lf 6125039693076896153626) (lf 1409392645) (lf 1409392645)) (lf 1466419) (lf 9076870068535266394278) (lf 9371864826031473524794)) (node (node (lf 237589) (lf 7969885260326791331908) (lf 237589) (lf 237589)) (lf 15235326147) (lf 9224480056518695862450) (lf 1130507970141470742)) (node (lf 53330676293661) (lf 1679437) (lf 3162383) (lf 1130514570432561222)) (node (lf 102816082649251) (lf 14832853149) (lf 1867876) (lf 5682263784414951669772))) (node (node (node (lf 112710479126669) (lf 8560081973902582349860) (lf 112710479126669) (lf 112710479126669)) (lf 105015911276699) (lf 136904835915977) (lf 9372062994310682837068)) (node (lf 50031738724379) (lf 1026932878649893058) (lf 136905775456441) (lf 1130494776672829472)) (node (lf 1335331) (lf 1695823) (lf 3277089) (lf 891794094777597960)) (node (lf 130304007577771) (lf 1843297) (lf 102266124582956) (lf 828747003226963980))) (node (node (node (lf 1433759) (lf 882806693175001126) (lf 1433759) (lf 1433759)) (lf 140200686117023) (lf 8523735143) (lf 138001460477960)) (node (lf 1286173) (lf 5973286983) (lf 2105581) (lf 1130534359360454692)) (node (lf 303109) (lf 794697) (lf 3227975) (lf 972867685371379720)) (node (lf 7449485359) (lf 15504007363) (lf 9371954890327439704108) (lf 6051252713483388846100)))) (node (node (node (node (lf 1161964990027153412) (lf 6125012669280108625942) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 4362477615) (lf 61029808136231) (lf 126458467762266)) (node (node (lf 1543675923) (lf 972881985465417790) (lf 1543675923) (lf 1543675923)) (lf 141300197630113) (lf 2007267) (lf 1130493676355878932)) (node (lf 4228112407) (lf 6107537483) (lf 3195139) (lf 1130531061630828592)) (node (lf 7046750245) (lf 1794139) (lf 139648446742556) (lf 130854232637448))) (node (node (node (lf 10000375941) (lf 828759099197227040) (lf 10000375941) (lf 10000375941)) (lf 102266595197074) (lf 9076870067985174806694) (lf 7527172407557188288576)) (node (lf 10470203538) (lf 14161633475) (lf 8523817079) (lf 1130491477735243802)) (node (lf 106113677910173) (lf 121509793849541) (lf 3293455) (lf 1130534363923857512)) (node (lf 102266125508770) (lf 15101288655) (lf 126456722931776) (lf 6272559594774731063308))) (node (node (node (lf 112711552966797) (lf 972878685588357156) (lf 112711552966797) (lf 112711552966797)) (lf 1126004372998078618) (lf 136355080077512) (lf 9371981942711529554020)) (node (lf 10404369013426501156891) (lf 1026932878649892996) (lf 9445854497302812360920) (lf 1130507970812559392)) (node (lf 11476967587) (lf 5302214727) (lf 3309863) (lf 747680004065902600)) (node (lf 130304007577765) (lf 15101304993) (lf 125355869110316) (lf 828752500785184780))) (node (node (node (lf 1187857) (lf 1044936279760633894) (lf 1187857) (lf 1187857)) (lf 1144019871287689390) (lf 69826438291535) (lf 138003205521416)) (node (lf 18143888187405) (lf 5973286981) (lf 8523792494) (lf 138001058676774)) (node (lf 125905692565637) (lf 119860928987282) (lf 3244363) (lf 101166210138120)) (node (lf 4228243495) (lf 57181383442468) (lf 112162668904506) (lf 6493992585651732906004)))) (node (node (node (node (lf 1335443) (lf 6494001593950499291158) (lf 1335443) (lf 1335443)) (lf 532529) (lf 131407277777063) (lf 136354475212896)) (node (node (lf 10403094675) (lf 1044942878038360132) (lf 10403094675) (lf 10403094675)) (lf 1153027619828400288) (lf 2023635) (lf 1130512368053829652)) (node (lf 1319071) (lf 113813212455107) (lf 3211529) (lf 138002266783818)) (node (lf 3288637449) (lf 14832853147) (lf 123156845821996) (lf 972885277557686280))) (node (node (node (lf 13221666949) (lf 7305658340891777351716) (lf 13221666949) (lf 13221666949)) (lf 294932) (lf 860263) (lf 9371981922920320254016)) (node (lf 2080563219) (lf 6778593349) (lf 974951) (lf 1130500273828397082)) (node (lf 123708011454621) (lf 121509793800333) (lf 3277079) (lf 972854491231649800)) (node (lf 26941055131661) (lf 17114603679) (lf 123158993305676) (lf 7231790286609372577804))) (node (node (node (lf 918828892453707908) (lf 8560181053094384680996) (lf 918828892453707908) (lf 918828892453707908)) (lf 35738356244527) (lf 7382777898) (lf 137998775795720)) (node (lf 120407060603027) (lf 113263121064130) (lf 9445854496202495295672) (lf 1130534359092019232)) (node (lf 12013854883) (lf 1695947) (lf 3244351) (lf 101165807435784)) (node (lf 1062946280693907620) (lf 123709890961569) (lf 8412553061706957799468) (lf 882806691430170636))) (node (node (node (lf 139277) (lf 8560181054193896308774) (lf 139277) (lf 139277)) (lf 1144019321196232862) (lf 139654017630382) (lf 1130484879725854732)) (node (lf 88521223348365) (lf 7047159881) (lf 141304358953151) (lf 1130514568285077542)) (node (lf 125355399856260) (lf 557076) (lf 3342673) (lf 1044926379994693640)) (node (lf 11879702695) (lf 130307497681061) (lf 109964048269376) (lf 6494001592850987663380)))) (node (node (node (node (lf 872488965) (lf 1071957876451164182) (lf 872488965) (lf 872488965)) (lf 105564995961004) (lf 131407143526599) (lf 139653412798566)) (node (node (lf 12013723795) (lf 1044953873154637912) (lf 12013723795) (lf 12013723795)) (lf 5033746499) (lf 2056371) (lf 1130493676490096662)) (node (lf 12819095703) (lf 113263389532354) (lf 3178765) (lf 1130514569895690302)) (node (lf 1400875) (lf 120410684874907) (lf 1638472) (lf 972888576092618760))) (node (node (node (lf 9887652997286160605188) (lf 828755800930730020) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 34638576115739) (lf 7047258185) (lf 9371981927318366765128)) (node (lf 1237138) (lf 125907840311491) (lf 8121139288) (lf 1130512368456482842)) (node (lf 1008911880453079196) (lf 1062962225558880396) (lf 3277083) (lf 747678904554258440)) (node (lf 24741830492172) (lf 139653010899102) (lf 126458870415456) (lf 8559955859918876213260))) (node (node (node (lf 1216014783430770704) (lf 7305703377987562766374) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 106115691405487) (lf 130307430383788) (lf 137999849668616)) (node (lf 981871590655615122) (lf 126457663250626) (lf 2105595) (lf 138001058660388)) (node (lf 1351717) (lf 1958095) (lf 3195205) (lf 792723697592205320)) (node (lf 1433647) (lf 843875) (lf 7527172396562072010796) (lf 6051207677487115059220))) (node (node (node (lf 3288604689) (lf 882806693846089776) (lf 3288604689) (lf 3288604689)) (lf 35738289045536) (lf 1144045712428351662) (lf 1130494775330652172)) (node (lf 990878240020267148) (lf 128106595147973) (lf 17114718399) (lf 1130507971483648042)) (node (lf 127005338427555) (lf 729161) (lf 3187075) (lf 891809487940616200)) (node (lf 12819226795) (lf 9003074085041039229092) (lf 139650862661696) (lf 8560081965106489327636))))) (node (node (node (node (node (lf 286739) (lf 7969876226739257507860) (lf 286739) (lf 286739)) (lf 1450033) (lf 61029942616135) (lf 126457528238156)) (node (node (lf 11879587985) (lf 7969876242132420296752) (lf 11879587985) (lf 11879587985)) (lf 141300197744801) (lf 974899) (lf 1130512367516958732)) (node (lf 4228128799) (lf 127557845983428) (lf 17249018081) (lf 1130511270421233712)) (node (lf 126455515504802) (lf 15034163400) (lf 112160655638556) (lf 108863999754248))) (node (node (node (lf 2483134469) (lf 828750302701420570) (lf 2483134469) (lf 2483134469)) (lf 483379) (lf 8781695141208057757862) (lf 8486484160886587736122)) (node (node (lf 172037) (lf 8560181070686570725444) (lf 172037) (lf 172037)) (lf 13624729795) (lf 2040053) (lf 1130512368188047382)) (node (lf 10625612834976808796176) (lf 5167996997) (lf 3211535) (lf 1130531063107223622)) (node (lf 837765199746654370) (lf 15101305037) (lf 1884262) (lf 5903624713299868942348))) (node (node (node (lf 112711552868493) (lf 855785095276511268) (lf 112711552868493) (lf 112711552868493)) (lf 105015911211163) (lf 136904835899593) (lf 9372063002007264231514)) (node (lf 50031738740763) (lf 918844288368394372) (lf 136905775325369) (lf 1130496975696117792)) (node (lf 2885984291) (lf 647243) (lf 3326241) (lf 972858889278226440)) (node (lf 95119232770189) (lf 6510288929) (lf 105564659515436) (lf 6051252709085342334988))) (node (node (node (lf 1695903) (lf 891813892429758502) (lf 1695903) (lf 1695903)) (lf 140200551866543) (lf 7449927727) (lf 138001863180296)) (node (lf 18143888236565) (lf 7047028807) (lf 1941725) (lf 1130496976098770982)) (node (lf 827429) (lf 12396644405983100600336) (lf 3342663) (lf 1044925280483049480)) (node (lf 3154468903) (lf 15504007331) (lf 9371972904725949218860) (lf 6125039689778361270292)))) (node (node (node (node (lf 1204357) (lf 6125039690877872898070) (lf 1204357) (lf 1204357)) (lf 4362477613) (lf 4353927054535982596134) (lf 136354072559706)) (node (node (lf 1812111379) (lf 891820490707484740) (lf 1812111379) (lf 1812111379)) (lf 1153027620231119024) (lf 2007219) (lf 1130494775867523092)) (node (lf 10805829787) (lf 6107553867) (lf 3318163) (lf 1130534360165761072)) (node (lf 3288653833) (lf 745546) (lf 1409068) (lf 891817184522125320))) (node (node (node (lf 11074117765) (lf 8560181050895361425440) (lf 11074117765) (lf 11074117765)) (lf 409636) (lf 1908841) (lf 9371846814931498893376)) (node (lf 10000416900) (lf 15235375299) (lf 991351) (lf 1130493676758532122)) (node (lf 123705863954589) (lf 112713566560397) (lf 3326223) (lf 666609712007053320)) (node (lf 102266259726498) (lf 17114603739) (lf 112163608428616) (lf 6493920523659648335884))) (node (node (node (lf 774704907479523460) (lf 1044936279626416164) (lf 774704907479523460) (lf 774704907479523460)) (lf 1126004372998013082) (lf 7449894987) (lf 9372063008604333998182)) (node (lf 10404369013426501148690) (lf 1630279) (lf 9445854497302812360888) (lf 1130511269347491872)) (node (lf 12013838499) (lf 7449731147) (lf 3195179) (lf 792716001010696200)) (node (lf 130304007577741) (lf 17248821465) (lf 136350985551916) (lf 828753600296828940))) (node (node (node (lf 1140957193) (lf 1071957877524906022) (lf 1140957193) (lf 1140957193)) (lf 1144019871287689374) (lf 140203773452495) (lf 138004279394312)) (node (lf 88521223397525) (lf 7047028805) (lf 69826908110910) (lf 1130507971215212582)) (node (lf 94569074278532) (lf 5973254165) (lf 3178833) (lf 882796790993436680)) (node (lf 7449468967) (lf 55531914428452) (lf 119859250413626) (lf 828752501322055700)))) (node (node (node (node (lf 1597587) (lf 828753600967917590) (lf 1597587) (lf 1597587)) (lf 106114751783085) (lf 135805324288199) (lf 139653010145376)) (node (node (lf 12013707411) (lf 972886383511928902) (lf 12013707411) (lf 12013707411)) (lf 1597507) (lf 2023603) (lf 1130514567077117972)) (node (lf 10671579287) (lf 120410416455883) (lf 3227913) (lf 138004682702958)) (node (lf 7046832165) (lf 14698569931) (lf 136350985551916) (lf 1044942872669356040))) (node (node (node (lf 13221798021) (lf 7969741127546529169444) (lf 13221798021) (lf 13221798021)) (lf 1573049) (lf 8121032805) (lf 9372062987713613070400)) (node (lf 152834129715218) (lf 6778626117) (lf 17114800375) (lf 138001058578458)) (node (lf 123708011454609) (lf 130305886822541) (lf 3162395) (lf 693635708220506120)) (node (lf 24741897609229) (lf 17114554527) (lf 125358016593996) (lf 7305577262904345001996))) (node (node (node (lf 647185) (lf 8781695104366632828964) (lf 647185) (lf 647185)) (lf 69823350956091) (lf 15906676941) (lf 137999044263944)) (node (lf 120409073885339) (lf 1035941177416278210) (lf 2089211) (lf 1130494776941264932)) (node (lf 15235080355) (lf 16040714443) (lf 3277119) (lf 891800691847462920)) (node (lf 1062946280693907596) (lf 1153045214430691488) (lf 8412580083304722071596) (lf 909828289194442764))) (node (node (node (lf 2214731785) (lf 8781695105466144456742) (lf 2214731785) (lf 2214731785)) (lf 1581121) (lf 131407076245678) (lf 1130485979237498892)) (node (lf 720662262378037388) (lf 5973286921) (lf 141304358887615) (lf 1130534359494672422)) (node (lf 1026915284114751620) (lf 5973270551) (lf 3318163) (lf 1071947978161569800)) (node (lf 12819243183) (lf 130307766132933) (lf 112163071557696) (lf 828753600833699860)))) (node (node (node (node (lf 1409359877) (lf 7969885235038023893014) (lf 1409359877) (lf 1409359877)) (lf 97318457409680) (lf 135805726941383) (lf 139654620758136)) (node (node (lf 12013756563) (lf 1071975470918910040) (lf 12013756563) (lf 12013756563)) (lf 13356277955) (lf 1859795) (lf 1130494776001740822)) (node (lf 1302679) (lf 119860593524939) (lf 3195149) (lf 1130534361105285182)) (node (lf 10994520702001000833058) (lf 9224362949183415074970) (lf 1671244) (lf 1044953867785797640))) (node (node (node (lf 9887797112474236461060) (lf 828759099465662500) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 34638576050203) (lf 991337) (lf 9150566957436944203852)) (node (lf 1294487) (lf 125907840344261) (lf 8121024600) (lf 1130514567479771162)) (node (lf 8265006124671624773776) (lf 1062970472097464460) (lf 3178785) (lf 792714901499052040)) (node (lf 26391299260428) (lf 1144037465285836958) (lf 136354475212896) (lf 8781316788803793485836))) (node (node (node (lf 1302673) (lf 7969786164642314584102) (lf 1302673) (lf 1302673)) (lf 106115691405471) (lf 909415) (lf 138000118136840)) (node (lf 981886983952629915) (lf 1646665) (lf 2056429) (lf 1130507971080994852)) (node (lf 6778298403) (lf 794703) (lf 3227973) (lf 101166075904008)) (node (lf 3288719403) (lf 15504023779) (lf 8043681230626878980140) (lf 6051225691885624573972))) (node (node (node (lf 270353) (lf 891813893100847152) (lf 270353) (lf 270353)) (lf 4362469408) (lf 909417) (lf 1130496974353940492)) (node (lf 990879889489035404) (lf 128107668906183) (lf 9445881521099734106302) (lf 1130512369530224682)) (node (lf 11678310562) (lf 991321) (lf 3219847) (lf 972874282441244680)) (node (lf 16040452267) (lf 9003056068993060733092) (lf 112163608428616) (lf 882806691967041556))))))
set_option maxRecDepth 524288 in
private def p18188 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x82613b80770236040402f8065061e26ac35889c50a6214d42be85790a3a14ac4b5805d04121b5c01081950dd21bb410d89db0362248433e420982361ac413b807700be019410486e912c2086c33e81b1003a24824b5c1210dde09e44b586e89357046c02f8065031e26ac11086b4935704040c78077138a14d42bc852b0a9626d40c586f0929b101423e492181d200f2372c703035a1b92378c10100ce019426b86db0292079c02e817b129a101423e870e861f09dc18784e10246046c07d81010de227140c5818f0a6615ec29d809101ca019406489210db6067409089cc924301944eb89ab0db2048449086de8de3046c032818f03161bc24d6c9a702511bc64d686b4861f1384091811b01f6039403b810100ce13643588091138a14c429a85330afa15e42bd85130a5614ec06480cb061e1bd446e831f065e1bcc37882e913e7008c01c430f820204843778255061e01724f8c1e903be1c124f7c42108f90bce01182f3007127b60f8870293d726a436c89e780ca241a393c42113ce1b840cc872693d310140c049e780ce019426b841508f9279626c84d709b6184412b85ee934b1b4c46e86d0928b1b1c0d686c2924b017c032807700de1b0c4d2867892430244084823f019227144a2853a8aef003402e89210a1915462bb85508db7136c36d89250df127864f086c0835b05340d649e386461b8a4f0c23f0e05277e04989dc8abf15ec2af49dd822202ea4edc1dd010a275c37381e90dde2766140822093af136c0e181aa92d7135c4b549d5812602ba4b5c34512d61bdc4e9c1f908f1256e4ad805c93a305340b749cf8a4e01724e6c6f9047e1c120d6c4db038206b24e5c23f0191272603789c88d1b007400f868d0cea258434949c9807a00e44e3c5170a41271604880b6938708fc0cf49b580ca26d24e0c8fd012a03fa4dfc20f04fd26f627084d909b6003c019802f01c226ee071810f01fd26e60f981ae9353136c4d449b780ee041409380b7128a150a4dac05f044126ce04289a493630a7c16a49af806602ba4d6c6af135702140e5821a92c302140e589609353054c0fd81ae934f0f141dc49a58396087a4d1c1f502fd2446174805d122200e24d0c11b11f9267e04980bc933b07d4483452d8a5a01724cdc2270461266609a8292932f12cc2784995844e08ba4c9c71d069e1c7a4c8c4db035a06ac00a806511f905e608b8178931f1acc22886be931b135c1ae84789307260c13a498b832a1b5a4c4c4d708f1261e04a8914921b017c486498589b609d208ec96f040a135c26d8275040a135c4c140b9823a02e24c1c06708f1260608086c70206041435981790d4124fe49f846d8a56152c02e846d02f525fe26c870111ba1bfa4bec149081a05ea4bdc57b0a9125e605b86a080e701e4039865092ef06240c7865a92eb047405f49738a86145e2bd851692e3136433588dd0cd125be240871692db114437a496b89b20d3c1a886f511ba1bca4b4c08100b9259e37a840d0e4925962bf851e92c7136435886bf081a237435e4961805e013a4afc57f0a9d25761ac895292b714942be851c8acf136c26b84610c5514be1a783510e4914462b3805d0a2214ba4acc52900b9255e02e82d30a5225562bd856492a7136426b83c292a300540d7494f92561b224a6c4d9069e0d444a5c70b11ba1c224a4c4db09ae044c13a494789b6135c09082749283250402e49458af614ca4a1c5330af614a24a0c52b127f234405b493d88a21aa249dc57d0a6124e602e89119222144a49bc20102fd24d609089188a7b15e429e491984022462499c4db09ae0a04136493183ee2462497c20104e924b608480b6925703c448d49298afe14e2493c1db124b05340d7492386aa0f0a2b0c57d0ac124862bf8526923f044c26d84d703ee0a14138491d8a7e04a248dc4db09b2037a48cc4db122f135c13a4915823223f2489c5310afa144a2a6c1f7010a087a287c54d00ba143c296417989b61364489417182e200440bc49138136038a488c57d0a49243e07280e701d21a64344890d805a013a485c72911ba1caa38bc717040207dc37b870f031e19c238bc4db09ae09b4338871705021c3c0c781950dee241c37249098402241e0a5817e920b063c3874903853e0b62480c013003205ba47fc4b109dd23f626d84d901c509be1ac83c284db09bc032826c91f705540ab84a491db0eac47648f980d20f0247bc151003523d626b84b709fd23ce09a83d691e3136c126824f045206a2477c3ab008a04cc07d48ed8262011407d448d8932123445948eb83fa069a474c1fb0351239e28084ce91cb003c00b82c691c7053c0a6825091c30934128814d11bf07f40d443bd854e0ef246ec353054e0c8a46dc8d305ce1e6226ac50709a92366054801502e9094626d825091af017c03183ba8aa715f42a948d589ae141427448d385ea0b943cd48d18af214d2467c411082e12920a8c14f02a21292466c35305a9232e1aa8322919312dc1dc48c7899a12e416e48c586ba01aa461c3a7067d230608a83ba917f12e426948bd802e02c20a1c3a7068504f60a1805f027922ee25384d49173129c25b84d0916f021c1448220916b07e423d43bd86a60c6a09cc115027204ec28583cd09d10ee61de8067077122ce1d584e891630c341c748af874e13a2456c20302fd061e0a981fb030d) (ReplayFast.packedGroup 6 0x48434f811f019214d4080805f09b20174293857f0a72153c23685f911ba24f404880cf047e1aea002c005007117e638d823f0bf11b0e490869380ca019c104800302421a7c4d486930d8d19de49986fa88db1b5438f890f047e06c40678007033d032608a800304120404033806509b2048408f86770d3e0324361821b11ba174c4c9823f0d3a1504236469d8d560d3c354421b823e0484001820913520404368821b0d391b0e4d486ff0ba61a4a34fc69f03d207ac38d85d30e3d1a7e4d486fd0dfe174c34740c98cee047c0908003041226a4080806700ca136402e85270afe14e434e88dd0ba61a7c36180c9012224f435546c38cee1a7c292857d0a7e048408084d909ae08fc4d686cc8d3b1a9c37f871b0122272a33bc67712421a72236c46d0da91a76001834b0d2b0d1c315469392fe0d3c3814677824208244d486c30cee1a2e34786928cef1b0c06280030a6a040426c805d0a4e14a42bf857b0a9e14cc36385f911ba19dc36a84510da519de06280e5023e14d410489a90202039c07489c50d1619dc4b0869c8bf3039436880e701d21a543438961121a17e437046c78202017434fc5290af614cc34f46c381ca000c29a820900ce019426b847d0ba61b44074868712c21c9a315c4d91215000e0018921041226a409086fd0e3e18ac35dc4510e391a4e37e81eb0e3d18ae10489a90692040400189210e3e1bf40f5805d00ce019426c83230c560a8438c40038692248410489a902021a3c02e8693022a000a349c3491242082408d806700ca136435983230c560a8435d4003841226a41a4810112421a3c02e85290af614cc3498003041226a41a4810112421a3c02e85270afe153c29c853500be019411f80c9000e067c0d8821e8d1b00c40274003800608244d4834902022484347805d0a4e15fc29c868d047e033c00482e90d951a36072820913520d2408089210d1e0174292857d0a2614d436382e901d219fc4b086d90a47008401c400381ca08244d4834902022484347805d0a4e15fc2a78535040e031436b86c30dbe000c010868d0db219ec291819e8dbf08244d483490202248434789108dbb0ba401c46db89b2135c1dc469d8d4219dc34e890d0bf3051c2fc46c381d21b1c3618147036e067a36bc9e704111b3e02f8065043d1b2e10489a906920404490868f00ba14a42bd856500ca0b4c35bc40503091ace10489a902361ab64c786c08d3f08244d4869382361acc080811f138a1a82347c1e913d918ae294857b0aca0a5c00c82e313d20b4a2abc5170ae514d629a855702421c122e9c4d713dd0c4611f80090622033a2abc11b0a6a1ad410489a90df208fc08084df022a1b2408f86a30a82039407380e90d261a044f381d5121914d6033806509ae11e42e98535022a1b5229ac11b0412174c49a89a90c561ab4080868f08a211b402e85290af6159434f85570a691a7e236806709b211a408a86d311ba0c8c368829705420b4c17186ce88db04542364557847e040402e852b0af2155c12d468f822a1b1a2e9c20900ce135c0328479126a13740918293042226a408d84df09b61a3c34f86c10e06174c0ea814b04121abe032817e8d3f0824033806509b206540bf89eb0032052c22889e28d1f08240ca868e8a5f14bc394834d0e551a6e292805c8ba709e411f85d28d1f279c36f462b93e2078c37e45f38e1a104c38445558aaa07bc0f886ee8aab1bdc0f6871e8a97062c36d44638d62063c35a4259835a062c35742098412046c26b84db0242047c352869b0d3e063c0c586a30d3a06b4350823f12421aac12c84690be50966104811f0d3e063c351892102361a6c09086a503161a740d686a1047e135c26d82590c56047c104892108c21aaa12cc4d909321244355842d08a2237435442098412118c2a582590d1d11b626c834f06a2269212cc11b0a6a062c0c781ed0202019c03284d709b604543648925128a052411f85f304b215542ab857b0af21524236817b129a1b52347c46304121adc366818f0e221c14144868e8d8b019423c46b780ca0824231894900be01940c786cb13b21b22356c11502421b32347c05f00ca0884382454b84ee118c104854a8d07052411f85f98362067a2a5c11500be01940c782210d9114d608a86ac88c7082408a86c4861f13642fc420984120c3c231853512661bb229ac30f0412118c033806509ae1ba423c896e8a630a7c163452383622432231c11b031e118c35a86b7050226aa231c101031e01dc04889c5136e14d407280e90af226ac295854b03161bc4140868312c21b72187c20900ee046c0808523031e118c35c8705012227144db853101ca03a42be830f0d0a144c01c896100421b7a231c5230316063c24882090236019c03284d90932135c23186b50d5e06b435984790d82263c22888dd12c610b4230861c88c7040403b81ed0316048c033806509ae13744e285350a6615e42bd89ab0a561554149805d04b211e411f84630dc9148e08d82090202019435886ef0122271429189b70a6619f407280e70af61a3c2aa890d0dae1b9c0f4823f04b12486033806513111b5e4eb81c713161ba2291c11b0d62082403b810100ca136c07481270a82151411f85790dce148c0d581b1003a00f22a0c09104360322187c2df00ce0ba4178871b13621c6210dc4d909ae14e42bf85411359)) (q (ReplayFast.packedGroup 6 0xc2e034800309ae136c13a800906ba03141df819d00ba0b3c2488499085a002c2b2818f0dde1bdc1aa823f06161c9a2b2c2cf0922126421684d909b61ba44e6870f081a189a062c555018a1c5a1dfc00900d20d742b283be8ad7063c37b456589021b0a227c6bb0e050efe2a586e88193000c26b80691309002600180c900120d1426c84d706920d2c1a3862b077e174c48687248623113c24440098d6e03240fa800309ae136c13a80090622042c2b2431180120c442b2c3590e350c4606489a906ba1a2c02e80090016136426b84db0622159411f856788c218a22b2c3590dfd002606480030012042c08485670d49002606489a906ba1a2c005805d0a4e15fc2b580090d8e0d5438e829d0cf9002606489a906ba1a2c02e85290af61594293857f0a7207d4005867b047e033c00486928cf70d54294857b0aca26a4372867b0e01159e2b389a281930324340c003126119de26b868081930324312c3450d6d032606486ef0006136426b83c300160d641ae83550e361b1c38e840d053a1a5433e85630afe15aa064c0c9068a0d241a583470dc618aa064c00309b2135c06483c28c4707cc03540c982160d641ae83550aaa0174292857d0ade032437986f50dee188c38640c982160174293857f0ad6153c29c849106ba12641ac842d06aa002c06487250cee189418940c982160174293857f0a72002c00184d909b6032411f80cf0c4e022c048840d01761aaa064c10b00ba14a42bd85650dca1c7c20681ad0d2a032233fc08500d519f622883130dfa0ca436c86848623149c2bf8539021618ac37283110a4e15fc2b5853902160d14031800b0c561b94189823f064a0c9c19480cd0e461a2407286798062014233bc1ed00c60c9419383290e421a1c36c80310dfe1a0c029462582160c4437f818b035a1b82311c45106521b9c36c867c8acf005405d400b80f6136426b800300160f0a063c0851245030e26c83228017002c1ac835d0d8e030c063846d89021c22063c00309ae01a426d800b06b21b34061c00b06ba1b1c06386d706ba031c00586c701860d54228846c861714a42bd85650c461a52063c00b06aa031c38e89330e29031e005835d0d8e1144061c00b018626a449a86fc81870d74061800b0d8e0d541ac83450932124421686bb0616031c2b38623881a1204374430b861603160f281ef0dd1030e00580c3135219dc37e40c380160d74363835506b20d1424c8491085a0314393862301861b6437e86e7123e07bc38989810a21030e00586850186247c08186788c47138426f803b06520cfc26b84db0c4a11a431140c580160d14034800309ae136c06380c5124a15c406186d90dfa09c414086fa8187002c1ae86c706aa0d1433f80c30cf92496005835d0d8e0d541a287010dea030e0f780c28ae30074194803f0a3e15fc2b8870c801701ec005492383ea01aa005c4d909ae000c491800a921f0bc41b3490d89b20c8c150831f09be07d403580850285002e00184d909ae002c388c3450785174e10185d28dc7135c4e9453592e604aa005c5350006136426b800b0e22114437147118016000c26c84d70d3a0f0a23cc4d708f117ce0c781930be51a761ac835d0e51002e00184d909ae0f0c29a81e902160174293857f0a9e1c4422885290af6159411f806905d2002c0cf81b10d3a242e031890580d2087a393c9670acd1c4626b87270e221cac1ae8479840611e2393c7270e2211b2393c4d70e221cac38cc35d13a51c4629a81e902160174292857d0ade0c34386c4d909ae0ba44d383668a6b14d426c84d70006248a29ac0030de21c4438681f10216000c26c84d700ba14a42bd85650a6a26a438087190cf726a433d86ba8d6f000c4a9467b83ea1adc34a45358e1a07c4085871f018619ec29a46e384de1c9229ac5350006136426b826f0de514d600184d909ae09bc29a467b83e2042c185c46d0006136426b830b0dd219ec03483c28cf7136c0d7814d13150c2e02e85290af6159438940c380ba000c26d81f3035a1b640d581af03620514061895d0e4a149c2bf850d0a4a15f428e86e10d0e008418540c380ba149c2bf850d0a4a15f428e867b0042062c37a867d053a030a33dc5270afe1434292857d0a3a1b8c33d829d003a030e061803c8e3f07c4085805d0a5215ec2b2800309b2135c38086e70e261c6613786fe8e27103434a470d8de21c32388c95d0a5d1c3638189a90dee2414372c70313521bdc0c586e48de3136426b80030dbf0d741e146938d6e1a4a36cc1f313ad0c2e359803d0616030e061800c8daf24d4368c4810e091b3638d827105021c4a365c18f0e091b1e38b871e8d87241437b46bb89021be2359c01d00811a7e03182208d3b12043854695868e0a74349c2e905a51a0620284748bf301e403786808a831be40c786e68a6b063c384446d8e1611ae0c786f480170514005814905a627a437a421b86ae11e2104c20508f103260c586e2800701ec104811b00ce019426c800301921af446e85d30d65032608a80c900060824080806700ca136426b84db0242047c34f892108da086c46e86930a6a14e42bf852700ba1a744c9823f0c52150423586d48a6b032c0668091047e1a92236c9210242032400184d909ae136c361846d0a6a23744c9823f0c5211ac34a453586961ca2236c6c31242019403382090006) (ReplayFast.packedGroup 6 0x24ac0bc80030cc2195403986510ca6078c086802508f200f428f857f0a4e0c4223cc003036206d44c8865e889f137402e8293046d09be04680b680bb01740d684d909b609bc087853884df01740d6826f0e3a26a437e89a308a2005436388fd00ce11e2137c05d135206b4001866b0cbe113c137447d802e0b2a227c0030cb2041c0fa89a909b2135c26d8541089e152c202847d0302019c00a80e2819f136c4dc405d835a01740018665021e24ac067823d8006198a067c289019e000c27084df0cd60c3419f823c80bb0efc02e81ac847b08f42fb405d8006136c32e866b0cb207b4083805d0ce2114432f81f3035e0c3e00a89a080bb000c26d81f900160d1c02e85290af61524187817b028a05240d7865e861f07e433b41ad8a5e0c3c0d6856b0a55159e0a588ac861f0c3c0d6808703ea153c110456580320b2a2a7c0030512198a227c1f509ae105423a430f861e06b42a7856b089d0c3e26e854f052606b44d484d709b60c3c38586d30e0209e411f86210ad61184395430f861e06b22aac05f00c60f0a187c9a90ad60c3a2a7c54f000619aa2a7c54f035a26a4187454f835a07d44c6454b8006197c00586690cde07a41a3829d05ce255a2a0c35b0ba514be0018656889f1b44363423d89ae113c12b860a835b06b411e852b869e149624084ea8357137c26d8927035513ae001866088d7000c4bb865c847b135c11e80670d89118e295805c86230d1c4b4423d89b2135c36f41ad80061994001866b09b608f4032846b035606c436c81ad08c60404188446b861e118e490823c889f136426d85ef061a17b21dfc0030cc90c3e001830f0cbd0d3e0018670847b000c32b80030cca0efc26d823d03e606ac0d886d9035a042c001866b0623000c338834f06210efe11e835d03e62622188c0030cba196c32881ed004e0ca403a804192b6010211ec95d00061994248854b093210b411e86ad09b608fc188872b12ce17c2188c23d0a960c3e001826f88a219c211ec54b0d5a136426b86fd0e0209bc38184990922135c26d86ff085a153c2f8861d047a13ac18842598006197a005c00300fe1962004c1f90441000e004800b00062462005c00b0006136426d825901c6005c1918069061d002e004800309ae136c497800b00120c3c0fe82050aaa1c5c2a0845108d50c3e26d8003122e002212cc46300171a04004c0090006136426d825900161ae438280e3002e0c3c38e832306ae0efa187c00900161ae426c84db0006038c00a830f0dde26a437e8451115a1b1a187c2590d96002e12c830f0016032426c800309b6113c071846d802e232a227c0090d82120435a40c986ae11e2005c25909b20c3c46e83090192159c005430f8de214bc4d4846d02f2113c378852f135211b426c84db0006038c04a8017002a09642b2868f061e135c2b887250d2e007c2fc85250afa144c2f945718de214bc4d4846d09b2136c00180e3012a005c00a82590aca1554347830f09ae15c42fcc71100b915c64d485250afa144c2b884510dfe1a4400f85f380720b7c0bf806905a915c6292857d0a261a64394801f0072066c16f872d0a67106c16c452f861e096400184d909ae118c0bc8533021a09bc353430f8de2096406489a908da05e42b28555089e11b426c84db0006038c04a868f059e14bc1878697003e2442187c68f00ba14942be853f0a26136426d800301c6025448d80e5061e15c422885f304f2049a2aac70b0df2114438740c98de2096423180c90d6d14ce12c86f10aaa118c26c84db0006038c045801502f2159426b83c309b601a40d785328acb000c03b8079129e17e2231c00908c50c3e03d8691003e1b7212cc0090006136426d854b04b21ae436380e3002e0c3c22888cb0e390c3e12c830f03e61bf212cc2590d6d11b600486ac84b3096403480030d3a25741aa846d08a21c92299c3450c4a0174294857b0a66159422880b70d5118961a2805d128625e212cc54b04b2032426c84db000614e2064c4db00d2136400180e3002a06bc045817906aa0324227c10d0d561aa422886a081931a3c03d8345089e153c02e85290af614cc064840d0acb02dc355444f859e124424c842d00f60d1403484d706161cac37a844f0d5205242b245f38daa24ac3444565927e18722a7c703081a1b9a12cc0090d8209644d4854e84b3002436086b104b2153e1aa898e84b3002412c454b89ae1c6229cc0e3002a268a288c5610a250c3e004800309b2136c35c830f0df911b6004800309b2136c35e830f0dfd113e004800309b2136c35f8701061f2544071430b8a221a52004c07b0011033e4f2830e819325b437b40098c4a0022005c4d91295002606480090aca002c38b846d00062572005c00b0902159418589a90d16002c1df810b00ba149c2bf854f0a720304067430b8016159422740cf8e062784067400b80121594005830b0d6e00244d486e9033a01a42a545658aca15ae1ae84788acb03242b2800309b2135c1e1835b0acf063c37945658012135c384835b0ba61ba42f98472889f12042b540c98d6e002400580c913520d7449a830b089e042c1df444f8016002406489a906ba24d4185868b00ba149c2bf85390a9e113c067823f077f120436340cf8016033c0038211033d0c2e26c84d709b627342b3870e819300241ae830b02161b1c24080c90e09))) (q (q (ReplayFast.packedGroup 6 0x10dc25f496d88860f7c37b49178886245a46dc4b111b51c461ed87108def12e421145f38dee1d022bcc5f30af125ae00981748167129c0594969829a10024b3c2c302da10024b1c2c3068512f60f9822081630254058410f821e04fa256c4ad0979257603b8128861701ec185466980ea19a237fc1f70dfd1a4603a869092b707a44e1495383d625f24a8c01d1391253e0aa818286270d1c189447583ea11d24a6c11b124d2476012891c8e730eac39c46cd88621b324a5c2030dc11ace03786b281c3136426d80e1002e037c0338323023201721ccc11b0731236628088d891eb140447a494986ba07fc035494786b21aa2388c1670e2125160fa8184928700540078174927f052c0c147d182921f4249ec2b707dd24c617488a69157118422f863c8be722ac2f9492f84a207042be4579915615e43cf48ab85d222aa1ccc0a1073124b60a6817286270a6c1938312921b094413a48bd882622f2474c15311d120d641a818f121911d620a818488e711cc034847492570eac07f40f181e20142095c2150255249e1cd80dc924b05bc2004705833e1544382492186da129243ac18f10e9229e17882f9114d24760768071007d246e170879692330b843c2491787be0fea3f5c18f032a1faa3f6c18b0fd90a2e14584e892271d041748800922312bc25e490f831e2202486c18b108123fe0c4877c91b312dc26648ab85ee0be4455477587be0ff2215c8d90ee9109e2158493084d1d4e08288248e73116c02683428e6f0a74189473382ce2652398c7310e721cbc07487368e631cc439980eb0ea51cc607680e70e61239e44787868bdb12dc2f6450d804600e415c850d0a29223e17482f1111d238622c84e890230ddc40845118532144241ac835032a217242fc18903161dfa41bc773106e065442f48db88ca13b246cc1890f01234e1d280d701f123361d284e88ffb1ff439f81930fe9231e0c7818b107d23161ef8428917f063c43f48bd86b60b5a45cc06700c6050218dc2a106350e661cc80e28fe323ec0bf42af855e12923f1c39b07791f460f3817a8e5b00cc2004589814a1622395c7f10fe60ddc3ee472989b613a2393c3db07d51c96272899888a7117c1ee84528e47116c02681d688fb003c23e405580620152390c4b90e3f1424267471d83721f4238dc3ab067d1c663f487e301d21ec238ac0a301f91c4e3f280e90f510fb61ed83ec8e2310ec1f6470f803a00e44e386b285e70bcc48980b68e1b00c4029470b88d223fa0acc15902b61292271c4e309ba08a4252815b04a11c160ef852c8d270a7c3494703833621b2380c0850386014a37fc0870dfb044c03546fb810e1be608a806a8def0bc43ff46f586b60b6a379c1f3043d1bc60a681a687df0f6c1f746ef86520c9c3da46e7842609ea372c23709a11b8e00e8329007d1b8621081808dbf07f403546dd811a02443d246d9813e038a36bc0370dab0fe40ba41178802115c22c80548137045c04d80ba859b0d4c16646d388aa094c0ce824a84470214029421d8446018410e46d18756013407f46cd87b20fb2059c50909d102b6059800f01591b2e0fe82728d8f0d7423d42cd854e0b5a162c2c500260b32362c031065e0a8416346c3899a124c1fe46c1826a0a4235fc3e300351af61f183e100351aee1bf84bc8d7305340d446b78a1613a2358c08300d51ab6007816e8d570e8c1cf46a9853e0bec16a4143863e0c8c1508142807b0094038803d04de24ec28e403d81da00f2353c3a901fd144601182e305a6144401c46a581362772350c45b06811a760fb821e8d3700b4057441f871a0eea20ec41d083e1292155c2ab0552129234cc2a3058d1a5e14684e88d13021c344469385fa0b5a226c3f908991a4600e82f1065600e4347c9c7007d1a2e0fc821e8d130a141104687824209aa342c2810d0707dc110468184be01aa33bc1210ced19f601b82c68cbf0d7432f467b86b20b7233bc205118919c61ac82da8cdf0a7c336c35905a9197e27e865e8cd700540574669865600fa333c01902e9199617e82d48cc7104c16e462b87f218aa0e8c1d109d119862b4891c8cbf081423d465d91c605ba32dc29f05b9196620282dc8caf05440bb4655853e0b5a329c29905a519461ad806a8c570a7c17e82c88adf15bc1b3448d857e115c24683fa854b005405842a3854a0a8c2524629805e074419b805289ef081427b82728c4f140445c4625802622f2185c34d0615188603d890e8bf3129c46345f3885e236a2bfc03311b115f626d88e084df0414137457985ee234a2bac4d9119515a62be869a8abb15f42b445598ab215d22a2c5790a8900362bf800c8a1b15fc2ae400d8a1a00322f7c091125917b625388e689ab129c26a45d3894e22fa1fec4a907f913fe26b84fe849b136c12644cd894e13321cfc4d9073d0fee25483fa880712a420143ff89520ffa200c4a90801133e25384ce89a7129c26944d1894e1342127c4db049d092e26d824a8007000c4b8457b854e23322b8c0030cd915ae00186688a97000c3334549800619722a0c0030cb114e600186548a6f000c337452b8a0613a2294c45709d1044608880be8a4f116c0ea451f88b60ce2054c02d015111e608a83d10275113e1e88311822a0f020d6c05d03ee251a039c57d0a6d017611e805d035a000c227866b0cca043c48d80ef01ca) (ReplayFast.packedGroup 6 0x12121c1c4af070606940898618890b0fb424281b308a9178e0a483dd83be1c121c1c383095e044c30a43838e160e0c4b480d70182044c1ee43838706172e25781130bc610ec4c643838b960e0c25f45cb8b960dec2fb43ef87de0dbc11a45f782260dcc05183dd13b203041d589a50791172e1bd81130b9605a42e745cb822624f43028608886f10dc4c643dd8722183a089c11307ba0694309411387ba044c2e589d70bed172e1ee85cb0bed18e600a89e48bef271430b45df8bfe0eea2e5c3dd0b962634217845282270e9406b83dd094e0694089850912d21ca42fb845d093e128c476824d04a2097c12e819d11d201ac1ae835913021154230898a82270e9406b85df044a044c118c0a304610f764e283dd0b5518c6476821e8c5f0944316c0c1072118361848213037e00ec1f782b1067506f60b481bc822703e44ed8065022623c222ac3db08a9182e1ed846108a9181e38a82288bef0e9406b839f0e2a27ba1eec9eb07ba140425b83870dc90f761ee84f706f218142fb80c1072216822fbc3ab0bbe08ac2fb46058756035c2ef822b0956048c1e445ff86ba23d22fbc9f1075612ac4ed8141015e03d4031801305820c8c19d45df93f2237a2eec355077515f60b4822e89ef12dc4e943dd89ee14040d284db094e117427483a507b913de458859e89db136c46f8251002a13b2279c2ab05b913b600c836d02b1130615b8370892b004400a8494895703e434d80fa88d30df42d8427d888e2362107c35d077506960d2820f0a1209f423480d7074a12ac46f89ed0963004433544ab874a035c251822b073e0d5418e8013092b02bc4b1446988d20d8c2d14469834a083c23485a313ae142413e84b10182182c2308495098212ac27644b187221812234c1a5041e168c284827d088e0c361b185fe841f0694107850104fa168c1868453846e17b218bc963006203f2186c42f088e110c2fb8363061a0d942ee430d842612141b2845f0c71083e107830d074a035c24a87150e5a08a4251822b073e0d5418e8013054227444b1430d841e168c0d2830d08a60f7c25c831707bb0d8c302431787220304260430d8b4613dc186857d0c3a0c5c305430d861a1834258846907ba13bc22a8253033a093c06084f2861b0e3c18688db0c0d15f61b1864089ef083c2d18457009215f415f84f68afb1cb406083910afa0d9431d457d80921cb4060857d07220af44f186d30c1915f6024845709ef238c1fd44f38722236c30644c18982139427384cd06f20dcc4d383c8898315f41fe82251311114e0d284b907be115c13e80490e5a0ff41fd80d1057a279c279814b09ee1092216c9ef073d083e0d2820f0886111c21785a306c60d9431686310bb90c5e1868452841f115c10780d7092a1c54024865d08020af44f1822984a21b2c126420f841e01240d2827d0982115c24a865d08020af411484a3085908a61d5831711bd083e2d18049034a111c22b8443085e030410784a1045205bc20082bd13c5083e107839106ca177a107c20f0c620d943174631842612141b288aa841f0e443188461041d27e60088317802a0c5a4fbc01500320db24f5c96901ae275a4e8c9af07fd083e10784849317117c325472d88ae262c161872c939b018c1e0496984c227320d2c1a5095e25a41b18608938f09cc4784969895e1852488c355063917de1b185f68e170e0c48846318da618c235dc3df07fd12be25786ba8da71c2c23483dd0da517fe1b285fe92c703e407e808300a524960088019058d15f624a857d07f9238e1f183e113cd1cb624a845707f60ff415e88e313cd01261d584570092258a279c9d102de138e114824a892b12841f188de885b12a426d89e309490c5e05789ea834b09f41d58457034a035c18b84f9049a128c250822b073e138c02482c30e5a03f218bc1a501ae1c541d5845707820c5c1ac835d09e61aac15e82bf0586125424f84a306d6006c12888e902b610b422544f3862e0ce20d2c3b9034a0af4161827d13ce13cc00a836d138d243e4f1824a834b115c0d283b889eb21ac4878788834b249413e83ab08ae0d0c4b48049092e13d40d2824a92d30eac22b834313ee01244e389e6834b25a40d289e693ef127c251836d0802034c2be49258032004c1f0892493af098447a835d13ae0eea4fac355063d27c6032826911e127be1aa83c093db237c07c80fd002204c402949eb93b6093408980f893d3278c12649e793c6006c4f2c0d311bd278e114822b00352736126849713992786130829093b703e407e80830281276630788b10c11275e08d871493a7140437249cd8a0a0984478824f139707fc27f44e381ae09f418c84f309c6006a4e4c2a10639271e25484db04520f8c25249c58966118427649c38886134a4dbc131052526b6060824c93170fec4c58402935710a4212835b05a91c56032812111e109f62548457132508ce129812304f906f611981bd00761c524d3c0a3134b048c07c49a185420c821f3c3e70949237e12888df049925a60d483e312d1264e26d88b2931f00dc164498d82d20fb235fc40307fa0b0c35f498b894215f2157c2ad055d26260ae822e930b0a9c1a9831c930312e4216497f80ce09ca4bec015002e06bc034832292e30194033897092f3005c00980ae92ef129c28384e882b7056c0a683fc92e306bc00c8322897f)) (q (ReplayFast.packedGroup 6 0x171e340871884af17ec12b85f0892b171c24a85d08b37166c2d54581814a16023aec3ab06711c3e19583270f710d6e1ad894b0842006416e42cb806e0b2a2d9c06f0e1d06360c6884f10da062c3c5418d8b66064c0c6875e8b6720cc0cc876c862b069418a459b8b66166a3adc18d03261da2215c7fd08561d240c787f888571f7c0c8873c832f10ac0cb87c90eb610ac0cb87c90eb9065e2158197033206343b5475b83221d6a411c2e91235187e16480190c3d1f9e008801905911f8601a89d48fbf064c0cd87f48f97116c45942eb885e0bac45347138e261f7a3e3c7c7104603ac3f247c98326066c0cc88308f8b03ac3e447c381d204a235fc4570d7d0b36166833e8e5b006400b822c8977115c1fd43e789ae12ec1f3452b89ae14aa392c0a50b051c761cd88c08ccf00dc33382c8872f01ec30242ad855a0e5c191471584c20a3a385c2010fe11c1622c83fc8dcb0bc444345eb86ba17aa256c11b095910ae372842b0ecd1b96372818f03162112372c839032a2182369c4e701f51a6e1d083a901b9175627381d687d7059c2ea43db81860a8402e42b787b60adc1f5420986ba0822340c6d30d021a6a369c0ed0d351b2e07680e70f851ab61ae84768d431eac3f080e90fcd1a6e3e580e70f891a0607588268b9b059c0b085cc8cd7024406541a782b2069a18dc35507360c6a334c38d13411976174880a8c8f0414306464581c214ba320c29d069a0b4a31fc01d007118f608f80be8467006400b82328c770f7c22183fc83f7054c0fd817e8c73061403280be8c6f0d4c15382dc8c5f07e434f88b48c5b0a844884565840606120bbc0370aca05da30fc03702ed186620684091131185622d821c8c27106c34945c5803e023c07380770196171401c461185ba00640c1460f850e13a2120c1670d99089e11382408c1b01dc09389730071182e3b6840d0f0d181e28289e0844b013411244f1874e13c213fc3a504fd165e22d8966867b11642cb433b867a139c19d460585e227ca300c219042e01aa1f2c3e505a917de47280ae849f12ec23884fe83ff00d416341bd89fe07fc0de824f013e03722f5c1f90df50996132826300d517a6281826309fe07e439245e183b6076410b81ae8b9f0b3419c45cb88060ff41f082c68b93247c02e45c5925214522ddc1350d4d16ce12b859884e30484138459787c605ac1fe415b82b606ba2c8c0ff01f602544d7457d90c6062c3c144ef80ce0c7c02e44bf8036034c4f4411d823a13aa259c8790e3a20f2256c1210499125612b85c4891313ac08e805c890f13a44e080fa890b00dc1fd4455805219a221bc11901c510c600a86ac876303ec07f83b1012a261c01a805d07df0a8400d432186420f8415084008763006400a84d901c6245403380c3818601721d6c20103010e0612b85ea84bb09743af88c7106509761c0825c8727080c0c0439190d621340c58788870306540c4876c862b1e2c441818f10d9097e026871a84bb216c4638778846708b415140af806a02ba118c09701321292114c237099d06960d2885b03261de2112c3ab0d4106960c8819b0ed905a612e8680825f05a4097811307520de428588f2833b0d6418241339186050c18a88ca825f04bc1bf8168825f04cc0978225034a0672112c3db0c1e08cc11283ef0c3d069608983a901ae1c5411483d304bd06760ce81a5078616ec034862d138d069608983a909b6035c11484a3044a123c13f84e9066608c407e412f870205a4099812f0726044c0d284970c0e03041c885c8825f044c0978497034a0e4a1c0c38102d104ce09985970266044c0b48485072504ce0b483ad0226140c1bc83a907ae06741d983af026616ec1c880c1090e093436f8250875b05a41bc88d9085e2632068c0d107850e4e1be859084ff035c1cf42739102120444f426980c2017c139422f86ae01aa0b4c4bf045e05a212fc22b01ae12aa119c4890966187a117c22502ce08ba0d2c507070a1b920b4c1a502d209a4119843709820fbc322423381ae237c08983a9092905a60d2827f02d10676068871482d305a408981350c720ea430f819d0c5a12aa0cec25f0bee17820b4c1690966118427782530496067422a41698bd218dc08983a904260eb43238373014608cc060839302d218321d6c11301ae093412881fd07620eb21c1c4b90af909fe089827f026a0ea427889c50b9616ca13fc4ad0226172c21884b9138a0ea42e883830c7a18d42788213024609fa218c38d094e10c22e5c2b508721c9a2bec507070a13b622284cc895b13b412f84ac89e3141c1c283d684bf035c126825d04be0eb2276c12f095b17242fb8610875b044c06b88ef075a01aa097c63902260ea406b8229025e12aa242c38509ed06960d282690982182221bc4c10c7d09a608983a909b611744bb41a5834a18b4089824d04a223bc13483b30dbd10c631684ec834b069430781a5022617244c6842f11b20e1421c86008467093411980f8870710c422f8484837b099c4e5824a834b0ebc089c1a5037a044c1bf8383095a186a1f7c99704a626b41c8438182d20fba0dec5cb022606f41c084ac837b044c1c184370ba1044e08981a50c3206f408985ce837b06f4243c2250af906f60898383037a044c30f860b033a18bc30741bd8c3e035c128819d049a094c1d281bd090e13c22fbc4610876) (ReplayFast.packedGroup 6 0x600083490f6e0014031834b0f7e0d1c00387b90f560a9c41386630f79001e1a487b706961efc210810e8003001c00087ab001b09ac00280610e5e05fc0c289090f5206643de841b001a1eda000c26b0f460014036872f031e1ebc04387a7020a15a428980a100022502050c00500da018c397860500721ed417b82e90f761aa43db400784d61e8c002806d00c61cbc3d9810d01421eac0c980070f79028605087af0f660086397899d0f520084002894504d61e8c086806d0332268c0fd87bd02aa1eb420c819f0a2e14ca050c72f032a063c05087a902961eaa050c00500c21cbc0c7815280b30f440f540078ad225644a0851312f600040038605007205ec3da82e9080a1a4c3db405785be15ea002c0050a1e00143ef800500b21cba002c7af0cbe1ef400280570f56106c4a240578f5e02d40a380570696051202bc7af0142015c3d681e70ac6091c3d887af0d0a1a220a3c7af06b2001202bc72f0316194a002c7b70692158c02b80b512461eac00281470f5a088400481f70f7e1ecc344819f12f6254a0a3c0b50c45001602b80b512461eac3db8005028b1efc0fc806a800b0d2439782e90ac602840f7818b0f521ec414482810f4e1ecc08381450f5a1a540cf8955000a0b4a02bc7b700d2015c11080a1028e1eac357872f03de1ec41408689061617ea0a3c90509ce036e0fd899d03b1015e3db8069043e0d14034872f00ae02d40d8828b044207140e687ad0f52051c0c587ab0f6222dc14087a701fe1ecc03b810703d214b44a289a30aa205f44ad80da851701a411086750ce60a2c3d840a1814200243df86810f5610343db80a100121efc1ac80b50c461eb420286370d49028634087ab080a197c3de872f07ce1a2c10f87bf00d207740fb840d0f6e1a4c3da80230142112c47a872f05e222aa050c72f05be158c1a586950cca02821f3c0b5042e0f9c3db835900d51a0620289448ca307e4328465f8e5e064c0cc87fd0f55196647d81808ca71ebc3d4814583e605122fdc3550f71036e06d87a4850b0d241708652821f25141ac87af05ba00641c9876a816f0a7c2fd40a18f921e9a02cc9070d01015e00b80570f6e02843d28059068a0d3432c40598ac6015c3db826b0f460ddc3dd80b70f5602843d28059020a04343d387b307a21cbc087818f0f5e1bec14288b8821f0f440308069089e230413180d5021d016613580590f45184e1aa86128cb31ee4309c39b0645143e36e87aa848f143c3e841eb86aa1c7205bc0150ff205fa050c26b0f46042402b87b7048e022c2b1834912810166123808b1281015e1ac801705aa016446885190e5e015c3d580a10f5e07ac302819b0f6a184c3de40a1802a19640fa86e080af1cbc02c88d10a32063c05087af00ae1962050c1930f7a0bf432f405984d61e8c05b805902121e9404f80a10cb21ebc00b86750ce60b7420e876a816f09ac3d1808b016d196613587a3048e005c41881f503ee07cc3d587b30f5a043432c856312b120c613587a3048e022c05a806b00da021c3d3810512811b861a586e10f7d19664bd86590fa1209e0c9872e8dbb063c397426b816a02fa0d7c24d035d091e0ee801502fe005c00787ab03da07840f387b30f5e1eb4397826b13c6091c497818b0f5109ae3d581e10f5e02d40ee86dd03da1ecc03581e70f5a0054475821904d51b763d581ef0d5f0d743df46a588a21ee2299c5630cea19cc30287b5054600e416f82e905f21edc29987bc8d2b144c2b486898d4a1eca332c07700710f9e20283e7128a1eaa1f3c405081a1efc1ae82ad83f211da05ac563055a1edc05a87ab07ce0d2c1a387bf0f72047c08d82a70f461e9439785ef032623443de85190bf6197e30287b487cf1cbc05a87ab07ce02d43d5865f03da04843d9465f80ce0ab43db865f0f7e104c34987b50ac604044ac85170c09197e2b182ad0f6e02d43d5810100ce07bc4ac85170c0a1ed414f86648ac701ec39743e783261ef2156c2ad023e1e8a156c349016a1eac08081150f4e01fc090811b0f661b740f6894082b305640d741eb80f21cba05ac72f00be01940bf814b0f5206543d782210e5e1ec40ca87af05120a0405a87a682a705fc3d540b5816a1ef439780770f660404032890703f606143d487ad083610543db87bf06a2067c28b82e90a4502d605a872e828b070410f40b58d5e06640a587a8801b052c3d487a303d608040908145080a19cc05a8153001a1ee20a9c06302a605541008121055a0f9c2aa839b121902d63d487a3028a01ac1aa87b90e5e003614e80210d2a0c2c2b180b5001907ae0a987ad02961ea40f587bf0cee07ac3df81df0f5e1a2432f47fd933a1ea23fcc1f50f5e1f7e101876a8d131cbc20a81990f79197e344872f03161eac030865f0f6e1f7c0c0465f810e1e9c397810500da0ba429185130a2e15a40cf81eb0f66197c3df47df8032018c16e4689868e0d243dc86370f6d11d60e0821c8477041c0f18568833f07a44ac417d82fa05540a9814b03a6092c3448153002a1e9c0d887ad047605141a4807f08ea1efc0f5819e88eb054c0a581d30f5211d43de81990e5d067e0cf895f139e041405d87a28f930a243d8476b89021efa352c107021a042c3d387a30d4a1e923b4c35505591c661cd88dc8d0306543d445fb85fa22f22f8c04301fd174617082e90f29)))) (q (q (q (ReplayFast.packedGroup 6 0x110c2674393875a0e4c47a44bb867a006c0b684ba874713641d186948a03129c26b85010f9514a61d58457090d0fbe1d58528830306044fb8658867f0fbc19f43bb8e761f941dd86470fb91e7e27282948f2f01341d586d10f2203ea3cac87b108e06543c14791812a02ba3bdc0af0685086e10d805a8ee700644b5476f8cf20c0a0d3c991034d1dae41a82630ec51cd602e828104791bfe25483fd093213a2190c32100b91b7609a83a90d961b722d7c4970bd10e061c082d104ad15f62be8846873b0e7402d450593ee23ea131c83511fe1dc20d0c02f0341093e2828263049d143e28286ff0525123e008804e833b067428742b3856616da207c48f0b5d0a8e151892087b30f64207465d8cba1d222dac5b50e690a2e2cf85a50516168a398c06912fd1c3e26c88cc8b5b1e4417488a2824b04942d643db89c2136426f805d07b61daa372c76f0ee518fe31f82f705da1dea31fc6e50efd14be26b84db0bea13ac31f896e82f3040c082852f02f214e2350c6a10e6116c6174882e85eb1e5417a85b08ddf1c3c37788048e7b1cec0c4873c8f2b16c417682f70f2d0b2600b82c88b631e5417782f10f3d16be2d783630b611a861dd818b0d4116d617b82e90fb1123e1b283610b69102e3d4876c881314242474407880e1024205889a880f219c203886e8edf0bdc176876e8f530ba4433479591520be43ca47a7934624dc1494765906e217c3b2818f10851e963b282e910a5108621086f48f430fe406947738f421dca3d1c2e910951e8617888708c3f0fe430f479990661f3c0db88588f270bdc17287708eef1dcc17488728ed70d0c18f4417882e091a31fc20513050bae175863e8ec3152c170856a8eb71d6c17c82ef0f091d6e3c582f111291cfe39f88e68ea7110c390473f911e246239bc4d9074a0f9a0d7c061035d1c5638a833a8e5f0fe439c44bd8d0a12f434946bf83b226e40ed46b5831e20b2351c18f10f514ce39c83ef00b504be1d5812e8977090c35f43b189c20ec2121c3e1097507f612181fc8477040c35a810502f21a8a067c4df03b6033c0ec42298a0e08a20dec065037908ae2218532814308ac0504029840e00a20f3c01103cd01f603e823a8097012c01a83428e530114495471d84c213fa365c135075216ec04a80fa844713940ea41a18396088a06fc4a3092e1fc406f40d9802e003c48789e903420364035425784ae1872350c6a10d961f1441247158026013a175c2eb05ce0bbc3c9423384660b1a25dc2bd09750db6218890102de0db40a84713805e00cc07f46b787be231414f89aa8d5b0ea435b45bd88b21ada238c21d0111109e31b833a824b162c09285bc884b017c4e6411d835a04721f2c427084a0d641f241d783aa19cc0eb446f88e211bc0354603809a0eac07d45f58a162662225c13508950e062fa83810c0513fe35684fe8d3b1a74148470389021e3237fc08904c91bf637e8329064e1f5237ec89106561f5a11cc239021d1be64dd80fc8dc308e414a46dd81c603ea360c72d048d161605285848d5f013c19d412f882a04ba352c45b11a91a5622d80b28d27116c02681d8856f10ec15b44bd810e12f2345c89710d6103444f46898fea1fb439f468783162052342c04d08b6076a247c4b909a1069e2528249034d07f60fe848e8c7f24c431f879a8d0320fc26588428a070afc25d43e387c6052c1fe43bb8e261f1c07680e70f8106ce0d987cc86a30b841a8431d864a0c721a8c29906a2255a1b5c50307750da61b583690035140e1e1850309fd19fe43f8377103119d608a83d68ce700bc0ba46638cc6040c084880e8cc71d4c406461991421864436465f81ee03fc1d2843683bf077c4ac434188c20d0206fc4970942109203ac11b01bd010603a80408ca706040c381f503a518ae01b862a80830ca41a380408c9f07b40f48858891f125c247849d0946056205cc09d017116fe08185be8b8b040c2e2463f85ce208a1d8c4db076104be1f4812e8c0b063c38144fd869a1cda104c4fd041117ee037863e818723f404a80e109c2005c06186ff01fe07dc33f41bd84ce06f22eec57b067d17560b88175029a1752078c08301e105161cd81448ba300cc47b45bf80e21f0a069c0d305ca1742069c0d305da0bdc3c940d381a622922b3c2010309158e089855188b6264a299c4b912da23142b387748a5b010c044450f860e196c1824475888a1c82234c35512f20c8a225c50b07520f5a20cc3a70a55105622d872887cf12a4470434188be193a18cc3a308ae0c6415e834086ff0dec2344345810e0502155c72d05550c2e0b383ec854b141438a428b86f6130213ac3c301ae09d2135c1050251097e20a856482ab0d540aa4251806a25e41644029807606d42594027803a009c0148760848f0aac16a41ef80220a920f5c2010d0d079e00a8019124a1afc16441e1814a162a0e2c50b0e510666016805082fb1af41ff417b82f621dc42b818b0f4105ee3ad8777033220ea0aac2a10645054e1aa86f8828f0dfc1bd85be828b046c2ee410f8a161b02069c5d105e21e6205ac459080102860698251038e03da02dc45b04bd008610286fc801b0cbc4d040078676116c46e83a30685001604281c30de50006000872f000a1eac0f081ed03ce062c3d787b30f5a1ea43d8828108e90016000805b001a1ecc0f180210f5d) (ReplayFast.packedGroup 6 0xfc1b387f7068e045a08ec76d008e21ac00e810b0cca146c2ac851512ca0f1c02f832b08aa098c48e811c819f033c3fb4047808e1f3c0bc88670216018c030876d019a20ac37d885b035e052412e81c7038221920e3c06300c220ac37d885b029210bc00e810b0532071c29089550abe0a1415c8481096a0f620e3c06300c21bec42d83d1003a01b4359803f036206d40728859027a1bc4152844e83830c042ce41af864a011c3e7819b865621940adc3290c5a21a2066c7cf0eda00741a48379021601b4091815b0112148429d85430ada15cc10385fb0a26066c43280cd06ce16fc1928329035b20a4093c31b10d103361a4806d078a235c1c681ad065221a41cd882901d2040c09380cd0ad2095413d41ad80da017c48e803f09fa04720cdc32b123a0dca023c179010a1db442d817b10ca00c412e819b10da0c043b280470c3d05ee042885b0eda219c1a4806d00c601842888405090211dc437417980c61bac376817910da05ec3e780850357120c42d417b8dda1bac031817910da251c0bd885b0eda06ac23f886f035a13cc27d88b4835b2194195803b10da042c03686eb0dda10743b4886906760d1c1b383c5084a17b421f86088357056c2b9417b8dda1bac031814902f30bfc20b867082d7277c40b415b8216145c2fd4159890221ba0a4c6050ed90506085806d06ce0ca419387cf10ca021442d81e50281050e04d88288283120c43780b710d904ae0d881b9036a20cc35c88588217018c16f810b10d60bb417288651362219a08ec7f7022f033c434410b8816018c08586a910c9042e178876c81fb0fe433340cf81ca03a44148095124d03261f188ac80f314fc03c83c70255031625483ee816b1424223848c810311cc450405b89720e2a024c4b9099900860bd82ad032d003636f894906d5002e24c84590016090c1fd82bf09b2126424884d70a6e003418488dd0646000c1ab82e7084622ac1a7400d823a0172005c4e108b2002c00683f9038e0d0a006c00b093a1264248849b08b2100415e800d03b615d40d6400d89b2003402381c300ba005627584810cee0d3a005c4990b2e136400784590016076408b8527001a06b2005c4e108b20fe41a1800b008e003c4b0845909c20fe40d88339002a0314184864504b213ac00180810a920d3c1a4814906ae00841df823f02160f7200ac00f0169002e02d800f12c2116400a80470362012427083f906720c2405a80c509d6191412c83bf0016000c2a4823f0692178a062c0c9069d02d64b085248093136427083f9067223744b080490e2e24d4062896f0e121b2411d87070dd2103403f835080b705e42a04049840a08ba00ac45909c20fe426c8067002a005c1918338802b1164007874f002a258408a804902420a4a024c3f912c20454270833906120a9c36d806509ae136c19283c504e2000c27583bf0ec21504005834900fa15ba00ac3f909c211641a1400f8952013400a86d10c06025400785510f961cdc294843700ce0f6a007c0150da2180c04a800f135e1a4a007c05b09ba00543688603012a0134254800f0e9e0af418c8225055e09244b886d8801f00543688603012a003c34280cf00921af405a82bd0036068c07e40cf8d0a07cc00a860300b6137425480d7073a056202dc0150c06124c06780b5057a184c02d40fd936a038a067c0cf002a1b443018095009a1d3c15e8319044a03f44b880e281fb00543688603012a1a0c067c4930b2e00543688603012a1a4c0b58532802b013422c871b002a0d5422c84a902860f4c3874015801e01341d584a91172016c00a84d707de056c19180cf067a12ec06a83b701fa13e41a28141012e06bc391415b857a1ce2067c00f0e5e12f200ac00f11720c42007c00f0e5e0eac0268685002a1b443018095009a0eac22c877a802b116425486970936124424c849d019e0c3c2008015015e03f2007c04d0756116419e82430976056c00785e108061bfc25f82870f2d056e12184bb02b61b4404a860282b70eac25486a508b204b40ad8723042e1a5c14682890c02086c24884990a6e0d3c2e484cf06a6108c1a0415b825a013412184bb0d9605b419e83ab09521a9422c81c102b601a402d832306d20354216415b895206ac0ad860f097d1e3e03b8660880312a420084df09491d961fc82c48b5b16b417b878e831306243b2477d9042132c40f4757870a06722d8c5b105ce0be43ab47778f261dda1a0c43f06811dc61c683b88e271c4c0b747638972270a341c1a3009214ca1d6c4b90759080e1ef8443097226ac483806904060b544b642ad8d3e0ab2134c2690d05175e10a85d68eb31e9417b82e50ec5175e10885d68e9f05b40b5801a8b6316c43ac41918e9e1df43cd81910ee11df60cd88748e9f22243be819310b91d361d083c28e0b110c38241eb84be07aa3a5c16113291cee0c587868deb15ec48183388a3f142c28f46c18d820b5228fc4a90f55013e19d851f01f2013a343c4130de9098e1a383270c41091612286d882a327dc0a841898d0e1cec3a5818904c60ddc3a6474b8ec60ddc3a5473b906a06540c788108d0f1cec1bb88130d0e1d3a3d7c359048d1e3e172878e83d707ac47a469f80d21a7a3d6c1fb128a074a164c00f05911eae22b88ae8f5307dc47a473b84c6210232cc5670aca23d2323c9b1112d10b61d2842c875b)) (q (ReplayFast.packedGroup 6 0x974379879880af0b9402b8866817302dc43580090fee009443483290eda0bdc01140b786f200d4055c2b106e100d601a8864805b0e1c016829f0cda1db403d80090fee007c16f82fd007221b428c8545015602c6019848308fe216c328886e81570f1404cc0090fee047c08a811b102e20ac41480e704d500b61e280090fee2194016809902021db41cb807b0a3215141e8811b105620a40738128813300b41e8809881530c944c2409990ca0f1400487f7105601fc3b6839700fa14644348545017e205c13580e70e3220a203ec3970aae098a016c865078a1db41cb80a90a360c1c2ac826310d20a9c1a98637082621bc1a5831d0c4100760d5886c801302b400483c501ca00743e780f501e620ac4148103005a219403f81290a86145c1cb876c80f30e3446e402d803a1f3c07a882b01e620a408180e500120f1403f81290a86151c28b8559005a219c1a486610eda102c291806f041620cc0d0885a805b1db400e87cf01ea20ac0798829020600241e280e500fe04a42a385590a86145c1d480330dda00b429188330c5225dc03781a1062a0bf4226406f864a0cbc0938366805b0a7c00e87cf01ea20ac0798829020600241e280e500fe04a42a2802d05be0be443681ff0c5601f430180b70035007600483a901ca0f1401d807910ca1db4037882b003a0b7c04c840b09ca0a7c2ee81fe81330ea41eb8947081501be07280ef105205ac049876d00de147428986e30bf621a404bc2df0af6102a049c93b0bdd01e607280358d221db2011c5fb00de1a3a004c00910ca00d44ea8817012621ac011837710cd008e2d1809310d60f1c41583590622189c0a3401d80fe00742fd85150a3225942a2803f0dc616fc19281ac801300cc004882b022a1db4067813a801302e43b68105012621ac1e3807f012e0b7c0198023072e01e428c851b04ee15142ac826b01ca0264310834b042a21bc004885a8127042c3b68093015902660198325065606643e7409381262194415809705be039434887cf01e620a408180cc812720ac04980990fc2205a04cc09705f6219c1a4876d060201fc16f8105071217b408b83b9071a0414072853d0cd61e444144093812e0bec4338349060200d4415807f05be00cc05580b10116026404988290cc60e242f683b9071a047429e80cb01d21f3c33c832f0d5504763b681178a32118c0ee85fb0f9e0c544d9818c8217025c16f80330216219423c876d00f6039407a80ef0f9e20a400e85fb0a2614540398965007e1b8c1928869015e1f840458817021219a4065410b8eda02b4067c0e501ea1a443e740cd80fe00cc3b68023072e1834289851904ee1514094835f0ad20774106822110b5025e1c3837f10d501f604c8097053e1bac376807c816f01dc019883303ce065405b885b10de087c1a581dd08c502a61cb851b0ab2098c05440b9933e205a054c57b10d1027e233886e812311fc43740838222205a03ec8cf05b101b64ee8816808f0d2c2f5886e8067011c085806d006620ac066807d10ca1db41cb80230a26145428c807312ca151404f88290152115430681290f9e0f1404288d710b60e3413c80cb10c6024404140a9819e1f3c019882b013e20a407387f7008e025c05c80a8813f01f4432876d072e144c2ae80b9008e017c04f80dd129a04aa067c07d10ca00cc3b683970a26157405c882b008e017c07480cf105221a404f80dd071a0c4a05cc1171052039403e8865008e00cc41580cd021601b43b6839700461a4428985190c1a1f3c0398545010a04a442d83c504f2235c431838d0172032c0488816822f039403e8865008e00cc41580cd0942125c251806d00c21bac3b683970d22145c3e7808502f6010c022885b034e1f8c42c8869068e077a03ec07d0ed90336083810510c6020e05c881680fb00cc415806300be047440b810500fa21ac1e3837710ce0a7c16a82fd022e144c28c851b0a8a15644ae80cd10d2020c067c0ed019d03360368347028215a203ec047006620ac4a38867019a021442d811d102e04141a4806d0062052428b81df10b201f40fe88628293011c12e8117029e1b5203ec0331056251c43380cd010a216c1a4810b00fa144c0e08116823b011c02f809d017500ce019886500c6018437d885b00be1ac43e7876d023a0c940ad411d821605e2019c06300c21bec42d805f0d621f3c3b68047092e128c085806d0dd61bb4195811d10521a442d980eb036206e43fb8833012e00cc2e88657052e0fa4286411d80be018403186b10f9e0cac37d885b0eda042c08e85b282570e34095411d808e128424b84a300c21bac0d881b5023904ae1898868823b069c42c41178eda042c2fd80838f9e021418a4079878e14d43324047822e1f3c042885b02b204744338349022e1f3c023886b0eda020c415808510b601e4104886280f3041c03e8078823b047443281170f9e021442d8063053e0b5417e8148823b011c435876d022e1f3c041882b078e021442d82b102f60e5c28d85590902098c4378869054e15ec33d8413060d045e08e806300c2045c41586fb10b61db4085812b0b6505e62d981b1037206d44198859006e24b41fc8148824f0d1c434411d864a066a08bc76d003a011c435810b078e199428a85190a3625942a285590b7e20a408e8865022e0c941948126822f042c036805f123a) (ReplayFast.packedGroup 6 0x1fcc1f68588820b03b4003837f016a006c4a2859d12160b6c3ac877702c2062c2c087468203142426684b901e303a42ce401b8a1224040b8804905b216743d080e8800f001c00d4041832201ec215401b8746142446484cc800f006c0768041016a1424078804907f224fc08081cb000e1e842ce410186fe167408086e5031e18fa078c041020a13841d184a7019e13140a8801b0ee6263c0ba802f01e20436069859c82031c943a3401b820a010427083a3019e129c00d84c5088e11140a881750dae00bc21383028037041402080cf0a12133405c84930a060c1c4a183350582006c2ea814d0502243c2cc87330b49010622d810509c20e8c0d880b5019e1424253863d0772232446b88d90272042c0888281021a177c47a837f0b3a1a1c08085ad0eb2034c3bb8165066a0cb40c581ed0b6a01043ce41118a120a4c0c4835904c904361d183b911b2111428480cf11920a0410b84fe821714143d3410983f625140ea40cd8e4a0332082c3a3094e1a941dc40b581da033c28484a70756158c05a81050da20e8c02682890df2250c3424105894e14242b1858f0e96166207ac3590cf611142fc40ed819e02b405a84a70a1203cc07a80a30ac603b4081c9950b3103d628484a70f960134342873905120ec2076c16113360faa05ac0ed016a0dfa079c0ad135e10c44a1800b0f9503c62bd833a81df169436685a681db14242b880c48153111c05484cc804f059c2db40018002009c1dd40eb8dde0cec2cf40e98af2240c17a40e785960c0a070c567128a0a3a067c0e111b6033a070c4090b4d033e31385aa819b1a243f5873c819707e43d440c9888e17b205cc2430ee5022e25c84ec80570f7c221824f00560ffc04581e702fd02de15a858881630ea41f3409f888e027a054c4930a05027e1c187568133097c0644097927e1eb2049c3df0e09024608c824480ef122c07084df09c2137418787130396121c08c84d9137a05d403b84ee811f110c35d402b8886080c121802b1201002e26e800a811b1e8c3af408b8972110c35b83fe810317b4040408385e2202203fc77909961e02024c443009101f61d3841480f30f7c3ba807906d901ee2c282d103c101e624283fc80ef002c1f340738d461e0a037c4070c3101b60b381610bcd01660b4824a80af0bbc3a14047824209d201dc4a90b7900e61d38976806b1e340c788848067182c3c6402b88b2245c31d822b006e14c2012c2fd1205008e098812d00d5007e272869d0f3d0076012882b003a219400f802b05fa21b408a80b0803b02a401582df0eda007c00e886905fe0bec436886500f60c9c14d8022805700ac432876d005b0bc42ce402b803e0a7c16a8359003f0094415811100131db4015881710ce0ddc435840b004a20ac1e8811500121fdc00f801d10d2219c03d80390a2615842ae864109fa117c1c6820f10dd00ae40b8325003a21a4012882b06520c9c3e78865006203c4414802b00f61db2015c0090fee1db4205801f0072024c2894025803a21a41a38025005600ec437802d10c6041c012886b00121fdc019876d003e01dc33280350a32193c2a28949078e026201dc025005600b443181f1020e00243fb876d003e01dc01ac9390cc900b6012886b003a21a400487f7006600d403f83c70f9e19dc437876d003e01f417b866510ca146c24080310ab2216c037870108a22162015c86b05be0bb417288650cde219a012c025081600243fb876d003e01dc01c8513127600ac13788168057009443380090fee1db400f80770072144c08f802b0206050a015c01d10d20d3414e856105a600cc2b481dd00d60d7404f4025803a21a44a38865053601fc193802d05be0bfc3b6886d004710ec286401d80121fdc00e882b004600943e740238046219c00e882b00121fdc2bd871905be20a43b680790b89008e00e882b008e0c9400487f70046219401d8829011e040c015805706aa00cc0ee806b0242218c32781e310b6070c24781a880af002400e803b008e0cc407c402b85c20d2414c807f005615a44ac85770ab6255415c828502be1b3201dc04706660cc401d86eb0dda13a41e78144808f0d5400e882b00121fdc04b804710ce0ef43f1838d105217143b640478eda008c432801d105600243fb8309072e144c0398047078a0514414808f0206039c1c780ca808f008c43283970a3215141a4801d105601fc00487f70066026403581dd008e20a41cd831e808f040c073878e803b008c432803b00661db403d805700b2219c1a9857b05fe21b40888817003a01ac08082f2803b00ec02c886706a615ec17f8111102e008c432876d072e145c032876d00f600cc0368863021a00740238623033e2162036c86d040a024202cc083069200ec01188650eda0e5c28b807b00660f440a2815310520774084895880af00243fb808b011a01b2011c03b00121fdc02b87cf004603b4075882b00b220a202bc05700761b14180886d06ae024202bc32f139100ee004803b0f9e02dc197805710c902de31688650153002402bc7f706de21aa01dc0090fee00ec41480eb004500ee01180e5073611b44a6403580121fdc012c0ed004700d400487f7004a02dc43580b90542015c3b6802312a20c940d880a9007600dc0bb82c707f20c12054c0090fee009405b886b0172015c3b680a9004500ee0d8803b0066))) (q (q (ReplayFast.packedGroup 6 0x3600680e08043034c181859c801b0e140108671076626c4020800d070a00841d9812080430f4400684d70a0e00841d481410b21008600684d70a0e00841e581408043003426b83af096e05441c2859d0042039c01b802b01e9008600684d7075e12dc0a883850b3a00840738037858a00dc16483a708b60cfa010c0ad001a0e142ce83790362039c1fc85ed0b6204140f084330c7a01ec3be803d0fb5003600683a708b60532006c0e1070a00340218085010e0864031805f004226c42bd82d5002e25e404183a90be1020e1d780dd08a6132c08a402181c20e142ce800d0086021410c805f09ae141c07382c5124a239405780930162194c05d8009020a078422f8020801316742658913011a002403d873a808700341d980cb00d604244da400d896e010c0e98083075e0ed4006408381c20f44044804381c20f2c021405781060be402b408381061d220abc3850b3a004c33680e68087038425b8507008605640af8229099607ac12e404381c2010c1c283af0a0e0ecc0ab8031058a249422c80930b960e4c265825c82af167425b84d701ce055c0de817482af1674073867109ae12dc0ab817b01be05fe265841b04b905ee23b841306b6065a021c38509ae141c05880430a020b1408fc3850b3a12dc26b83b5023e0ecc237806b11ea093c133823702ea1cfa08fc59d089219c4175410b823e042a079c11f01e505e608f82aa80f3047c03c4177823e1eba0a8c11f02a105d608f86c082d7047c0c04169823e0a8a06fc11f01bd059608f86ac825f047c0974163823e10620afc11f0d49056e08f856282b3047c20a4157823e091a0a9c11f0389053608f852a8293047c3854147823e1f2a0a2c11f0d31050e08f82308283047c0e8413b823e13a209cc11f0949014608f86ad026a0122025c11f075204d4285845b00fa01443e5804d0c06012c18781750d7d04de44c81930f0d04c639f859c825b10cc2ce412b86c21672094c2b50b39049e1bc837280fb047c03e412385da1672090c77305a9047e25380ce823b26bc37c40e98752136c4bb400b8016142c39b80b10bea068407441058cba0b9c0824117843a20fa05bc0ad109202dc3f741158b8e1bf42c341118c0e033c086c00107a20de409183c90b45039e07382ea805312cc01481b30fa5042e26b823282130ed430041058e8a0be440541018d6a1d5207ac443097208a2005c3a7001600ea077c8e5124a08b2076c211042a176a006c3b3001903ae49f810881d31164005832081cf132c39f40e1800213da03fc07f0efd00a62598029036e20fa040c5ed0e4202040708509052a251400e819308e611fc3c640e18e42142407083150a121c7c000821901ce073424884a70d2e0f5425388c90e1e11e2073c5090e4203840c640818e4217b407385ab08ca0202073c7210bda17042308080819f12bc2d440cd895e12dc2d440a98ece0ba442a408b826a0ea407d811b0db9014602685ba80930cdc369879101fd010622c891680370e1c0004007829619ca000c5090036022c0038001081d006e00085a30036010422380070619010600380010515006e0ce80f08003112c31e80070002006c2848049058a02b42ce872506fa201c15a82b2803702b40008007003615ec16d890305b2018c00980510e4a03aa00dc5a70002001c00d810d015a249433c8183010a06243b280408037033c0568001000e142400d88e5124a060c2ce80e905a21d943b5858305120f5c07686a080370434000c383000e000413e801b0ee60b2c33d83028037142400084b70706196413e801b075202b41d084e1094e02a433d8359002e0aac0de8261079a0ed403582930d36021435085a50482162a054c0cf000209f431e801b075202b41c1865903120a042ff83b50c020402000c0cf00360ea405683a109c20e0c0038509094e09dc05480cd0aaa06742628447021600043b7830308fa039c076c11b0d35039e350858d11b6162a000c5550c7a02b416f86370cf60d6432d801307860144392811b0dde009c00040cd8152006c1d083a909c20e0c06784a7019a060c4a780b502ae27dc18284c5094903360678289015a0332054c0070a120e0c0ce84470ee60b2c07a8302803714241eb8383019e1424144801b088e133424883e7015203b405a8901032d02a600d84470609006e09b81350c7a0e0c00380e7003602a44bb81830022014404b845c8153033c31e828901ce02a40c440e7819e039c09a8289070602d40768773019903b628480f481cf04d406782890a1218f41c1862503de15fc0c180f5031102d60c280690c2102a6003877301cd027e2c081630b11001e2538007074e027c1d186a50d2a033c28483d70cea0f0c141835500b9027e003863d016a027c05480ed070613c409b85cd01de18dc33d801305761aba077c0ad01dd03b600380ed0152027c05a863d015a04062e680ef8e4a1caa076c0a9000e0e9c284857b07ae0d64336813713621c52054c44b000d027e31e800708ae14241d3809f009202a205ac3a70a1205c42188049013e115c05e80a98dea147c00dc5710a720ddc2b540078a12001c00d80b5015205c205ac5090036022c00380b50b9a03ba05ac457088e1b0a00dc007016a03b41bf801b0202041439287f2820b05842c087fb032a1d1a080c0ed016a001c00d837f020210bc08284430b9a) (ReplayFast.packedGroup 6 0x5600a802680631c442c44015802a1c92005c00b0e4a009e06781270001008e012802d0ffd002e067810d0015006e251806a801b1c442d2400b819e006c000800d00160e1a006c0cf0036003401182c50a120a5448582910a9a0004098838705aa25e43534023819e14241488295001a006c2a6802311ca17dc35381130cbd008e0678753019e142414a890b0122006e0678023003600c42848291052a07dc367890b043e021407d841f00a1008e0678081088e11d400680230b4a033c00083790981008e2dc85b7004e1b3200dc0cf0062006c088877100a9006e06780c10a120a4412982270b310036067850905220a540fb83ab002a0034018815b00360464485821f0186008c02280b3012a012403a805f0675006e067850905220a540fb80150c610036067801b019e08f40068038802b033c2848015028d013e3a0808b1001000e067800109ae013c00183850ee1000e04980cf09221c7c1678003061201744998488805f00bc48180888127024c29b409185b604c2044c787005e022444c408380aa0932038c0cf0972133c27285d307be245c17d842901321bda030c75106ee1e1a02cc57d0f2a106c4d187e70261014e0178898809700740178136808f019447c403f937e05844ca8107046a06ec0df80a703d201c401f825b0aa61472011c06300c2008c394404183ae052c111402f8122022c3c5402b80f21e1a00fc80301061ffc48180911001001639280a3026a0ea407c85bb0a1600140308063010a26dc00f8009008d007e09a850b014616ec00280850dc100160518005019e04d42dd83a90a1600ac11e801e805700c42258677001616ec14084cb098e14bc0b2802b032e159c0a482010096127c0bb86f6805705c4017845700a50016051844b026a0ea407c811b001616ec285810f05260014485821f018607d40fc8165013e08e426584c700620f9402c80770ce20e6402080a9016e00ac05840b787ea05c2058c4cb0162173435e83f302ad02c63b3808b10a902a6018800b027208b4008814f03ce05f42e68102813f03342f440598236015402c85af00ed007e14a813b010a073c00f4093812215aa02dc38b00b6133a048c2e70b39023e172859c811b0b8c2ce408b85d21672044c2f90b39020e177859c80f70d942ce407985ee167203bc38d078501d61c680e280d70e7c2d0405f8736168202bc3950b41015606b85a080a30e942d0404f89b21682025c49d01bd010e21c859c808303542d0403d842a17f201dc1fb0306159c2714037842208542ec400d8002167427384df026a0144006402b8882167200ac01509be00ac0ea89a908d613aa015c015006e153c0154037809a00da015c4e109be136c35f830f01f5005611e801500ba00ac2708289039601dc07d402b89b213ac015831f06ae12041a7402b89c2136426d804d0e4625f408e401585060a04296801480170ea4015803b08b2054c28587370116002c11e82810a5d00de26c89f50e6900ae01580cf00630e14000402b8096033c00081350b3a0b14006401391a61682006c2df00120f2c009875b05d6131c2bd866d06b20aa44bc8057005605d40068724805714dc177854a8027132c16f801301ce19c433684430c4a17cc3b9858902ce2124178875e8027130c26583cb05be0024073857b0cda0d64154823d02ee1cb4006c27f12f2034407c400981c20e142ce800901ce00ac0708385001a19b400c8013055200c425b84d702de065c210814911e900c607083850cda004c00c8671005600342658443083605cc12e402b81960ed41d9806b010a002407083d1070a167400680e70ce219b400c8017002625e401b80f7005601040b7808e805703841c280090b3a039c33689790ce2003426584430be605c404f80b68013003401e80090e1a01840154009801200f407083850bee23941e8803701ed00ae070803d070a0b1400485f707960f441d983b5001a0ebc25b84d70a0e01ac015821d011200c40a280f5096e13fc04883168057038401e8385058a00242fb84b70a0e16ec015871d0062042a004c0e1070a00f447280bd0bee0b144a383d1001a0ebc283804f00c2010c02a89010011015602a84708087018402a82c50bee19f4044821d001312dc26b802b02d6002402185ec809f0ecc1da806b007a03841c288e5058a0f2c1d784b709ae141c0de814d07e603bc0b4403d81c20f441d98385001a00f403080cb00be013c4a3868d00ea230c22b850f0b3a08dc03c4075809e0ebc0aa404f80be00f4070838507960f441d983af0a0e01842ce84b7037a01d403d80ad0b3a013c00982d501cd017e01e806101c2017c0418457023d020e02f80e1070a16743ae807b8af6039a02fc0e107960f440248162807b03841e583d107660ed41d7806b007a011402f80490265017e022833b08d224aa01ec3b5076601ac01e805f01c2132c1d983850b3a00340b880790ce21aa42bd833b010a05fa03cc171015a023404f891280bf00f407080ad070a167400681710082251c0828589013e10f4054404182e202b402b8589013e10f43b382f110a100f622b803d008217b4161800d075e12dc26b850700f205ac021815102dd010e0cb84ff05020872020c0e1128e02b41c283af096e135c22183f90c7a05ac004403d88ae03841c2859d122e19c40734037875e046c34d80ff01b9)) (q (ReplayFast.packedGroup 6 0x40048147009a116c02182cd0095002600e809100020de40358073034a0c5412e80b30892033c1fc85cf042201fc43f808d10f9001e00283ab014e001c01880d3019e01ac12e83f90b9e04c2002c003001a001402f8081015a01c439288030fd210d406f40078892029a002c3870001000e04c800301960032001c001000602b40508725003e1d04011800100061c9405680a1009d000e0028003000e038400080a101320de407e83f7058a01f409780ab01ae17340614003800a0004050813100060f441d48009002603e41ac811b00ed0016004809100020284002800701fa002c06e80b700b1002e004809100020284481800b0f0e038c3c1400b8012024400080a1011602dc44540078002028404c805b005d001600080a1013204c4002805b0ce1001600080a1026208f404a81790cd9000e000823d014202644bc800302620b6416a809300b6106c0348063010a104401e825c8007000425880a1013217dc128800f01e6032c0c1818c8003000c0008093014601d4024806b0009000603c80070002017c1824001800605c4035800101ae173441f4001800601ac00088db006e059c41f4007800601ac05a835905ba240412e40038006002c008800700ce035405d825d062a017c4a14007802a004404d8003000e02bc05e80bf002e027403280d105ba093423d801d00e600cc060401592ea00460058007000602bc00880c5007e007427a802105ba01840c7867e802300440058007000602bc00a801b05ba0094052805f0ee615f405b802b04b9009600d80af004a03441e04025802a001c00d82dd0016000c010c31504ba017c3b9401b86b2005600a806700c600b40018007001600940578355060a008402f80390ee200d4041805500a2006a01ac01d011200d40804039847a026403e8049092e092c1268039008202a201cc003008900560168003000e009411e80af002a026402484970496093401c807700ae02a4022c1c904b9010623e869a807302640248497095900560168003000e009400e80af084a1dc41e0831101b2046c0808015006b00cc06f402d800e0094015c0af01a2035401580d501a202bc043802d01321d341eb402d815e0f02015c6230496125c02480990781009600080af004a236c06040259036222c1bb888c8023001c076400b80f2001e0518075006a0354047802d13620392001c00303f600940058093019a012400382228017000c01281830ace24fc05a85650c7200440058039005603d201cc87f109606543c3402b800202bc015879508ca0302015c3771039009606880d5018d000e0fd80970126033402484e501b60102000c001015e000c052837b0c2d000e001805f015e1c4430d40018056000421780a48003000c057889d01e21874000800301e202bc4a280b101aa03bc34540038006029401c8024800702bc0014039815e024c0248099000701ec0014001800200d604980a300ea0124002c099008d00060578001008a001410a80e711010016002842f015e000402f830b0c9900160578001014a192c1bd802a800302bc01a80690002027c02e84e5092600141fd83fd0cb624fc239806e800b000404f84e5000a03ac18a4001807202bc0008473006500e6036805f000200d4034803904b901b6000803500d203a427a4001806a01a400088810306006416e86390cfd00d60c280ed09ea097418a80330002039c02f87730cf5000605780008067007401a8033081a22fa002c0af02e201b400240f180ea028a023c04700f300940784047814600ac023841301ce01e4381404781ca00ae02382730056028c03a80d5011f023c323802c808f00ac05180750826023c44b402b815e1094023802b010a09ca07ac0ed04e503be16d82dd00be1dcc1c840ed815e11ca015c0470d8d0096016808f004a00ac44b402d805a048c03c8784805b224c0168788811f023c045878881d3048c03c808f0f0a19543c340e780f21de2072c079011e1e1a067c457089100f60a189ae8003000401e40098012033a01bc001006d038e000838081c303a406740df8002049206ec0cf000203d2064c0c9019d01fe03f80ce81af00042eb40d580021a7a069c501019d034600089b4819b1d8c06740cb875a033a062c0010e61030e34080ce8183000412b40b78002166a059c001092902c6000862e815f189c06740ab80021852054c977019d029e2f680ce814b135406740a38ba6033a050c385019d027e45d80ce8133141c06740958986033a049c4b9019d0246000826c8113000409f408580020882040c001027901d622280ce80d7000410e405f888e033a02ec4d3019d012626880ce808b000431a40438992033a01fc00104d100e63b982dc806319640674027800208da00ac0510955003e0578251019e130c1f88142801700644f181a30495001600080ed022d000e0018005001604ac321400b800218cc00785e504260c94072803f0dcd0016324812900861c9a001c5c3014a0dcc09183748003009c39280cf000a000c01380a300020de405580cf08b2000400584cb067a100c1fd815d02da0f844ca85990d7a12fc14180a08007000c2cf82b70b4900160018027000a1c94018874b002900c62ca83630b25005608985988007033c00580270002132c0018509002a00c406287248063033c00285090b9a26542cc815b0061) (q (ReplayFast.packedGroup 2 0x40018387000a01d4038800c800b001400480070b55002646d85a6800f032400640058006103c003800500060004004815b0076010c0c6804b062a02e406a82d6801300141d5823d000202440048187128a061449f81830e4601a43ca801905ae03040598131025a00a419b8053008604ea004c3ab047a) (ReplayFast.packedGroup 0 0x4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18188 : (runProg 6 (evenMask 217) (s18188,get4 s18188 0) p18188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h12 h20 h27 h28 h30 h40 h46 h56 h64 h68 h76 h84 h90 h91 h94 h104 h106 h107 h111 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z3989 u12 12) u27 27) u76 76) u91 91)
  have u67 := (R (R (R (R Z3990 u12 12) u27 27) u76 76) u91 91)
  have u5 := (R (R (R (R Z3991 u12 12) u27 27) u76 76) u91 91)
  have u69 := (R (R (R (R Z3992 u12 12) u27 27) u76 76) u91 91)
  have u26 := (R (R (R (R (R Z4784 u12 12) u27 27) u76 76) u90 90) u91 91)
  have u42 := (R (R (R (R (R Z4803 u12 12) u27 27) u76 76) u91 91) u106 106)
  have u43 := (R (R (R (R (R Z4804 u12 12) u27 27) u76 76) u91 91) u107 107)
  have u53 := (R (R (R (R (R Z4809 u12 12) u27 27) u76 76) u91 91) u117 117)
  have u41 := (R u57 (R u43 (R u42 Z2086 42) 43) 57)
  have u54 := (R u62 (R u56 (R u53 Z2774 53) 56) 62)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s18188 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7130 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1172 71),Z2611,(R (R Z5446 u27 27) u91 91)⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z7693 u28 28),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,Z1637,(R u56 (R u40 Z2888 40) 56),Z6060⟩,⟨Z705,Z1858,(R u126 Z3291 126),Z6472⟩,⟨(R (R Z966 u67 67) u84 84),(R u43 Z2248 43),(R (R Z4734 u12 12) u76 76),(R Z6837 u68 68)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7276,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1233 u84 84) u120 120),Z2658,Z5520⟩,⟨⟨(R u65 Z431 65),(R Z7768 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u65 Z1692 65),(R u121 Z2962 121),Z6188⟩,⟨(R u111 (R u71 Z751 71) 111),(R (R Z1922 u69 69) u117 117),Z3375,Z6604⟩,⟨Z1051,(R u126 Z2377 126),(R (R (R (R Z4805 u12 12) u27 27) u76 76) u91 91),(R Z6883 u68 68)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z7515,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),(R u56 (R u20 Z2685 20) 56),Z5731⟩,⟨Z599,Z1751,Z3102,Z6292⟩,⟨(R Z809 u76 76),Z1975,Z3470,(R (R Z6738 u28 28) u68 68)⟩,⟨Z1103,(R u111 (R Z2452 u107 107) 111),(R (R Z4897 u12 12) u76 76),Z6918⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7586,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1583,(R u56 (R u53 Z2827 53) 56),(R Z5988 u68 68)⟩,⟨(R Z650 u69 69),(R u40 Z1819 40),(R u126 Z3198 126),Z6376⟩,⟨(R u26 (R u20 Z875 20) 26),(R u56 (R u40 Z2042 40) 56),Z3642,(R Z6798 u68 68)⟩,⟨(R u7 Z1135 7),(R u121 Z2541 121),Z5290,Z7055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z7150,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u20 Z1187 20),Z2620,(R (R Z5462 u27 27) u91 91)⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z7716,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,Z1649,(R (R (R (R u57 (R Z2948 u41 41) 57) u58 58) u61 61) u185 185),Z6100⟩,⟨(R u7 Z716 7),Z1871,(R u126 Z3303 126),Z6508⟩,⟨(R u20 Z971 20),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R Z4745 u12 12) u76 76),(R (R Z6844 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7322 u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u121 Z1279 121),Z2663,Z5565⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z7813,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u65 Z1700 65),(R u126 (R u121 Z2996 121) 126),Z6212⟩,⟨(R Z780 u12 12),(R u40 Z1928 40),Z3385,Z6652⟩,⟨(R (R Z1072 u69 69) u117 117),(R u126 Z2390 126),(R (R (R (R Z4811 u12 12) u27 27) u76 76) u91 91),Z6887⟩⟩,⟨⟨⟨Z291,(R Z7523 u28 28),Z291,Z291⟩,Z1490,(R (R Z2715 u84 84) u120 120),Z5842⟩,⟨(R Z620 u5 5),(R Z1762 u106 106),Z3114,Z6308⟩,⟨(R u1 Z823 1),(R u40 (R u7 Z1984 7) 40),Z3501,(R Z6746 u68 68)⟩,⟨Z1109,(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R Z5214 u27 27) u91 91),Z6933⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7591 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1595,(R u53 Z2836 53),(R Z6004 u68 68)⟩,⟨Z654,(R u40 Z1825 40),(R u126 (R Z3210 u94 94) 126),Z6408⟩,⟨(R u26 Z882 26),(R u121 Z2126 121),Z3661,(R Z6805 u68 68)⟩,⟨(R u7 Z1143 7),Z2560,Z5312,(R Z7072 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7202,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u56 (R u20 Z1195 20) 56),Z2642,(R (R Z5487 u27 27) u91 91)⟩,⟨⟨(R u1 Z398 1),(R Z7742 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1655 u94 94),(R u121 Z2954 121),Z6124⟩,⟨(R u71 Z736 71),(R u53 Z1888 53),Z3328,(R Z6536 u28 28)⟩,⟨(R u20 Z977 20),(R (R (R (R (R Z2318 u41 41) u46 46) u47 47) u61 61) u173 173),(R (R Z4772 u12 12) u76 76),(R Z6852 u68 68)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7490,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u56 Z2667 56),Z5627⟩,⟨(R (R Z491 u90 90) u106 106),Z1712,(R u57 Z3029 57),Z6244⟩,⟨Z798,Z1959,Z3422,(R Z6715 u68 68)⟩,⟨Z1076,(R u111 Z2431 111),(R (R Z4842 u12 12) u76 76),(R Z6891 u28 28)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7544,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1498 u94 94),(R u53 Z2735 53),(R Z5956 u68 68)⟩,⟨Z628,(R u43 Z1773 43),Z3120,Z6324⟩,⟨(R u65 Z847 65),(R u7 Z1996 7),Z3524,(R (R Z6754 u28 28) u68 68)⟩,⟨Z1121,(R u111 Z2487 111),(R (R Z5221 u27 27) u91 91),(R Z6972 u28 28)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z7608,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1603,Z2869,(R Z6028 u68 68)⟩,⟨Z680,(R u40 Z1831 40),(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191),Z6420⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58) u170 170),Z3690,(R Z6811 u68 68)⟩,⟨(R u7 Z1149 7),Z2589,(R (R Z5426 u27 27) u91 91),Z7088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7238 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1222,Z2648,(R (R Z5497 u27 27) u91 91)⟩,⟨⟨(R u65 Z422 65),(R Z7752 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u1 Z1663 1),(R u121 Z2958 121),Z6168⟩,⟨(R u71 Z745 71),Z1902,Z3355,Z6572⟩,⟨(R u20 Z986 20),(R u111 Z2334 111),(R (R (R (R Z4799 u12 12) u27 27) u76 76) u91 91),(R Z6865 u68 68)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z7499,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R u56 Z2678 56),Z5658⟩,⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z1735,(R u121 Z3046 121),Z6260⟩,⟨(R Z805 u76 76),(R Z1971 u104 104),Z3443,(R Z6733 u68 68)⟩,⟨Z1088,(R u111 (R Z2448 u107 107) 111),(R (R Z4854 u12 12) u76 76),Z6895⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z7568 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1574 u27 27),(R u126 Z2816 126),(R Z5972 u68 68)⟩,⟨Z637,(R (R Z1815 u67 67) u107 107),(R u126 (R u121 Z3156 121) 126),Z6356⟩,⟨(R u65 Z854 65),(R u111 (R u71 Z2021 71) 111),Z3613,(R Z6791 u68 68)⟩,⟨(R Z1127 u94 94),(R u57 Z2509 57),Z5242,Z7018⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z7633 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1614,(R (R Z2875 u117 117) u120 120),Z6044⟩,⟨(R Z701 u94 94),(R u40 Z1837 40),(R u111 Z3247 111),Z6452⟩,⟨(R (R Z916 u84 84) u90 90),Z2242,Z3823,(R (R Z6829 u28 28) u68 68)⟩,⟨(R u71 Z1165 71),Z2602,(R (R Z5435 u27 27) u91 91),Z7105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7135 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1174 71),Z2612,(R (R Z5453 u27 27) u91 91)⟩,⟨⟨(R u71 Z362 71),(R Z7695 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1638,(R u56 (R u40 Z2897 40) 56),(R Z6064 u28 28)⟩,⟨(R u7 Z707 7),(R (R Z1866 u68 68) u104 104),(R u126 Z3293 126),Z6492⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R u42 Z2254 42),(R (R (R (R Z4736 u12 12) u27 27) u76 76) u91 91),(R (R Z6839 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7293,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1234 u84 84) u120 120),Z2660,Z5537⟩,⟨⟨Z440,Z7778,Z440,Z440⟩,(R u65 Z1694 65),(R u121 Z2963 121),Z6192⟩,⟨Z758,(R (R Z1923 u69 69) u117 117),Z3376,Z6628⟩,⟨Z1054,(R u126 Z2382 126),(R (R (R (R Z4806 u12 12) u27 27) u76 76) u91 91),Z6884⟩⟩,⟨⟨⟨Z287,Z7518,Z287,Z287⟩,Z1484,Z2694,Z5737⟩,⟨Z606,Z1757,Z3105,Z6296⟩,⟨(R Z810 u76 76),(R Z1976 u104 104),Z3471,(R Z6740 u68 68)⟩,⟨Z1105,(R u111 (R Z2453 u107 107) 111),Z5041,Z6919⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7588 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1588,(R u56 (R u53 Z2828 53) 56),(R (R Z5992 u28 28) u68 68)⟩,⟨(R Z651 u69 69),Z1822,(R u126 Z3200 126),Z6380⟩,⟨(R u20 Z877 20),(R u56 (R u40 Z2044 40) 56),Z3644,(R Z6799 u68 68)⟩,⟨(R u7 Z1137 7),(R u121 Z2542 121),Z5296,(R Z7058 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z7156,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u56 (R u20 Z1189 20) 56),Z2623,(R (R Z5463 u27 27) u91 91)⟩,⟨⟨Z387,(R Z7734 u28 28),Z387,Z387⟩,Z1650,(R u121 Z2950 121),Z6104⟩,⟨(R u7 Z719 7),Z1876,(R u126 Z3306 126),Z6512⟩,⟨(R u20 Z973 20),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z4746 u12 12) u76 76),(R (R Z6846 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7413 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1280 121),Z2664,Z5580⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z7828,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,(R u65 Z1701 65),Z3018,Z6232⟩,⟨(R Z783 u12 12),(R u40 Z1937 40),Z3386,Z6672⟩,⟨(R (R Z1073 u69 69) u117 117),(R u126 Z2394 126),(R (R (R (R Z4812 u12 12) u27 27) u76 76) u91 91),Z6888⟩⟩,⟨⟨⟨Z292,(R Z7524 u28 28),Z292,Z292⟩,(R Z1495 u94 94),(R (R Z2717 u84 84) u120 120),Z5846⟩,⟨(R Z621 u5 5),(R Z1763 u106 106),Z3117,(R Z6312 u28 28)⟩,⟨(R u65 Z840 65),(R u40 (R u7 Z1987 7) 40),Z3503,(R Z6750 u68 68)⟩,⟨Z1114,(R u111 Z2481 111),(R (R Z5215 u27 27) u91 91),(R Z6936 u28 28)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7593 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R Z1600 u91 91),(R u53 Z2839 53),(R Z6008 u68 68)⟩,⟨Z657,Z1828,Z3229,(R Z6410 u28 28)⟩,⟨Z897,(R u121 Z2128 121),Z3663,(R Z6807 u68 68)⟩,⟨(R u7 Z1145 7),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z5419 u27 27) u91 91),Z7082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7204,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u56 Z1197 56),Z2645,(R (R Z5488 u27 27) u91 91)⟩,⟨⟨(R u65 Z415 65),(R Z7744 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1656 u94 94),(R u121 Z2955 121),Z6128⟩,⟨(R u71 Z739 71),(R Z1893 u5 5),Z3351,(R Z6544 u28 28)⟩,⟨(R u20 Z980 20),(R (R (R (R Z2320 u41 41) u46 46) u61 61) u173 173),(R (R Z4773 u12 12) u76 76),(R Z6856 u68 68)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7491 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u56 Z2672 56),Z5637⟩,⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R u42 Z1723 42),(R u57 (R u43 Z3030 43) 57),Z6248⟩,⟨Z799,Z1960,Z3425,(R Z6716 u68 68)⟩,⟨Z1077,(R u111 Z2435 111),(R (R Z4848 u12 12) u76 76),Z6892⟩⟩,⟨⟨⟨(R Z296 u69 69),Z7548,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1553,(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),(R Z5960 u68 68)⟩,⟨Z631,(R Z1788 u3 3),Z3121,Z6328⟩,⟨(R u65 Z849 65),(R u71 Z2016 71),Z3606,(R Z6764 u68 68)⟩,⟨(R Z1123 u94 94),(R u111 Z2490 111),Z5222,(R Z6982 u28 28)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z7614,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1604 u91 91),(R (R Z2872 u117 117) u120 120),Z6030⟩,⟨Z683,Z1834,(R u111 Z3243 111),Z6424⟩,⟨(R Z913 u84 84),(R (R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58) u170 170),Z3691,(R Z6814 u68 68)⟩,⟨(R u71 Z1158 71),Z2592,(R (R Z5430 u27 27) u91 91),Z7091⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z7248 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R Z1229 u84 84),Z2649,(R (R Z5498 u27 27) u91 91)⟩,⟨⟨(R u65 Z424 65),(R Z7753 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u1 Z1666 1),(R u121 Z2959 121),Z6172⟩,⟨(R u111 (R u71 Z746 71) 111),(R Z1919 u69 69),Z3359,Z6576⟩,⟨(R u20 Z989 20),(R u111 Z2336 111),(R (R (R (R Z4800 u12 12) u27 27) u76 76) u91 91),(R Z6867 u68 68)⟩⟩,⟨⟨⟨Z247,Z7500,Z247,Z247⟩,Z1447,(R u56 (R u20 Z2679 20) 56),Z5686⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z1739,(R u121 Z3055 121),Z6264⟩,⟨(R Z806 u76 76),(R Z1972 u104 104),Z3445,(R Z6734 u68 68)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R u111 (R Z2449 u107 107) 111),(R (R Z4881 u12 12) u76 76),Z6897⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z7578 u28 28),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1579 u27 27),(R u126 Z2818 126),(R Z5976 u68 68)⟩,⟨(R Z646 u69 69),(R (R Z1816 u67 67) u107 107),(R u126 (R u121 Z3157 121) 126),Z6360⟩,⟨(R u65 Z856 65),(R u71 Z2022 71),Z3632,(R Z6793 u68 68)⟩,⟨(R Z1128 u94 94),(R u57 (R u53 Z2512 53) 57),Z5246,Z7020⟩⟩,⟨⟨⟨(R u40 (R u7 Z341 7) 40),(R Z7688 u28 28),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2876 u120 120),Z6048⟩,⟨(R Z702 u94 94),Z1846,(R u111 Z3254 111),(R Z6456 u28 28)⟩,⟨(R (R Z943 u3 3) u27 27),(R u43 (R u42 Z2243 42) 43),Z3854,(R Z6831 u68 68)⟩,⟨(R u71 Z1167 71),Z2607,(R (R Z5438 u27 27) u91 91),Z7124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7146,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1175 71),Z2613,(R (R Z5456 u27 27) u91 91)⟩,⟨⟨(R u71 Z363 71),(R Z7696 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1640,(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),Z6068⟩,⟨(R u7 Z710 7),(R (R Z1869 u68 68) u104 104),(R u126 Z3294 126),Z6500⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z2285,(R (R Z4739 u12 12) u76 76),(R (R Z6840 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7294,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1235,Z2661,Z5541⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z7799,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,(R u65 Z1695 65),(R u121 Z2964 121),Z6200⟩,⟨Z774,Z1924,Z3382,Z6632⟩,⟨Z1060,(R u126 Z2384 126),(R (R (R (R Z4807 u12 12) u27 27) u76 76) u91 91),Z6885⟩⟩,⟨⟨⟨Z288,Z7520,Z288,Z288⟩,Z1485,Z2700,Z5752⟩,⟨Z609,(R Z1759 u106 106),Z3106,Z6300⟩,⟨Z811,Z1977,Z3472,(R Z6741 u68 68)⟩,⟨Z1106,Z2454,(R (R Z5208 u27 27) u91 91),(R Z6922 u28 28)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7589 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1589,(R u56 Z2830 56),(R Z5996 u68 68)⟩,⟨Z652,(R u40 Z1823 40),(R u126 Z3201 126),Z6400⟩,⟨(R u26 (R u20 Z878 20) 26),(R u56 (R u40 Z2047 40) 56),Z3645,(R Z6802 u68 68)⟩,⟨(R u7 Z1139 7),(R u121 Z2547 121),Z5297,Z7068⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z7175,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u56 Z1191 56),Z2632,(R (R Z5483 u27 27) u91 91)⟩,⟨⟨(R u1 Z389 1),(R Z7737 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1652,(R u121 Z2951 121),Z6116⟩,⟨(R u7 Z722 7),(R u53 Z1879 53),Z3319,Z6528⟩,⟨(R u20 Z974 20),Z2295,(R (R Z4750 u12 12) u76 76),(R (R Z6847 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7434 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1282 u90 90) u91 91),Z2665,Z5587⟩,⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R u65 Z1703 65),(R u57 Z3019 57),Z6236⟩,⟨Z787,Z1955,Z3388,Z6712⟩,⟨(R (R Z1074 u69 69) u117 117),(R u111 Z2429 111),(R (R Z4833 u12 12) u76 76),Z6889⟩⟩,⟨⟨⟨Z293,(R Z7527 u28 28),Z293,Z293⟩,(R Z1496 u94 94),(R (R Z2718 u84 84) u120 120),Z5856⟩,⟨(R Z623 u5 5),(R Z1764 u106 106),Z3118,Z6316⟩,⟨(R u65 Z843 65),(R u7 Z1990 7),Z3505,(R Z6751 u68 68)⟩,⟨Z1115,(R u111 Z2484 111),(R (R Z5216 u27 27) u91 91),(R Z6949 u28 28)⟩⟩,⟨⟨⟨Z334,(R Z7595 u28 28),Z334,Z334⟩,(R Z1601 u91 91),Z2842,(R Z6016 u68 68)⟩,⟨Z663,(R u40 Z1829 40),(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191),(R Z6412 u28 28)⟩,⟨Z909,(R (R Z2131 u106 106) u107 107),Z3665,(R (R Z6808 u28 28) u68 68)⟩,⟨(R u7 Z1146 7),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z5420 u27 27) u91 91),Z7084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7216,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u56 (R u20 Z1200 20) 56),Z2646,(R (R Z5492 u27 27) u91 91)⟩,⟨⟨(R u65 Z418 65),(R Z7746 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1658 u94 94),(R u121 Z2956 121),Z6144⟩,⟨(R u111 (R u71 Z740 71) 111),Z1898,Z3352,(R Z6548 u28 28)⟩,⟨(R u20 Z982 20),(R u111 Z2325 111),(R (R Z4777 u12 12) u76 76),(R Z6859 u68 68)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7494,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u56 (R u20 Z2673 20) 56),Z5646⟩,⟨(R u43 Z506 43),(R u42 Z1726 42),(R u57 (R u43 Z3032 43) 57),Z6252⟩,⟨Z800,Z1968,Z3427,(R Z6727 u68 68)⟩,⟨Z1079,(R u111 Z2437 111),(R (R Z4852 u12 12) u76 76),Z6893⟩⟩,⟨⟨⟨(R Z298 u69 69),Z7550,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1555,(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),(R Z5964 u68 68)⟩,⟨Z632,(R (R Z1813 u67 67) u107 107),Z3123,Z6348⟩,⟨(R u65 Z851 65),(R u111 (R u71 Z2018 71) 111),Z3609,(R (R Z6783 u28 28) u68 68)⟩,⟨(R Z1124 u94 94),Z2493,Z5229,(R Z6993 u28 28)⟩⟩,⟨⟨⟨(R u40 (R u7 Z338 7) 40),Z7616,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,(R Z1605 u91 91),(R (R Z2873 u117 117) u120 120),Z6032⟩,⟨Z689,(R u40 Z1835 40),Z3244,Z6428⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58) u170 170),Z3696,(R Z6816 u68 68)⟩,⟨(R u71 Z1161 71),Z2593,(R (R Z5431 u27 27) u91 91),Z7096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7256 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1230 u84 84) u120 120),Z2651,(R (R Z5502 u27 27) u91 91)⟩,⟨⟨(R u65 Z427 65),(R Z7764 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u1 Z1672 1),(R u121 Z2960 121),Z6180⟩,⟨(R u71 Z748 71),(R (R Z1920 u69 69) u117 117),Z3372,Z6580⟩,⟨Z1023,Z2339,(R (R (R (R Z4801 u12 12) u27 27) u76 76) u91 91),(R Z6870 u68 68)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z7502 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1459,(R u20 Z2682 20),Z5701⟩,⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),Z1744,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6268⟩,⟨(R Z807 u76 76),(R Z1973 u104 104),Z3446,(R Z6735 u68 68)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R u111 (R Z2450 u107 107) 111),(R (R Z4884 u12 12) u76 76),Z6899⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z7581,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1581,(R (R Z2821 u117 117) u120 120),(R Z5980 u68 68)⟩,⟨(R Z647 u69 69),(R (R Z1817 u67 67) u107 107),(R u126 Z3195 126),(R Z6364 u28 28)⟩,⟨Z864,(R u111 (R u71 Z2023 71) 111),Z3633,(R Z6795 u68 68)⟩,⟨Z1129,(R u57 (R u53 Z2518 53) 57),Z5247,Z7039⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z7689 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z2877 u117 117),Z6052⟩,⟨(R Z703 u94 94),Z1847,(R u111 Z3257 111),Z6460⟩,⟨Z956,(R u43 (R u42 Z2244 42) 43),Z3866,(R Z6832 u68 68)⟩,⟨(R u71 Z1169 71),Z2608,(R (R Z5442 u27 27) u91 91),Z7126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z7148,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1182,Z2619,(R (R Z5459 u27 27) u91 91)⟩,⟨⟨(R u71 Z368 71),Z7708,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1642,(R u57 Z2941 57),Z6076⟩,⟨(R u7 Z713 7),(R (R Z1870 u68 68) u104 104),(R u126 Z3302 126),Z6504⟩,⟨(R (R Z969 u67 67) u91 91),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z4740 u12 12) u76 76),(R (R Z6841 u28 28) u68 68)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7297 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 (R u26 Z1242 26) 57),Z2662,Z5561⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z7801,(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,(R u65 Z1698 65),(R u126 (R u121 Z2992 121) 126),Z6208⟩,⟨(R Z779 u12 12),(R u40 Z1925 40),Z3384,Z6648⟩,⟨(R Z1070 u69 69),(R u126 Z2388 126),(R (R (R (R Z4808 u12 12) u27 27) u76 76) u91 91),Z6886⟩⟩,⟨⟨⟨Z289,(R Z7522 u28 28),Z289,Z289⟩,Z1487,Z2706,Z5837⟩,⟨Z615,(R Z1760 u106 106),Z3107,Z6304⟩,⟨(R u1 Z817 1),(R u40 (R u7 Z1981 7) 40),Z3475,(R Z6744 u68 68)⟩,⟨Z1108,(R u40 Z2472 40),(R (R Z5209 u27 27) u91 91),Z6932⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7590 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1594,(R u56 Z2832 56),(R Z6000 u68 68)⟩,⟨Z653,(R u40 Z1824 40),(R u126 Z3207 126),Z6404⟩,⟨(R u26 (R u20 Z879 20) 26),(R u40 Z2052 40),Z3651,(R Z6804 u68 68)⟩,⟨(R u7 Z1141 7),(R u121 Z2548 121),Z5302,Z7069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7189,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z1193 20),(R Z2635 u179 179),(R (R Z5486 u27 27) u91 91)⟩,⟨⟨(R u1 Z392 1),(R Z7741 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1654 u94 94),(R u121 Z2953 121),Z6120⟩,⟨(R u71 Z733 71),(R u53 Z1885 53),Z3326,Z6532⟩,⟨(R u20 Z976 20),(R (R (R (R (R Z2316 u41 41) u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z4769 u12 12) u27 27) u76 76) u91 91),(R Z6849 u68 68)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7472,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2666,Z5597⟩,⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R u65 Z1704 65),(R u57 (R u43 Z3021 43) 57),Z6240⟩,⟨Z788,Z1957,Z3390,(R Z6713 u68 68)⟩,⟨(R (R Z1075 u69 69) u117 117),(R u111 Z2430 111),(R (R Z4838 u12 12) u76 76),Z6890⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7529 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1497 u94 94),(R u53 Z2731 53),Z5868⟩,⟨(R Z625 u5 5),Z1765,Z3119,Z6320⟩,⟨(R u65 Z845 65),(R u7 Z1993 7),Z3519,(R Z6753 u68 68)⟩,⟨Z1118,(R u111 Z2486 111),(R (R Z5220 u27 27) u91 91),(R Z6961 u28 28)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z7596 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1602 u91 91),Z2868,(R Z6024 u68 68)⟩,⟨Z679,(R u40 Z1830 40),(R (R (R Z3233 u61 61) u64 64) u191 191),Z6416⟩,⟨(R (R Z911 u84 84) u90 90),(R u42 Z2151 42),Z3689,(R Z6810 u68 68)⟩,⟨(R u7 Z1148 7),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z5423 u27 27) u91 91),(R Z7085 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7217 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1210,Z2647,(R (R Z5493 u27 27) u91 91)⟩,⟨⟨(R u65 Z421 65),(R Z7750 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1659,(R u121 Z2957 121),Z6148⟩,⟨(R u71 Z742 71),Z1899,Z3353,(R Z6568 u28 28)⟩,⟨(R u20 Z983 20),(R u111 Z2332 111),(R (R Z4782 u12 12) u76 76),(R Z6861 u68 68)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7497,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R u56 Z2677 56),Z5652⟩,⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R u42 Z1729 42),(R u121 Z3045 121),(R Z6256 u28 28)⟩,⟨Z804,Z1969,Z3441,(R Z6732 u68 68)⟩,⟨Z1082,(R u111 Z2443 111),(R (R Z4853 u12 12) u76 76),Z6894⟩⟩,⟨⟨⟨(R u7 Z306 7),Z7566,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1557,(R u126 Z2815 126),(R Z5968 u68 68)⟩,⟨Z635,(R Z1814 u67 67),(R u126 (R u121 Z3151 121) 126),Z6352⟩,⟨(R u65 Z853 65),(R u71 Z2019 71),Z3610,(R Z6786 u68 68)⟩,⟨(R Z1126 u94 94),(R Z2506 u104 104),Z5241,(R Z6995 u28 28)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z7632,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1606,(R (R Z2874 u117 117) u120 120),Z6036⟩,⟨(R Z699 u94 94),(R u40 Z1836 40),Z3246,Z6448⟩,⟨(R Z915 u90 90),(R u43 Z2198 43),Z3756,(R Z6817 u68 68)⟩,⟨(R u71 Z1163 71),Z2598,(R (R Z5432 u27 27) u91 91),(R Z7097 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7274,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1231 u84 84) u120 120),Z2656,(R (R Z5508 u27 27) u91 91)⟩,⟨⟨(R u65 Z430 65),(R Z7765 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1689 65),(R u121 Z2961 121),Z6184⟩,⟨(R u111 (R u71 Z749 71) 111),(R (R Z1921 u69 69) u117 117),Z3373,Z6600⟩,⟨(R Z1044 u5 5),Z2346,(R (R (R (R Z4802 u12 12) u27 27) u76 76) u91 91),(R Z6879 u68 68)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z7512 u28 28),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1461,(R u56 (R u20 Z2684 20) 56),Z5730⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),Z1750,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6272⟩,⟨Z808,(R Z1974 u104 104),Z3469,(R Z6737 u68 68)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R u111 Z2451 111),(R (R Z4887 u12 12) u76 76),Z6900⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7584,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1582,(R u56 (R u53 Z2826 53) 56),(R Z5984 u68 68)⟩,⟨(R Z649 u69 69),Z1818,(R u126 Z3197 126),Z6368⟩,⟨(R u26 Z873 26),(R u56 (R u40 Z2038 40) 56),Z3635,(R (R Z6796 u28 28) u68 68)⟩,⟨(R u7 Z1132 7),(R u121 Z2535 121),Z5250,Z7054⟩⟩,⟨⟨⟨(R u40 (R u7 Z343 7) 40),(R Z7690 u28 28),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u56 (R u40 Z2884 40) 56),Z6056⟩,⟨(R Z704 u94 94),Z1852,Z3259,Z6468⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u43 (R u42 Z2245 42) 43),Z3868,(R Z6835 u68 68)⟩,⟨(R u71 Z1171 71),Z2610,(R (R Z5443 u27 27) u91 91),(R Z7129 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18188 ok18188)
