import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s31612 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126452293746699) (lf 90117) (lf 90117)) (node (lf 58827026571307) (lf 125352782102580) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510599237829) (lf 137998104707084) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244315) (lf 666609712812425228) (lf 3244315) (lf 3244315))) (node (node (lf 614411) (lf 8855337961075482624028) (lf 614411) (lf 614411)) (node (lf 3691405347) (lf 116561923440716) (lf 3691405347) (lf 3691405347)) (node (lf 14832738461) (lf 16844898326) (lf 14832738461) (lf 14832738461)) (node (lf 3424597) (lf 7231916391796985692180) (lf 3424597) (lf 3424597))) (node (node (lf 117108525670547) (lf 1117010363385823272) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161633475) (lf 8855401031261475225664) (lf 14161633475) (lf 14161633475)) (node (lf 136355549855972) (lf 1130500274633703462) (lf 136355549855972) (lf 136355549855972)) (node (lf 918820095219302428) (lf 882802288551657504) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 14966579355) (lf 900819985864507444) (lf 14966579355) (lf 14966579355)) (node (lf 12175328519691862294538) (lf 8486484176279750525014) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712130743) (lf 138002265882694) (lf 16712130743) (lf 16712130743)) (node (lf 13422911560) (lf 909834889216999492) (lf 13422911560) (lf 13422911560)))) (node (node (node (lf 1204359) (lf 7379472334386467536924) (lf 1204359) (lf 1204359)) (node (lf 3020201997) (lf 8486367065097252634678) (lf 3020201997) (lf 3020201997)) (node (lf 103367511405016791359471638) (lf 134699570216972) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3457321) (lf 693631313126834188) (lf 3457321) (lf 3457321))) (node (node (lf 112711552966797) (lf 1026915279751708712) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015642841255) (lf 119861129461846) (lf 105015642841255) (lf 105015642841255)) (node (lf 1004422578034032798) (lf 1103489671180615706) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3375461) (lf 747687700647411734) (lf 3375461) (lf 3375461))) (node (node (lf 14496727176) (lf 900814488306352172) (lf 14496727176) (lf 14496727176)) (node (lf 117111478853827) (lf 8855392028460266979400) (lf 117111478853827) (lf 117111478853827)) (node (lf 7584145455) (lf 134702523826218) (lf 7584145455) (lf 7584145455)) (node (lf 126450682626059) (lf 999910174259494944) (lf 126450682626059) (lf 126450682626059))) (node (node (lf 12013838499) (lf 900825483422728244) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849485) (lf 8855473103149164445786) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056413) (lf 882780298318888968) (lf 2056413) (lf 2056413)) (lf 1138794))) (node (node (node (lf 2483134469) (lf 1035913683047710748) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 9150548930943806783542) (lf 3288719403) (lf 3288719403)) (node (lf 8120901705) (lf 1130496974890811412) (lf 8120901705) (lf 8120901705)) (node (lf 3522869) (lf 7231916387398939181068) (lf 3522869) (lf 3522869))) (node (node (lf 1695879) (lf 136347495333928) (lf 1695879) (lf 1695879)) (node (lf 368669) (lf 15435907174) (lf 368669) (lf 368669)) (node (lf 15504007363) (lf 134702925594656) (lf 15504007363) (lf 15504007363)) (node (lf 3309935) (lf 104458302767126) (lf 3309935) (lf 3309935))) (node (node (lf 981870491076804746) (lf 117659287601196) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 7822338331541218279556) (lf 9150666034429723279432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2023669) (lf 134701986136112) (lf 2023669) (lf 2023669)) (node (lf 105562176487476) (lf 972867685371658276) (lf 105562176487476) (lf 105562176487476))) (node (node (lf 88255274414894044026257412) (lf 1035937872303685684) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 598033) (lf 1130484879457419272) (lf 598033) (lf 598033)) (node (lf 3326211) (lf 6125057697579801018376) (lf 3326211) (lf 3326211)) (lf 918844284206678088))) (node (node (node (lf 1122439) (lf 10469851164) (lf 1122439) (lf 1122439)) (node (lf 62126769446953) (lf 125357211287616) (lf 62126769446953) (lf 62126769446953)) (node (lf 1558297154224209946) (lf 16844587030) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293511) (lf 828747003763834900) (lf 3293511) (lf 3293511))) (node (node (lf 1204243) (lf 1032232) (lf 1204243) (lf 1204243)) (node (lf 4362592305) (lf 900825485704495168) (lf 4362592305) (lf 4362592305)) (node (lf 7986798663) (lf 1130500274499485732) (lf 7986798663) (lf 7986798663)) (node (lf 3416479) (lf 101165405093914) (lf 3416479) (lf 3416479))) (node (node (lf 120956816408724) (lf 918828890439909420) (lf 120956816408724) (lf 120956816408724)) (node (lf 5973286981) (lf 8412679184486756958292) (lf 5973286981) (lf 5973286981)) (node (lf 2040053) (lf 138003206307928) (lf 2040053) (lf 2040053)) (node (lf 9060728884) (lf 999890383050162214) (lf 9060728884) (lf 9060728884))) (node (node (lf 10847144912193109426215) (lf 1117009263874179124) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14430134419) (lf 138001058430984) (lf 14430134419) (lf 14430134419)) (node (lf 3244303) (lf 101164197134344) (lf 3244303) (lf 3244303)) (lf 116555346771979)))) (node (node (node (node (lf 155659) (lf 136348502573176) (lf 155659) (lf 155659)) (node (lf 10994736874783047434250) (lf 105565330604086) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9003002018649834406036) (lf 1103472078054785036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211553) (lf 6493920523659648335884) (lf 3211553) (lf 3211553))) (node (node (lf 1663115) (lf 9150503880653881835548) (lf 1663115) (lf 1663115)) (node (lf 100067571941522) (lf 126457528238156) (lf 100067571941522) (lf 100067571941522)) (node (lf 8523604059) (lf 138003608223766) (lf 8523604059) (lf 8523604059)) (node (lf 3408215) (lf 855765297758978068) (lf 3408215) (lf 3408215))) (node (node (lf 117108525670533) (lf 125351439925288) (lf 117108525670533) (lf 117108525670533)) (node (lf 42336097181763) (lf 8855464081656258527296) (lf 42336097181763) (lf 42336097181763)) (node (lf 136355549839560) (lf 1103489671985922086) (lf 136355549839560) (lf 136355549839560)) (node (lf 9060122664) (lf 12348604448) (lf 9060122664) (lf 9060122664))) (node (node (lf 2214830097) (lf 12885426228) (lf 2214830097) (lf 2214830097)) (node (lf 927853687049044106) (lf 981902374967394390) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1117028512710705334) (lf 1130525565817438282) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 14362402902) (lf 118759604551750) (lf 14362402902) (lf 14362402902)))) (node (node (node (lf 1335435) (lf 8412490002516081475612) (lf 1335435) (lf 1335435)) (node (lf 130304007577771) (lf 8486403093894271664182) (lf 130304007577771) (lf 130304007577771)) (node (lf 1108007568621101266) (lf 1103500665357533196) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3260715) (lf 101164465258508) (lf 3260715) (lf 3260715))) (node (node (lf 7527046286980775231620) (lf 94566456066088) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1107989974287311014) (lf 136353804124246) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 729121) (lf 1103500666297057306) (lf 729121) (lf 729121)) (node (lf 3506533) (lf 101166210138134) (lf 3506533) (lf 3506533))) (node (node (lf 118759605043336) (lf 981879282806980652) (lf 118759605043336) (lf 118759605043336)) (node (lf 125908377182403) (lf 9150548940839411433544) (lf 125908377182403) (lf 125908377182403)) (node (lf 1648386740367212590) (lf 134701583482922) (lf 1648386740367212590) (lf 1648386740367212590)) (node (lf 11543085067) (lf 7969741127546529169444) (lf 11543085067) (lf 11543085067))) (node (node (lf 15235080355) (lf 981890277923356724) (lf 15235080355) (lf 15235080355)) (node (lf 1062970472097464516) (lf 1117012562812010586) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 137455329968348) (lf 828747002958528520) (lf 137455329968348) (lf 137455329968348)) (lf 16643981323))) (node (node (node (lf 4630814725) (lf 85770363109404) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 981884781439172662) (lf 3154468903) (lf 3154468903)) (node (lf 14564384981) (lf 1103486372243030036) (lf 14564384981) (lf 14564384981)) (node (lf 3277119) (lf 909828289194442764) (lf 3277119) (lf 3277119))) (node (node (lf 1140957193) (lf 981884780365135912) (lf 1140957193) (lf 1140957193)) (node (lf 69823216672799) (lf 16107044970) (lf 69823216672799) (lf 69823216672799)) (node (lf 195719848542244) (lf 16442245152) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391859) (lf 972885277557686294) (lf 3391859) (lf 3391859))) (node (node (lf 18143888236557) (lf 11543593004) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172896167501956) (lf 8855392030659290234956) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2007219) (lf 1103500667773452336) (lf 2007219) (lf 2007219)) (node (lf 116557292929076) (lf 828759099599880230) (lf 116557292929076) (lf 116557292929076))) (node (node (lf 125355869642914) (lf 954875276826345524) (lf 125355869642914) (lf 125355869642914)) (node (lf 6107603027) (lf 1130488177992351752) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 7969732104954111623176) (lf 3211529) (lf 3211529)) (lf 1026930675263766600))) (node (node (node (lf 40134926016521) (lf 7379562406379015110684) (lf 40134926016521) (lf 40134926016521)) (node (lf 91882494649641645491159056) (lf 136352327729216) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122610245066955) (lf 137999849668630) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244363) (lf 101165002129428) (lf 3244363) (lf 3244363))) (node (node (lf 10403094675) (lf 1026926274868150312) (lf 10403094675) (lf 10403094675)) (node (lf 106115624272048) (lf 7896125303430559924288) (lf 106115624272048) (lf 106115624272048)) (node (lf 16577781927) (lf 1130507971080994852) (lf 16577781927) (lf 16577781927)) (node (lf 3441023) (lf 792723697592205344) (lf 3441023) (lf 3441023))) (node (node (lf 1302559) (lf 8412679162496524402732) (lf 1302559) (lf 1302559)) (node (lf 14564270277) (lf 981901274113589332) (lf 14564270277) (lf 14564270277)) (node (lf 8523817079) (lf 134702925660222) (lf 8523817079) (lf 8523817079)) (node (lf 900819990092513334) (lf 7969786166841337839658) (lf 900819990092513334) (lf 900819990092513334))) (node (node (lf 126455045701766) (lf 1035945568885194804) (lf 126455045701766) (lf 126455045701766)) (node (lf 1744981) (lf 1130511267736879112) (lf 1744981) (lf 1744981)) (node (lf 3178773) (lf 855758700689211400) (lf 3178773) (lf 3178773)) (lf 981902375571374166)))) (node (node (node (node (lf 548883) (lf 864776894657396764) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 117659958689846) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 1103475376589717516) (lf 1761367) (lf 1761367)) (node (lf 3195173) (lf 666609715362562060) (lf 3195173) (lf 3195173))) (node (node (lf 81000834017446539126980612) (lf 1080949679992946716) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 30239992635415) (lf 13691240524) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825364451415) (lf 1130493676758532122) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359067) (lf 909808493555925012) (lf 3359067) (lf 3359067))) (node (node (lf 1252047979033059346) (lf 1080990361923141672) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 55530505183301) (lf 1116998268758081600) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177933) (lf 1103492970520854566) (lf 16175177933) (lf 16175177933)) (node (lf 109960223064104) (lf 972881979022753824) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 2617548835) (lf 14362001460) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 9150611998930776129622) (lf 1679437) (lf 1679437)) (node (lf 206716307161176) (lf 630578716770140168) (lf 206716307161176) (lf 206716307161176)) (node (lf 14630871130) (lf 7969876249829001691198) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 1597603) (lf 10469408796) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 8486421108292781178934) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777753) (lf 1130488178797658132) (lf 1777753) (lf 1777753)) (node (lf 3178801) (lf 828752500785184780) (lf 3178801) (lf 3178801))) (node (node (lf 1215997190170869770) (lf 109955995041832) (lf 1215997190170869770) (lf 1215997190170869770)) (node (lf 16711622839) (lf 14630600794) (lf 16711622839) (lf 16711622839)) (node (lf 7181475939) (lf 137999715434528) (lf 7181475939) (lf 7181475939)) (node (lf 3391851) (lf 792726996127137814) (lf 3391851) (lf 3391851))) (node (node (lf 85232590831888008332066826) (lf 1116987273641361452) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377215173) (lf 8855419050058031251528) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175177905) (lf 1130522265135022122) (lf 16175177905) (lf 16175177905)) (node (lf 954857688062918700) (lf 7969786163542802956324) (lf 954857688062918700) (lf 954857688062918700))) (node (node (lf 1351717) (lf 1080969471201902644) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 9150666050922397696102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3187075) (lf 747672307484590088) (lf 3187075) (lf 3187075)) (lf 1138814))) (node (node (node (lf 13221568645) (lf 105563585773596) (lf 13221568645) (lf 13221568645)) (node (lf 385063) (lf 8855473083357955145782) (lf 385063) (lf 385063)) (node (lf 14564368585) (lf 137998641971220) (lf 14564368585) (lf 14564368585)) (node (lf 3178821) (lf 7969876222341210996748) (lf 3178821) (lf 3178821))) (node (node (lf 3288473609) (lf 13422362664) (lf 3288473609) (lf 3288473609)) (node (lf 11732696719070564040734) (lf 16107159664) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15369789637) (lf 134704670638112) (lf 15369789637) (lf 15369789637)) (node (lf 3408249) (lf 738675003700281370) (lf 3408249) (lf 3408249))) (node (node (lf 2214830101) (lf 7379562415175108132908) (lf 2214830101) (lf 2214830101)) (node (lf 1468229559387750471) (lf 9150548943038434689100) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 2023603) (lf 138001461477438) (lf 2023603) (lf 2023603)) (node (lf 119852807651339) (lf 882806693175001126) (lf 119852807651339) (lf 119852807651339))) (node (node (lf 125355869642884) (lf 1035940071326974004) (lf 125355869642884) (lf 125355869642884)) (node (lf 5839151123) (lf 1130493675550572552) (lf 5839151123) (lf 5839151123)) (node (lf 3326217) (lf 747672309632122888) (lf 3326217) (lf 3326217)) (lf 109960223506504))) (node (node (node (lf 1188989886728839172) (lf 8412580074508629049372) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 132504104607889) (lf 117661166649416) (lf 132504104607889) (lf 132504104607889)) (node (lf 9224371956933029675162) (lf 138000520839190) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391821) (lf 828752501322055700) (lf 3391821) (lf 3391821))) (node (node (lf 945853788618653843) (lf 981896874993221672) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1597507) (lf 9150503900445091135552) (lf 1597507) (lf 1597507)) (node (lf 15504023753) (lf 1103492970386636836) (lf 15504023753) (lf 15504023753)) (node (lf 112159246352395) (lf 792724797103849504) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 6375612447) (lf 1026915280154820652) (lf 6375612447) (lf 6375612447)) (node (lf 118760746287240) (lf 8855473099850629562452) (lf 118760746287240) (lf 118760746287240)) (node (lf 8523800679) (lf 1130522266477199422) (lf 8523800679) (lf 8523800679)) (node (lf 1035927978913873974) (lf 101166881488944) (lf 1035927978913873974) (lf 1035927978913873974))) (node (node (lf 26940786663461) (lf 1026940568519524404) (lf 26940786663461) (lf 26940786663461)) (node (lf 1531272257522516036) (lf 1130514566271811592) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162391) (lf 7969876220142187741192) (lf 3162391) (lf 3162391)) (lf 1080981567373705302)))) (node (node (node (node (lf 1138821) (lf 85770363011100) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 12214681654) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 134702523580428) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260711) (lf 76967961608204) (lf 3260711) (lf 3260711))) (node (node (lf 112710479126669) (lf 864785690750451752) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512780695877238806) (lf 14227947604) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1004422578034032798) (lf 1130500273828397082) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3318163) (lf 12348293142) (lf 3318163) (lf 3318163))) (node (node (lf 14563844233) (lf 131949851967528) (lf 14563844233) (lf 14563844233)) (node (lf 55531042021381) (lf 8486421118188385828936) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906480301) (lf 1103503965637296166) (lf 15906480301) (lf 15906480301)) (node (lf 116553870016523) (lf 999906875724562464) (lf 116553870016523) (lf 116553870016523))) (node (node (lf 6644097059) (lf 868404) (lf 6644097059) (lf 6644097059)) (node (lf 1495237412451287052) (lf 1080981566769725526) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16711884985) (lf 666607516339306504) (lf 16711884985) (lf 16711884985)) (node (lf 15435874315) (lf 999906875724578884) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 1409359877) (lf 954848888547082268) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907620) (lf 954863183674900534) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5973401673) (lf 1130493676355878932) (lf 5973401673) (lf 5973401673)) (node (lf 3375413) (lf 747674508655378444) (lf 3375413) (lf 3375413))) (node (node (lf 1695889) (lf 119852807651368) (lf 1695889) (lf 1695889)) (node (lf 532525) (lf 15301689444) (lf 532525) (lf 532525)) (node (lf 7181459491) (lf 138000118136864) (lf 7181459491) (lf 7181459491)) (node (lf 3162479) (lf 107764488110102) (lf 3162479) (lf 3162479))) (node (node (lf 120407060603027) (lf 105564659515436) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747289221) (lf 8855473093253559795784) (lf 117111747289221) (lf 117111747289221)) (node (lf 811091) (lf 1103486374122078256) (lf 811091) (lf 811091)) (node (lf 100064618266676) (lf 999900283352629284) (lf 100064618266676) (lf 100064618266676))) (node (node (lf 55528894308389) (lf 954873077803057204) (lf 55528894308389) (lf 55528894308389)) (node (lf 630857) (lf 1117024657439916144) (lf 630857) (lf 630857)) (node (lf 3252619) (lf 74771488571400) (lf 3252619) (lf 3252619)) (lf 981890281211904064))) (node (node (node (lf 11074183301) (lf 117658213859356) (lf 11074183301) (lf 11074183301)) (node (lf 62126769446959) (lf 112163071557696) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794139) (lf 1130522263658627092) (lf 1794139) (lf 1794139)) (node (lf 3162439) (lf 792714901499068436) (lf 3162439) (lf 3162439))) (node (node (lf 401425) (lf 15301640232) (lf 401425) (lf 401425)) (node (lf 12886466718) (lf 7896107289032050409536) (lf 12886466718) (lf 12886466718)) (node (lf 130307497435301) (lf 1103473179177041956) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506553) (lf 972862187813208090) (lf 3506553) (lf 3506553))) (node (node (lf 121506572230805) (lf 7896107278036934131756) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933166964805) (lf 981896877409255500) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859795) (lf 16845832262) (lf 1859795) (lf 1859795)) (node (lf 7113965579) (lf 999900283486847014) (lf 7113965579) (lf 7113965579))) (node (node (lf 56628540153895) (lf 963886874261880884) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295916739) (lf 1130496974085505032) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 792708305905909768) (lf 3260685) (lf 3260685)) (lf 963886877550231636))) (node (node (node (lf 1138699) (lf 9150449837458353291292) (lf 1138699) (lf 1138699)) (node (lf 131954281685136) (lf 13422641224) (lf 131954281685136) (lf 131954281685136)) (node (lf 14832853197) (lf 138001460477974) (lf 14832853197) (lf 14832853197)) (node (lf 3244369) (lf 8191102047635353419796) (lf 3244369) (lf 3244369))) (node (node (lf 10182836931262867980292) (lf 963886874261880872) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 6644359235) (lf 954868681233039424) (lf 6644359235) (lf 6644359235)) (node (lf 16712081637) (lf 1130525563267301412) (lf 16712081637) (lf 16712081637)) (node (lf 10470088732) (lf 999890383049900064) (lf 10470088732) (lf 10470088732))) (node (node (lf 4228112407) (lf 1035922479409578028) (lf 4228112407) (lf 4228112407)) (node (lf 58829979623499) (lf 9150666041026793046100) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986798647) (lf 1103492972534120516) (lf 7986798647) (lf 7986798647)) (node (lf 12886007872) (lf 8191327243009885143088) (lf 12886007872) (lf 12886007872))) (node (node (lf 1333091880732508196) (lf 119855223881780) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 119311307530437) (lf 1130525561388253192) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293463) (lf 999873890375745544) (lf 3293463) (lf 3293463)) (lf 1035953267681312868))))) (node (node (node (node (node (lf 155653) (lf 131950455947370) (lf 155653) (lf 155653)) (node (lf 10994466657705893576714) (lf 1080990361923141684) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119311307415701) (lf 1130488178260787212) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277083) (lf 6051198665889813790732) (lf 3277083) (lf 3277083))) (node (node (lf 1155211) (lf 8486421093999130017820) (lf 1155211) (lf 1155211)) (node (lf 3691405331) (lf 117661435084876) (lf 3691405331) (lf 3691405331)) (node (lf 995415378645057692) (lf 138002265882646) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3473749) (lf 792714902975676436) (lf 3473749) (lf 3473749))) (node (node (lf 10537312389) (lf 1026940568519524392) (lf 10537312389) (lf 10537312389)) (node (lf 15235375299) (lf 8412697187890150195264) (lf 15235375299) (lf 15235375299)) (node (lf 131956832239816) (lf 134702523793446) (lf 131956832239816) (lf 131956832239816)) (node (lf 963856091224653852) (lf 96761721258016) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 14966841503) (lf 918834384642424884) (lf 14966841503) (lf 14966841503)) (node (lf 120410416455883) (lf 981902373625217110) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781975) (lf 134704670638150) (lf 16577781975) (lf 16577781975)) (node (lf 13691347020) (lf 972885284000301124) (lf 13691347020) (lf 13691347020)))) (node (node (node (lf 1335431) (lf 7527046286976412385308) (lf 1335431) (lf 1335431)) (node (lf 11068262641749675245580) (lf 864791191127326774) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 122610110882003) (lf 137998105100300) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162411) (lf 7969687071156861091852) (lf 3162411) (lf 3162411))) (node (node (lf 6346382602072256233604) (lf 94565113888808) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 855785096552530086) (lf 126458199326806) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 778329) (lf 1130511268944838682) (lf 778329) (lf 778329)) (node (lf 3391845) (lf 101166075904022) (lf 3391845) (lf 3391845))) (node (node (lf 14497022100) (lf 918828887084269612) (lf 14497022100) (lf 14497022100)) (node (lf 125907571876035) (lf 9150539933640156676168) (lf 125907571876035) (lf 125907571876035)) (node (lf 8523702375) (lf 138001058709546) (lf 8523702375) (lf 8523702375)) (node (lf 131950455947304) (lf 999917870841004064) (lf 131950455947304) (lf 131950455947304))) (node (node (lf 15235063971) (lf 918839882200645684) (lf 15235063971) (lf 15235063971)) (node (lf 130305886871693) (lf 1035947769519194202) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007277) (lf 74771488489480) (lf 2007277) (lf 2007277)) (lf 16107044875))) (node (node (node (lf 4630618117) (lf 85769020932124) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 963870384271835190) (lf 3288719399) (lf 3288719399)) (node (lf 12691900403601495457864) (lf 1103478675661520916) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3359031) (lf 7969786150348663422988) (lf 3359031) (lf 3359031))) (node (node (lf 1695903) (lf 8456142888) (lf 1695903) (lf 1695903)) (node (lf 1564735) (lf 131956831289446) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 138001460477984) (lf 15504007331) (lf 15504007331)) (node (lf 3342703) (lf 972881979022753814) (lf 3342703) (lf 3342703))) (node (node (lf 981871590588432522) (lf 119858310889516) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412634141899923931268) (lf 1080973870188331080) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056437) (lf 138000521019440) (lf 2056437) (lf 2056437)) (node (lf 109960223064116) (lf 999889283538534436) (lf 109960223064116) (lf 109960223064116))) (node (node (lf 125905692565667) (lf 1080973869248479284) (lf 125905692565667) (lf 125905692565667)) (node (lf 1513271052548505616) (lf 134699301388296) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 3350935) (lf 828752500516749320) (lf 3350935) (lf 3350935)) (lf 954873081225707592))) (node (node (node (lf 1368199) (lf 131951865233436) (lf 1368199) (lf 1368199)) (node (lf 91880723694654925561987088) (lf 126456722931776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1558295504352788506) (lf 134701180551190) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3342663) (lf 693635711173345300) (lf 3342663) (lf 3342663))) (node (node (lf 1543675923) (lf 900825483422728232) (lf 1543675923) (lf 1543675923)) (node (lf 4362592289) (lf 8855337980866691924032) (lf 4362592289) (lf 4362592289)) (node (lf 6912794663) (lf 134702523777060) (lf 6912794663) (lf 6912794663)) (node (lf 3359103) (lf 999883785980395546) (lf 3359103) (lf 3359103))) (node (node (lf 120956816408716) (lf 8412670155297269645356) (lf 120956816408716) (lf 120956816408716)) (node (lf 4899512329) (lf 8855401042256591503444) (lf 4899512329) (lf 4899512329)) (node (lf 2007269) (lf 134705074077790) (lf 2007269) (lf 2007269)) (node (lf 8456142859) (lf 8191327237512327004198) (lf 8456142859) (lf 8456142859))) (node (node (lf 10847144912193109418018) (lf 116556688949300) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14698569923) (lf 1103486371437723656) (lf 14698569923) (lf 14698569923)) (node (lf 3260687) (lf 909828288926007304) (lf 3260687) (lf 3260687)) (lf 1080980467862077524)))) (node (node (node (node (lf 286731) (lf 774704900767809564) (lf 286731) (lf 286731)) (node (lf 11544125578) (lf 109963377180726) (lf 11544125578) (lf 11544125578)) (node (lf 9002984002601856041108) (lf 1130493675819008012) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244321) (lf 828743704692031500) (lf 3244321) (lf 3244321))) (node (node (lf 1155085) (lf 8412679153700431380508) (lf 1155085) (lf 1155085)) (node (lf 3557072917) (lf 13691076684) (lf 3557072917) (lf 3557072917)) (node (lf 8523604055) (lf 134700509429786) (lf 8523604055) (lf 8523604055)) (node (lf 3424599) (lf 882786895523250196) (lf 3424599) (lf 3424599))) (node (node (lf 954848892909928580) (lf 1117018059967332392) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55530505150531) (lf 8855473088855513284672) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181262891) (lf 1130511269750145062) (lf 7181262891) (lf 7181262891)) (node (lf 3489988619) (lf 122058139484192) (lf 3489988619) (lf 3489988619))) (node (node (lf 4362346525) (lf 13422362676) (lf 4362346525) (lf 4362346525)) (node (lf 981897982156300426) (lf 8486529212276024311894) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2039929) (lf 1130525566756962392) (lf 2039929) (lf 2039929)) (node (lf 14362001419) (lf 122058139484230) (lf 14362001419) (lf 14362001419)))) (node (node (node (lf 1597579) (lf 774704904928591900) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 900819988146356278) (lf 95119232770189) (lf 95119232770189)) (node (lf 135254427492562) (lf 1103503963892465676) (lf 135254427492562) (lf 135254427492562)) (node (lf 3309867) (lf 76970511826956) (lf 3309867) (lf 3309867))) (node (node (lf 253969) (lf 100059182432296) (lf 253969) (lf 253969)) (node (lf 1107989974220161190) (lf 14362329174) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 193520355442720) (lf 1130522264061280282) (lf 193520355442720) (lf 193520355442720)) (node (lf 3539301) (lf 91264163037206) (lf 3539301) (lf 3539301))) (node (node (lf 1269787) (lf 1026915279751774252) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 963880279876485192) (lf 117111747322053) (lf 117111747322053)) (node (lf 1648386740367179822) (lf 138000118366250) (lf 1648386740367179822) (lf 1648386740367179822)) (node (lf 11543863340) (lf 828755800930730020) (lf 11543863340) (lf 11543863340))) (node (node (lf 12013887651) (lf 1026926274868150324) (lf 12013887651) (lf 12013887651)) (node (lf 990904631520952460) (lf 9150666049822886068324) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523604031) (lf 7231817306008113594376) (lf 8523604031) (lf 8523604031)) (lf 16644137080))) (node (node (node (lf 9463472261) (lf 100066027552796) (lf 9463472261) (lf 9463472261)) (node (lf 4228243499) (lf 981884782781349942) (lf 4228243499) (lf 4228243499)) (node (lf 14564384969) (lf 1130507970007253012) (lf 14564384969) (lf 14564384969)) (node (lf 3309887) (lf 972878683977744396) (lf 3309887) (lf 3309887))) (node (node (lf 2214731789) (lf 1026920777309929512) (lf 2214731789) (lf 2214731789)) (node (lf 11732417495893667069982) (lf 16643981418) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1603336999258325028) (lf 16844898336) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506547) (lf 118753161953302) (lf 3506547) (lf 3506547))) (node (node (lf 2214830107) (lf 131952938975276) (lf 2214830107) (lf 2214830107)) (node (lf 56630687899719) (lf 9150539935839179931724) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056439) (lf 1130522265537675312) (lf 2056439) (lf 2056439)) (node (lf 116553870114827) (lf 792724798580326438) (lf 116553870114827) (lf 116553870114827))) (node (node (lf 1026915284114751620) (lf 963882476215304244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5704933443) (lf 134699301470216) (lf 5704933443) (lf 5704933443)) (node (lf 3227913) (lf 8191093033839028895752) (lf 3227913) (lf 3227913)) (lf 1035937874518523976))) (node (node (node (lf 1188972292932182020) (lf 7527136358968959959068) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 106114751766673) (lf 12885934144) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245066907) (lf 134701583253526) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260747) (lf 882786895388737556) (lf 3260747) (lf 3260747))) (node (node (lf 12013707411) (lf 105560230330408) (lf 12013707411) (lf 12013707411)) (node (lf 12953567416) (lf 8412634137495366893632) (lf 12953567416) (lf 12953567416)) (node (lf 135255434215590) (lf 1103489671851704356) (lf 135255434215590) (lf 135255434215590)) (node (lf 9060024331) (lf 101166075904032) (lf 9060024331) (lf 9060024331))) (node (node (lf 2214846491) (lf 8412697176895033917484) (lf 2214846491) (lf 2214846491)) (node (lf 119310502109321) (lf 8855464092651374805076) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121147495) (lf 138001460543550) (lf 8121147495) (lf 8121147495)) (node (lf 954863185621057590) (lf 972870983906541610) (lf 954863185621057590) (lf 954863185621057590))) (node (node (lf 1035927981061849222) (lf 1080981565829988404) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933972369477) (lf 134699301781512) (lf 48933972369477) (lf 48933972369477)) (node (lf 3195157) (lf 7969849198544423469064) (lf 3195157) (lf 3195157)) (lf 1026938371845161046)))) (node (node (node (node (lf 548899) (lf 1026906483658653724) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 119858981978166) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775720983) (lf 1130496974353940492) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162407) (lf 7453151215494289850380) (lf 3162407) (lf 3162407))) (node (node (lf 81000834017453136398098442) (lf 94561490010152) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 34638307581975) (lf 117661971955796) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245099727) (lf 1103473178505953306) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391835) (lf 999880487445512212) (lf 3391835) (lf 3391835))) (node (node (lf 1252047979033116695) (lf 131948912394280) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 55531042054213) (lf 1080969472141819968) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177901) (lf 1130514568285077542) (lf 16175177901) (lf 16175177901)) (node (lf 112159246352424) (lf 999903577189629984) (lf 112159246352424) (lf 112159246352424))) (node (node (lf 2885984291) (lf 14630469684) (lf 2885984291) (lf 2885984291)) (node (lf 5167996997) (lf 9150621006130030886998) (lf 5167996997) (lf 5167996997)) (node (lf 25233924184) (lf 8190984947447971807240) (lf 25233924184) (lf 25233924184)) (node (lf 15301927012) (lf 972881979022819390) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 7158066364012550996100) (lf 864776894657495068) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 918834386655871030) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973401685) (lf 134700106776596) (lf 5973401685) (lf 5973401685)) (node (lf 3211569) (lf 738667309400621068) (lf 3211569) (lf 3211569))) (node (node (lf 1187979) (lf 112155286732840) (lf 1187979) (lf 1187979)) (node (lf 16711688377) (lf 131956025983066) (lf 16711688377) (lf 16711688377)) (node (lf 6778806339) (lf 134701314785312) (lf 6778806339) (lf 6778806339)) (node (lf 3441003) (lf 101166881308694) (lf 3441003) (lf 3441003))) (node (node (lf 10404368998033204142090) (lf 94566456131628) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 117111478853765) (lf 981894678385999944) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175169712) (lf 1130525563669954602) (lf 16175169712) (lf 16175169712)) (node (lf 1026915279751708683) (lf 882806693040783396) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 55528894275619) (lf 1116998268757737524) (lf 55528894275619) (lf 55528894275619)) (node (lf 1062970472097415308) (lf 1117019159881777254) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3195139) (lf 792708304429383688) (lf 3195139) (lf 3195139)) (lf 900825487650652224))) (node (node (node (lf 10000375941) (lf 109961632350236) (lf 10000375941) (lf 10000375941)) (node (lf 516143) (lf 9150620988537844842550) (lf 516143) (lf 516143)) (node (lf 16711885013) (lf 1103492969312894996) (lf 16711885013) (lf 16711885013)) (node (lf 3195205) (lf 972854491232124940) (lf 3195205) (lf 3195205))) (node (node (lf 139273) (lf 13690830888) (lf 139273) (lf 139273)) (node (lf 106115691372703) (lf 16644030584) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789605) (lf 138003205521440) (lf 15369789605) (lf 15369789605)) (node (lf 3424633) (lf 101165404782618) (lf 3424633) (lf 3424633))) (node (node (lf 2214830093) (lf 8412580083304722071596) (lf 2214830093) (lf 2214830093)) (node (lf 1468229559387742274) (lf 8486484170782192386124) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 2056419) (lf 134703329247300) (lf 2056419) (lf 2056419)) (node (lf 125353386082356) (lf 101166210400294) (lf 125353386082356) (lf 125353386082356))) (node (node (lf 1368103) (lf 1080976068271767604) (lf 1368103) (lf 1368103)) (node (lf 6107586579) (lf 1103473177297993736) (lf 6107586579) (lf 6107586579)) (node (lf 3178765) (lf 7969741112153366380552) (lf 3178765) (lf 3178765)) (lf 1026932871938015243))) (node (node (node (lf 1188989886728896521) (lf 8486367050803601473564) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 105564995944592) (lf 119860189937736) (lf 105564995944592) (lf 105564995944592)) (node (lf 9224371956933029609626) (lf 16443179030) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490125) (lf 738671707447132180) (lf 3490125) (lf 3490125))) (node (node (lf 1220629) (lf 112157300195368) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 7896161332227578953792) (lf 4765294659) (lf 4765294659)) (node (lf 16712081639) (lf 1130514568150859812) (lf 16712081639) (lf 16712081639)) (node (lf 117656804573195) (lf 101166210138144) (lf 117656804573195) (lf 117656804573195))) (node (node (lf 2080595991) (lf 8855464070661142249516) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 1035944470984310868) (lf 1663051) (lf 1663051)) (node (lf 8523800663) (lf 1130525565012131902) (lf 8523800663) (lf 8523800663)) (node (lf 100064618692662) (lf 882802288686039088) (lf 100064618692662) (lf 100064618692662))) (node (node (lf 22542605918217) (lf 1035947767908483124) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531272257522515988) (lf 1103500665089097736) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211543) (lf 8191237149027105013768) (lf 3211543) (lf 3211543)) (lf 1117010364392734806)))) (node (node (node (node (lf 1204357) (lf 774704901304713244) (lf 1204357) (lf 1204357)) (node (lf 3288703013) (lf 131953610063926) (lf 3288703013) (lf 3288703013)) (node (lf 65426780905495) (lf 138001058463756) (lf 65426780905495) (lf 65426780905495)) (node (lf 3309863) (lf 792710503452557324) (lf 3309863) (lf 3309863))) (node (node (lf 95118293049477) (lf 918828887084204072) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091763) (lf 131955623329876) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610177982622) (lf 134702523695130) (lf 122610177982622) (lf 122610177982622)) (node (lf 3440993) (lf 107756703186966) (lf 3440993) (lf 3440993))) (node (node (lf 14564139157) (lf 819749693805723692) (lf 14564139157) (lf 14564139157)) (node (lf 97926090784102505085681668) (lf 7896161336625625464904) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584178279) (lf 1130525563401519142) (lf 7584178279) (lf 7584178279)) (node (lf 117656804573224) (lf 118753161953312) (lf 117656804573224) (lf 117656804573224))) (node (node (lf 87650737709102135901454371) (lf 16107044916) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 121509793849541) (lf 1117010363788755030) (lf 121509793849541) (lf 121509793849541)) (node (lf 1121531563521802424) (lf 8191020976244990836744) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 15436177510) (lf 8191327254005001420868) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 2483101701) (lf 963856087936040988) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693907596) (lf 954863185017077814) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8120901719) (lf 1103473178103300116) (lf 8120901719) (lf 8120901719)) (node (lf 3391797) (lf 6494019602851450667020) (lf 3391797) (lf 3391797))) (node (node (lf 1302667) (lf 125351036878888) (lf 1302667) (lf 1302667)) (node (lf 532509) (lf 131956697071716) (lf 532509) (lf 532509)) (node (lf 15504023779) (lf 138000520839200) (lf 15504023779) (lf 15504023779)) (node (lf 3211631) (lf 12348604438) (lf 3211631) (lf 3211631))) (node (node (lf 711654513434574986) (lf 109962706092076) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907840311429) (lf 1035937873914544200) (lf 125907840311429) (lf 125907840311429)) (node (lf 811059) (lf 1130507971886301232) (lf 811059) (lf 811059)) (node (lf 1105972) (lf 855774093852000292) (lf 1105972) (lf 1105972))) (node (node (lf 55528894341157) (lf 963880277192015924) (lf 55528894341157) (lf 55528894341157)) (node (lf 7583932489) (lf 1103458883646619656) (lf 7583932489) (lf 7583932489)) (node (lf 3260675) (lf 909801896485847048) (lf 3260675) (lf 3260675)) (lf 1026926277217255488))) (node (node (node (lf 13221666949) (lf 119857237147676) (lf 13221666949) (lf 13221666949)) (node (lf 35737416605737) (lf 116561118134336) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232909840411) (lf 1130525562193559572) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211591) (lf 6051225691885624573972) (lf 3211591) (lf 3211591))) (node (node (lf 9731940489) (lf 15435874344) (lf 9731940489) (lf 9731940489)) (node (lf 105565935550622) (lf 8043681241621995257920) (lf 105565935550622) (lf 105565935550622)) (node (lf 9003074083391570215076) (lf 1130494776941264932) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539321) (lf 7969732114849716273178) (lf 3539321) (lf 3539321))) (node (node (lf 121506572230797) (lf 8412616112101741101100) (lf 121506572230797) (lf 121506572230797)) (node (lf 40136939708425) (lf 8486529206778466173004) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859763) (lf 134703731900490) (lf 1859763) (lf 1859763)) (node (lf 131950455947316) (lf 882796791127900198) (lf 131950455947316) (lf 131950455947316))) (node (node (lf 56628540203047) (lf 1026937269984591924) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295916691) (lf 1103478674856214536) (lf 14295916691) (lf 14295916691)) (node (lf 3326221) (lf 7969786148149640167432) (lf 3326221) (lf 3326221)) (lf 963886874261880843))) (node (node (node (lf 106507) (lf 864776898818342940) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 131954818023496) (lf 1466419) (lf 1466419)) (node (lf 14832853149) (lf 134703328296982) (lf 14832853149) (lf 14832853149)) (node (lf 3342673) (lf 6494019607249497178132) (lf 3342673) (lf 3342673))) (node (node (lf 10182981046450943836164) (lf 1026937269984591912) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 13624713411) (lf 8855392024062220468288) (lf 13624713411) (lf 13624713411)) (node (lf 16175112393) (lf 1103475378334548006) (lf 16175112393) (lf 16175112393)) (node (lf 10469212171) (lf 792726996127137824) (lf 10469212171) (lf 10469212171))) (node (node (lf 6375596055) (lf 8855473077860397006892) (lf 6375596055) (lf 6375596055)) (node (lf 12175256454401242972170) (lf 1080980467258097748) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 7986667575) (lf 1103500669115629636) (lf 7986667575) (lf 7986667575)) (node (lf 12885426187) (lf 882809992917844030) (lf 12885426187) (lf 12885426187))) (node (node (lf 1333088032240467976) (lf 1035953265466703924) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 119311307530389) (lf 1103463281961631756) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326231) (lf 8191327221019652587528) (lf 3326231) (lf 3326231)) (lf 1080989263955099748))))) (node (node (node (node (node (lf 286725) (lf 1117024658043895920) (lf 286725) (lf 286725)) (node (lf 90068884478223274941366282) (lf 8456585268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330671253) (lf 134699569905676) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293467) (lf 6124985642184786214924) (lf 3293467) (lf 3293467))) (node (node (lf 1269899) (lf 918820093004709916) (lf 1269899) (lf 1269899)) (node (lf 12282388643) (lf 119860458373196) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 134704670638102) (lf 1826911) (lf 1826911)) (node (lf 3490133) (lf 882806691967041556) (lf 3490133) (lf 3490133))) (node (node (lf 14295474325) (lf 119853881704488) (lf 14295474325) (lf 14295474325)) (node (lf 1017928978064244931) (lf 8486484164185122619456) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 136354878750920) (lf 138001058676774) (lf 136354878750920) (lf 136354878750920)) (node (lf 1116978478555529244) (lf 972874282441244704) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 122058542669978) (lf 1026920777309929524) (lf 122058542669978) (lf 122058542669978)) (node (lf 120410282221763) (lf 8855419057754612645974) (lf 120410282221763) (lf 120410282221763)) (node (lf 16577781943) (lf 138003608223814) (lf 16577781943) (lf 16577781943)) (node (lf 14228185172) (lf 999906881764573252) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 1597575) (lf 7822194192156302082076) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 8855301946572114755638) (lf 97318390292645) (lf 97318390292645)) (node (lf 135804653084887) (lf 1103492968776024076) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195179) (lf 738667307118886924) (lf 3195179) (lf 3195179))) (node (node (lf 7526974222789667537028) (lf 1080958476085461032) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1107989974287311026) (lf 14362165334) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 6376071201) (lf 137999044624410) (lf 6376071201) (lf 6376071201)) (node (lf 3424613) (lf 90164651393046) (lf 3424613) (lf 3424613))) (node (node (lf 118759605043336) (lf 954857684640104492) (lf 118759605043336) (lf 118759605043336)) (node (lf 117111747289283) (lf 954873080621727816) (lf 117111747289283) (lf 117111747289283)) (node (lf 8523702319) (lf 1130507971483648042) (lf 8523702319) (lf 8523702319)) (node (lf 9060728872) (lf 828753601907441700) (lf 9060728872) (lf 9060728872))) (node (node (lf 11476983971) (lf 954868679756480564) (lf 11476983971) (lf 11476983971)) (node (lf 121509793800333) (lf 1080983764853407834) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007261) (lf 999873890375352328) (lf 2007261) (lf 2007261)) (lf 16107266160))) (node (node (node (lf 2483200005) (lf 1080949679992504348) (lf 2483200005) (lf 2483200005)) (node (lf 4228259887) (lf 8412697182392592056374) (lf 4228259887) (lf 4228259887)) (node (lf 119311441764553) (lf 1130500273425743892) (lf 119311441764553) (lf 119311441764553)) (node (lf 3408183) (lf 882806691430170636) (lf 3408183) (lf 3408183))) (node (node (lf 927828394321723526) (lf 12214255656) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 35738356211759) (lf 136354877866086) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876069) (lf 134703328296992) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 999903577189629974) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 125355869110316) (lf 1286173) (lf 1286173)) (node (lf 8412670170696942895236) (lf 1117002667207360584) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2007267) (lf 1103492971191943216) (lf 2007267) (lf 2007267)) (node (lf 109955995041803) (lf 8191327236412815376420) (lf 109955995041803) (lf 109955995041803))) (node (node (lf 125905692565637) (lf 1117002666804314164) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728595) (lf 137997836271624) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 7231862342004387381256) (lf 3514795) (lf 3514795)) (lf 963880280480464968))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (node (lf 91882494582086001678942224) (lf 12885770304) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610379350219) (lf 137999715434518) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162443) (lf 7969687075554907602964) (lf 3162443) (lf 3162443))) (node (node (lf 1812111379) (lf 918839882200645672) (lf 1812111379) (lf 1812111379)) (node (lf 35738356162593) (lf 9150485886046581620800) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400238163494748198) (lf 138001058660388) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3383707) (lf 8191327230915257237530) (lf 3383707) (lf 3383707))) (node (node (lf 990878240020267148) (lf 8486457131592242069548) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166948361) (lf 9150548947436481200212) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007253) (lf 138003608961118) (lf 2007253) (lf 2007253)) (node (lf 12214951990) (lf 828759099868315690) (lf 12214951990) (lf 12214951990))) (node (node (lf 127005875298467) (lf 981902372551442484) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698569875) (lf 1130507969201946632) (lf 14698569875) (lf 14698569875)) (node (lf 3293455) (lf 972878683709308936) (lf 3293455) (lf 3293455)) (lf 1117009264881107028)))) (node (node (node (node (lf 548875) (lf 85765396955164) (lf 548875) (lf 548875)) (node (lf 94569476931722) (lf 112162400469046) (lf 94569476931722) (lf 94569476931722)) (node (lf 9003002017000365523092) (lf 1103473177566429196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277089) (lf 7010429357724455305228) (lf 3277089) (lf 3277089))) (node (node (lf 80999653353768227677749252) (lf 1026906484061798428) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387137825643986964) (lf 131955086458956) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376054815) (lf 137999044313114) (lf 6376054815) (lf 6376054815)) (node (lf 3490135) (lf 7969876226739257507860) (lf 3490135) (lf 3490135))) (node (node (lf 1252030385236402194) (lf 125352782102568) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 55531042021443) (lf 9150620994035402981440) (lf 55531042021443) (lf 55531042021443)) (node (lf 1630361895557480490) (lf 134701315047462) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 100059182333963) (lf 882809985133166624) (lf 100059182333963) (lf 100059182333963))) (node (node (lf 10625612834976808796176) (lf 13690830900) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 981896882577490058) (lf 1026938369899003990) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 206716307161176) (lf 5460866824533992112136) (lf 206716307161176) (lf 206716307161176)) (node (lf 14362435670) (lf 999917876880851032) (lf 14362435670) (lf 14362435670)))) (node (node (node (lf 1335443) (lf 8855211860285916020764) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 7896125297933001785398) (lf 130303739125925) (lf 130303739125925)) (node (lf 135254830153943) (lf 1130525561656688652) (lf 135254830153943) (lf 135254830153943)) (node (lf 3326251) (lf 972854491231813644) (lf 3326251) (lf 3326251))) (node (node (lf 253963) (lf 426024) (lf 253963) (lf 253963)) (node (lf 12953526455) (lf 125358956118106) (lf 12953526455) (lf 12953526455)) (node (lf 1859683) (lf 1130525562596212762) (lf 1859683) (lf 1859683)) (node (lf 3457383) (lf 972868784883023894) (lf 3457383) (lf 3457383))) (node (node (lf 50029725442067) (lf 94565113954348) (lf 50029725442067) (lf 50029725442067)) (node (lf 125907840344261) (lf 8486484168583169130568) (lf 125907840344261) (lf 125907840344261)) (node (lf 1974385) (lf 1130514568553513002) (lf 1974385) (lf 1974385)) (node (lf 900814492534374444) (lf 828759099465662500) (lf 900814492534374444) (lf 900814492534374444))) (node (node (lf 15235113123) (lf 1035933474257109044) (lf 15235113123) (lf 15235113123)) (node (lf 1062962225558880396) (lf 1117018060370149476) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1720444884563509310) (lf 693629114103578632) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1106046))) (node (node (node (lf 10000343173) (lf 7379517370382741323804) (lf 10000343173) (lf 10000343173)) (node (lf 385067) (lf 1026920777712959542) (lf 385067) (lf 385067)) (node (lf 16711885015) (lf 1103489670777962516) (lf 16711885015) (lf 16711885015)) (node (lf 3350935) (lf 999900281742016524) (lf 3350935) (lf 3350935))) (node (node (lf 139277) (lf 1080963973643681832) (lf 139277) (lf 139277)) (node (lf 11732696719620923834398) (lf 1032298) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1603336999258325028) (lf 134703730999328) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3252619) (lf 122052099489814) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 136350985551916) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468220762355195970) (lf 954875279644983372) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2023651) (lf 1130525564072607792) (lf 2023651) (lf 2023651)) (node (lf 117656804573236) (lf 7969786164642314584102) (lf 117656804573236) (lf 117656804573236))) (node (node (lf 125355399856260) (lf 981896874993221684) (lf 125355399856260) (lf 125355399856260)) (node (lf 5704933395) (lf 137997836353544) (lf 5704933395) (lf 5704933395)) (node (lf 3260681) (lf 6494001586253917896712) (lf 3260681) (lf 3260681)) (lf 109960223342664))) (node (node (node (lf 1188989885118226436) (lf 7822284264148849655836) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 132504104607917) (lf 112163608428616) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610245001371) (lf 138000118136854) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342667) (lf 81368558338068) (lf 3342667) (lf 3342667))) (node (node (lf 14161191059) (lf 105561572507688) (lf 14161191059) (lf 14161191059)) (node (lf 12953567408) (lf 8486421113790339317824) (lf 12953567408) (lf 12953567408)) (node (lf 16175128805) (lf 134701180829732) (lf 16175128805) (lf 16175128805)) (node (lf 9060122635) (lf 90164651393056) (lf 9060122635) (lf 9060122635))) (node (node (lf 2214846487) (lf 8486484153190006341676) (lf 2214846487) (lf 2214846487)) (node (lf 13490495625) (lf 9150611997831264501844) (lf 13490495625) (lf 13490495625)) (node (lf 8121147479) (lf 1130514569895690302) (lf 8121147479) (lf 8121147479)) (node (lf 963870384875814966) (lf 855785096081817648) (lf 963870384875814966) (lf 963870384875814966))) (node (node (lf 126456052375686) (lf 1117010363385823284) (lf 126456052375686) (lf 126456052375686)) (node (lf 46734814781461) (lf 137997836664840) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227925) (lf 882780298453483528) (lf 3227925) (lf 3227925)) (lf 1035945571099918422)))) (node (node (node (node (lf 9518817198302440800260) (lf 85769020833820) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 3288703019) (lf 125356540198966) (lf 3288703019) (lf 3288703019)) (node (lf 48934106488855) (lf 1103478675124649996) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211559) (lf 7969660049559096819724) (lf 3211559) (lf 3211559))) (node (node (lf 112709673787525) (lf 819749693805658152) (lf 112709673787525) (lf 112709673787525)) (node (lf 11437512784544503578662) (lf 119860995244116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245099679) (lf 1130494776270176282) (lf 122610245099679) (lf 122610245099679)) (node (lf 3440987) (lf 91262015504406) (lf 3440987) (lf 3440987))) (node (node (lf 10256777044239291965458) (lf 136347495776296) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 55531042086981) (lf 7822338331533634011208) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676941) (lf 1103500667102363686) (lf 15906676941) (lf 15906676941)) (node (lf 112155286634507) (lf 107756837699616) (lf 112155286634507) (lf 112155286634507))) (node (node (lf 6644080675) (lf 15301640244) (lf 6644080675) (lf 6644080675)) (node (lf 5167996941) (lf 1035945570495938646) (lf 5167996941) (lf 5167996941)) (node (lf 16712130777) (lf 666607513789169672) (lf 16712130777) (lf 16712130777)) (node (lf 15301640203) (lf 8191327250706466537534) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 1089541) (lf 900805692213329948) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 8855355989767643299894) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106603593) (lf 137998641659924) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244337) (lf 7969732107153134878732) (lf 3244337) (lf 3244337))) (node (node (lf 1187975) (lf 116553870114856) (lf 1187975) (lf 1187975)) (node (lf 136352328261814) (lf 136354072559706) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181492323) (lf 137999849668640) (lf 7181492323) (lf 7181492323)) (node (lf 3506539) (lf 882802288551657494) (lf 3506539) (lf 3506539))) (node (node (lf 10404368998033136959498) (lf 100067101294636) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125907571875973) (lf 9150611991234194735176) (lf 125907571875973) (lf 125907571875973)) (node (lf 974947) (lf 134702523875376) (lf 974947) (lf 974947)) (node (lf 94565113888779) (lf 101166076182564) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 29140078370853) (lf 105561572507700) (lf 29140078370853) (lf 29140078370853)) (node (lf 14966972619) (lf 1117024657037197418) (lf 14966972619) (lf 14966972619)) (node (lf 3219847) (lf 101164196823048) (lf 3219847) (lf 3219847)) (lf 954868683179196480))) (node (node (node (lf 11074117765) (lf 112160655638556) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 1035927978309894198) (lf 1450033) (lf 1450033)) (node (lf 16711885001) (lf 1130514567077117972) (lf 16711885001) (lf 16711885001)) (node (lf 3227973) (lf 999876089399001100) (lf 3227973) (lf 3227973))) (node (node (lf 3288604689) (lf 14227767336) (lf 3288604689) (lf 3288604689)) (node (lf 105565935550622) (lf 7527172407557188288576) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906676933) (lf 134705073340448) (lf 15906676933) (lf 15906676933)) (node (lf 3449251) (lf 882790193923620890) (lf 3449251) (lf 3449251))) (node (node (lf 1946329101) (lf 8855301941074556616748) (lf 1946329101) (lf 1946329101)) (node (lf 1646665) (lf 981896876067078220) (lf 1646665) (lf 1646665)) (node (lf 2056403) (lf 138001864130628) (lf 2056403) (lf 2056403)) (node (lf 125351036878859) (lf 909828290939273254) (lf 125351036878859) (lf 125351036878859))) (node (node (lf 30239321546787) (lf 1117004865827602484) (lf 30239321546787) (lf 30239321546787)) (node (lf 14430150867) (lf 1130494775062216712) (lf 14430150867) (lf 14430150867)) (node (lf 3195149) (lf 8191102041038283653128) (lf 3195149) (lf 3195149)) (lf 112157300195339))) (node (node (node (lf 13490004101) (lf 864776897476165660) (lf 13490004101) (lf 13490004101)) (node (lf 131954281685164) (lf 125357748158536) (lf 131954281685164) (lf 131954281685164)) (node (lf 9224362949183415074970) (lf 16845832214) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178833) (lf 828753600833699860) (lf 3178833) (lf 3178833))) (node (node (lf 46732801187861) (lf 1080976068271767592) (lf 46732801187861) (lf 46732801187861)) (node (lf 5033730115) (lf 8412670166292385923136) (lf 5033730115) (lf 5033730115)) (node (lf 16175128777) (lf 1103500666968145956) (lf 16175128777) (lf 16175128777)) (node (lf 131950455947275) (lf 91264163037216) (lf 131950455947275) (lf 131950455947275))) (node (node (lf 4228112411) (lf 9150611975841031946284) (lf 4228112411) (lf 4228112411)) (node (lf 50032947060803) (lf 1080980466318524500) (lf 50032947060803) (lf 50032947060803)) (node (lf 8523800631) (lf 134703328313412) (lf 8523800631) (lf 8523800631)) (node (lf 1080963975187660854) (lf 7969876242132420296752) (lf 1080963975187660854) (lf 1080963975187660854))) (node (node (lf 26940786663433) (lf 119853881704500) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531270608053633044) (lf 1130522262853320712) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227927) (lf 909801896486158344) (lf 3227927) (lf 3227927)) (lf 117656804900950)))) (node (node (node (node (lf 1335429) (lf 94568469331996) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 136351656640566) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151174) (lf 1130507969470382092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326247) (lf 6051225687487578062860) (lf 3326247) (lf 3326247))) (node (node (lf 112710479093893) (lf 954857684640038952) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107957927) (lf 136353669906516) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610177917086) (lf 138001058578458) (lf 122610177917086) (lf 122610177917086)) (node (lf 3490145) (lf 4697882646) (lf 3490145) (lf 3490145))) (node (node (lf 14564139145) (lf 11543150636) (lf 14564139145) (lf 14564139145)) (node (lf 97926681079912863791333380) (lf 8486457146985404858440) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523751531) (lf 1103478677137915946) (lf 8523751531) (lf 8523751531)) (node (lf 125353386082344) (lf 122052099489824) (lf 125353386082344) (lf 125353386082344))) (node (node (lf 11208532131) (lf 16643981364) (lf 11208532131) (lf 11208532131)) (node (lf 130305886871749) (lf 8486529214475047567450) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056411) (lf 74768938352648) (lf 2056411) (lf 2056411)) (node (lf 1106026) (lf 999917870841004102) (lf 1106026) (lf 1106026)))) (node (node (node (lf 4630585349) (lf 981870486713958428) (lf 4630585349) (lf 4630585349)) (node (lf 1062944631225090188) (lf 8412679167994082541622) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5973385289) (lf 1130494775867523092) (lf 5973385289) (lf 5973385289)) (node (lf 3473717) (lf 828755799320117260) (lf 3473717) (lf 3473717))) (node (node (lf 1695883) (lf 126450682724392) (lf 1695883) (lf 1695883)) (node (lf 434221) (lf 136354743648356) (lf 434221) (lf 434221)) (node (lf 15369789635) (lf 16443179040) (lf 15369789635) (lf 15369789635)) (node (lf 3244399) (lf 118759604551702) (lf 3244399) (lf 3244399))) (node (node (lf 8043492070650799079562) (lf 112161729380396) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182341) (lf 1080973869248757832) (lf 125908377182341) (lf 125908377182341)) (node (lf 679987) (lf 1103489672657010736) (lf 679987) (lf 679987)) (node (lf 425995) (lf 882795691616272420) (lf 425995) (lf 425995))) (node (node (lf 88253503491431971867082756) (lf 981894675969933364) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 925773) (lf 1130480481410842632) (lf 925773) (lf 925773)) (node (lf 3285391) (lf 972852292208558088) (lf 3285391) (lf 3285391)) (lf 1035933476472012864))) (node (node (node (lf 13221798021) (lf 125354795368476) (lf 13221798021) (lf 13221798021)) (node (lf 62125695672361) (lf 117660629778496) (lf 62125695672361) (lf 62125695672361)) (node (lf 1558297154224275530) (lf 137999044263958) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227975) (lf 6125012668180596998164) (lf 3227975) (lf 3227975))) (node (node (lf 11879456909) (lf 868392) (lf 11879456909) (lf 11879456909)) (node (lf 12819284126) (lf 8412616123096857378880) (lf 12819284126) (lf 12819284126)) (node (lf 1892455) (lf 1130496975964553252) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 828753601236353050) (lf 3187075) (lf 3187075))) (node (node (lf 121506572181645) (lf 8412634126500250615852) (lf 121506572181645) (lf 121506572181645)) (node (lf 5973286983) (lf 8855473095452583051340) (lf 5973286983) (lf 5973286983)) (node (lf 1728691) (lf 138002266783818) (lf 1728691) (lf 1728691)) (node (lf 131948911951883) (lf 8191237165519779430438) (lf 131948911951883) (lf 131948911951883))) (node (node (lf 10846928735012546469922) (lf 1035944469373550644) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14698602707) (lf 1130500272620437512) (lf 14698602707) (lf 14698602707)) (node (lf 3162383) (lf 855785093397463048) (lf 3162383) (lf 3162383)) (lf 1026937272333533268))) (node (node (node (lf 221195) (lf 7527172387765978988572) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 136352864600136) (lf 3691421747) (lf 3691421747)) (node (lf 14832804045) (lf 138001863180310) (lf 14832804045) (lf 14832804045)) (node (lf 3375445) (lf 765693305211404308) (lf 3375445) (lf 3375445))) (node (node (lf 10537312403) (lf 116555346772008) (lf 10537312403) (lf 10537312403)) (node (lf 14161584323) (lf 9150539929242110165056) (lf 14161584323) (lf 14161584323)) (node (lf 16711983305) (lf 1130496976098770982) (lf 16711983305) (lf 16711983305)) (node (lf 10470121500) (lf 93463186325536) (lf 10470121500) (lf 10470121500))) (node (node (lf 6375858207) (lf 1116987274044571692) (lf 6375858207) (lf 6375858207)) (node (lf 12175328511995280900106) (lf 1117009264277127252) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16712130791) (lf 1103503967650562116) (lf 16712130791) (lf 16712130791)) (node (lf 13422878792) (lf 104465953243198) (lf 13422878792) (lf 13422878792))) (node (node (lf 1333091880732508168) (lf 1080989262411497524) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 121510330785989) (lf 1130484879725854732) (lf 121510330785989) (lf 121510330785989)) (node (lf 3162395) (lf 666609712141336588) (lf 3162395) (lf 3162395)) (lf 126452897759334))))) (node (node (node (node (node (lf 548869) (lf 131950456062064) (lf 548869) (lf 548869)) (node (lf 10994736874783114616842) (lf 131949851967540) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 9003002018649834406084) (lf 137998104789004) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178785) (lf 6272559594774731063308) (lf 3178785) (lf 3178785))) (node (node (lf 1400971) (lf 8855355975473992138780) (lf 1400971) (lf 1400971)) (node (lf 12282388627) (lf 125358016593996) (lf 12282388627) (lf 12282388627)) (node (lf 6376087639) (lf 138003205521430) (lf 6376087639) (lf 6376087639)) (node (lf 3359063) (lf 101165002440724) (lf 3359063) (lf 3359063))) (node (node (lf 14295408773) (lf 119855223881768) (lf 14295408773) (lf 14295408773)) (node (lf 1613893) (lf 8855419045659984740416) (lf 1613893) (lf 1613893)) (node (lf 136355549855944) (lf 1130507971215212582) (lf 136355549855944) (lf 136355549855944)) (node (lf 94560953106443) (lf 107764488110112) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 2214846493) (lf 100064014286900) (lf 2214846493) (lf 2214846493)) (node (lf 8043708269824413548682) (lf 9150566962934502342742) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577650871) (lf 1130522267282505802) (lf 16577650871) (lf 16577650871)) (node (lf 14227767307) (lf 111063023042630) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 1204363) (lf 8043555121041219354652) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 7527172402059630149686) (lf 97318390292621) (lf 97318390292621)) (node (lf 122060287959250) (lf 1130514566540247052) (lf 122060287959250) (lf 122060287959250)) (node (lf 3244331) (lf 792710503452639244) (lf 3244331) (lf 3244331))) (node (node (lf 7527046280383705464964) (lf 1116987273641295912) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1107986675685277862) (lf 131955757547606) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 778273) (lf 1130514567479771162) (lf 778273) (lf 778273)) (node (lf 3457381) (lf 792724797103849494) (lf 3457381) (lf 3457381))) (node (node (lf 14497022088) (lf 963864884029063212) (lf 14497022088) (lf 14497022088)) (node (lf 125907840311491) (lf 8043744296414825070664) (lf 125907840311491) (lf 125907840311491)) (node (lf 1648379043383132206) (lf 1130511270018580522) (lf 1648379043383132206) (lf 1648379043383132206)) (node (lf 94561490010123) (lf 747687702794911780) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 12013854883) (lf 963875879145439284) (lf 12013854883) (lf 12013854883)) (node (lf 130305886822541) (lf 1080983765792981082) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941725) (lf 693629111553441800) (lf 1941725) (lf 1941725)) (lf 16644104312))) (node (node (node (lf 4630683653) (lf 1116978477548339228) (lf 4630683653) (lf 4630683653)) (node (lf 401455) (lf 8486484158687564480566) (lf 401455) (lf 401455)) (node (lf 136903762043093) (lf 134702523645972) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244351) (lf 101164465569804) (lf 3244351) (lf 3244351))) (node (node (lf 1187857) (lf 918834384642424872) (lf 1187857) (lf 1187857)) (node (lf 69823350956087) (lf 15436071014) (lf 69823350956087) (lf 69823350956087)) (node (lf 195719848542276) (lf 138001863180320) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359091) (lf 107756837699606) (lf 3359091) (lf 3359091))) (node (node (lf 18143888236565) (lf 126455380754476) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172895966150788) (lf 8486457149184428113996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007251) (lf 1130514568956166192) (lf 2007251) (lf 2007251)) (node (lf 112155286732811) (lf 828755801064947750) (lf 112155286732811) (lf 112155286732811))) (node (node (lf 94569074278532) (lf 109959619084340) (lf 94569074278532) (lf 94569074278532)) (node (lf 5839167571) (lf 1103466580228128776) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 738665110377365512) (lf 3178761) (lf 3178761)) (lf 981894678989979720))) (node (node (node (lf 40134925950981) (lf 10470015004) (lf 40134925950981) (lf 40134925950981)) (node (lf 91882494649641645491191824) (lf 131954281152576) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610379350171) (lf 134701314785302) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195211) (lf 738671705165398036) (lf 3195211) (lf 3195211))) (node (node (lf 1812127763) (lf 954868679756480552) (lf 1812127763) (lf 1812127763)) (node (lf 106115691389105) (lf 900825487046672448) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007335) (lf 1103486373316771876) (lf 15504007335) (lf 15504007335)) (node (lf 3408255) (lf 747687700647411744) (lf 3408255) (lf 3408255))) (node (node (lf 120956816359564) (lf 954857687458938924) (lf 120956816359564) (lf 120956816359564)) (node (lf 5973286921) (lf 963886876946251860) (lf 5973286921) (lf 5973286921)) (node (lf 2023543) (lf 1103489673596534846) (lf 2023543) (lf 2023543)) (node (lf 864791193073483830) (lf 792726997603581994) (lf 864791193073483830) (lf 864791193073483830))) (node (node (lf 100066766635142) (lf 1026938369496236084) (lf 100066766635142) (lf 100066766635142)) (node (lf 8043744303020015894674) (lf 1103489669972656136) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326223) (lf 999900281473581064) (lf 3326223) (lf 3326223)) (lf 116557293273172)))) (node (node (node (node (lf 286739) (lf 10469310492) (lf 286739) (lf 286739)) (node (lf 11476942986) (lf 116560447045686) (lf 11476942986) (lf 11476942986)) (node (lf 9003002018649834291348) (lf 1130494775330652172) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3359011) (lf 7231790286609372577804) (lf 3359011) (lf 3359011))) (node (node (lf 81000833945388945089052676) (lf 1026906485403975708) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 136353133035596) (lf 1499191) (lf 1499191)) (node (lf 8523603999) (lf 1103472078994309146) (lf 8523603999) (lf 8523603999)) (node (lf 3277145) (lf 8191237155624174780436) (lf 3277145) (lf 3277145))) (node (node (lf 1252047977422446610) (lf 126450951569448) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 46734412161093) (lf 1080969471202246720) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175177957) (lf 137999849930790) (lf 16175177957) (lf 16175177957)) (node (lf 105562176487464) (lf 104458302767136) (lf 105562176487464) (lf 105562176487464))) (node (node (lf 1335331) (lf 14227767348) (lf 1335331) (lf 1335331)) (node (lf 981897982089117834) (lf 8855464093750886432854) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 25233924214) (lf 5682227753418909384712) (lf 25233924214) (lf 25233924214)) (node (lf 14630469643) (lf 882809985267433534) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 1597587) (lf 819740897712701468) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 8043699250522946633782) (lf 97318390243469) (lf 97318390243469)) (node (lf 135254830145746) (lf 137998641578004) (lf 135254830145746) (lf 135254830145746)) (node (lf 3522861) (lf 999876089398689804) (lf 3522861) (lf 3522861))) (node (node (lf 385055) (lf 105557411659816) (lf 385055) (lf 385055)) (node (lf 136902151184567) (lf 126458467762266) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913040483) (lf 134701180551200) (lf 6913040483) (lf 6913040483)) (node (lf 3359083) (lf 999890383049900054) (lf 3359083) (lf 3359083))) (node (node (lf 10404098780955983101962) (lf 1080958476085526572) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 112713432342661) (lf 981894677043822664) (lf 112713432342661) (lf 112713432342661)) (node (lf 925745) (lf 1103500667370799146) (lf 925745) (lf 925745)) (node (lf 918828887084204043) (lf 792723699068698660) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 8338730055520019054755) (lf 105560230330420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1062970472097464460) (lf 1117019159479009382) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3162371) (lf 738665108095631368) (lf 3162371) (lf 3162371)) (lf 1032203))) (node (node (node (lf 11074084997) (lf 819740902544556060) (lf 11074084997) (lf 11074084997)) (node (lf 4228243495) (lf 1035927976967716918) (lf 4228243495) (lf 4228243495)) (node (lf 136903762026697) (lf 134700107087892) (lf 136903762026697) (lf 136903762026697)) (node (lf 3547567) (lf 882782497476739084) (lf 3547567) (lf 3547567))) (node (node (lf 2214731785) (lf 12885426216) (lf 2214731785) (lf 2214731785)) (node (lf 96114251527134608588390430) (lf 136355548954736) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 195719848296484) (lf 138002265882656) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375481) (lf 999917870841004054) (lf 3375481) (lf 3375481))) (node (node (lf 18143888187405) (lf 11543756844) (lf 18143888187405) (lf 18143888187405)) (node (lf 1468229558448218178) (lf 8412679180088710447180) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 2023635) (lf 134702926594110) (lf 2023635) (lf 2023635)) (node (lf 117653515960331) (lf 855785095410728998) (lf 117653515960331) (lf 117653515960331))) (node (node (lf 1026915284114751620) (lf 1026932871938015284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107619411) (lf 1103472077786349576) (lf 6107619411) (lf 6107619411)) (node (lf 3293449) (lf 828753600028393480) (lf 3293449) (lf 3293449)) (lf 1080973870792310856))) (node (node (node (lf 9740205152083120300036) (lf 8043645193033766928412) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 132503030833297) (lf 116561655005256) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956933029675210) (lf 134701985955862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375437) (lf 972858889278324756) (lf 3375437) (lf 3375437))) (node (node (lf 14161240211) (lf 1117002666804314152) (lf 14161240211) (lf 14161240211)) (node (lf 12953518256) (lf 8855355995265201438784) (lf 12953518256) (lf 12953518256)) (node (lf 16711999717) (lf 137999715713060) (lf 16711999717) (lf 16711999717)) (node (lf 100064618266635) (lf 999889283538255904) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 4228128799) (lf 981879283881033772) (lf 4228128799) (lf 4228128799)) (node (lf 14564270217) (lf 1035944469642133588) (lf 14564270217) (lf 14564270217)) (node (lf 8121147447) (lf 1103500668712976446) (lf 8121147447) (lf 8121147447)) (node (lf 1026920779659116598) (lf 882806693846089776) (lf 1026920779659116598) (lf 1026920779659116598))) (node (node (lf 1035927981061849222) (lf 117656200593460) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933972254741) (lf 1103492968507588616) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277077) (lf 7453367386077380771848) (lf 3277077) (lf 3277077)) (lf 1035945568885194763)))) (node (node (node (node (lf 1106053) (lf 1116978477548240924) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 126456051843126) (lf 26941055131661) (lf 26941055131661)) (node (lf 47834326425623) (lf 1130500272888872972) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227943) (lf 8191020978444014092300) (lf 3227943) (lf 3227943))) (node (node (lf 95118293082253) (lf 11543085096) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512784544503578646) (lf 126458065109076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610177982670) (lf 1130496975293464602) (lf 122610177982670) (lf 122610177982670)) (node (lf 3490139) (lf 96760244731926) (lf 3490139) (lf 3490139))) (node (node (lf 12416360585) (lf 8456585256) (lf 12416360585) (lf 12416360585)) (node (lf 55530505150469) (lf 8043699260418551283784) (lf 55530505150469) (lf 55530505150469)) (node (lf 15906676909) (lf 1130522264866586662) (lf 15906676909) (lf 15906676909)) (node (lf 116557292929064) (lf 972885277557686304) (lf 116557292929064) (lf 116557292929064))) (node (node (lf 2886000675) (lf 15435874356) (lf 2886000675) (lf 2886000675)) (node (lf 5167947789) (lf 9150666042126304673878) (lf 5167947789) (lf 5167947789)) (node (lf 16712130745) (lf 7231790284410349322248) (lf 16712130745) (lf 16712130745)) (node (lf 15436144742) (lf 972885277557702724) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 872488965) (lf 918820090991247388) (lf 872488965) (lf 872488965)) (node (lf 792728653582860428) (lf 918834387998048310) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426882133) (lf 1103472078591655956) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309873) (lf 828753600296828940) (lf 3309873) (lf 3309873))) (node (node (lf 1302673) (lf 117653515960360) (lf 1302673) (lf 1302673)) (node (lf 532533) (lf 14630764634) (lf 532533) (lf 532533)) (node (lf 6913024035) (lf 134701583253536) (lf 6913024035) (lf 6913024035)) (node (lf 3539307) (lf 972874282441244694) (lf 3539307) (lf 3539307))) (node (node (lf 120407194837147) (lf 8412535047308448284716) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377247941) (lf 1035937872572366920) (lf 125908377247941) (lf 125908377247941)) (node (lf 974931) (lf 138001058758704) (lf 974931) (lf 974931)) (node (lf 1080958477629521964) (lf 972878685588357156) (lf 1080958477629521964) (lf 1080958477629521964))) (node (node (lf 55528357437477) (lf 918844280247222324) (lf 55528357437477) (lf 55528357437477)) (node (lf 14899863754) (lf 136347898544234) (lf 14899863754) (lf 14899863754)) (node (lf 3227907) (lf 882780298318970888) (lf 3227907) (lf 3227907)) (lf 963875882433953856))) (node (node (node (lf 13221601413) (lf 116558702215196) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622121) (lf 109964048269376) (lf 35737416622121) (lf 35737416622121)) (node (lf 1117012018962530504) (lf 1103500665894404116) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3342661) (lf 8191327223218675843084) (lf 3342661) (lf 3342661))) (node (node (lf 270353) (lf 14630469672) (lf 270353) (lf 270353)) (node (lf 12886466742) (lf 7822320312737077985344) (lf 12886466742) (lf 12886466742)) (node (lf 15369543845) (lf 138003608223776) (lf 15369543845) (lf 15369543845)) (node (lf 3473785) (lf 84667093221402) (lf 3473785) (lf 3473785))) (node (node (lf 86322065875085) (lf 864785694911365164) (lf 86322065875085) (lf 86322065875085)) (node (lf 4899528773) (lf 8855419052257054507084) (lf 4899528773) (lf 4899528773)) (node (lf 2056371) (lf 16443179078) (lf 2056371) (lf 2056371)) (node (lf 126452897726516) (lf 972878685722574886) (lf 126452897726516) (lf 126452897726516))) (node (node (lf 30239724216359) (lf 112158642372660) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698586323) (lf 1103475376321282056) (lf 14698586323) (lf 14698586323)) (node (lf 3244301) (lf 828759097586614280) (lf 3244301) (lf 3244301)) (lf 1080976069815566412))) (node (node (node (lf 900799099506311300) (lf 8855301932278463594524) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131953275011216) (lf 126457259802696) (lf 131953275011216) (lf 131953275011216)) (node (lf 14832853205) (lf 134702925594646) (lf 14832853205) (lf 14832853205)) (node (lf 3211601) (lf 747678906701889556) (lf 3211601) (lf 3211601))) (node (node (lf 46732801122309) (lf 1117004865827602472) (lf 46732801122309) (lf 46732801122309)) (node (lf 5033746499) (lf 8486457142587358347328) (lf 5033746499) (lf 5033746499)) (node (lf 16711999689) (lf 1103503965503078436) (lf 16711999689) (lf 16711999689)) (node (lf 85770966990876) (lf 972868784883023904) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 6375596059) (lf 1026915281496997932) (lf 6375596059) (lf 6375596059)) (node (lf 58829040083011) (lf 116556689129556) (lf 58829040083011) (lf 58829040083011)) (node (lf 7986798679) (lf 138001863196740) (lf 7986798679) (lf 7986798679)) (node (lf 100064618856502) (lf 999895880608301104) (lf 100064618856502) (lf 100064618856502))) (node (node (lf 26940786647049) (lf 1080983764853276724) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531272257522401300) (lf 1103503963624030216) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3277079) (lf 972852292208869384) (lf 3277079) (lf 3277079)) (lf 119855828156506)))) (node (node (node (node (lf 1597573) (lf 7084324429206577840156) (lf 1597573) (lf 1597573)) (node (lf 3288702989) (lf 12214845494) (lf 3288702989) (lf 3288702989)) (node (lf 103367511432038939215151126) (lf 1103489670241091596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3408169) (lf 828747003226963980) (lf 3408169) (lf 3408169))) (node (node (lf 112711552835717) (lf 981879282806915112) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091751) (lf 14228111444) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609909481630) (lf 1130507970409906202) (lf 122609909481630) (lf 122609909481630)) (node (lf 3514795) (lf 118753161642006) (lf 3514795) (lf 3514795))) (node (node (lf 12349243528) (lf 864785690750517292) (lf 12349243528) (lf 12349243528)) (node (lf 112713432342723) (lf 954873079279550536) (lf 112713432342723) (lf 112713432342723)) (node (lf 8523751527) (lf 1130500274902138922) (lf 8523751527) (lf 8523751527)) (node (lf 126452897726504) (lf 972888576092618784) (lf 126452897726504) (lf 126452897726504))) (node (node (lf 11476967587) (lf 1032244) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 1035947768177016922) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056429) (lf 747672307484508168) (lf 2056429) (lf 2056429)) (node (lf 868363) (lf 8191327257303536304202) (lf 868363) (lf 868363)))) (node (node (node (lf 1409392645) (lf 1026906483658752028) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693858444) (lf 8486466144289054965814) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120901717) (lf 1103475377126588436) (lf 8120901717) (lf 8120901717)) (node (lf 3506485) (lf 828759097855049740) (lf 3506485) (lf 3506485))) (node (node (lf 1302663) (lf 131948911951912) (lf 1302663) (lf 1302663)) (node (lf 434205) (lf 15301853284) (lf 434205) (lf 434205)) (node (lf 15369789603) (lf 16845832224) (lf 15369789603) (lf 15369789603)) (node (lf 3285391) (lf 122058139484182) (lf 3285391) (lf 3285391))) (node (node (lf 981871590655615114) (lf 116559775957036) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8412670172896167502018) (lf 109959619362888) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1666396739890462770) (lf 1130511270421233712) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1138740) (lf 909817289648947236) (lf 1138740) (lf 1138740))) (node (node (lf 88255274378863047984037892) (lf 1026930672914726964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 925769) (lf 1103463281693196296) (lf 925769) (lf 925769)) (node (lf 3318163) (lf 999873890375434248) (lf 3318163) (lf 3318163)) (lf 105562176995392))) (node (node (node (lf 7231862348606289805445) (lf 126454307012636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 62126769446957) (lf 119859653066816) (lf 62126769446957) (lf 62126769446957)) (node (lf 1558297154224275482) (lf 16441933846) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260743) (lf 6493947549655459119124) (lf 3260743) (lf 3260743))) (node (node (lf 11879456905) (lf 16107044904) (lf 11879456905) (lf 11879456905)) (node (lf 1581121) (lf 8486403099391829803072) (lf 1581121) (lf 1581121)) (node (lf 6913024071) (lf 1103478676735262756) (lf 6913024071) (lf 6913024071)) (node (lf 3219847) (lf 8191102050933888303130) (lf 3219847) (lf 3219847))) (node (node (lf 86321998758028) (lf 8855355984270085161004) (lf 86321998758028) (lf 86321998758028)) (node (lf 4899528713) (lf 1117004866230616140) (lf 4899528713) (lf 4899528713)) (node (lf 9224480056518695862450) (lf 134704671424600) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 136347495333899) (lf 972868784883286054) (lf 136347495333899) (lf 136347495333899))) (node (node (lf 10847144907794660253730) (lf 1080980466318344244) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14430134467) (lf 134702523547656) (lf 14430134467) (lf 14430134467)) (node (lf 3211535) (lf 882806691161735176) (lf 3211535) (lf 3211535)) (lf 1035944471588290644))) (node (node (node (lf 352267) (lf 8486403079600620503068) (lf 352267) (lf 352267)) (node (lf 3557187619) (lf 13422805064) (lf 3557187619) (lf 3557187619)) (node (lf 14832803997) (lf 16442245142) (lf 14832803997) (lf 14832803997)) (node (lf 3391829) (lf 828759098391920660) (lf 3391829) (lf 3391829))) (node (node (lf 14295408787) (lf 1117009263874179112) (lf 14295408787) (lf 14295408787)) (node (lf 15235326147) (lf 8412679173491640680512) (lf 15235326147) (lf 15235326147)) (node (lf 16712081609) (lf 1103478676869480486) (lf 16712081609) (lf 16712081609)) (node (lf 900805696441352220) (lf 101166881308704) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 12819095707) (lf 12214255668) (lf 12819095707) (lf 12819095707)) (node (lf 12175328519691929477130) (lf 8412697199984778100822) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16712130775) (lf 1130525565414785092) (lf 16712130775) (lf 16712130775)) (node (lf 13422362635) (lf 107764488126532) (lf 13422362635) (lf 13422362635))) (node (node (lf 1400875) (lf 1117018059967332404) (lf 1400875) (lf 1400875)) (node (lf 117112149942421) (lf 134699569823756) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195163) (lf 5682263784414951669772) (lf 3195163) (lf 3195163)) (lf 1080990363466727526))))))
set_option maxRecDepth 524288 in
private def p31612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19844b850a98b72429e2f080b0a14b02c42ee85e10b6216e42e3865d12e325c403750a381620d3c2f090a18d9a197284fc61b0d32198284ec52f1585426e0c7820ea12f065c0ef509385ee10641a9507d89c60d3a413d0070b6b00b410742018402415481385b5104e348a83bc5f50219411e07080e7206a325a413c2010b6a01fc41382ef05ae0b64147816902fe424a81cc0e7212140360358003021934de83e80b0904f080469b85b5a0aa409c03185a10b3a0a7c16e81e70176030c0b4818302fe00c40c7819d02c60e3c80685b51976326460b8ce11a3e35346a3814908b6086441345b5921e411c81c85b50426085c6055039848e333c6138ca71b1203540a49038a08f16840b1859d1826337464b8cb91a5a34cc10e814908b6209a806c0bb204e41dc636420180c608040ce9047201a05a40bf82ef05ae0a3c84b50998d9a17d2589cb13161e148c5855097810641cc48790931a6d425620c8c74a127091c63a8cbf193a039c06a9091821a423e058908b8bea41fe36685e0a0fb1794133900b8b7e18da4b8c007069d243e03e807f192d0806100900a8c071b742f842018c06167c04190730472018c2d085530a8602dc0b4818302fe243c03f824d211641fc0f381e9053e41f40258077014e028c0a2816101fa00cc18f84db09ea32744b882130402423606b8cba92e325c40dc8933125a14744974201842631c41008d4c92e325c44bb851d12e5422e6708c65192232c467c80d52072020c0a281470146014c61c507f810641cc301890f049a01fc0bf818302d202dc2cf823920fe32ec64c8c711a9a42245ee804b0146051406b9038a11300ec067908780d64216058901ba036171a83fc08320e6180c48781690426036483f50838832045283fc24d00fe407483f50818b621774058507f849a41ee2978264a0eb018c823c29f03cd243e03181e7053e348a301c59f010641cc11c85a10b3a00740168031206a243c80580b7018605a40c180a701460e3c0b08391028a41d40169035031e167c839823900fe093483d904720fe32646a68d4701ce116c285837f0c0604c283fc1f7042616d46ae811717e116d6126807f0b3a142c4b782050c4a16d42ef80b101aa323422d8cd6a08f33846488cb119f233cc07380d5208d402e16c900b05b941f669b81f717c141ee2cf9073047241dc16e829f18e941de0169035006216740618183071e31c46328c5d19063224109850b08b625ba83ad07518d9243e83b81e511b6243a83cc0b72019243e2cf890f122e147c299891291b7238429188daa0ef00b481a8031003a167c04190730472167416b901705ba0b7c05180c302d2060c0a2838f20ee31c46368c6118ca091c03f9078a0ef41d483b824d00fe351c6798ccf20f3084c06a901ea0ef142c46e50759972347c64b8d331a5a0354123807d01ce411a839c1a5041d41c616f818ca0df4134303506d85ce41ae14f82d6a0d30a3c16f8fc88b7b18642de85f70219419e12180b1203e178416f85b905ae185c14781dca0cb0b7c14782d6a05740ac309506382e60432830c4f103993f261318fc903b9417e36e8612a0bb0ab4177505b821a17cc2da85ff025d411e22d9046a0b31b7c2ff505781ce116c09850558b3e08ec11f9051810e4142829c23f20a3067c107504f876a1272826c6dd0cb1412e0bb80b10bc216e432e84870699412636f85dea08f04c42ff90378b6a19ae2ef80b08c07180c35f866a840301fc2ce9037016208045668489156140de0739036a08b0b6416f9043831a02c480d8606a083167481fc085027d40f616c903b816e09ca81cc0e7016240de2ef85e10b6a16e42ff85f50262121c087503582fe401a819c1dd0bee40c635f8618a05f0434035902d8be240ae36e85c68bd71b7c2f550298dca1b1a813c08704153f060448fc0a04b16fc30d46b18dc21ac2811c61b03a302c42df85e48393072400e81d0a043065c0ee501f84c64076058863120371b742ee501980a6028a80bc0b705b940560319013833a079a807c061201d4046031819d03d1403e03b811d016e037c806c2ef05b1402e14f82eea013007c01881c6a00f1674802c0850285400e2b4858ea0031594195847d080d06a62b284470b35069e0d381a90abd3f5e2408fd69fff0fcc2e2c6850b22171436c4ffd8ad216b231dc6e10c753fee2bb834b08393fe60c182d89fef16042b082af0b353fd62b485909fe706840194ff18aea16b27f7c6e50c853fb608281609fd715941ea844908fe04142044fe9856e24aa7f3c3c907e53f9623c85a89fc709f40ec82948d031b5434046918dca1a427f0c6910dca1b3a7efc41d1fbb19f4343c6e50d0d3f6e1768fd984e203127ebc09902c53f562a985451f693f4e23e8515066e0ea27e8c6d30daa1a6a7e7c4351f9b0f1c1f84fcb803600bc1a04fc98c261b743184fc78cbe3f1635f85f6834702f40608032834306840d1855e9f8702245fc8fc1876a0e3a7dfc57f092d3ef603080df00ed3eee0308fb986da01da216c54b08522a92213c42d0a9e109a24dcbf108b62fe224bc49b0186125a7dbc5550a8e3ed624085a89f67163c2648fb18da21a8e37086a29f5f15742a7817f05493eb61bc84629f571b943714fa981de04f25b1c43b087e2d8a7d3c56f0b213e961ec83db00653e8e24383cf08b93e8621d844115b1) (ReplayFast.packedGroup 6 0x19563668654a2c7067c11d46638c9a198a8b0d15f049a33f28afc083044e082a302c2cb025e192c34c8604a15f42bc058515d80aa08ac0cf81c6a2b7033c65a515981c631a2870c59d21c2043404280e10281455e0439072a2ab03741395153828a052485a8c1aa2a3021c112820ca29f43240c6514d833a41d28a5c05921d945260649148987300dc01c8c3917fa42d46225149811a451e0369145a182175a8a1c0e7021945061e7848708bd44fe0bf82d8a27b0f241f8513b80fe080a89cc2b71331188680186d70d8a18840fc413f810a16842ce8273016e037409f9137a00e03a40b350f1810a16842ce801b00b201548784b0f84b609745875133a266266289ac59f041e08f2899c42d0f3a019489782ad22630adc532512f8aae152c08f897b054944b6067816d031a043484c860aa257167424b51298cba0d3a57cc67b0c9a176a3cec79d15f230c408d8c9ca24f3244883c0dd045e09ca57cd0c315f232642d080f302c2327421682ad10c243a485a8c9101ba020c1479129193e441c62e907304e6438464b890f042217dc12581930d7e449a894caf9193216840798161193a10b4156886121d242d464880dd051e0a7c64a8c5d04e606448708211044e17dc64b890f0d7e0924893c62904092be62d080f302c2218464685a101e610b464e82ad0a861554893840903162be44d7512781e643a464680d5085a327414788dd023a31748618bc921c200e40fb81f50be2324464a86dd00aa0a7c0ce85c70c62327c0e3806d048a0b9410883bf04cd2be607a8af8a16b020c06e822f2169448e3628620a2330d7c80dc0b1203601b2881c01b009643c60b381408aeb045c175442d885a15d462e479d995612a46464575885a1e8456691190b3a15d409f86938302190e2d58c888aeb10b42ce8ab1159a15d40749007030212246444575885a286456685750b42150c2aa864308121a4c3ce8aca8d2716745588acd088e2a9424b90f08c8710b488c910314ca0b0c46e85a11532190c63a899905660bb40b38acb087e321c08e8bc503e63194117867f857a2522321ca99133210b450c8acd0aea44648818a6504fa0a6463a864305661b9456586cf087e1642216ca19159a15d42ce8ab12232440c53282c3052619fc17582b313322b2c891842d0f3a2a641e4843f0b221b443708693224b122422f479d959a167455885a10a8615542048feb08622a942c883cf09221b44889845e885b1e743d0859d15622b342aa8861027e05040c0802d03ce30f468d80f509222a6455284490859448e88c910314ca0b0c33f87a114320bb44cc82930f3a23742d085430aaa32546188161202621840f38c9121d203d400e81b901ba2a6455c80a5066e103233fd11922062994161867f1596448615982ea8cff286456685750cfe10fc8908a988cff03cc2ce8ab10b221b44370867f22423f9c54c5121820a44764cc82bf10c1446688c8c9f1aa244842d085430aaa44746b884091532152c2aa843308562a9288ec59d1aa22ac456684891ae6125c226911d056944862ce8ab1159a15540749007030235cc248811b0859447688e8d50a23f07c46745119a2320b5c88ec59d15622b341599111159544562d080b7222a09ca88dc2e705ad44468889002a2330b740bf8c9ca22f02142ce8143027e1684016801b01d2071c88ac22f02cd444e370869293eb12244fa51118d9e1b9437184891ff93f462558fd10b211b4e36a86d2a21f1794058510d8dc219fa885c38f1ad944261078d24a207440c5665107992a327c2ab854b18ba0aac1498a18a20b0b9c64e5103858e2862880c573091616b287fc085041543f60bf82dca1f302142ce90f8a1f702142ce80370072307462590f981d2055c0a050f78dca1b8c7fe50f5992e142c653449b89362f22879c241048633f2823cd331a56411c841c17b210543c62488c88a1df07dc66d497b81d240d203cc25512f601e2876c19d038d43ae05b80bb203143a687490eb17fa051c60150eb829e052461850e9986a32340a68c06a1cf0b7415682d892f709544a481d30aa6152c2cf894f0a3a148c275853312f54396667816d1905430e8618c5d02d63182871ccb902da31b2870c10d01ce038c61849178bc602c246dc2050c4702c482486248b731b7431145b1848e02c42f085b90c2e17742d88631212e408426e828f11b60b5c48b82df0a3e09a2833c0870416083c108818f20cd437e0cb84e303c543763668616a1b7043463650d983e207d45e850c98c16430636685ca904f07d48604079840201e486b8c69219205b465a407980f201f403f8c9519fa05fc41350d781aa32d2864c20118d2091c05885e10b7217d4864859d021e104424b8d1b0832343a86ac50b1a25434e0a2818ca0ef16e483b50d18162422c08a50c981c2039c86450cf8b3a104420c84a11a35433606c80b0a1970bec1d950c9a06a3252863c0c305b9431606a80d11799430e0b681731919430601c806aa17f344c2718d80a17b1b7c2ea501da03a099285dc28f204142e664a84e3194942de26490298a7e40a435050b580aa028a859c6df0c4941fe83f8616a16305ac0a480b1011e42be2ee86dd0ba542b656390ab8a3a2b024b8c5a1009601340b24659806e16fc03781df0b8e004c309c5b10cb20d3a2e1c6630162170c2f345bf8c26186c2d885bf0b8e)) (q (ReplayFast.packedGroup 6 0x178c82d81f503e6192c8af910722b23372325c1690c96456612480b08bab0b7c0f785a102c617542ec807d0b4207bc0b181690bb2450c2fa86cd0c02039c0a2812ea24f457c8838cf919ba060c8b38ce8a0b7033c0b48d0b84a223222ecc0cf03de05a42ec88c90486092464c915f192d17660f781f503e6449c64c45d583de05140b48c9506ef01f4073905a858b00f403641ef82d2030c05d859d0aae152c0bf818106ee07bc16285d50556456c6838d1b196a45a46858cfd21fe083c108802d006205041c781451a2602048ac82e5230634048bd915f0d7e303c2ec808ca2b345a48ad818d225a18348ac86bf187a176487c808d181d17568ab85d522d6460603f917ea2d717548b5915722ff129c65c517d821a092c847516d8496090469d516b8baa05fc0b480d322d602c412584a7198545ae16281ef02d216742f085e30d9a1afc2fa811322f6122c55b509b849635aa2ead157058a07bc0c0817f02d202dc05d859d1ae6335c69980cf00fe092c05885dd0bc21b7436685d30c0e17d48b6810d05be0b94070800301c635340a08c5b04e6051487c8211011a30b2162c2c503020a3c1bb8d1b22ae34cc0959133018602fc05d859d03ce00c41c7850b1b110b161bb817f02d2030c05d859d2136456c6838cb522d2342c67e90ff041e08440168031033e05041c78cdb028a344c04082c50dbe17540468c0f22be3404172824503ee407a162c5df0c1202c4162818c9a170ddc0bf8d0722b604ac899816900fe092c05885e10d9a197468590d4a2d300dc01c8c0f21f230f2685c37703de030c05d859d071e343c17882fb08320d341ad8d0aa137455c0f7817f2136197432f86cd0d7e17842fb91691a4a09348b55169a136197436685e122ae05a48be8cb9019e45a40408253016145f684d865d0d9a17840b4807f049645ce06980b0a2df455c2de8cdca137426c8b4d157051e07bc0c0817f02d2030c05f80bb0b3a152c2aa81e7005a00c40a0838f028a333c6b68d2d019e01fc12580b10bba1b74303818d1b0210bc16384191555426e8ab828f03de04ac89980bf0a1607b426e90931a5516f605f901283df0ddc095913302fe05a46348c6118f2455c0678c6d00fe092c05885e10d9a19742de828f03de142c64141ef818602fc05d859d071e320401882f105f607bc63e84dd06b60d3a817c4dd03d116f60c08c8902fe31e41bb8c6922ae31b41258c61019e05a403f80b10bc61afc32485bd18e20b948bf45bd830232240bf8c7906ee31a48ab8c6d04963184067816900fe02c42f286990d82178c35f8649017e16f4632819d03d213740b480b70b5614ac167852d05be09e22dec181191205fc63c837718d2455c636824b18c2033c0b4807f0162178c35f8649025644cc06180b7017616742cf81b10b56142c1678c8305be0e2c1c78273005e08f4050814086ef06040bf85570a96074c15583770b7a31e464485ab143d16f603285bd205e033c8628cbaa05f16f41bb817f0aae152c0e982ab030205a481781f503e6353432591690d7e45ec8c1502f86ee05a48b9824f1191403605d902103ba426c65c48c9a01a1a6430d81dd001e001481745bd86ee06040b480bb22de45cc12785bd1192403434c861b2042077484d8d32a01b173c2fc900c8b7b45bc8b9824f06ee05a406780c9180e43e48af8c351972038c2de9020919345bc8b9824f06ee05a446486bf0bc618640ee800b016123261bb917b119141fe83f81e0919345bc1bb817f0aae152c0e982ab0b3a23228b9c37702fe155c2a581d3055606040b4859d21f6330c6b980cf00d6171c2e686dd0d7e17c48bd81130916292a8b7c12b226605fc0f9916f22e641c46745173a2de07cc069818102d245cc8b486bf230245f48838cf8a3071674509518183e6034c0959133018605a40c0917322d21afc05d85a10b3a167c285917d0d2636228bec37702fe155c2a581d3055616742d58a4b22f717dc0b48487022545ce8ba917b094e33e28b7c1f301a60ddc0c0816905be45bc127917322ea45f466e8cf922be302c03d81d122ff16ac167517d830245ee8a89179894e34ca8bbc6bf0c9145d665c9151196145ce1278377030205a48b486bf0bee183432482cf22da16ac66b516d82d202ec2ce916ca2df0ddc0bf8169017616746618ce9019e454469291690d7e17dc306916d821a0634070916c86ef06040bf83770526432e66184a71ae541c68a88d25018602ec2d0859d0b3e441c2858d6d0d270e2c865838e86ef05fc1bb82ed222a31840bf8c7905ca1a4c5354377a0e2300401b817f18f2093c63080cf02d245bc05885df0dbe16cc2ee86dd0c0e171c2e9812b226602dc05d859d00d607541bb8141028a063404682df22e30844139437798c2030c05d859d005e0384074838f002a30bc6418377029e023a838c17f18f2093c63080cf02d245bc05885dd0dba181c2e390f9185e00e403581f318ca41c485a516f80fe01ec636915f180145b60a28140a2d705fc0c08d7302d245ac62580e3021e10646b5516b82fe330c067816921f2307403d80b0a22b34ec1498c70a0e305140b48c6518c241c488a5169849201fc48b516781ce05cc03f829320b5414684c8600a093005405890490b65338634c862a8c9733848288d1e83a307443255151833e45428b2c38f19e518160ba807d0c09) (ReplayFast.packedGroup 6 0x7bc0e89157121e05a464f80b1201a407a12fc25d04be233a655c1d119560804176903114ce096c46f503183a2455c6558201143e0bb453382e503de327c0e89157121e05a480e80b1201b07dc2f08ce90d9a16f463c85f5051e450a655c59f0a6530f61728938986313b40e44a1fa2da091469245d98bb232d2483c90f192e065c314425784a2094c68341d183a2095c64484a718c118a681181de84af07442ab854b03060aac63482570c52076450f8523143118a631488c78aa6152c31bc4eb158118a60e88c6904ae07d463881ef18ba060c63c81f318ca4544636807d049e31840678169018602ec2ce850b190602c41c785e119020bc4366835f225118662a985b18a9613aa12bc1d118d216c40c18c79049e095c0ef84e3190116c605d818f032e083c636425783a2318406781ef18ba01f4634818318f2093c0b4902283a3095c31b86190b6207bc6468293049e05a403e80d303a20b2a2d8c2571986095c4788cd70c6e07bc64688c70c5207bc646807d02d232fc1738cbb01a232ec83385b11971231e0f78c8d00fa05a40fa81f3197e32ec8ba89072235186612b81ef0c3223c44638c8c91e3060c66148c780fa186416f863704ae05a446381f503e623c416b8cbb22ea241e14780d3049240e2478c169016e442469d8ce904e6454488390710422349460e82490192236a463c2570c32335c16f8637018602ec2d0859d0aae152c2cf86290556231c483824304924454692820f22be00c460e838f075e35b41ca845b11e1241e884807d02d2034c05885e10d9a185c0ef84e31ad51b2637086c90a7d231e8848169118e241c0ee48c7818602ec2d0859d0b3e090c1248d3b1a4a083c8af8031183a0e3c1d78d6d072a231a314c0e70c6e095c2d0859d0b3e0b5c1478629199e116c6188243049232ec65c915f180e0ebc1ca88f0986305a480689078c361a642fc91428c5305a406180bb0b3a0e3c66580310832083c08a8cb90bee092481890208c330b7c31b825703de323403e8293049e05a405b91430bee1afc30c8629201a07d40f98cbb22ea09cc325c19720b518de12b8cb48bab16748c182c7156d172e2ce8a5e84af17540c182570b9617662538d1a8b97060c06781ef02d2176432586370c16183436686bf0b9617d42f1890700d607d40eb8c9900fa02c2483c1690006043c4838d4d0832350a483c001019e30f231bc64b0306033c31b85f10bee1b7435f85c70bc630c40358001120e30f60b48caa9863060c0fa8907894e353231bc169019e06342ec828f05ae192c177818303de18dc0fa8c991a9a051c2528c450236352a31bc169019e06342ec828f05ae192c177818303de30c403e80e7187a043c31b89070d3235342f28cab848602c2618ccad094a241c655810f01c6046c6184c3d828a060c0b480e7028e052408789071a9a30b462d824304c6306e10890ea920f1674243848b120d192e2ec828f0306446c323c4a71ac917660f7816922ce191c64c8c9d05ce1762323c16922ce033c03e80e7228644b42f885f7028a052436e86bf0bb2171c2f18a510c960b9c3234a5183e600ec0354647983642d467245d584ae033c0f781690baa30f48b38647193e34ec0739143225a17c40a281490dba456c60e85c700da42d401d8ce88c8f05a42ea8c3d04ae033c1278a510c8e07bc05d820b121e05a464b8197016242e42f090dd03c5294661e81690baa459c2ab854b0556095c0f78553210a44cc64c85d904da42e42758a550a3a2942842c169049e191e8a185f50d9a191c1654c3d8baa07bc0c28257019e05a464a8d0701ce450c842912d0bea303c0a281470d9a30f432390eb22c233f412582ca8bab07bc0c282570baa32540a59126a2c308448af822b1a02336c12281f70076098c31ac06b218218d2893c1ef192a05a4685508583de32540b481491a17039c03e9159025d17560f78185019e05a42ce8293193e039c2ea8145031a342c30545d583de0a4c64f807d2212033c0b480b70176456c8b08035006e00ec60e8ce9014642d4108911503ea090c80f4257819e07bc0b482df04ae0a3c16b85d50526327c03e912722b644248b080370076307467490b5222a07d4121908500e545860f78c9f01ce01f406780c30176167403685c70dba16bc00a82f1071e35b417b8d6aa21302ec0c781972211449e0f7828f05ae0a4c64f80e7030a05a42ce84970822043c2f886dd0b8e449c8adc35f1ad5449e2d081ef02c6051414782d70526327c0c28485019e01b4039803b03ea449c88a51598b3a1804685c6cd0bea043c349c411092d175616f8257051e0b5c0f781690b423254683807d01ce0b1c68285d5028a058409781050236180454f8d170d9a17d4219810e8bab062c433425785be033c0f78169016e17542ec8c9500fa450c2f885f70dba1afc2e985c70bc602c412b8cdb007601ac0fb8d0104e64584108915b181d095e06780b70176095c0358035006e303c85a80a31a0208ac879425783de325403e82df019e02dc12b8d01216a09cc6078211006e456a2ecc1ef02d2030c05d85a10b3a167c2ec916722b232648998d0b1922454434990f49a17033c0b481f31a15459e06781f5048623228acc169228617dc35f80cf04a245628adc149011945662f1807d02d202c282dc2110405176606781690bb201f48a185f70d7e))) (q (q (ReplayFast.packedGroup 6 0x82c1078c2d0422063c01b8375a30a02341ba9179825a0052292c0d30a49412e244852f231614a2292c07d02ee1494825824d01621784366865d0bba1b7433a8489159a45e48c5c0890b3a0d7c81c851b0786121c1c8834d05e20e328c4c0b10bc21b3432e9038a30702e413c5179894e332a8b5cd6b21530b641738d58a08f341c8b582d898fb0bec06e83b2914731f41c7452582ee01f40e8854b0aaa228c82391571a56349416e80d3051e31b421780e70832434455285251555411e823904b03a2034c8548257048e094416c8d0122d70b9c68250a98b3a02241078031071a0e440cf820b0422152c2a984eb02ee01f405885dd0dba174c8c2918322be12248b55047914605dc03e8cfd1a4a094406990a90bea074416e828f208e31b28b5c59f0a662b34563851b15a1228e82580d322f2455c6958253011216748b580b9114545ae8ab835f00fa05dc12980b10bc61afc32485dd0dba19d42d5859f059a14cc8b58d1e859b094c16682df14fe09e427a8063011216740f681e9051e00c4167838d05be0e4413c91878a5a0f0a8bcc2c304ae152c2ce904b0aa613ac044817700fa167c05885dd0dba174c2d591790416083c1088031033e0e341c88acd158e146c568853322be460c8c2c0370121460e6078c2318160d7c27181f3214945e62d5854b0aa613ac6958cfd09c62b1a8bac5530a9613ac85f8ac6a2d714bc568516582d6335a8acc2f722530d7c1a750eb85ce359212fd073041e346c0cf824f04be33e2451c38f05e2228a83cc6dd0cea0f0a82dc1f50c51412e22d84a7199d30f6613823b042e30f281cc35f090e0d42817c00300d940660c78013032e0d3c8178d129a17051405c80bd028e052462a9019184d31f601280c480f3084c03c4c519a5631b41af90389837037483c48a380fa034c1af904a84bf02c40f9803b0bc2430403741d181a607420f7c5550a9610bc2ce8d2518da34cc20c85ab171107460f788a3194a306c6858c7d03a2228c60d818320b6097c0f79157121e05a405885df0dbe1894628509b800e01b2842d06d1a4541c68ab8d228bcf179c05850659912116c6414d0b914607bc0e89157121e05a46408d0b01ce456282dd09b22ae34aa685cc8101ce04ba66ec25320e131460a28ccb028e05246288c23216a43ac82d8cee98fb07448ab88a31a55306e12f81d103de06148368d59114707bc0e89157121e05a44518c9719ba093405848a38b3a228c5588ab70a4614745578ab309ea0d7c53948a3983605a44518c7d0306342c63c4c7d83de07448ab890f02d231f4058824d20ca039c6364c7d98fa228e09688a3030641948425071849a3492832c1d122ae05a406180bb0b3a09346368d330832116c0878d2d0bee0e3c35f82f105f6197c1a6835b1a4d31f62f086cd0bea177436e860704be07440f78169030a41b465f8c7d031a41948a14c7d83a2030c05f80bb0b3a322422d8c83071e41c417d8c7ca10b228c12f81d120da07bc8ab890f02d202c42f086cd0bea31d408784191ac9228e0a28c1b04be07bc0e89157121e05a46928cc3049a051c0a480b1189630742ef90b521d61b7c67482110b6618944514c1b83de07448ab890f02d2094c0588c1b19b9190e487859d156e04d4073864299bb07440f780c3017e02ec2ce9129071e41c417d8ca2983707448ab8c1b210a306c0f781d122ae243c0b482530162177c36f86250bfe33740975085997242148bc4cdd8022003c101821106be459261cc03b00d9306e0a281ef03a2455c487816904a602c42f186bf0c92177c36f862504be09548b591752306001401d8c3919ba302c60d8202a30707bc0e89157121e05a41299118a2f70d7c036505b8326416a8bac149197232c40c98219040545be06180b7017616741c580a5184e116c616516b828a074412981ef02d202dc05f819d216a07a40f390e9051e016416582df04f213b40e6516583de07448ab890f02d2094c05885e30d7e19242f086cd0cba097c05b80bf069e458626e915b83da09cc14782df059544a60e8915703de449e87a9132a217142c1c0508583de07448ab8c9702d2342c63650718bc21b3432e82f100620d6c817834e91e323c466b45bda0da359212fc1d104be16f41008d3aa0731064087900d9f8e0d4260bc50b0412081c00782c1025d16f60f781d122ae243c12f8d1f049605a405885e30d7e19242f086cd0bea07bc12f8c9903a2455c0b480c3017e02ec2cf8cbb201a353463880e7021a342c1478145028e05246228c170b7a08e4875500da2ae347c125859d0b562adc168845b051e351c1c7803103cd32ae20c85ab1555097e80681d122ae080450f825f03de243c0b480b10bc232e417686cd14d6299432e850b195540c601d81f700d540360e8825f04020b846614cab818602ec2ce8523199e0e3c66582f105f60d3c1ad8cc6914707448ab8d2503de243c06180bb0b3a00ec0c98015040a0bc4285910a84bf07448ab80c3017616742cf820105da287c655825f201a0b941308d25206200c40ce838f047235b428588a2a06307440f78c9f22ae243c0b480bf03ce0a3c81c8c78a01b074410082ed1956097c8ab8a1f201a07bc0e89157121e05a406180bf0176167480f81f72062079c8b78a65006206742859164a06307bc0e89157121e05a405885e30d7e192414782caa01b) (ReplayFast.packedGroup 6 0xdfc6878d7f1a250dfe03e81750162177c36f86670c4a177436e85d3076a02f4168902f06be3604325837f06f6142c0038d76a05f01f40ba80b10bbe1b7c2ff85dd0dba171c09ac2d1205e04d284ec26f0189097e12f909d1ad5442e885837b1a4a0e548af8c1ca13b097c168859d1b0a426e2d58ab69aef34ac8af820b18460844048464b849e02e405e807d07220e4c1ca8d771846457c02b8d2b0c96029a12fc2d100fa16742a9854b06be097c12b84eb213635cc683817709c602c45d185e10d9a1974245909ca137095c03e8175213602c28b0ccfd22be303a852c5ab1745426e2f086cd0cba177436e85c706be426c89484e30bb142761a6835105e20bdc37190be84bf0d7c168807d0b3a154c2a5825f1ae6341c0bb825709d6138c0588ba30bc21b3432e848b06a1190e60e915f1a49097e1af807d02ea095c058909d00fa05d405885df0dbe17fc05e82d10256190c12f9151041e1064632818f22f231a284ec5e10d9a19742ee86dd0b8e24661af891885a3034c16850858b3a127283dc0b12116043a48cc06d000e0d32488c12b21851e6e06e8d0a8dc716741bac089071d0b461ba859d05a213860e8849c86eb1e6c2a9854b0b3e0dd46b584e11a8614cc100852f1a1e13ac0fa89111226148c48c44e183a21e6c8b583758f360b441da859f06ea138429986e3040235b469d850b209f14bc56446e385a2167c270853306ea0ed42a9854b09d61b8c2859047985a2b06566851f15911b8e6a390bf213913863cd82d1076a411c2708d6d20da3572270d0470f360b441ba824d06be02e4060848500fa0bdc2858acd14f2413c56084e10a3e2b2427f81e91596063c7fe82090dc6189c37286cd0d9e19742c6843b0699413e1af8a7909ba456427a865b04ee1b7c1088625040d411e3cd82d106ea0ed40e890471ada0b641738d5ca08f152c2a984eb0f3607442858ac109c6411a1bac79b06ea413c8ab82011a49413e2cf83750a66154c2a584eb185a138c8528d00985b42b45614c13848e094468043758f360dd48ab90851a490dd63cd82d1076a02f403e81d10aa6152c2758c1315120dd48af8cfd04a230b487185c286eb0dd40b58c06951316842cf808b072a0ebc5444c139a5a42fc6b6820b215a0b641368ac295132a2c548852315110dd616883b51826303c12883748f37034c3cd5031852640662858a189a17018c0624c178bfe189460b479b8b3a0b440e8904f0f35302e1728a648f37302c125817500fa02c42ef86df0bfe18943cd8c171b011e6e605824b00fa05d405885e10d9a19742ef86df05a207442ce879b094210441af834d0c4a17fc03e8011002604bc16082028f37302c125807d02ea02c42ef86df0bfe189460b879b00c61784366865d06be406410182111a1608546a34d0b86be02e4031807d02ea02c42f186bf0c921784366865d0bba1b742e3909b22c244a23cdcc0b049601f40ba80b10bc21b3430b865d0bbe1b7c31285ff03a2154c2a584eb182e344c8ba90bf032e18a40f190ad0f2e1e6c10181f5058e2b0c1088d4714c63f6466791291a1600440974c17849605d403e8c1698170b44605859d03a2413a605c25302ea0b4403e80b10bc21b3432e8c0b22ae34b46958d7f85ee16741af8cef8d260d32605c25302ea35fc1ba8c0b02ea01f468782530162021c2ee86dd0c62171c6a181f520620844106819f14a233ba818c25320f5302e129807d02ea02c42f086cd0c2e177436e85c71816344c85f8d4703ea077c002806a981701f40588c0b1a02021c2ee86dd0b8e083c0cf903119b5302e05885e10d9a19746164375810e01f4058915122be082c1078211031e302c6c085df0dbe16cc2ee86dd0ba601f46778c2300760dd2605c07d0162177c36f85b30bba1b742e98c0b007645e46898c0f05ee45928bcc4e303e618a2605c5df0dbe16cc2ee86dd0ba601f46798c0b05ee00dc8b2d179011935fe129807d02ea02c42f086cd0cba34b467e8d2b185b138c8ac461b83ea149614988c885c309141278d0085a314941708d850c36034c1688d7322ca16f62de824d00fa065c61684e3231e18a2168c0d300fa05d4126918d1b0a02c42ee85e10dba1b342e3865d23220b446a68d7f214b167c297853315a2148c5644d7f81621784366865d0bbe1b7c31290a5069e07dc00982f319f2080c6bf819d09ae017410881ca85a346346c2824d0162177436e85c70bc21b3432e919100c6178c35f86490bbe1b7c3128675232644a426e81e903da063c14782090a460b428c9c24d011216741788013071e0e3410480b907220b3428e83c2a323361468d84e321d7426c1a7461b8a4a0b8403e8d3301a6186c6b9817521d5463e0fa8d4ca31b0d7c6c250eb9b0a02241af825e85c3034c17050739a36154c2a58d8509d623762718ac085c314946c482e11ae6186c699850b11ba16f668d85bd040123762928c2d1a9a07d446e4c2d83a243ac16c461b80fa074404390731a36083c16e8251031e067c1478cf903e6077430d86990bca459405842e18a4a01f40ba82530162177c36f85ff0c4a0b848ab8c171a650b86292807d02ea094c05885df0dbe189468d82e11a66142c0cb820885c3149468d807d02ea094c0588c2d1a9a07d429782530162177436e863105c209a2616c0870bbe1b7c2d985dd0dba174c292807d22be)) (q (ReplayFast.packedGroup 6 0x3a4285838a8fdf0b940c645ff9a8e142c68f413598d207bc12b908b0b3a02140e8814301c200b46178c51093a095c0f7908b010a30bc2ce81d1028600b40708c510fde02c42f086cd0bea31040f7825721161fbc2ce808503a2050c07085570a960aac61785ff026a43fc1088a1e8fdf15542a5842f0aa613ac0408c831b1242fc20c87ee943f07d42a5855309d6407427190ac826b351c88a8c71026a020486845ffa1160214617859d03a2050c01680e118a2287c2ff8d4700fe065c85f905a98a3083c628508b8a96154c27581150b3e3254271853318594086043820f031e077c80dc35f0b7d186e30d8c8098fb344c30d8c8298d305e40b78c60985f033c0688cba943f0bdc04082e10b3a02140e8814301c202c42ee85df0bc21b7436f86cd0b8e16cc2fa8617143e30bc620cc69219e043a617c59d010a07440a180e901c2065c00a8039188a30bc0fa82932041287e2ce808503a2050c0748d1f1882209c67e4801a2da287c68f438b81a6310401c917a83df045489981d10b3a07bc64f8c79010a050c87d802f071601fc126850b1ada0e3c6b583b501a635cc1af817b20350e2e2da81ef83a216842ce859f03de20048ab9077207202241c5838f18fa342a400c80103de074483b82cca0db167404281d10286038408a91330102142c67e8c6d052604342fb86bf0bc602c40678cb8900307bc2ce81d1093a152c2a984eb04ae07bc08a81d10b3a41b48458089071e00bc17882fb200e328c65690b906b616ac1a788010cba1b342f09172a11741b412b81ef03a241dc0698115192a329c271902ea0ef16842ce9164a0730454893465998da44b465c45ff8a96154c2758d3322ea19620f7c0c1017a07442ce80d303de17fc836903922ae094c1668143005a03846958c8100fe02c4838c1e70bc20a3c83b503983de17fc8368257207117fe05e811522660ed42ff9094a073034c05e81d10b3a0b340a1802d01c2083c6958d0f22f23202628c1152266314403f80b10bc21b342fa850b1a2646246414c51817a41c467e8c6d01020a4c058908b21b50b3608a8ca483df030405e8115226607442ce82cd028600b4074820f04a62e040f484dd03de0ed48c5835f01a602f4817907118aa01fc01c901a83df0b345c080c10b3a02f40e88143005a07a40f3828f09ba083c129835f01a641b462881ef00fe02c42ee85e10dba1b342e3865d21d5314683680bd0b3a0744166814304a603840698c5100fe02c42f086cd0cba17d481c810d1911314605e859d03a20b340a1802d041e41b40708c511a652e0605e859d03a2050c016820f01c204548998b81076a42948c5c179190643562858c6ca14b094c08a9133214a45d427190d4a3130a4c08650a581a602f48178d1320e245e46414b818aae152c155855309d602f42ce81d1028600b4107825301c200bc1af80d3022a44cc2aa906d076e10bc1c68391231242940f7807f0162177436e86750786146c2ce8ba309162e028c4d06d04a634cc68d8c8922f301fc1499090a14b094c0698115226642948ba807f016217742f086dd0d9a19d432e918aa2eb138c67e50a58a96154c275825301a6196403f91888cb333f463685ab05262952166c35f01a602e408a913304a619648ab890f21ea0ed48368cad016216ac2ee85e30dba1afc33a86490599196608a825306be034c899859d0aa6152c2758c9509c6196487a83b5195a45d48524659822a45448af8c91180607cc32c5175822a3254271854b0aa613ac12980d320da32b42d58801231145ae1278cfca2cb02148208143004203a48a9c0c501ba059a885c06d069a42a682685c68b6b04540e8859d193e349404285b4a12b04540e8859d194a16d46955071822a07442ce8ca71a5a16d62da8142a0db05e40be8c88a05f02042e19158822b034c08a4fc99a0e16742a9854b09d635ac2718b9e8b9717542e544e183ea1382168c59d0a5e16ac5d3411585a204542cf85330b3a35665588ab70a3a2aca09ac1351a9924462ce8693974e2e942918ba08b7b14bc1e144e1817a083c105818f04223f2212fd0f30492340209ac41918e10456488813504be04542de906d09c235922dec2d10a961554242842f215104d608a81350b7a07442ce849d1b0917fe2858d808b7b04d46b582d120fd045612f902f20da3564817825f03a20b74147891120da455c03e859d06be17fc2de83b520e2093405885e10d9a19742fa8693069a004417b8115190541c612f906d20e116f62de8d328bff0d7c168807d0a961554242917f085e093405885e10d9a197484a859d0bfd42a62ce8ab709162a8284dc419021d40be8178d6b04be455c81782d10b3a41fc6958ab10a1636141da8d80a0ff167484d502f826a05d40b98c78826b097c8ab8cdd026917fe5c183510a462e2209ac07d0162177c36f85ff0bba1b742e3835f0269348e0ba81771ae50dfe2858d2284bf0dfc12f81d121510dfe12f81d105b20b9c1bf816b197d0dfe12f81d105b20b9c68281d104be0b7414782d905ce0b7c03e825109c602c41bf85dd03e61b7465f8ce50c0e454c0c6437fa0fe02c212fc37f1a0e097c0e8859d093a0b4403e83b51ad635b427182f722b2442c32d8d7f8dbe199a1bfc25f06fe13826bbc087018913862ce84e08c9702241c5437f82ea097c03e83b504ae02c42f086cd0cba) (q (ReplayFast.packedGroup 6 0x36484641ef83de02ec0b482d1193e329c64a8081049e0e3c8a8915f04163244601821100820e542f780cb1919186e6b685a10b3e30741d78163072a05244424617822a126c83f8bf88b6b167450c8a1306f22832168c07d03de05a412b82d11ada341c6b5910905ee138c63c80e70b6a142c692864322a233a402080150b661b7c2ef865b0162424c06588f08b6b152c6838d6b09c6154c31b42d18a96154c275855705a2344c85f82ab0b6a320a2eacccf094e3622168c1ef04ae152c2a984eb00fa05a42ab82ab0c2e022c8af85d50c360b448b045d5a032175230bc54b0aa613ac30b8a89181d185e2cf85a1075e2374463865883df07bc30b8c95194e327c8af85a10aae154c2a5859f09d6329427182ab18ba0a4c1d786588c2f07bc0ff86170c86454467480411ada01f412b8087041e063c6b582f718f2039c0b980150b661b7c2ef80cd0161185e12b81ef0aae154c2a584eb0556185c2cf85a122be0ebc8a8807d0a96154c27581ff0e4223748b08cdb072a033402090b1196923761498a8918011c868af81ff0cb2231c39091608cb3167432c8a46918f138c6118721872a28cc2918a368cb3293c1bc8a308bdf42bc04841ef8aa6152c0f7838f02ea35b46838d250a1613ac46e8d6a83df17bc1c7854b022a15540f78be51ada142c7e4845b1ae6354408e842b225507be2a5855309d6155c15581ef0c2f344c64190bf0b6b0a4c50b41ef8bde0e3c2ab854b055607bc48785b50c2e4212318c84b058e214230dc2931902435446e46178b3a185c2858ab08c2f185c30d863105a30b4465a46318526320486a84e3118d186e05c80c10b42167c50c8379141a0ebc1d4804b1f71185e08a8bd520622f122f7c5570a960aac6928cfd18da0a4c2eac5530a9634ac2759175142d16d62858acd0b5641ca270c45b20fd0e3e87a879c85a3035c81b8c16859b035c667425f822a035c5e641ef83de092c1248d0683df45ac69241d188b6359209ad17f1a6504560e8813504be0b6416e82df051e07bc08a90c305a20ed483b4115822a080409a41ef822a455c2da4115826a07442ce82cd011204540a1802f071e0ed416c82dd05be0a3c1684115859a02240f7825f015602bc09a811503a2167464a8c990baa325c16c82dd041e0b7c147803109c20e3a2eac1ef022a326464a81f5194a097c05580af2172406c84b42cd83a216741668085028600b410785b48b7b1afc2f745b584be045489990e30a164392168c59d010a07440a180e12082051412f82d1225a05ec66b42d198c205c464442cd83de097c05580af026a04540e88c95193207d481c8087204e083c10882d905ba063c834425f826a097c06982d103a20b7414782d905be455c044859d059a41040a185b5028a03841268658859b074409a80d3059a0b460f785bd18260b422dec1ef026a04542a9854b192a329464c81f5048613ac27189070e42419a12fc13504be074416e829f22ae40e40e8813505ba019489745b58b3a02140e8814301c200b48208145026a0b7414782d905be455c031865900fe4114058907118c10b3616e829f022a327212fc1350aae152c12f82cd185e078689f81e121f90b3606781151919097e09a81d10b3a155c2a582cd05b20b7416f828f0b6a02148208143054e051401680e105ce083c12f86588b6b04d40e882d9022a3254121910519310b3616682d18b3a02140e8814301c200b48208145026a0b6416e820f05be0a3c32c807f016217742f086dd0d9a181c2fa818d021a3182166c1ef022a326464a81f5022a329c040813503a202c483385e1192e1b3430b90bb05b907be09a81d10aae152c16c82dd03c30b9c1534135822a07442ce81ef026a327c69d8c79010a050c617802d005e07846b6838f071a35ac1da83910b6a083c66e8d7300fe05ec2de80b083c3045409a913303c2341c8ab850b1a49078609a8c7903c205b466141e183de04d469d8115193e167404281d1028603a46258c2f104e171c36e85dd04860204058413583de04d40f09157100231a42ce8089022a07442a5859f0aaa0b346a18ca5028600bc1c783b50a663614217852f05a216ac1c5c48717310b362ce808903a2152c2aa82cd028630bc017838f071a0ed41c8842f071616f4058807f230234ca2dec5dd0dba19d41af85bc871735346558c70859b04540e8859d1932317448780d1016217742f085e50dba1b3434c86750cba1b0416686e305e20bec651835b069a104420c84a119590b3608a8c9901a2167c1da8533195a412c16841e198d207bc17081e11a86343c068861a83c307bc09a859d011207440f08143005e2e041c741e185c2045464c8c95217203440fa8907022a42e48108c94826b04d46c081e1026a045489991570a1634aa0f0cc6903de04d412b8c2f03c231f46a141e184ae07bc09a82cd0aae152c155906d21fe0844040859d010a07440a180e12082051461780b10bba178436e86cd0ba6171c2fa838b03c245a40468c0f00d608ac87741e1810202c42f086cd0c2e177436e86310ba6084408a913303ea099480f851b0baa18a40f08379000a0644149809118ca08ac600438b98e24624680413583de0454899813522ae30bc8c590390b3a02140e8814301d2094c1c58d2d18aa01fc01c91188717094c04080b10bba1b742e381152266167404281d10286) (ReplayFast.packedGroup 6 0x178436685f50b6a06042ee81450aea038c62c84a318b517760bc80850b3a050487080e10526043c68b84131a3516d6042859d2082050c0a280e10ae90b4604082d08aeb05e42ee85e10dba1b3430385f5021a0a4c6808cb521ae1fba167cc6118e205bc06a82e50162177436e8607031a321c25281451912060482042cd81020b8404281150b3a2f545ee90c5178a2f34149817905ca02c42ee85e10dba1b3430385f504122f0407490d302810826071810c827f04fc10441ef97ca04746b884a9198504fe0f78063026a155c2a5813f054a079c01690070302191c65f413f826a07bc031813f03ce00b48038181025610b4166811d059e333c6c38529894a3622167d157059d0b360f79157022a2fc412bc50b17b104fe0f79157051e095c08b813f21ca34b46418c550496038c08685f70d7e178c8ab8d2d00fe439416680b0827f02040f7825701be04d42fc8063055a09e4296813f0422045c08e828f22ae16742a5855519ba190c0f4842b0c46063c24b81790bca1a6431586c1059e081469985ab0a510b3e16784a70a1632e2167c50b1a65095e0f78135022a2fc408a915717b2142c1258bcd02de020412f80b10bbe1b7c312866704ae04fc10882050026064c1be8bd1072a441c5de42578bc61afc32485df0dbe16cc1258115179a05bc040828f010a167416f82cf0b562fe40c08143222e2fb407080e917a20bdc5e08193008a0052105c11517c107be0f782099986354408a8be5023a08220f7c1350aae152c15581ef0bf2095c06f8061025610b404285a10b3a01dc1aa820b22be083c016814102ce15d408b82790a5a185c6ae420b826a155c2a582ab03de095c10585b50aa6155c0d7806101be17e403b80850aa615541b7836d02460c1407480328bf301342fc45b583de037c095842d0b42167c0278fbb075216d46ae45f9810a16842ce91028b6b43542fc85b4841707bc08b80df00c21c84105804b00ee213c15a84ff04f1213e06f8061009601dc04285a10b3e0acc427826d06da0ea4053420b8b42059c1059040909f012c06f806100ee150c2a9854b0b3e0db427584db0a011c860f7804f1f7a045c06f9117041608bc13b84fb0391082e0c08169025610b404285a10b3a082c0b3814101c21c846898ccf190631546c48c27052616ac0a7884e8e43020486a80b10bc21b342fa810d0bf30a4c2858cfc8bcb17942fc80b1021a038c06b8c348d7731d435d85b48c2f020430b46bb8526341232ec4a91b0d18de0dc8fb28c4731842548c868c2f082c2e5837918ea05e41c7c0b120f217720f7c12b085a021408a859d17aa2fc45e68bc5049e02040b782930a162f6487f915122be083c1088bd1177a00b406580410bde401c1bc8181149616ac5fc413583de455c09a838e840700c41a34135826a35b40f791571a4a080c2858d3b0b3e14cc827413584060bb40f7915700c6045409a8bf11a8e333c31b82e50096036c5358a650a3a148c533864314c518560ce81cc89c306740e5413583de080c176861522ae185c09a84e10b3a186e05b80b9093913868ab82ed026a018c2ce854b0aaa01dc311859d0896125a09ac13509c235343908cd68c2f16842ce859f009a012c4b8805121d20ec442d886106f2215230ad157022a231c5ee4203840635b40f791571a4a142c08a8be501be330c031861b009601dc1b78209895235c2101c2090c2a04545f880df03de455c696817519ba243c32e82cd0162185c06f85df0bc61b7c35f86250c92080c46e91708c2f455c696811517e2018c0c7819303d233cc02786428c2b08240f79157121e185430b891301be455c66e80630b3a152c2aa865d0a5a142c60b86df0d76149c26e81e9003a01dc1b786229227455c06b8cb88c2f07bc8ab890f041218540ba8cdd0c2e197405880df0bbe178c36f86bf0c4a192446e82730422142c10348dd81be05d403182df04da0b2c8ad828f0c8600740f3465d81be16742a5855504f20bac08e86238856125a30bd15719ba34ac06f859d05ee02c42f086cd0cba33bc8ab806306aa0d5c03b80511a4d18560ba915719ba04545ec8c170bab1b7c2ef825f0161082e06b80cd180d082686585d51a4607bc8ab890f0c2e037c105827922ae018c104804f033a190c0f4420b9a46455c48782eb041608262708cd701ae094c30a84e11a66142c0c986230411185667c84a71961082e03182ad202507be10581ef193e32641768c8d05ca237464c420b8c2a07bc6b6807d198605ac69d8cc301aa341c12182ed0b3e14cc2978913010e082c1078211033e447c80e491381aa090c05885df0dbe189469281970a1608145878912920f146c5d1461583de18544834a138c0e0632483cd47199e0b94176859f14ca29ac28e853314cd18560f782ed05c205d403e86151426241c50c8cb5010e082c108822b01b214bc65881f12039286617288dd8aa6152c2cf853309d62372509c2e102ea01f408a8bdd1a02241c02580db022a2f740308d4305a20bdc27185e10d9a197403b8355069d241e043859f20a6082a30ac1ef05da0b840ba807d0aa6152c2cf86150a6613ac48390cd0bbe1b7c60b490799720b9446ec52f1625231e08a8bd9179a1c862858c0a8c2b0b842ff8d011a3e2b3453282c7182e1b7c30a90df1a851966025864389ea01da31bcd2d1a8e167c61e42d18162))))) (q (q (q (ReplayFast.packedGroup 6 0x241623f85a883a30a4c81981d08d3f1a7c1a048f18322294481581dc91bb0af407c48c7806e0d8c1cb806d109f45140474827872e0f0a3cec36f02451c8612690a68dcb09dc05385111f691b8622283d520011b7e179834c8dbb17b42eb46d58a5a140a366c397011d1b2e23e84088d8f00c40e646c5834207322ddcfc50b751b0e01883428d8315842d446bf821e414409846bb8b7a16ea35cc023038d1abe14790d08d5b11f42d446a785e60d3a352c4d706891a5e04686970bad1a7e17f82fd0abd1a760358699a05a17da34bd0c100d51a3e23f816285530f2418783f085470a8c2a882a88d1b427c1a745ef80f617ba345c16d21111a1603d9148841305b4104465980c21962321c0610c8519ee0b6810e8ce705b48b3467180f6461224dc115093519b602c81c68ccf16747e1412f80fa04ba048c07b0121081603f8204826301f4098408d80f602321bec08106f904ce03e813286f702041bd408f80f6023a1c0c0810701081e03f82068ccb1b54345465d8daa1a9232bc6e10ce116de36685b68bdb1b342f645af8dba16ba329c6dd0d71193e36e86648c83193c320462f8c9e18ba326c69f0d39192634f86968c8f1a7c346462b8d3e1a12312c69f0ce5188e36286ac8c331b1435345c18dca17020cdc6e50335185e37286ae8c231934361460f8c9a19ea306c64d0cad181e34c86c08c031afc34745ff8d7e18322d9c6df0b6517f636f86528bf31b7c308453f8d9614fa2e0c6c70a7d066e307819a802b170400a45bb8b7600522dbc5b7002916ce2d980148b5f16bc00a42d1819e0b422fbc0e720c50b3e0b582ce835315fc0d4438781120e1a054c0830151029e04180a683cf018c0f3438981120e221c6c089071907ae03181ea83d3018c0f441ed80c607b2106c087041910262b2840888e3167423844738b3a11ca23ac59d08e911be2ce846e814b020c05240a38106028a26dc56309b5103e2b2840e8817159420544078aca101a206c565081901de03080768b3715842cd45f5810a3ea209ec085027904ee042813a828302140a0409386e6024a107c087041d17c60278fbc8bcb04545fc45e3822a2fd22f0c11517e1177e08a8bec8bbb04545f445d9822a2f722eac11517b1172e08a8bd48b6b04545e84575822a2f32294c115178910b608a8bc086ff04545de431f822a2f22170c60b03190b468a7806a859f01f40728147025d0b36068882684af14542d441ef8a3208e20f0c519075107460ba8293228504d624e849f07ba11d2049c0b10aae152c0f080b101260b5c0e8902704da186482380b101260b5c0e8902704da18642ce81350162024c16e8183223607ba0e8c09304ae074405882dd0b3a29240c189050c322e7c0ec85d883a3095c3ce80b10126074212bc0b10126446c1bf41d185ba060c88d81d08127155c2a58093054d07be0e88c9c827f19343364135922214744834093851e02c404085a105ce0b648618183026a024c09f915122be409c0b1821104ae07ba09fc28f012602c417382d9016e02fc05d85a10aae154c2cf8555027e0b34025910700ee045c0d7816101e200cc052831f07510b362d0816304af045c8748860827f0a3c04980b105ce0b6405b90c3010204545ea8bd90492065c1398211040a17543124093826a02c417382d9030602ec86180810586168409f915122be409c1078163042200740f782cd022e438487485f10bea1b7436685d30c02024c646905711e1024e108808104ae300c1ca809284af0204073813122de0de4049c0cb012507be08a8bc9179a126c5e88bbd01ce01040a480cb011a04c42e981438dba17f209fc0b105ce0b6409f81830a1632e4699811d094a34c209fc11504ad04d605882e705b2060c2ce8c5d20ca04d486a8ab0826b02c417382d9030631748328c610b4216748af81631802052442d40b18162357409f80b10416155c2a582a50286354435d813522ae200209ac135027e02c410581430bf201842ab854b054a02142d0859d0b3e1aec8ab81ef200e050405b818103ce067411c80a702ce046416782d1197d07be030802d03cd050e09a85f900c202c42d0859f028602dc03b82cd21f207bc09142cd8b42167c1d74143826a17e403080b1010a16842ce859f2082050c07481670246036c03b81ef86d60ea2058c11503de04fc09a811501622fc46a38ccf022e0354172811d1b0e0b340c08528859b361c6418c5501c6333c8729041028a063430586cd0bea043c208841322563622058c13f059a455c40082ed026a02c408b811d059e05e4170818105a230d46698cd701c6104c2da42d182f210b406a82e5010202142ce82d10aea0502216cd4b094a3532168c063005a03840f3828f05a20432170c135027e455c40082cf02f202142ce814301c20b8421685b585a2043a216ccd30822104c8958cd685c304d48208145027e455c40082cf02f2020417080d505ca410a170c135027e455c400812b188a17fc216828f04120b462fb86bf0bc60b42167c081027e455c40082cf026902c6040811517ba43145e28bcd02f20b941708bc101c616d40c08bf90162178436685f5021a043c14784870b9516d604090410aeb051482142e1822a2f645ee859f21f22ef411d821712710b3608a81ef022a0b345f88ccf023a1972166c135027e0b3408b811d05c20204167817905a2) (ReplayFast.packedGroup 6 0x18c0308dcf1e9207dc792501b83ea07cc79650198ed207643e550138f660adc3a14fd780c237840fa8f709f93005c01181cc8d5b144435649198b9a197c48c4629848618a22dfc5bf03bd0d6617983590699222e21d888a9f8706447dfc25103bd3ef617d838688d711ac8024fbb834e079a0f1c24903c5124e23c838309251afe0b980e7028e1afa7dcc0db00ed3ea615b899a9e4301840904f1f8da21a8c2634ec58b0e157a734c44f2001398629d828c9cbf0c4c71ec4b1098d38b618884c69b13169c0b1816100a6029a22ec48908b9361e079828c9abb114c2cd472b9aba1caa3c8cd2b0f213616343841e8db71b6c05d8d8185ba0baa6b9c21d1c7935c60db84ce8a7f14fc6b6c62b07e13546315853e9a0f143c2d44ce986f23e8a3d5c481075d10a622584288ecb39a473081491c151cfe72f81f11cb51bf60418019010e00a40e6823c8db70acc3d587651aba1cac36d8ce90df91b6e68381b119fa03cc39f827d051a190436d8d509ad7169c11d468f810602143474d5d857a1cfa6a8c56f0b1d35362c1842a9a9714ac303910e9a8f399c0a48e029a67022404183ae9a6312c42644d2d86f21172695c089010a11dc1eb84749a0f020c04380851a0e08f2693c0190052071a692cb130479348e1598cf89a3f08f468dc0190052073268bc5f105dd344e044808507ba11d2687c03700da45143384d078b4e058a67ec083010a057a67cc57f0b3533ce059827699df15fc226859a99d30afc39f4cdd829a38b266dc1a503d1335e816810c835b015c05341ab835606b42af4cd380fe09048874ccf832216ba661c0e720f532fe0409080997332e425184a91e3132e67cd84a71e2d32d665a8f9f094e3c7a65ac4a309523c82658c0dd044e029a656d0f70d9d32ae2588fb2994f3ec42c74ca3872a0e4c707462d8c2218b264fc0e301ce37fa64cc05d1913135c0e640a989b6145428b80a898eb09040c98213040931b605c81e9003a01da54bc16d211e044a532c17f05a91b9e24080a102cd1016202858114ca2a5c15f82bd0dce219c636894e952f267c373ca65056610142c086e7057e0af454b881d05d60b7405b817f02c2057c08f84810096029a54bc6e7057e2994159857d080a31d42c08c6d05de09b428f88628dcf2994159857d080a31d42bf899119121b9c41882c1123a0bbc1368c988dcf0bac16191010dce44348898a969913101453282b30b0215042a585a919122474160883105d6327687e816094cb16042bf85410a96323453282b905760adc48e8831132225fc16391010dce44348898c890b522a5e23f848108f6263c4c68a97132529962028c8d0afa299463a4c91877a2962532c52314c92a5e1e3843307e20e4c7d14405952e10146468c91193a0adc28f8a66993b32442028c8d152e326628f899a9923101464680f30b0215fc648899112fe262416382bb10620414551898e9923101454b80f30b0215fc2b385410a960afc15e82b710a224e45048a5d020a144c13e8a5b0b520f1c23d8a5f090e31a4219867d0d0e170426f841c991b29ac15b899e9907267c640c2bd129d101620282b305d6160416e80b7058604140818a9701e615fc2ca812700ee13fc27e8c8315562a7c4cf88e1157e06e46404c838a3e2a9c6418a9a880b0acc079857f0a82152c20282bf057a2164433881d0916320c42b8453191a214c21c83bf10c6144c2d484771f7e3e32646c54f200213fc42a83bd10c5101615980f30afe267c4c88831058224742028c83131d10162a0854b08a610142d48c898a2614644cd8c87877a2632202c57f1322267c245847708fa10147df898d190e26541de899b09fe262c21c83111f35321e4c684f9077a266a641caa305860baa640caa318d22afc3418c7d8c3231e625784c898d30f1c21983f2958b12bc85b4aa3878e10cc88083f30dd31a043744a978afa265c15f82b710be298c1598ac50afa15fc5518ac701e6159c08282eb152e0b0c1e383f30cfa3eac63485ac958b15f45624c758b02265c15f82bd056e217c4a38a6318db0acc17582ef04d60b740bf815f0246047c04d845500ed31a62bf8aa309162b1a562cc6d158a10fc21d8a9715463fac6344c6d886215fc5518433152e31b40828c6898db153c204847f18d3265c15f885e98cb03a409d4c618a9616a262ec3d72001316e1eb8406869316742d4433f867e007c1a44c5980ae0e7c17d834098ab12242554c5188ee0f5c2044c4ba21a1a8c263853907e131162b185a898830f5c2064c3d8b0e10ba61ac3d5081530be19b84da984f161c152446189121182611c6d90b2130763688590982f04242064c0f897e12f40194c0b887e0fc418383b2980f15042d44c03820a1022600c26d05d92fe608d816097eb09b42994bf1810201fc5f24beda2822fa634a86d30b212f96258850c97c30f242314bdd8036071a5ecc4811fae0314041816297ab11e423a4bd180ae02925e6c05903992f260b9817702ea3b125e2d0bd0cb52f061a790a900dd2ef601f80cb17022e8e1048b998c06174a5c0c14f01192c4e2b181cc961f00f41ad834f215201b2544c04b0149124e24983dd08dd293e28c83b09497037c524c0511f75291e0bc9188943f135c1a1834706d211dc2044091819a010c1cb80909433013c4b8c36f00ed244e01d806e922311f4483c5650b51)) (q (ReplayFast.packedGroup 6 0x376417382d88b8701845f5808100fa1bc437a8df51b5a144423687bc84af146405083b2808b0f041df844306ba0d7c1ab8045100a164c36886cf0db244347d5864d04ae1f8c7e783f1095614dc1e683cb0d7e1bd403180611b3e201c2d6816f049e138c2e183528d7f0d540b6810f0bf6198c1a984dd0a0d095e1df804507721f5c1aa844308fa15943da82570a1101161ab835f06ba0ee422180c1017e01840228df11bbe37cc35f872308921262391c3d708ee046c20646bf80c20d5c1af8da106ba37c41aa8457023610446db875b02da038c08785f31afe1c8c22c86bf1b5611b46f787c385ee0dea391c0c1017e1272022c35f07720f041aa8723008a1f0a3f5c17319851ef605f80211f6a04f2022c44308ae10440128017068a135c2b183410dba1ed403087bd1bce372c6d2811b1b7e366c0b6804501c6043c2f990bd0b5202fc0308021090211e41d2813d1b261c7c04747bd804a005c1a2856306821b743da80c1017e1ef23e1c025002e0d5439183450ac60d0436e835d0f6a030405f87090f7b3f9424e472386aa1b741ae87b50e461c242b287b5018202fc24e87bb88ee16a2377c293049e1bbc54b47b5818202fc030859d093a1792391c3550dba1004483471f8e3e36440a68da68e3f053c0a38d8e8dbb009400b851109aa0d0a300c08f0dba03ea221c4430c02166438f845306aa02d40318061004a005c3da8de11ea61c741a284f90e4609e47eb47b586aa02d40318061004a005c1af83571b9e377c1a284f90e46135c13c901e8ecf1c746f04737802600145e047318a22200a38fc6010886115480946018566110c22986008dab00f4036831d0bfa1722300c76701e6110c22a871f0f8611343e287310c021b52398c06305461f441618aa28c03110c22680c1017e018c300849f1eb11c7e36a84f909de1d9c0798443089a1c7c1df87e28e3f110c21883bf0f751b563b380f30886115436a8025002e0d142188561018202fc030844d0e6213cc38f87cf0fc61fec3f883b906260f1c3eb83f30bba1a0c30c8d710e6e14642d48479093237cc1af8f988e63110c226876701e6115421887310f921fe43f587b50fb91cc63b38443089a03cc22a86d508621cc43e187cf0f8a1f2c3e683c707e61c443968683036e31f2398c7670886113407984550daa009400b834500c2008c3de87df0fb21f8c1a587cd0e2e072c39881b71e7a0d8c6e347bd888610c418983f70d0619f430c86870f7a1ffe25784c68ffb0f1c7fd47bd8f7a1fb23e6c26d05dd1ef62218431078e3fec72f87fc8dab110c3b3845501e60efc3e187c9089a1f1463486830c321b5438f87bd099212c43e647bd83721d0a3ddc7ff0fe21ed61e38ffb1fba31a23bac76903b21c423b3c061023d1d6e3ad835f06c63a2a3adc0611b320d5c6cb471f89e61c7a38ec35f06c63dfa300c6010e451c6e5e2808e8e1f009400b84d506891c260308dfb06be3e72221c4430e1e1c24213470f88861c6c384c70f05660ac438e87088e4713f427c871f8e220efc391471d80c6005c011871d0e3e0d7c7af860103e607347a0471f816a018c03080170046374c30081cd1b9207c46ed827909e6412a38ec0b500c6018400b80230e3e073438e8dd31b9207c46ed827909e613fc82187ca8e3f02d4031860109fa13e43e787b304f209847a6471d816a018c00b8023039a1c7479481f71e9a09e427f874303721f2238ec0b503e607d479887bd04f11c6e221806300c2005c0118dfb1d9e3d8c7ce835f0e3607cc7c68f45056218040e6471b80c21c6c388841706e213fc27e84f7060e1c8c38e871f077a12bc38984c706561aa46b6871688870184221875b084e1c6c21984390e2e1c441b884ff06561c8c1de87128eb71c3c15987088887018c2218ff71a460acc3878f590b363e2c75f857d082a40c2221c4430b020ac42cd444388861d6c27b87668eb7110c2b080b500c2009400b80230c020734809835d06ce0d842ef8ded1b8e0d141a181f108fa376413c85310b51180627784f9209e0efc3ba81d90ffd110e22186010eb613f427f8017004607343da47b784fa40a23dac0b504f2018c25487b503ee3b9a3dac0631de11d6e82390128e830bcc5874601a08e018c03080170046180427f84f90e8607343e481b91b81180605a806300c209e46e6860109fa1ecc13090188c03018403180b504f2373400b8023039a370430082610eb606e43fd46018e8206e43dd44438b1602d40318061002e008c74a84fd09fe073413c901d0b2e3c9c2218d9f1b9a10543da87b704c21fc2221cf27208e018c0698ea71d421054221860112313a9e03181f700763a9c03684150b9a18042214f2780c601846e88f2703ee3d2a74ad04700c61f0c25490511d2a3bd2828c57f20713a5603187c5082a3a52823c06300c20d741b38dd08f6b40e43da82b70e91406621e87ce8f7b13cc27f90188ecf411c3b382b70f791d9e0ec82b70ecd413e27784fd2031412e82381b90ede07643fc50478e7207643ab504583e207cc6ed504380c2138c6fb4cf9818202fc24f8cf90939410616182aaa05312bc63c8579205140e61ea842aa06f17f418d503380c237ec6d284151bf140c63f6876d03b21c6a67cc3dd08551c3e06080bf19f2127a384c70f056e1c22815c22504e5408623d85a8a03f370c0f88dd6a03b) (ReplayFast.packedGroup 6 0x2d400b86e501451afe2d4853104ed0c2674e80e300c63bd401c8355004a005c715807b01921afc6cf85d7011a023c10883910d723bb452881910b9216cc2f5830901f63c541f483409b3f1afc71580c91d3a038c0318ef500720d5486085ed14a203ec77683e9008a36661b18f148d7f02fc01081451b310b364018a47161e02fc01086bf028a0b346ccc13b0e110b364018b0f148e1afc0a280631dea0b342e7900b048607d406880b5002e028c10882bb04c51afe74e80e300c63bd416685c90bf217ac01c80fb07d2018c77a81f506aa009400b802306c61afc02283451dda13140c881bf0422084c1068efc878316641e04d97804a005c23c8d9588020d026c9c479075d363e2b68c23883a191c61146b9802e1ae2661c14f1985348e03f81970b65330e065808e98fb161c1554601807e032c3004bc18ab21032587c0611b72291e253800e920f0dd47e948f180c236dc1ab8db8900f121406080bf00c2009401085550a96167429486e3200e10bc20c849b0fd119ce1498672900b1b5c2c948038ff21d6c08d800f100601841af84a71b29200e0078803094e39b2401c7f902361d6a3fdc6f50b511fe600787f906be129c78447f980c2129c6da47b58ada16423adc00f0f6a1d6c1b384a71e351ed61ae835f0f691f8e06881f50486420483d85c7000601aa381c2bf0e051f5e1af83631ae91ed603084a71b791d6e0308db9095237da36ec6dd0b511cc612490968e4707cc4784705995a400a37bc5130b5118a60f886288ddf018437785d88deb009400b85650ac60d12378c0b504f101e603c85d48ddf03040318061004a1b8c375c0930bc11afe1af8f148d4b0d5c6ef46699bee0d8c7cb45c38b1a16f62e086ce8a4b197c8508fc5214e002408744258c7a448c0fd44238ab2153421543c1878216a21fcc5090a0e12ec26d43c1816a14c4284851704ed0e9e127852485370afc3824045804a005c352400f86aa1ed4221806300c20094010801700460f04022800f1aae37847a98ebb1f160d9c38e8f8905363a1c2018457068a104421284231e12134426b816d0abe3cd452885c70c061bd4089429b801e018409fc0f3023d019e26b8fc8801f011400786f11d99003e007835508860efc1e083b9008a170c37786eb08ae0d8c1b387b5018202fc2de875b1d2639b41fc84010932116414d80670022000c0738e6308da3a441bd8669027e43042ed86bf011e3842033ce6d02da018c73b8025002e008c1d38e110e46294435f8e7300ce135c0e58a1f0dce1bda391c16d00c639dc05f85c70b9a180c2ff8a47021a0634744828f05be0b6a35fc0631cee005c011806b14a207d47398e8309ae08bc0e543a780f600dc04785d70ba6430484c908100d6075c086429b8aca05141d38e110292398c23686bf066e0a6c1d743a7816a005c1d380a48b7b003c1aa844307820ee402285c30dde1bac22b83e906c602fc05a8021002e00e407186f11e3a3e640b683f90802180472a85bd028a051c0528ee3073e11bc09e45bd80c63d8401c80fb0bda16f430585cd031a294416682df1e86441c7bb4601829e1802378c5c3001e0d5422183bf0772011437786eb08ae15941b183670f6a030405f849907ae11dc20686bf066e1bc21d3c3a70b511afe01280170d7e0d0a384c7091dae05347154709829e051c71046eb86c60d9c1aa87b5018202fc6c187091f2e12643758c5108f21c3c2d446ef801e030405f85c306ce046c384849906aa0efc1dc804506c63e5c37584791b061ed422186ef0de30a6c2d446ef818202fc24c84790f6a1afa375c0631ebe009400b834309ae3d040f987128d7f158c2d485150a1e1f5a14dc5110e6220143fd84b11e3e164a007c4110b860d8c02283b907820d540318025002e008c35f86eb001e0d143ad8ec71eb6038c78a867b0be63f1485e85cd14a20b3479e8f730536072a375c06108920482007c6eb06aa009400b800f06811bae208836300c6005c011875b1d8e3d6c0718f150cf617cc7e290bd0b9a29441668f3d1ee6071c14dc211045e19c4727400f86aa14542b184110f6a110c05a806309a2135c790800f1d563d8477a8e77084a108c01c80e30abe19ec2f98fc5217a17340358f2705360ab413982110ce238e41d285a8853700840118288801f135c26885630042008c0078e9d1d9a3a94212842303e629442af85c70dd63b0414d82888dd705bc12786eb2101003e2b184c508221c8c3778211001e29447a18eed1ce6109421180e3059a157c33d8f2f0be642f433887e31c663cec62c86f101023cfa3f1c29b05ce0ad2007c5c70b92180c2fc810f02260024001800f01c6420473981d7037d1bbe05a87e30b8e29447768e73059a3cbc13982ad05ce1bbc79d47e38046180c087800901c64204124820d1cf91c8e0108023015e05b47768f1d03e6109421188f10abe1bd614782888d7f170c1b18367008a0f041aa84430d7d1bc6149824f152d1afe2088025002e046c7cb8f1b0de20d1435f83428de33b2c0318f5f0046131426b8f4103e600ec52881910b8e172430185f90cf606fc00482110d1609241068f6a8d7f40e419b85830a09170e02280610b8612a46dc45c38f6a0efc1dc804500c237e42e183c1018202fc6fb811b1b3236e435f8411093d1afe0308da302da038c0318dd1017e41ec12782431bd2))) (q (q (ReplayFast.packedGroup 6 0x12bc2b58fb29b9b09f42bc85c08c8f191c3158573078e122c6e64ea5856e20fa750c2bd12a539f673e89b4903f0af440f481b90360ae44194e958c3238f2748c0df04e50c0e018801f0605366615d8d98904b0af44124829857a20a2496c2c112593666160891e980f301c275430386060bec6cc4e8989b613ec1a04e8380aa029273ec523135939de15b88729ce720dc15d89a2902306e44084e5f862a3f3272ac73d0df70afc37d4e4f8afa13aa71cc0b906e938ce2c184ea9c47262c43cc2bf10a5211e43c88469c4338844c54c1788fa0ce460b4e21856e295a6fbc00f0fa11ece00787b29beb0f240508c0a9bdf0adc52f4de184fa0a326ecc32d0ddd302e21f859309021b448868c0a8b7b12d42b585bc9b6b18ac35449b390820aec4d64879857e0adc43c4847908e0aec4d94c958da2163a43dc87b19292dbe2cc8db4844712c4111405f80ea017a487cb6f16e91ef63de890e96df147c5b7487b857e0adc43d4b398a3a148c59c4dd18a3a148c5b84b1b8876110458d445d879211726d3c3c908ba15a46d34dcd87e20d5c20e4dcb87c2157a6e0c2c30e0936fe1898c4b0da136ee15f88709b6f03641c74dad896218da6d5c01f0399369e7f0858e9b3f09ac11f4d25931e0adc52d4cd58a362dca656ccad0b21330e24584aa994b0c4c7e74a47948e2cf2197c32f0765325e42282bb1361325642482bb13692fa619d8b81838a136a594c33b0765287e15682a28e87003c3a149ed8ad23eca3b1c7d30ec5261e091836b023d24664d582bb107d21b648c82bf056e21b248cc83905762692487c843057626ba463c0e9021521d621e843f08662ca242bc98f057e215a405c4a309523352403ca030a46281a3e9c2b7057e21423dec2b7057e21d237fc2bf0dfd1dee2b4856f130d1d8e3ae89888ebf10fc21989ec8ebb0aec4184759856a357a3aac43d087e27123a8c05d143d023606a808c8e9f168c692474b81a624620e8c24f03a11d1e069902e884315b421046cd819a1b323a2c03f17011cd606688c68e67092c89d472f849a437a342c0370d091ca602e880a8e4f06043de47158302367a387c03f19851bbe24082568cb3036c32c4671819219c2333c1150ccd1b4e03e8ca500fe325c8ab8c950aa6152c36946af8b3a0504017903f01860dd40bf80b08943008c1078021017e401c48780610a520c7c07385df004a167406083750dde018c2e58243100e1794250841102e602c486286af05b903be0c080ee8e17139c387470780963ee2324c2b319dd16fe25a850c88c7138c2df421b8436118c32485130f451b4e27184eb0f311ad61eb86b3820a103232ec2b70ef5118e231821a8c930af43944463877a118c28b85150c91118e23187d30a320af43994649857a1cba231c2bd08c614643ea8bf109621acc32e82230e29118e39a8bf109621acc32e8707044706e4264421b8c921d54231875d04360ef43a3421b84461464393875917e212c4359821b0cba1322324c4630eba088c28b872704ba1c2a317c56d0c4b2fa47d144638b4e01f4040807b0a22143c3ac87470eaa2fc435a86250c920e641838311062a1d143a5862f0ea2118c7d183c50e9e1ade22284068c5f169c3ac850f0eaa2fc435a8625010201ec288874707320c443a283150e960c1c35986d307ae101c218844f088a1d7c3da874e844701ec03f87630eba144c28787270eb21d545f886b70c5e088c0db870a8ec71d8c28e87589b4b112c2134da3836e31e26cec02d003607326cbc0d10b7d36562ae82a69b2340b40364737809e43b22dfc7370b7d33760c1849c83c7065c0f14ccf80b2042a210c437078e1082389c71319ba3b6259bc5770ada15cc5d94a89948e2cec28d8b3e948f147c28e8b368d2f037c13c446b806e1a5a077c0ef08d523c606d8a889027208c41483151049202e11284d7033e072a401c3d708e11fee06685ee8ff3130c019437b85ea0e4c1bd47f1834a083234bc0c90d2d1ef61da846d09391d6e3ad87bd103606e441447bd836a06dc41f475b9016204c0dd880c8e3f09cc28982788e1f15342a285530ab21bd60d381e88dcb01f4073817320911b762b584af1e3e163a314c43f08761f622dec5bd0b1d08ce2718fbe801f01840078233148e0d7c6ce43c18902059a046c14f01190c2623e840c80cf151c2a0842e808b0644314400f8eb6200c07187f904660d540318061004a005c18488f10dea1fec6ca86dd00f6022c01f80cd001e169c2008d97068201143de83910e3e291c0478db11b7636bc2e982f7199d003e401875b0ff20c243fd88f10dba03346ca83550dea01841e083b9148e36cc007817b00cd1b763fc875b061223c43fd8d950dba112452383550e1e1bd40308d910dca16a236ec2330ff21d6c18488f10ff636541aa86f500c2291c6c886e5001e0efc20c86dd0fe1368622c84988ff700943fd80c107111fee478802501821b8c1cd839d06aa1fec4784067807e01840318db1048617bc10e80671b5d367e236813c9b33071c26d4d95817e439c0584cd3a27633846694b0f851e2992478c309148e23c2389c14f028e388a372c025002e0e946ca430986be08ca166c17b2135023610e808c84672c3c4018063148e3bd41668f0306121b94119822f1dda07cc1dc871284671b941198cc900c2177c2d483a51b311b9666480610bbe) (ReplayFast.packedGroup 6 0xaa68868a9f156e29fc1548a908c67143c588442da2ba015416f850f0a5a158c2d4859d0bba082c2ea842d008e432c0e38211014209b478f85d901621784120914d05ea172c0b090c5206a099c0708d230c65432e0b090bf806200b42ce9005206a030c85dc6e301612c4602a8b108d673e9435950b78aaa16a2858c47f1fd9423e23f88428d6b11fc35a496f85560ad24b6c96f0a4625b2846c157025141de2ce8d068e5b41dc3964a6b8ac640820c2ca6b03091fae20c87ea9623029c586c0dd0a6504e6287813922aa14ca17ec48905f906165888523161904e60c284bf216e026c0508083211a04e4847508d830a134c05090b7030a0e3425f855b0ab2026c27687070106143c2b1820f04722c940ae815b0f6603c4019413988f604e20c2c50f030a42c2810c59d204104e61f28139211a42e680e8474a11b11ec8468471071204e40d150b78a1e061425e90b189b608bc29950a5826e11c280dc9cb077226ea4fac2b7214a27ce4fa84890a4627ca0c2c4ed030929a62c28b870abd287650e8a68918b00e403643498692231273ece7d1b86406c79250af888229ba511c0b705b106160c291551445372e2c38dcaa13f24ec1dc893c970f0a145c35095928e148c4a44e7da13e42520c2c4d703092e1e143803286930b1c46741858142143c2b1818518b20bec23f834907192c960f486eb0b510bf62458b86830b143c2b1818508fe041417e85a8876f04e423a42fd816244fc0b041858a1e39f411c805701421c1c2b18341006207a437585a902b6057423d805701420d0417e8025012e1c1c0418b25090a0edc062818502412c9618381210862422c59290a501d942b60698722a14b400c36c864d214a12aa73ec2271447143c2994a219446148c51049af9cfa26ba852c2e30e09427e0fb81f11b9d426e09b8160a12f1fdc24387f4a0b711fc7d28033020210227fdc8cf056e22b25becb7d087e3fea61ecae5056e1d525b2c11902bd2d362c382a6830b061457e82d6964b2c942c98b45968a0ee45af4b258da244345b2913d164a0ee45a64b65a0b62d62235cde508d6392a57ecc3d08ad28461638a1095cb2d94572843d15f92d9621f8b6496fb2d1421e8b7ca12b3d2480d8dd6951f29a415b899c8f5702843d54a1d858e2872076ca8f077229f2075c0eb01da157a849c47f02cd423e3d98032949f1204527508d88f611ba845ca5707722962844ca7f07722a4283fca0520fd421624587888f7f0adc3df4da793420ee44d14a6b94be296c6d38a6a972b15ac5ca507f93a641e61dc89c2962f0efc5988b16a0ef0af43a15073934241c62588e2c8e5b003c396506d857a1cb27eec1ff1fb9087610e846a9fbb0dcc28645ad8ae616b25c2c3c9078e2e124aacfdd12a941a615e89d6a0cf0c446b8504188762d82302c25301ca18123fcc24d122d13062c1855f09821fe22d6cfab092241042d64899856e0af444c4ed989623b62656c5691959201640284c89b0b36143674bed88762fb2832c3071f7d22a646182bd1151418e15e89e29f6314441d948058c322012669c24119a5170e2b785c29e7716347d88d30813b02741e048a38112228a44fc1b9113d27c61e982830d9125ae4b589f09d8f25dc15e8a00926724cc15e8f3a92673b1c499492d890224b282dc3b91665415e095845e9fbb0adc7ee495592aa26c2829c48909162e12828c10508a610224aac2bd12a9413e1e489b4a05f0cac7df4499876a12627f4c03107cd254681789509d433fa475089aa92a325444d0502f856e40ba825c313136d3fa615c8fe8a09336d426750478172127a5f6c56d17d9410e1ef8304a0730ed4325503187be157a817c2b9124140b634a8681227940a61de83b915c5407e1de83b9164140761da83889f9f0c3c7e750198256058235dc28305021aec07c4627832616dc313913a984f0ab46135013803a00c41a0500787924492594c4810a2a02745944ffb88822c927fbc27d0ade0a523aac755138a10f44f047558eaa11044dc4b6588822b5a591c707023d2c6e1c183a88f671ecc3a1487590ea2c6c59147b3856e1eca591cb6508722c8a52ac5690ade15ac52a4a05877a0efc4db49f593ea28124fcc43b137527964f289f9090e27ba4f2c48b091227927f0c8af0572224a7eec92f057226c2789c4a309523c4a788cf11094e3e527ebc0b904ed3f2618280329a0f158c6834f9788fe3e5a598c3bd07722cc259ec3bd07722cf27dfc47f020a11442074fb982563eb27cbc45310853dfe28a8fb49eef0bec1c64f73857a25ba7b5c0530145210e082840e905720ac421492d8a221b02421c92d10853d7e16391009eb706ec0dc88a69e9711fc3594f438ab2153c79f4f4188fa027419c83b292a30af44a8489f8376227a79fc1e509d53cee0db88c29e5f3ec42c64f2788a21022022c0d500890c0e28783029e3f143c1c68bf506053bf62898bf49adb12c431b88e6903f329c71e462588761892354cd6d0d51206e40f881a9b3306ec0dc88989037366440d481f856e0afc40f4829857e20a2415c2bd057e20aa77ac1e709d53bb621e831307e1170e13e85c29dc70c54625496b857a25aa76cc1b71f653a5618a89b59d2a1a0c1f84957936a0adc15e8956936b24cc15c89b491f706d447d4839924a0b0441c4ec7837222a2760c01d03cd3aae160883e9d4f)) (q (ReplayFast.packedGroup 6 0x1df26c2c47f020a3c9a404c49d101242143fa480989161eb209fc0610fce04fc63447f38c5231443abc1050e051ce637f849d0e9a10ec06080bf093e1d84245875700c63d847668cad1f160a4c15687388eaf12743a687610916030405f849f0dfe10ec2c580630eae3d8c0318eaf00c237543a687431d120da41568f5d0b12034c26e87408eaf159c27187570b0a1ce43f483c7082e1d2476784510e851fa665682931b0a1ed23e7c2931d7d1f06067818d219201b23c9c2c51ba91bfe37f87a68eeb094c25580d702de245c84085ff0b8e06340a280f50216366c1628e8e8dff165437f4753a12e122c24487e88dbb003c36e46ff80c20acc09346dd8f8a122c3e8429b820a0a6a305c80909161fca24ecead0b061e5c30585830ea6153c24e86dd0dfe112420346ff801e11fc37f46dd801e12742bf86dd20da003c3e08775077a1f3a3bac025002e0d0c28b80b501da029426b842c8dbb0c1c00783370dba1f2224ec0c1017e1114213849d075a0c1c19886dd0f251d4e06080bf0eae1124213849d075a0c1c3a183310dba1d4a305cf1f0b063ab43cb800f0b0e104416f856700c2008400b812101e6042c0a28785087e164430586d1221a0fdc18383710ee93bde21f8fd09d5b15fc3d3460b80c601847568dd31dee033c0b6818d0c16430484c806d0006043a78fc00f08961df2744c0631ea610647ac4e3588321d2a6f2c5171782136a36ac2f30da9372e26285009b4f104431484330fc9023601f808c949f02845274c5b88fe41425f4c51917d130be28a8c2e8ebb0adc3ae474581961d121d6c47718b50eae1d685a707551a36271868d0465367e0b68b0c858b0d8c162474b8e960d7c7e2867b0022000c8854d73809e3fca683c6a3099d2d1602d83408f67083c11e46b389123fc2336c0971b3d0ec6041808907610f6e5c38dca830b036c0534139a0b21722076c1390a1e03b423f895709da0612154c3d707b640120c2c66d0f66061409c82a9168a070c076868f038a11fc3594b95871a02c2154c18501da04e423f83290a1e158c26b823d047e16a466d8a4b0b3a0e3437540ed89da04e407684810a1e0ecc0c28139172a03b607681390a1e0aa424083b3030a04e41548b9589ae12042878563168a2c9625085a8926b030c32580b08553061409c82a9126a070c2878b950386143c2b185f1164a3c7c0618472926b2d14287823d010e158c2688935226a16a261ec4bf126927d6163897e88d7292c6f28f3708d607cc7ab42a99a4619b423d82a9211611ec4fa4b95841e08ea5a2c50f047a136c25f820e966f161c818496d81fa03c2154cb7d0551210e59b8b9488bb40b422e41858cda25b40c28da7086230f419b884292f70ca41ec840c830b06144b681390a1e369c4abc337076524d62878e88919f3d946b98f2a860702245a24185830a0c0a396c59d20690c0e3368956843f0b1c49a41859a0e369c4b681390a1e0ebc09c896d1b4e143c0c284d7076506164b681390cda25ec6d3818506060224287856307662ca4268821f1272233c0da8988843f1cb449c8fed08ae38d410f8f309fdb16747f69035970e3b127f6c939056a3cb410f8e30830b13b4287818506e60eba03cc5d9016201e42da4da78cda341c6d382bd213d3f2e05982729e3f143c2b185a90b3a1b8c32583270765341e15b82b9123925ee4bd896d20ed25ee3368d070eaa25b409c850f12f60eba683c66d207a1d5478f80b112da341a762c3dd1d8911ce2d4913702c504d609a84729e3f0c0c1c4496d8cda1204276903512ad1d5605c82728cdb04e428785630eaa11fc2d4896d0a1e11fc336497b86060dd2366c0430d9919b62b185a90aa6128433684da8eab04e4287856312f61d542d4866d12db09b482a466d82c6059c85f866c8eab25ec09c87550a1e09b411d81c3041d1d564b6875516f934de0bf900492db120423d84ed1a6e0bac161896c9a6f120423d82ad1a6e42525eec02d17b9306e0fa8f7892f704e42878563183616a42a984db094312840b18167010a42fc074897b00b602c45a2c2fb006527ce1c684bd05f6136a4b6cb4501da3fd43678fab1ffa12244f982bd12d9306e09c8c1b16fa143c216875589da3f2c3aa4c1b983611ec2408b45968a0aa615485929d1300740188e889a6f120481a4c1b8a1e04e4216848109da40d2586c0e3021d10b6136823e841b033c0c641398272158c287820d08fe16a42ce8553085a30bc78f81390ac6143c23f85a90162154c26d8057185e2c343e68c1b014d2c3609c85630a1e11fc2d487070bc2020405885b509da0b7c29682e70bb2431403c82110472433466d90bf0b96430c1218d36885b158c287820d08fe16a47f6855508fe055c26b840c841b04e4287842d041a11ec240815d215e015c1a08031219a143c58681aca15f143c276870709b612fc86690af023d4336136820f047142be38382ad024210c485742a985521b42857d035212b2b4c1548a55183925364ce82bd129940d67e5898b077226327e5c2bd2129348e21f90ae841b143c38385630b52154c10585b509b6316405882e70bb20834691816080f3409c03c420d98b202c481a90bf1f9602841068078a197142c102442d89ae1c1c2878563085a05742d4820b1a47152c2aa811b0bc618ce2158874885b04e4383842d090218cc588c50f17e9) (q (ReplayFast.packedGroup 6 0xf8c5ea862908dd1fd67978e3c8fdb041437347e98a2e31123f3c517067a2e023f2c23d0fbf037405247dd897e070c61747cb8f9627823ecc35f19d91f462b185610a111f3e4f583bf13751f2e18a89d48f9331fc63d802981a61d0200cc029010e0064041874f0e551f1e5b681b911fd1f1644781b910311b1e02e86c706891efe2548bca8f7710c409047b59c66140200ac43101e6005409047ad895232ba319c5630ac2140200ac01507de12a421885410ac215942a38cc506da18ca00ac4310a82151c00a842b0ac6159447c8b610372276200ac4a90862158c2a085610aca151c657804f18be0734071818f033e32dc03f8cc9085621d41b68cc5008e066417980148f4f090c0ef4797a15201c2328d04d0ca11e4e1cf83468f1312bc6e6471b819a06341ca871a8f0b034c162474d818a06043a647798b4a454a3bbc58505551dd62b289048ee7312c60e41a78abe13ac0d387728d87007436147738542079a3b8c47d066e101a1edc3db00651dbe2cf823900f11db61ea876b8b0e10aa3b4c5650b3a1eea1e8c47f07a1061602581848ec324740dc88968eaf42ec17d80b08e933f341e38fde8e4b0f3c69647178e921c5c392475388fe103235bc3d50d6d1d362d281608e93053c392474382de035c2f3473b88fa103a39cc7391c21052670a8e65029239ba39cce6d0292398a392ce29028e387a38bc14d1da51c4648588c10376229a37fc1b5036e27fa37cc6f9130a06d449b46f9837206dc48d46f383422f32376c3b51f791b9622c813c8dbb162c284431f8d5e0c7a346c2f7069d19ce01b806c8c53060409d4609a0b21822306c1490082023a305c60d0bb517167898f108b7706940f344df8e16404426d449d8a2608e2221c5bb0825080e24384aa839f017410181ce88270a5414c8179021d0f862ce847b0d810e1e1da838687a33e94203437787c210aa1acc2431b2d04e6351910d099e0a2c1fa40158cc60052072c03901ca051c0678131027201b20edc17b08262c320ccc41506b1063617b834c827f03940b5813081832e8c38740bf88ee200a00bc0c1017e127c00b81990f1204fc3b084310f6a1b3c7d591010916094c3a186ed0d0e1b44886856d00c601842288749078e31a47e68ef7083e03dc0b680d7214e424486087e90f2504fe0ed8025002e06643c4813f06ee0f4421887b50d9e3eac007858b00c64404161818d05be25bc2ad84eb0f2d0dde0ed8025002e06643c4813f018202fc24f811b06ee04fc1e8c777055a1efa1bbc00f00c6018424583771d5e3be46ea829b1cf10dde2718e8f1e3a3b34749829b819e082401c8d9083b7009400b81990f1210c43da86cf1f56003c2b680c1017e127c13e87ad091644047af818d03b60a4c2718ecc83b7018c7b08eaf09be105c2e0418d891615b42188063031a076c38887cb09d612ec25686370f91076e03184510e2e1f7c27584bb095a18dc3ee413f88621ed43678fab0da2443400780c1017e127c14d81db0fa2114409f429b8862030405f849f0f5a1ed43678fab001e15b4031848b22023e2c7ac82c309c60a8c3b8876909d612ec25687730ede13d428e86371199076e031848b03b644020ccc19908861e9a0ccc0170c16115436e40179e421eb407980c1017e127c0318021002e008c0cc810b028a1e2424590330886369c7b18ecf001e3c8c067829b1e3e093c33987231ef23d140e38211045e1a1472b429b891632b455187e4833306643ab874c83b71f3c7ac419983321d4c06080bf093e1cec0ed84430535076e39d82bf0ae610ec0318f631d9e3e7420b87e9017e0084082813d1dca05cc1bb4199818202fc24f83d708ee11c405f80210fe604ea012c0250ef20adc39d40f781c60f4420f40b583221a32012c6290df2030424e80bf093e202439c86ff0b160b7c2b380610042005c01280b508ae0d542e2858903b613742c886d90c9a03dc656836903321bcc3ba87d883330b7c2b3818d0f0903de2c886cf0d0e1b44889910d0fea1f9c3fb872518d20f1c77b8fa3228203dc2e1841f083a035c0b682f702563a240cc81d70dc917160128567055a287c1618cad0fea171409f40b580c202d40ed8703855a049a0edc7770ed63ab43b640b580c237ec0318f631e3e3e346568f9505ce306c3924025818202fc24f854f016a018c03080250042005c38187c506aa11448008f631d9e37ec7ce87f3070e029409e8f9f1cae3b9404082f7006e03240b9806d0b8e41343019081069e076c2fb47c5818202fc24f858b0ace018c0308df7001e164465687c70da21b3c12982c3079e2fb48898687143e2f247d1841f083a16243b484dd05261d1c6ea47038fea1c0c228800f0f891c0e0318f631f3a138c3f685850eda3c7c65646298e72127437f843b0a9e10c431487030fe711fc60146f98e721bfc24e86f9086210ec3f946f99dbe1be405f80610042003c09d81051b353c7e0318f6305263b3a76fc49d10121ce437f80610f5a3b7c1568a1f0586047c079878915461e1276fc7850f123ab62c5858909ba0b7c2b38591031b0f1c36886cf0db244347d586870c9a191c6348fcd1ffa107425580f505e605bc06b818d20de0d3a37cc49d018202fc24f854f08e211ec37c8738943f018c50f46f9857e1be2747c06109c637e2744c06300c2375476f806d028e453a6cdc12108a2) (ReplayFast.packedGroup 6 0x42c08d805b198a35ec63d842f8f8e0e360b68112868f03041088685028a034c68783950722027c01d806d0b9242f4048801b0b4a151c626834718a50d960a283910b4a151c0a78b61198a0d1e17d8124859b158c2b28d531ab60cfc17d834700b60da409441d1882a0052060c3550a26027c0d8823d04da0844069836306ce0d7c61081d10ac6159452882cd0b76360c6ba8d57051e0cfc08d839118fe313c0608cc8859b15846818d15056a046c1478c3b18ce2ef465941d186be0d8c1aa85630aca08442e490bd0ce20e4419f8d74837f01741a341318192343a092c389203a0e34061813b08e10396029810a8157015c2b1856501c9027e136809f019e032465791071809027e289809f0156049411787d8824b1f641aa89ff0e3102ae04f801b0aca084405581250262331460f8685028a053c6678c4c8263158c02e81cd033a1594112874f068e0e4400d82110a5a04c46678d0f17f600e403685d10c1e0f0a098c5630aca1d3c1a383910ac209b410881450d0a304460691870cf2437460c82b518420a3c39741258aca32bc6758c090d0a05140a78c3701e3016c08540e585f61e4a055c09f045e33ac02b8caf0036158c2b2852d015601b401c8c370216028419f84a906d233d2055c5630aca174430784a9078633d41c88369067d027e13682110a5a0c1c01e80f1015608bc1b1806d218219e404f819119e1027e117806d0b8e050c00d8565094e33dc1da80e50c961bbc04f810b0e2a30dc1678c8e81cb11642368c8f02d6159403680e50b8e30dc0a180530216051409880e718c502ae108826d01e200f418385a50a2614b41d980ab18120d8c112874f00da174430784a7024a30aa0c8c3930785049680e83c307263092055c21106c600f405541118b9242f404840f1807a32bc8838363180a02ae8a380908043158c1378513213a35dc0418d1e8037158c6ce80ab0042046c00d80278f5a33d200dc74d01a615942b18111003600bc1a2856104da00841aa82b5051e1d3407080f1004d04463a6826d0ac2008415a828f015603a406980270222328463d85f71f8a17341b38c38822309b42b08021056a0a3c3a680e1004e0d94078cc390b8e180c3e381110952317a013c26d0ac2008415a828f0156046c074874d19522f246428699187100863a680d318e61d342b18d9d19c603c40108027213a32f403280e1005e006c2b08565024e04941a28d53058a171c301867b0822115a078c0ab18e603a464d85631b3a338c3a6802d01e2060c6b18cbd019e38d46ab40f198e615042a482a51a9e079c68181f303220742055c1bf0a92151c078826d0ac21d34032811f056a0604055856515fa00b40df85490a8e03c40bf854104da15843a68065023e0ad415584f503d106fe07085631b3a1d340558021004e4274069802f0036159429681bf186e318c01c842f06aa01b467685c70ba2180c30782cd078633dc1c883b5068e33c41c98cea885f158c2a085610aca151c1a28ceb06c60b142e8860f07860e4c6788457076a10ba0dfc0e10ac61d340108027213a034c3dd802f003600b42b28125068a158c2b08505037e194c2e38c390f930b1438cc35f1ae9194e2b085630a0a180c32984dd0a8a15042968ef5051e0434057817b02f214ac65687d70ac6158459a88ef037227120dfc4dd0f9104963a6803b01c200bc00d802d0ac61594108852d06aa01b42e385c90ba2180c82f860f07860e441a384f503d2049463f8c6709c61f22092c1251a1a342416683931a320ed468841258bf200ec2b281f3032206fc1198d75062a0c2c38c85b281571eec3a680650ac63674070826d19ea00ec3ac828f024a3214055810d1f8a17345e480d300d92f263a6802f0036158c2b28355068a0d8c6bd40ab851e02bc05581790e4635bc14f8d148eb315843ac47bb8e9a01943dd4ba38f8e00523a6c01b005a09bc136874d00ee13d41b781e917462f0665e84a91abd2e8e2b18d9d01c2158415a8117051e2e046c18c851a2a3344271825101ae05b43cc909097032e043e38c63082a33b23e3c5610aca1f1c219843b13c11f1e2b185610aca10cc21d87c6970300542548c32816b15042a3842b0ac6338c6a98d5f18e6355c68182f3082a138c05a89e903722e2a3a6c01b0ac600bc2b2874d06aa0d145f3835717d51d365e58b810e992e662b082b517bd2e062548bf302362f7a3a6cbcb01ae158c6ce8bcf04de006c0178021004e15942968b81173219dc1e18391068e2f9c1c9839717de2eec1da874d01492e665df802f0a92151c10890b3217a1d145dd822717ae09340c982050a162fbc7e0846d01e12e065e584a717ed2be657c83c296c30e540a78ccc961b336c808823c8e9f00c400f874e943f2e6408949ff8b4a158c2b2833f00ba0ebc4eac2fb068926ee83d8525130b00441a648e9858e282a457c8af1b3223a220ec3cf083925be56f82b713811ba6374913c825f039c2e98143025d24de06f891b80a201da482c44d092d11961cd84650dd9233600e803106891bf628986fc8e2702cc041808704f208ea0a4c3c7086e0fca05ec515017904d63898148817b11f419b83b08177167405e80bb0112021409a48198a323ed239ccd471cb505367128ed1029a399a384c7090e7120262018344884b109414648038a261b023fbc47d066e2f046174629805e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37fc64f87eb80fa42423ecc525152e01fc0068e0706a6137466d47d79b1a033c0ce90111c2213743a08c991c1d1f262dd807f1c0d1eee6fe84191c2e07943c9c18305b91c9e3938e068ecb0ed470b4759833a32223a8c2f506f91d3e2978db68e9b05c4700474580c2037c062472f80fe092c85346999c1207dc06c82470a5e336c13282131c0d12361738e0a85f31a6470286bd2142085426e9010842b0d7c894915906a20854709848d05f2385a316cec100ed081612682050c5a149a180d1571c0a1c7c2ac854f0602030c1da8e1109d6385c27182d91c1a16ac563430186022ff45fd83891fca0dd2393c5bb0e330a7c7054717851e1c565328dfe8d33185c33dcd8d0ce3382c08e866f9c2a12a4700461781b209440fa846386be118a308cbfd17f616a217cc7271bfe05ac700421585ee384c1798e0f001a0bc4123852f01b2179c887838f0c2233841c882150a4e13742718e0505f2385c37684690ea2380c63a850d99b6381a17cc4a71c01085617b82f305f2004c06c83990cde185c286821519a51966700816902de0b74706465388121fcc63246158a2236222dcc35706be37c2217c4a909463bba1b2c43f15e90ae600d82b913110d1e38b876484df29841638a14843f298c1638a1683a324e410f894e824b2874569406392fa10fc4b3402188f6429200dc2b7057a24e200ac02100362f2c031801b024a04746198cd118be005420a8cc8824b006c65e409f99ea318c67681d1186d018e00d81171979006e010826d00360a3c5cc806302320d92031c26d0ac2006c14782b5188e08440318c1900422e642968c730e8a176c30785d72132032c2b082b50aca367c25484110eb2115c1b58355104e354a031c26d0ac2006c14782b5188e00845cc826f045e012c6718ba312e21d6200dc02104da0844031809f17322f0c00d811f177e0a7c5de820917c62eec2f98227045e42cc5eb842f179d006e1368021013e2e645e180630036144c0928b0d03ca0d1c02c8b12868f018c2898346824b05b406b8565044e03940ab8bd7178e01fc073824d2121027e0318125013e09bc289897100960d1e8ab823c824b013c0de40b597ce02ac5f7409f813e0494031801b0a8215242b2826d0246013408580b5044e0d1c152836589521d621a3c12302ae3fe46398d571a42326c6b180d700fe09343f540b584de144c3218b0c813f008405a811700c6027c62b85410a8e10ac1a3409f822e15841368063056a0a7c1088365190a027c6b78209044e08bc2f98d2f19ea42cc217c1930e650d9608b801508220d1e2b0856510ea01d45c081bd8ac61852031c02100c62f4c0de8d151a06045c61d8c67002a105468641bd823a340a092c0210169018e1088063024a06f41a3811d18e62ef408c811d188d0d1e08e8c18837b0494031826d042212a40de42d182da105408941bd8a8215243ac809f022e0a9a092c063004215042a4826d04222e645e18bbb054e2ef45df811b016b12a45f9409f985232145de8c5680c708bc1138021016a027c0318bce816b08bc01085410a9209b41538b990e0e19641b78a4b06aa02d204fc22704a208bc010809f00c7292c031409f97862f5c092807f01ae046c54b87c717e5018e12885630a8a15042b084eb0a0a018c092836f1702027a092cbc317ae2efc0b6807f01ae03060719090813f34bc6c18c8500fe1cbc06b816d2045018e08b811b06e1008600d856104da027c060822700420ad41478063053e049406781bd04a21c8a0dec0cf19f6319c0de807f02da3f143fc41bd8aca319c10485f71876324c0ab80e4824b00841368561056a018c14f828f0182089c04f8cb719660924856406380421584136812500c6317c08d8c3301c633040bc82d1056a0a3c06981bc80c70b4403f809f0076033c0318c7702de092c85390c100da0d7c63f4063819e027c16881930042049408d80c1042205b40318c49049601fc33590a72166430410282c50a1631340558c5280c7033c04f82d1032601fc2a4854104da158401082b50556018c14780c1010600ec00d856301c608242f98fc50b661734178806d06aa14140f2803300ae1f22168c26d0ac2008415a812502360a3c0608227013e00ec6358c3f196e08240678fc50b9a01b41af8d28824b030411381251a5e12a465b4125818201942b0826d0042027c15a81210aca006c0728157051e08440c982d11982317c0928c8a85a30b442548d6e85a3027c0c980c100ca158413680210242159400d80e502ae0ad41478211095232146548125824a17da0dec07f22f904962f990b30e65008665e80cf013e03041138d21032604940f98d0300c600842e382cd18710086126807f042216e4840820502d205c428580211ac60ed46ad4125997a033c04f80c1044e34840c9803b003609bc108806b0b9217442fc860f037a0d1c092814506ca055c64d816b056e0b421b2c28b188d0d1e296839107860b361af8d56824b16942a3852d17a202946a9801f06c604940c88d5a8183027c01d826d0182034c03685c70c060b3460c8561056a0d1c1478bfb180a08245ff43478ac20ad4147811b18522ffc2178c04859b034c060809f007601b42e490bd00ca0844687809107220e54166826d01820844342814501a6027c01d806d0b9242f40488d0f0b8e180c00d85610aca0ad41478365068e) (ReplayFast.packedGroup 6 0x266fe8e0102da01f438b8008840b008c06386710fb23632005cdfd0046031c3388d8d1c1a05e40058e09040e38141498723040a380a103c2071c1a07763388d8d202a380c01d80231bfa05e406385bb1c0e1cbc86087ea8017081c3388d8d001607dc0fa82291c060674702400b8046031c3388d8d1bfa38340bc800b074e3812005c2070ce23634005803b202a380a005cdfd1c1a05e43388d8d0046031c84382071c1a37f403f80010016381c10a8e03033e08a411285c720be077480a8e0483bb0a4c0ee42298ce236340fa81e71c09089601180c70ce201ac6c64215840e37f470686711b1a07dc10a8e0505261c3210ac7c9040f081c702867112fa3632103c28f1bfa38340bc8023018e19c46c683a70e4607d47018e09040b002484090910b8e000c3ec4009804637f406386711b1a01fc0048e07021a1ca47e28e0f0b9a0b120f1ce1106be01ca0d2c43b087e2bca011c0231c2101a601e836300e1008e0348e050ce2363430b80228333119c09e4069804619c46c6806917fa2fec70881a509ba13a427382470a5e078c0cc81f71c06382c17c914d202a14ac706829d1bfa16ac2af81791c2e1d1c70983b508d2228a0ccc1990ce236344c28035000e00f401d91291c1e380c33084d7033a402c0e5821104c9078e3388d8d0b8e413410a41a59c22008c12a86711b1a4044701803b03ee26142e7900b0d31008e70481a51c221fe43388d8d00d219ec1af80231c264564850867903c6381c0438d0b1c0a0814103852d0786328c12883530e5207cc70142059bfa19c46c687d70e8e093c24641e39c221fe43388d8d0046384c8ac8661204a0814702824903c61d1c1478658840b008c70981a500d2342c28587a0804708140118278840f01a43788d768047069403480891a1638143fc80c5004637f4413867b1c160b9c706868b05261cbc86e81e2840b069403480891a16381470886711b1a09441a981f31c06081413686b91fb108162988bfd17f616a43388d8d04a20d4c0f98e032056381c1038e170cf61fe423287411c1d069670887f90ce236345fe8bfb0452169c11881a504f214b41028e050e162c3412584e909ea13b41128e13076a385c1038e07060225c42af42258ce236341af867b22b2428433c81910786383c1c8833f080219ba102c2110ce23634128835303e6380c1128e07040e065c10241a584621fe40d284631c0912362468e0c88c719c46c6825106a607cc7018e0b044a0b9c703868b040e1d1c3b243538ce2363433d8462834b08c413681a4849716ec80a823c834b19c46c681a51c2e081c703897d0b7508c63fc82770ce236341af867b0eaa092c70282311c06382c1738e011c1a14340b785bb1c0e30e4860872e849719c46c682511c160b9c7008e0d02de1d1c70983b506a508c6618901084532ff45fd86bf0ce2363410886110e3e08a41188e071c0601fc0c98e0b05ce380470680cf02de092c8878ce10e6508161028e170a1624e24c2c35f00e11fe64c287f91c09261626e8671130a36324ffc247214d1d963b28e12938b05b41ae8415138a00344dd49c586ba05b420a85248d4f0d5c353498583da25f6705850d851e0a7c6fe850d1c1925c614e8e0a92730ed47094827841e381a3fcc4e31c211f5e0b68e008a1b05e433d87d70fd6171c860904d0c0604340088e1122521cbc26e850c8fd719ec3ecc06d06be38423ebc179000e000c01d810d1c0617ec808866309ba1d368948e108e4f094c853468b9c1a05bc70045e78c3a417c33185c7069e001c03842078e9a0d7c33d824d00fe245c2f38fc50cc6081c34584e31c0a07b41478dfd08322614841468b80fe093433d85e70cc642042e3835f21d5081e33d85e70cc642042e3835f09ba43aa0d2c27704220ed43458e1322b2196c85981a51c0e0934285820681df03bc0d341a5844a069411487b28d3b0934865468b89ba138c70281ed04f209dc58685170a020abc70545258a4a0d32034c0691c2119ee06b8e00894b0d5c36f406980d237f21a9c4a71c2d01a60348e0502d2380406b83530832385c0c181811c1a37fc64f824f05261faa1a9ce0101ae1d2c33d42d18356083a0ccc0d51c0101a60cc8dfd1c023634034803b0fae380a034c0690d16033c0b482d100d6002466b42d180d205a4067868b0d3a421c6ff825302fe38320ccce0100d206640c08dff02be052c40741999c16047470a8e01094a385a034cdfd05a2066403442d19c22079c00e80b700d201dc2dd8e0700fe05a412683551c020dbc41341998332137470880b71492383c1478e0105e6035c1ab87d9069e383432f817f03063f1464f90831c2d066605b81e903da007414780771c020dbc5248e151c1e38441688fc7033101a603481ed1bfa382c14f835280d337f46c6872700d2385c0c183528e4f363405b81e7033a380c0fb8e091c161c9c13c84f305691c9e6c68e0b03ee382417383538ff23802034ce11083213740b4828f022617ec331887506a601a400680112122094c12687271c1923be7e3811290eb10641a8468b851e16ec703824d00fe079c0ce8e03003a05a405b8e0b0d1601dc08e83551c22209e70a841501ae26ea345c68b1b191fe66c680cf1c1a05a43fc828f202a16ec7018e071c221cbc860835f18711fe66c680cf1c1a38443ecc16904a61f6420c8e170302)) (q (ReplayFast.packedGroup 6 0x13c4be8077202206740f384dd051e031c2f88707041213842fd83570d4e149432f86611f8a181c21181170232392a211c4dd051e073400084ef09da038c08681790a5e108c6568b408bf713844be87071ca2047472244e1833a25f402781e700ee031c80884dd015e08b42738585051e06f403d835109c2046408e85fb198e39ac071909102e605e40bd8ed51e1a03bc78c45fb82da42440718e8489c30a3c78b816d2122038c74681171f050d4635383510cb6131485e84e104220242104c04f041204647828e431eea05b403d82e986ae27fa104c28f039a131417480011c4e39042fd820885d301ec1a88f011d0205b4060422d809e25f4808819d09ba17c4383822d05d23a5c70d8eb70232073472c84d7029e3ad43668bc50d4d0d461cb804306ae0bcc353865106390ba6116804f12fa40440ce8351039a135c276811d0be214bc35c82e90e6e0d5c75c473795c60adc4e146b9809e25f48074351809e25f4808819d03ce14bc1a881171d790d460ce81cd0246135c276914d055a25c4764835715c508b6765811d1d7502be4be85f1015e23bc39b822d06a102be05787368bf71ae42fd43518e0e26fa057d157042225f40ce81e7051e17c438380af06a209341238efb1c763da45de81191cf502be808819d03ce1374057835192fa17c412682471d6102be057828f082a044c2fd866306ba0d42477c247049a3d9a43ac415127114960bd841911de21d2006c9bb001a149209ec0851f5e261409e4a1780fa05cc073874f2122035c781452b97222db45518bac8847091c297852a87b7161c21584230aaa15741ed476d8ada1db250acfa5081927fe17990a287b72cdc1ed497192e23a7a4bec19d12fa07a24e2c0ff081525f6027897c8b9f15b42e749bfa2ae08ea4c2c59d0abe0f961f283e3006525f60ce906092e30b947614939a01a044a474c2110e6d236e02781cc81e3333c07884da91930ac42c08d5c914701540e647bb9ce60adc3dd489196c62e5c2198b7890d712945e2809090c72c645a3831316b50d661af83588c6318c443344cb895e06e4265481d8912121c595467b857e0af440e424180fe090485346798cf619e2421c4af1c5908162288204904f114462e480991d229fa3fcc43f1fcd1fae0d881e28fc70ad409147d9805e007c08540f5933e219c07a8a9e8faf09e411b46158ab618523e4c43f15011eee15f886a8f57038c3004551857e2242137c26f157d0b462a885490aae1574168479b93360afc4314499893211d23b9c991057e21623b6c56f0ad2290a356c5650d591d962b683cf090e308a3a8c2fd175103fe07f81070065191e21a86468b07160c1d3474d81ae2712314c3850c5108360b6820c8c1b032c306473b87261d42199c451066518b606f862c8573084415c473381061e6a339c0c90ce51276136849c8e5f11243b6413f828e04fa38bc58b0e2d10b6289842c8e5301846b947238a26433238fc10521251c662ce8ec48e2f15a4421432f88f6426a04ac095065d1c56593848b16651c360e481cd033e35aa114c46d045119a61cf8c591fd623c20ccc05705f60e7c1a14159830203a40ac81988b57153c6ca417d82fa16ac6a545b98cd20d742dc46698cd20d841b38dec8e170db437746f1862a10fc3b945918a261dd220fc47f0d6d0b860a2911c81ef0f1c2b6843f0b223bdc36886cf221a1a1c0a48fcd083e03dc023816d01f2035c2f682e08d7f14443b446b98cc61a9a34cc3d71b090cce0838333081506be0f281ae8d170f247f3845f01e6406233dc67b1762148c5da467b8a3a147c5d7467997662ee428d8bb682e305c40b78cac892b12540104671836a06dc4fe466f89f603b232cc47d080d18be03f88da8c2f016c40446158dea0a9a308c4af04c9182e021831b0c16023a2e7c43b1e7514361b5833e89d304242018fc889930f1c2b68ffe893304ec0a0818108dd085e0458217119d12364df8469936e119e18a89b888cb016402a816488c7144c3b4413d81d204f2200c05301490e9e225842a86a72c5c5988b56860310ec31742f985f20c046d981f31de10c060fb81f11b610be67748daf03ea3b9a162c5130c290a76351863b1cc21322132c315098d098e1ef842a8493146411f4231a0a62e9a114c181093108962a7855d054908561eb856918a2103421883070fe9081e1ea8770840b0cac39d41e38a2e136a0efc34300ae059a0eed05702c1057e21b8e5e815b207c035c3070ddd008e2a08c60801714643d54009873e3dda003c0d513fd000e0bf815e8003000400182511c09000e3388d8d000638344be81dc8003002c0008e0500071c646fe8023018e19c46c681e703da380470887bb0e9500060018dfd0046031c3388d8d000e382400482df000217342e785ff20163804131816d05820832000c0030046031c3388d8d00d6077c00080ac8013000c0058009015a077e3eb8dfc815b001c70480031bfa008c06386711b1a420485390870fc6171c86e800500e6077c1a58e10801337f401180c70ce2363403e80ad1bfe2c3c46440078006002c6fe8023018e19c46c68e0102da2324705828f05ce001c03e8714800f37f40118e0102da031c3388d8d2102171c0f14003801637f401180c70ce236340fa81f31c12380c70582e71c0205b40049081214e171c8508205000e000c84881d90e99) (ReplayFast.packedGroup 6 0x2bec278851b15ed268e2b782151346069400d858d0da21ac444680a10a322bd457f83c71815268e10a81a516e615bc2c686d1221a1a8c69889a70516296c2c686d1221a197c0a48ae8842b15bc10a8fa11346325256ac3d7217202fa4d1cfbf060e1a6435191131c7a2b5210ac56f0b1a1b448898105134631440b983070fea085456ad02f15fa2bac57f8ce91605268e228821588fe15942c5821501da2efc19b8515216e3d2a10ac105042a26144d186e71d4108562b7858d0da2444c23f8105042a268c1dc8aea842b2b6456e8ad515ce122c10a872515b5095e12b801a977f2edc1dc8bb9877e2bba5dbd02915a9268e2b7858d0da21a8c23f84b1103e41c41838f4b078a006c2e1825713452ed618380f302e52ece13e89889763376407644e5896a07641a584e48fa71f4c4c44baf8212040443f48e783ea3db2472cf5f1401238e4c7865f1319204615d875a8c6f0afc408441f9c7a0c1c258856f11c6107c472863713461bc44d248e591ce197c47248e38962238c31b90731345238e472907111c5247e6cc88af036e247a4d3c9a71346057c4d24bad9572197c5454ba996ce26b25d1d0710f75293e6dd89aa85230f1c2b78290911b3cec25887f5084306c418385fa852312d42de834b09ca0a44210476586961d92170c2e11119131e21f84c68ecb10ec3b2474b819e1d2a3a7c17f207d18a623c86288943168425044e982da31c2026c59f0f65012e2d0804b009a059a1fdc3fb09d105d6123874e825f05d4097421784aa085a329c2a90ca517ee2fd8fdd149d2e5e28e887a970f32ac4cc4b8581320f0244cc8991fc12e064c782bd127d2de67d48a6696e72a5c5304b37900e2662418cb37106128f621f88b4904b0afc41243f1970a0fc250bc56d0ade28f24d9c9b3057e39da438ca171d4a21c25b6c445186913867858e291e0e3c242708e9896cf0adc5314af3887e2bca10fc21f158d2d8621f9040947f15ac51f4b0f8ab22c3c43f4b5b857a26525a3c43f16e5277621f89dc947710fc51d4b418306109a48ecb3313290ae605b80b905ba20b200dc01b0572247259bc2c112392cd622883ac947f15b42b78a3e964f251c4cb4b199632266a104c209164e0b044224b33857a2512450c8a1057a22ea598c11b05d52cae02a805902cd0cf6194833c964f0af41044947857a251a58cc2bd12952c5e05b827691db10fc476433d89760cf447c4b0f82021d4a57ec3311f7d2a4e21d8a9295e710ec5b34ae3867a21fa103c449040d2a5e15b899486430c8443546f5844a1bd224ac3dd092911d624c80e908e9225e45682bd112d22e644f88b894d302dc8234a658aca16741eb855e91f315943ac88e891db10ec47c48c3a2622662192c8c3056e23b207fc47d06721024203832501fd0ce623e83d90eb203fc19c840e8303127c0c0847494af08e4451823a94a3005481d4a43828e1d6a50ec183018903de24580f6850f0a1c1534a1785760afc4d54a1585a603124eac00b0dde01744ea49cfa03e2c524e2c0f30ea526fe53e898594fe29d453c84b10ad226124ddc0a10902058a0efc1df0142424a404c80914ad26162f7898a8f130f3c3c4497d8eb210221c9c97d072a0e4c722497d9f020e5c72441df88fe102420783d903bd25c643482a6927708e411e892b81ba09e2492c17f02c1213615f884c92430afc43e482190420afc1608920904320d415e8820801f003c50a43e5801e0f92477c00f138903fe00780fe89d3003c27444c1801e1302474c00f14d121fe0078c0e8ef3003c3bc43d1801e0f42181c00f06051cb6007872c90d7003c82d4869801e2e1a416c00f1fb51ede007909c8efb003c5ec40c5801e0312019c00f00651d660078fa48e9b1ce443482bf13411ce615b82bb10691cde4e082bf10fd1ae60dc88d08d5314e4132468b857a24ea29bc5190d81131e18a86f10a6a14dc35484c68cbf3b8c60e465183721eda303c93b057a262a2fdc519014208f22fac02d1fd117be31b88d08a4b0a7c2dd44e7864a1962270c41910d5005e179831a801f005c007448d9e8a37ec0f98f62884707c45e943db89121a2a1a8c4771881092628b8774804b02841244017804a005c2258cf91b49003e007877c854307dc6e9422d90523aac495421387ae17d2104c82d057e24ba0bdc17b14da069e1de8a7a82f70ee41df8a8c82e711fc207414d887e2492091c1230e7104f624689db061e273a091c14d029e051c70e40ef819a036471f40af842638c2030c19d009e25f40f380772022137405c80b701661c1c0de8061015e1d64077843107b6048c09e817309523a6a0b9c3510952386209ec35d051e1d342928431093e38bc1a88cb8824725f40778707024612a47154123824605cc74e412380f603bc218804f12fa06740f385f100ee40442c2806109ce1d64057828f018e06f40b98f0319963c542978361072e010c1e1838f142e19dc0bc8ed7217a3c3c047914d0542069c0a2813d024505ce25480ef841203bc08b81191f1103be104897d0e0e03bc729811d1c8d03be104822d015e013c4be8077202206740f384e70b0a0a3c06381bd00f6108c7368ccb01c642440b9817902f63b5c78780ef1e39108e104822d009e25f40ce81e700ee1d64057828f018e05b42118e8b072e010c47485ee884705b403d80c08413013c3ac822d015e))) (q (q (ReplayFast.packedGroup 6 0xd7c7a944e59be60d5c6fc42a1854241146e481f51e610a867a682a11e5109a602d83448487090c06881f50c6a09a2235c3b30c9510861cb8130883f371c1ab8dc487d7207438a4037807200dc000438b95120e2a1e9c5dd06ae177a1b2c3650ecd0e2e59c8b428463414c1c5823086cb1c743524317948e2cfa144c2ef05070bac58b82dc84af2dbc6de4207887e110459041c5817a0cdc58741738fee02f419b847d0a2a25ec1d98055001e1f7405180b9120d01ae0358de48093012450482b712fd04e629c83f480930124461412d8d5204e2056c7f7066e1f74035c1c5001d012600d806b015a012415b899b0a36265c27883bf1c410126024881b107604b2024c04900d604b42c58bb10eb904b600d80ad809201ac3ae856f015a2dca035c01b0fa60124240825700d616743f4406b851205cc024806b04ae0a0c2c582070a3204b42788ae5056a11aa144c56f02e6012412b82830b1e10c414486e68507081c52d425780d6095c5cb8a6684af05cc024856f0506095a185c4b1103e1084698412d8ade163c3678519025a146c6fa8b04850715bc2c786d10d622ecc5b984b1103e22341f586c884af3fac1418af480d7006c035858b0cde1f4a035c25702e60124035856f149e21b421f8f3b0c6e262212bc173009201ac224847d07aa101c18386e10ade293c3a684410fe901ae2b78feb04ae14442c786d100d62c0c6fa8af480d71a8c0358e3c84af125437e84930f6e00940d8856f0b1e1b443518d3116e5085627889c6825b2bec4d88b0709ca2c2a024c04906ca206a024c3650422095c0b987bb00920aec15b8441087e1ce4436812d107e13c44d984fb0a36325a096c56f0b1e1b4435886a3098a12c440f8d310c4e0c5c18585c080930d9412b84410e9a012452784f11366148c43d404986ca095c21f886d086215bc2c786d1103e0c1c1d687bb06161a8c6988049042218dc3589113106626a41bc821507a604b47d6436584ae05cc7f5841f06c9130621f89c8883f10fc15b898e86cb095c0b98feb06ca3fac2c58ae5087e3fac4d343658ade0d9421f82839ada269212bc01b0506095c20f82b70f760ef464b84fb0981107e141821104ae107c0b94627889215bc1d68307056e207c48c441f9f4e1b4435886a30ade0aec15b87bb10e21a1c258841f0fea3cec225830700920c2c1d685c1907a0de44f8821489cb12d41e48dcc85070a0c12b82b709ca17042e1c9d3140a13c447245c189ca05ec2728257056e0a0c27883bd166d139641d828384ae05cc27282b705062632272c2b71fd6263a141c56f0cbe2a5a12bc01b05061eec12b84c187721d32148c5170ed1095e141825709e213ec14842838ade1634368910d0d9e095c0b9828317660fcc52f83c9227a170425a8ba909e238841878a5887e7145c53542898da2443431d856301e603f408183f707e63f9c18383c509ca167423d8d1310fe078c0d881c3051213046f089ae89cb26a43dc8de110fe1faa141cfeb14b5095e00d81730ade095c1418a4f083f21b432f87ba85072dcc2b7858d0da21a8c20f4257842205cc7f5856f0f76163443886d10fea1a8c1838687166a15bc3fa830b1e7601242c686d10d6212c43678257057e26a41bc821507a60a0c2e042578ade1fd41858f3b0092163436886b1096220cc43785c306f20f4c10acbf117ca0934313417390ee095c0b982150d7611044fc8afd0ee1095e0b9821509ca095c43b8c9705760efc41a84f10a36210212bc7e304ae05cc00d85150b160ad46ec845708d711ac424c4d70ddd11ae0508211028a0094377824b08d51f8e27289550b16095c22b856f0b1e1b4488688771092238c0a480f30fc525562728173042a0adc278899b12a30ef4472c51b13a1238e4e583bd13d521264e48623877a277a272c8e302e615bc10a858f0dae188c43b884909da0aec272883491c720ec0b9484989f605ca41dc58b0cdd20363838a4b047d095e43b8173042a203441d82570576206c64b8339077e114441a425790760cdc23e8256907720ec64b83bd0f7520ee57e817a901b21dc0b982150b160c3442444e590762104272880c90930aec2b7858f0d9e3eac41d8f5f10910c3657e80ec82e708540b9830d056e1aee21f843b13b10c360b982150d7621dc48c856f0b1e1b4435884b10fea3cec5f880490ade163c368910d0d9e0aec436830d10751aee4718b72861b0f1c18681490d761702471c1730ade08542c786d1056e3cec0d887f5060e1ac4258801b0bf6238a43bc2b7042916f67df86dc82e708542de875d086215bc2c786cf1f5604140b98307103e21da2dec2150eba15bc2c786cf1f5616f443bc2b711ca279a2dec1050ade163c3678fab0fea0c1c15b85bd1f7e3d2c1a883c513ca3d7c6c78357138d1dc615d843b107516f615b8990852316f415f829113610ce605e87dd06721dc2439c33706a1085610a87d28d0f1d345d188708b7b21dc28d88728523146c4d6421594c6268c10a858b15ae0a4428a80ed0b7a028460583c715b20efc58045bd92aa0efc4a84291842a069453189a315ae29742b7858d0d9e1a1c36b86230da244341e385bd1f9e0a4457684ed177116f65db89a109da09f42de8ade95af162c56b80ed077e2bea531c9a3042a296c52e83c709e2298c1e389ad176616f2531c4f104fa16f453149a789f6) (ReplayFast.packedGroup 6 0x1120d2c05f097618540f1851709e213b407890130f66015c14286350472025c13c415b8b3a34ac1eb88e880bf081c2c3861500be0cc4347876480bf081c30a858701e2195c02f86150a2e195c078814b0fa6161c3dc815b0862069419a832310d20fca0d2cb63034a2bcc15b867e82b7195c10386150b0e03c41bc805f83c61ee42a987e903c612fc2ad85590a2e017c43f896d02b61eca1bcc615040e195c183837887e7109c7fc8c7c86f30fcc1bc85928caf13ec2c3405f8136040c02f461581e2006a2c3c2070b1619bc28343f187aa112447742078ec603c607884f101e20fc457e820689bf15645d7875287e3052c10380f10c2a195c28b83f30b0e137c18386a90e2e1634368910d07e1137e28b82ad09b6137c2a684bf050e1ecc041880687e3196489e8fcd07e22e2428e8b828b0f0ab42b1844b0b0e1c0c2e183988cff14744cc46578e2a185627d80f08b8715642a9861487330db426d42078cf603c427885c304da44743cd851d0a362b1a078c2070296162c2e180f101da19fc28b826b07f2246c1cc420781e2170c0a5858b01da081c33f851704d60fe448d82ad020a047a084c47f0212059a1a9c0b105ce082a103c58b01e203b42b1867f0a2e0fe418390130f66022c81090891fea1b4432b910d040e14741a9467f8b1603c407683fd9632320c28e81ab8cfe2662078c5c302961ce425d867b04d6078c5e8891b01e2145c11e80870976078c2c285630fce0ca443487b322ae29944f986eb07fa06aa078c67b0a2e1ce425d81e30b8609ac5e88285047903ae07580f08e73170c2c5867b04da141a022c5d90b6a17842ba85cb010214a40224285a026083a0d7c285035d1c563a78b188d270efc30345c3a0ba052a1fec3fd0b510e66218870286f31b4488687b68297052c39f875d1435052e0a5858b0b861a4c186873886a72a2c2968b3c840f081c38a8399167a0de41a947b7904220523a7c7b7190d19b628e8c828b8715bc0a585c30d2601243fd874f103a145c33689f30b1e1b3c7f78808903b2bf415e843b08823fac4ac474f8ff6052c02486930e7e170c2b7858d0d9e3fbc3a785170cda27cc404c82304911d9623f81e3175e3792349c73f10121d9439f881d03c612ec32c856f0b1a1b442e1827d0eca20740f184ad0d9212ec3fd869307920ef45aa851b16a5207634987fb0ade1cfc40e865909e220c41df8b1490630eec4e7481d860e1634368910d227a0ef45aa851d16b11a4e3b285c30ff61cfc2b7858d0da209f440e830703c612b425d86930d9120762b7858d0da2443440e87148d271a4c1e48b7b10622d2238ac71516ad20762b7858d0da2443440e8831227a2e942918ba109e20d4a418cb750a462dc4278901e9047154c05881e3058629247fb820b21b2446c2ec48218da244341de8a85227a2a0240ecba7227a2dea40acab3227a2a6a404cd2309e210fc32c48078a2e12fc43f809b0f651fee3b283f302951ede15e83bd12791d962e182bd0eca320c28e89488ecb1cfc4a5474f857a24f415e83bd12951cfe41d814a8e471cfc64145c393321c8c2e1872313320ef440384f120f11c8e0a5858b061a012461e872309da16fe4cc8c830a46265a0a5c763029616fc61e874f0e4620c23a7c5bf09f60afc42983b910a91cfe29189468b7f1e6c2df82bf077a221428d888309e20efc43e45bf9332146c50284f1132d0a8615f884a83ff1e6c15f83bd10a9052e0a5833103fe145c0f18559097a12fc19987b705410be615f881483ff052c27884fb107207fa150c45111dd07fe4cc82090a36265a0a5c8210ec6208c0a581ff09da09b415082ed058616fc2b7858f0d9e3fbc7fb81d908821cda150c763104207fc24e85bb085a1c1c411826d08c613b40a582a108920bb439f82f9144e28c4517876514591cfe16185930d9e3fbc2768ff703b21cfc15f88828e7f164c3678fef05863fdc0ec84ed07721cda2dfc441109907fe0ff814b0b7e0efc49045bf857e221a17cc3b9109907fe0a583b9057e0ef4440414b8296260c1dc898082971d8c410856f0b1e1b44358814b103a0be4276849d08c620240ff87fb13320de42df42f9940a20ca0a5c8230ec6208483f84ed085a127413684630e0e16ec1508e7d0892046c17c8c010e9e052c4db89d1139a1d944e5414b82960ee441a414b8296054439f8e5c9047203c15f88b1077222ca410c83d10420ee43fb8822907b0af4418483984120af415f83bd104519ee33d8830904b209441c48338882270a40ec441136d202622089c08ff711044de47f785820afc49147eb8772221a3f2c68710120d2c10f47e384a21fea3ebc36908ad1f4e66d893a8f77336c73e47b9810e020c05987d68f6f021c31a4771953a10cc554476791aa1bc4469475d877a28323abca4d1472131c5194751975a2a6239cc8df077a234a38ec71d148215dc529471d8af215ec5c9417390e605ca2b9c8ed120210cc47f4475818604ea238c475071240740618c6508e115c62b9857117151c5689e8b488d5310fc54946a5941a0b1c52c40a782ce029c05b90048cb319646e8890e8d0f2aac5088a5c8cb32dec66a8b768c6b1f9411c4627953e296c1638a0e85fb0bf43a884871735177e52a858e88d716842ce859f01621d5c235452982da14a22e0c5c11b9d0e2e32c80bd0eb10c5e1c583168b83)) (q (ReplayFast.packedGroup 6 0x6862fa81a089cb115459144c1816e09e21a4c34911c101ae24a847f020a01aa25fc79d023d12ce272835f06c63e6224ac517097e070c26d44938ab21f9c3ac446395c6137a22ec04f12e10ff6240851508e50cee193833b10d10aa67d782a887e71bbc005830706e61172130c26104b624ba0a5c3f3029622921f9c1b7037622fa1e8c8b9113e06dc49443838b02158437a82a286470b4c175432186262722184c6cb0686102a15cc99d057e219214bc75f13c10a1679e835f083d08b62628863062a156a106c47d0751051e0a39140840f131448f4087810e020c11d41db8e0e01dc02883b282131c1c1d9409b813604220d5c32107a1060e0108048826f01441a2413396ce265a090c3d910d5011e24083c102c603f469b40218542011c01087ed024200847f582a082430484010804705420ff428886ad0ed23edc05881050e3e002418441218542011c2408021020a0584492876d0552194c2068431060e1fd40d54093836e225a010c2a1008e008404985450aa62062049c2a1008e008405085190126162c26281210d52092c3da4121814208440a285090e160d5407885e3018a2062078c3690ddd03165f986851851024e050848102c643f460040218542011c01083fd00c714447ea402180422c640d5858b018a024c3689003040e018a049c6a3012634c2062c4b1100a1474499402396360312010c2a10242011c2888fb70046060c0108481018603c404e84c509ea04dc240851103b5008e15080470a22048406180f1013a04cc15084810a22008c26284f509d604de0f3803106ea0d141d4413385420bac0b482df028a11648108495065e04dc3548117166232a46428cd117e604cc304820c82430a8402380f1098a1cac15c82dd013a14447db84810b160bac41684f50c86261409081db03ce00b40189005068a2fe42dc41db8b62301a090c3830926364c5ea845702ae0482078c0f114aa163436886a3045a076c44b422d9a62266415e832283b706e42df40f194aa329c078409d82060272023c05f03620a840ed8431045a011c14282a11f663fac3b642858a6a163c368829d176a341a023c1db0f9208b402f81b1008e0a1429a858f0da204b4256428593da15ba116c1db0862017c0d882a10ef6163c36886a3099e0c1c847804703b60a141de84c083b7017c0d880470b261b4435184cf03b60c1c15084c50b79076e02f81b1098a164c36888050a6a1a8c698875083af00c46d541d59a622662023c2a1098a011c02f86571b3a09b423182ed1a6e42c2023c52d0cb209b402f82ed03620b0c1f984c50ad2400c38286d10d9e1a8c31d8fef1a6208b44cc875704fa3fdc6f08ea71f66133c14b81d703aa011c07184b30a4e1af484c85b703b61f8432f87d48cb3131432bc1c900bd0a8615087628c6b0afc3e2462387de267a150c62305420fba311c99f054319ec88e851d0f360a84310c51917e918564cc851d133515be7d988050ade28ea150c2a1057e173c0d8877b170d0a8630a85cf03620a8230ac82f0ade173c0d88b8687eb0c541fa45cf80be1d8a2c3c8b7124e368c4f4455b86222c72273c8f117a20dc21c5c3370715130e23b8ad486b307d41ac41af898606ba1ecc3d909cd0fee08083fa82fb094c0be446782c6059c0748d36850b0a144e942a18542163c36886a3066b34c488e42a18ade0a82160c2c113290ca615f880e86473a9c4bc405f80be01141948323066a2afc47081b9159a173c7f58aaa866b0ca419a83f39522131c54f43ef857e219a19ac329008a2afa194c05f008a400c36886a306460ca423383ef077a0cd21f7d0030da21a8c46f855b07e60fba2adca8d20061b4435183b911be29ec0dc9065099d12b61de8a9a88cf2a1c1de8aba87e7400c3688569025a1d9c6d68a988647017c0ff805f06460afc4078855077206e44298ea709ea217a191c32300bd0cd619a83ef83720de66988a8a866b23d428e88f2825b1a8c0964323808a0b0615f885c80bf017c4cf422d91e6131c47e4185a02e0bb202fc18500be08b4194899905820c8c80186d10d4638f418390710a3a3efc4e142c185820c8a194cefd00bd08b677e822c864714744e9422d845a2662160c3bd050b131c4ef422d8a3a1e6a0d2c26d20b90616022899480bf225c02f8c82829b0af44cf405f808a24742b4805f057a3b644cc405f927a011402f867b020a1c7c0c2812108a20ee44c2414b837224ba02fc04500be22a480188a10da208b415e88b3098e22d202fc04500be3b1c0a59063098e41a20a5c961098e259a02fc04500be0b7c2b490030da20a140a58145029a0af40db8fb3034a12b416089c909ea274c12e862103a638cc07b89ca85830af42b490030da206dc0d286f109ea188a0a6c569127e1bc449e414ba0061b443518569029a20940a586f10fed0a165ad895d077a25cc1dc84f512b508b6351889b11262274096c3150259081e2c782bd0ef5069635182bd099e069482589c8834b419c233415b862a133a0a6d0030da21a8c11682bd1ae20b044128315106d052e3ad8813099d03c60788093812610fc51e82bd113903c62678c7913ba2d1c80186d1057a0a741f78964812706dc0dc814c80bf16fc15e8723129101160a580f100be185425d81e30a2e13c40d287e70652158c0ad89f309ba081c40682490162082c2f0906b0126) (q (ReplayFast.packedGroup 6 0x1b342eb85ed002e39d401f801107da056407c8f530d9a175c32a90a10ba60e5c03d82f3094a1a9c18e85af0aee06cc13f8ac482b3005c73a815381c63aa2008c6cd0bae17b4066803f06fe004407d413f863e3d4c29680171cea00fc09f8f5102830e5c1ab8386827f04fc006836b123504fe00b8e75007e373c39a8f510b8219cc06485c707220e540a18f55011a07c47ac8229021f1bb476e8459027e3bca086cdcf1e4a3d2473e821c811b0da40468dcf089200f662c8e37021a0bec7a9841100a20d041c880171cea3bcc754870f02da00f42e9410d85f610447a980171cea0d541ae85c11eae01443348449068238dc77983910e1e3aa42eb90991b3d039e2e485eb11b9039606a87ee819319cc064884e81c31aec14b4017802e0c7a01ed04d0c060d34008810e802f3d4c00b83691d523bcc08c8dcf0e9610647ac80d7002e112c0068f51007a1e1417987410b8e1724860860302a638dc0708edd02ae05641148f6b03c21002070c74b082e106c0b680d700fa039c2fb85b3050212dc36486450e4e0a5200bcef3032a005c0ae8ea902da097c226800d0232373c0a08f51007a10c40798d0507ca1e1453885c70b92180c2fe816b00a63dac20080e5118e0e440708edd021a01f42bd82591eaa0e8429b42598c9e0bd439d837b063a0c6c2d784b107923f9c1408d5082d73d440a98e3682bb065408c8dcf04be05047a8814502ba1cd471b415d87ca05140068d0502ae057476e82c500fa05ac53d811901ae00346e7803d0f0a1f042e382df2102096413c8f48858b0b14360425f832a005c22b811905d1081e2538f58828305040cac25f1eae3d4c1ae832714e105060a08391002e097c7798ea902da04646e780cf08ae3d4c2e0874b08323d640ca826905fe0bec4828f5508b21f0c32786750786393c54441959ea6033c22b84f914f6135c7928c390b8e1724860904d217a06547aa8c59045238dc3068edc832b081c290868c828304646e7801704be3bcc0678ea908ae10c47a9805b060e03cc6818d05168a0cfc17882fb1eaa02042e0874b0832106c20b84f9139e0fdc33e869102821654792869f007630e413d85c70b9214fc826864f032a44a42d984b501ce117c1c0425f9ea6104418f81191b9e097c7794017863e005c1c883b6802f100c7a883e507d204646e7803d0f0a17242fe80171ea50f961b181191b9d0ede7a984031ea20fa4006835705e6041408c84011b9e38dc01e8785072e40dc2e44387819a2be4047437f872e182a006c24d14d21044754800d05d3373c046c2e91de500367a9808d018e037c7a48ef302da091c00642e985d23d4a18fc31f1ead0d0e6818d050b510cb62548f56864f1054754431f89523bca0a9c1530e690ba6208825f8e963aa2126c1f11eb102360468f57044f0d747a9408d86aa031c2e08f5301be036c1ab8f491c6e3bcc7a8807b011a42f412382018cd605b475441f1894e3bca046c05103e20e441ca8f5505f602341a084031ce907c638781191ce902360f8808d09ae3c920f8c3430c2e0e443878e7483df158c7bf41eb87ca0edc019417791820afc40b40a9886a1ff2004c5a10a2e002405484d704560eca054c00922ae03a42ab85530a9615541c88517042207ac1968327101a0c7c2da85cb015208fc1bf86eb0082199c0bb87e28153455c2e582270bb207c4297853311bd00262a98be90b3a03a428b8211040208f405481ef0012292c2ea85e10b6a097c1e981930a16093431742018b42145c26b83b301d242d42ab854b04020bb417483d30e0e018415584f109f613f4024867885d303a410090b51002135c35786d3070e17646a18cbb1a7e34ec03082f306ae1d0c680866320f9080626b90b50d5e1b4c1008c1308da350c65d84e91a7e340427180d705d111b635790c3070d0f4e2948574870f135c35786d307220e1c383835502e90e1e1e9817481d321241c384810ac6028428b86e7137603a404e887f164a136a1c3c089001504e6266862b027108ce37486b283d7158c26d859f0abd050626b833e814f11b41c34013814e0502002c4e30bce08cc00980050f2e0d3a03fc07f0e41071e22c8496805f00bc38841979656071a017c02f0dfe3d6c498402f92161bfc4ba401f8ade07ac00f85b1005e00c40cb855b0dd5065e00f85b10ade172c12881eb006217642de85e1041e17543b78575218a065c28590090a52084431745bd803e00bc018855a8adf00c40f3455b86060f4a0f5c03103d6079c2a9854b09d60c5a0f5c55b003e16c4018856f137e13cc0f585cb141623440ec8a768b631c1c03b80b9202e11aa2b7c4f914f9156e2ad898b130a162c07688788ab729ec53f851d14f1149e2cd857d0a0500de1af803700d9081e04090a683bf0e5c0e5c3570bb6183c2eb865521420bcc3538527063a13742968dca8243081c45789ab036a254a04dc42b084e0f7430d406392c623ec4ed400f8306161403181050306072c04d84c503be10c42c986d10d461bf423f8121060e10347a1800e83bf13d40ef41cb898a072402f801a8243133c71e81b11332017c03cc2b7037223aa031c6bf00c6156c60b851108fe131469981831e7e0484356856f09ea02c4005900f0396082c03c829f0dd515be7a580090e3d156e288847f1e8234cc0c18f3f0eb115666f18de708b636a2293c3570785) (ReplayFast.packedGroup 6 0x1f41c740c180fa030214bc07d13fd0a5603e90a282fb01f40be428d80fa421a142c07d0e4d05d603e8174850301f4221427f80fa424212fc07d122d04e618a81b9027214ec29e84cd1b6a0fd212cc11b06c9093628081870a05004628480df123617c40f1801084932d7c5a88aa3169508a623483110641089e22981548437085c4c942199bde264a00bca45173a005c4814217857a250a0a9c1531bb507160228b29038a050a0efc8cf042e086479641a98162236a0b9d00917ba05ca0c3c45502a905660c3848f095502a60dc88de80fb02a403e90030f5d0206083859280fb056403e86d103521e5203ec5630da2444c03e80810f461ebc28784610f1e408472a41a98d622fc43cf41598f3e14743d740a98152197439e40a982b21ea43c7815508a6115432481a90d2a199434087870f161dfc1e484871dda02a43ca84ef0f3106a603e808117c23e8c3ed41598f521cf410d856120421bea0a6c2b714b103ee0a680fb042219ea07dc2bd01f608444cc851d0a46266c0078b2681f708440a682bd20061b445c0843f0d46056430a88ad1b4613d44cb40978e5e3fac04b40b1a2c608fa04bc847054221c2043c4450dc21cbc1ea8feb066602c435b8b6d166a169c11380fb010e025c1f884950ec6169c0d4870d030a3a0a0d4c23f030a100204bc5a703be075c11f809709cd03ee1ea83330dc23fac3ef844501622db459a82270e5e0dc408b81a9084e1e4c1758049072603ea113d0391b4902c67f584450dc202c42e7822702aa0ae2113cfeb0ec502c6058833107aa0ccc2b286c50afe3fac3978331043b0ae40c182c081631114370872f0b421adc2ce8f7701622d0416e420d84da1422103c28506c6107a101c10d0ec508060aa876283e3052c4b941e19ee23df41728f0883bf12f482141cf81d21d8a0ddc44b0ed5025e04b80db090611141b841b3881e01444be41ad83be02420cec19d114505561598154834f099429c83f4827306e418a828d0c7a18fc30c8138833337341e2842a832f172c02585b082e70e2424c4155880a166a083c6a90876055202bc47d07b205cc19b8515020e0eb402b4155888229c40aa8afd033105562208a7102aa060c2188b8d142e279c2c782bd057e1b444b4888b222611fc3f981050d321fb41e28b7f02c23ee45a741558862065c15681a7033211fc0aa87f2834f04140ccc43b0ee5065e21d8991056e29720cac4a71d7d051e0a3820283270abc1054191890205841e0870709ca4232072c16f01c906062a68180815b02f4056418d947e1c7207cc5430d5e167c2d090bf032e08bc239817f0b3a43c40e680f91269062e21b84c8830315142e14141856e18da021c043028105ae2ce801f17290576136842d093a1c1c3dd41598b26181c6df8b8082ab0aa40b040ad88fa02b20a9c5991bad050e6178044827f0e442e7412f994a36d4421410f8b76405411c410d89f219ba07dcaf10576222207cc0090fd1039e4738ddc819b1be445588950376232a064c933121a25dc0da8a00814f00bc67140a583160482051c0e90f35023623c85150b3a311203dc81f1331015e1d980a31c72083201fc56d0c4a0dcc7e9401783b2001a008c27705dd001e77984a7000e0cb2006c1930d39001e7ac80a5000e00fc2e087071c6d001e00b8e751eb200346e78039019e01b42e8860f0b8e430403d8f53007e38dc02b8ea902da00447aa82f7209a0d3c0409081000e3d2403f85211e8e02341e1400d80f60294006891a80f700447aa8f5305ee029c7a8807b0cee03241a7808101ae064429082008193029c32d807b80223d546bf807a814f3d4c0088f55002e029c73a40a59ea600447aa80171cea0d541b480a5014f10440c680a71d5102967a880111eaa0dbc6e787850b8e193c03dc1c706f500f60c084968023005c73a8ef3002200f471b401180f63bcc00883b5040d004677980111ea2005c73a80a508223d4c75483570dbe029e7e38d9e814b02946e788f1049a005c114816108f6192a052c0111ea2093477980171cea1e142e3814304520b3c76e408d872232c2008c0171cea02340088e36811b0c7c1b48057001a0e7c05281ad05f634141a08249033101ee1d183a1068500460aa8010807f005c73a803d829e004201bc5270a11004600b8e7502a6004409f80171cea00fc01b8f57044e00f46e780c90ce61a141c885c9042217ac07d83e900f6135c0e7407b8422003413b810c807b004401b8f5700f6005c73a803f007a0e4404680fb0bd2050c05384a31eb1029e17d80171cea029c087408d807a0e44008805100f60bec1f4836d068100f600880371eae01ec11380cd002e39d401f808f0bae17b407d83e908660db401e8a7080f700dc7ab8011019a005c73a803f001a3d541ca808f0bae17b407d807b1b9e02341aa891a811b005c73a803f1eae3d54219871b1ea501ee1b380c8806f01ec6e780cd002e39d401f808b1ea6170401b80e70d0901ee2188011060e005c73a836b1de63aa47a9807b1eaa0234044813f019a129c7ac83b504523b7407c83b9034d03e600b8e75007e0034047812f143a3d3a03dc0cd007e01ec1ca82f7011e18042eb85d30bda42642db864f01f2367c13f837d082e106c25c853e8023005c73a803f001a3d4439a86cd1b9e175c2f6801106c23d5c0ac8a1901f20a2c79240119ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x158c2b0856501c215cc3e381b916c22e42052c5630ac2072401780a7179e32bc08d80c480db0ab4053826b142a0baa033cad3159e147456540418ac22a3a013c067014a010401385410a920a9c173877680cf009c05280410a8e3534033806d019e0ab45ef40cf8b4a158c2b08a4b06de08342848707005e3ec432b406d814a01042a382ad0376338c2f88bde80cf010405285630ac2151c0328067055a06ec08f8ce3041a452a033c067014a01041568cbc80cf02940208067055a31ca033c0cf0076019c24280a500820a3c20885630a9215840b681131f8a17340368355041a00bc0648dc1184d029e2b185610392029a052c0a5015a009a066c5a50b46076a056c5630ac2151c2c18508814b009c2a2801509ea029471940638b4a158c2b28063015a1fe48038c5507b6290a056c56312d5029602080550ac607242b0856503ce18b400e8031068a081c0178021128a23640da89948083029402082d6814b158402082b51a9e158c092818304dd023e0478561056a158c0e48ce30242033416d80c9058e353a020c041011f29442604041851e009c20885630a8e02b400a875522aa07241398fcb0e8a031c2c1805502062eec5e78bcb17860104052816d0772287c0474103815a00547e587550e8a151c0138583020601548aa828f0b4a049c1b38cd10236059c40d41278a8e009c2c180550ac607248aa84110aca049c6048c6306ce0d8c1c68cf519d617cc08d833f217a30dc1c8870e824f151c7e587550ac61504052875b0ef2046c215410380aa0b345ef40ad8a8e06ec3e840278ac615840138500815302a44cd4027804e158c2a085610a8e14141b7842a80fb09440b7807c804f158c2b085050ac6005405681c9020615842258127005e009a093c0150042049a0d0c5630392357c67a8d1517e6034c17380cd03e6032401d8251051a0b246b741278ac62472056c103015a00542b1856103920ad45cc800719c607cc44c4103815a00542a48b4d18fa0ab481e40ad820602b422585630ac21412081c5410a8e07a406f801d074e01da056c015015a07b2062cc63053630da056c0ad024d00f608180fd002a1a5c0a285a50a82168c2a382110e2624ac8c18b0d03ca00cc0d0811b04c6073402a80c506e20c0c01e880a839b0d543e841a18a821524152419782321c1c1a34055832e01544648244832f29fc53781a114e6181c12281971c4607340aa843107e605ea0e6c19714f6262c15b82ba832f065c2798244832f065c53b41a184f609142b090211c45015613d82450ac208b42798a7b13160afc02a859d20421b0423c83bd10f901564c58245045a388415984ef14ea234411382bf057a06e4324857d0ac20fac24b8d651e72346c6ce81d703420f9c39481cd1bce01543428e4c845b065c4b782c514ea065c51482cf032e1cdc1228649032e2cec122856104f640845968489163a05542188317092e0acc8908d65058624b41168232859f089c12242c5848a13e418b41979c460b140cb8607059e1f3471042cf85620912162c4dd0c0e140c074817a832f13740cb831685771474570419794fe148c12284dd0c0e234427c8a7504f607b41f08a2b165e07640cb8591163e0f24328899884f7181c122859f0b4e200c28c817a848b091413d8e22848b29f4122818301021b4435189c7167e1ae4698427b84f6091453e818301021b443518a791c7a0c1c2b486b10c0e0c2c114851d14f63d2c2aa859084f7091453e8a79096215a42f742459c46181c53a80e91c422c440bd421596e6077e69284c7029b05344c640af919e077c0578e3e83f70efc71141cf8862045c20586a883470b9c093418b8d262c620b9c22f00bd05ae23b83d720122f740b98475098505461eb8563204213647a541438416446c0b54129823a117208acb11040503d604085de81cb1c1c21640bd82de091407285ff04bd0046278801101ea045405e80810db203a415e868b170225043238c82822b02f427880810db204545368a811506191c548411581021b4405e84f1221a0ef42768a9b154e3f3c53d40f5817a13c404086d1221a1b6442b8e230ee6052432380f4817b04a433d80bd09e2045423e84ed02f502f604086d1222602f43c687a10f221e0c39284910f61045625d8143038604a40d880110b0a0204368863b0926062c2ab859d022a020436b9123065207ec0e980810d9e0afc42c885b0b5a219a094c58b09e204a407680e90976050c0a8806b89ae01aa0c5c4bb0ac6161419e81090abd05463c0878307761e92094c01109da0af44a4866d129504262ae827b1b0e1032056c2ad003500462788151140a12ec00880bd08fa145419b81090d261f9c3ee80e9015a00241c588f9023618a44cc89e5092e14747c28de706c6271a07bc1cf00350046278858b097603dc27681a302520044177412989e2162c22b84ed034604a4079899b0f9e0efc0c589b883470ab407bc0f709e213b400d80e913360efc3a640f78d760204368910d034603dc0a8c4ed133503de36c864d0d9e3eac368910d042a440466183bd05c6272407b815118d108561de89ca834727bc4f189d71f9e0852040c0810e5e0aec15685930862163c2b585672006162c5be8b471a9a36941bb83dd07be08942d58cdd03ca068c03a87028577400c64642a9944611aa150c51512ad03ae2b180ea80fb) (ReplayFast.packedGroup 6 0x45640858663188600f62e888c48077137400287411a8100d60028563003207240cf915d04222c4c02e803517b6305401e8d3c806b00ec00c819f162601742b181c904224574006803503ea3034684803d872e0d8c09840358032457406c819f1626017401a8563039208442b08052807700648ae819f1626017401a856303920844319800d0ac200ec06c803d00a72eec5f38091072e072c5f5403d89ba00f468483591ae900f626e80690b8e172482690bd0d4e0244610403b800a2f6c60a8d3d022201a2014cbeb0d1a1a9c05a4019801a0064013c02700522f3c0fa8cd8805307dc2114027800a2f6c66f81f319fd006631984dd0ac615842848355001a001446f852f17b6337c67f80d31226171c82f8fc2801b158c2b08501001a158c00c81c9004e2f3c297899b11be052c0da8972804f073400c800d0052009a017c3550a1100a602a856303920da429788df03ee33d405685610aca2242013c5630032006c16f81c9001a034c26e82470a5e266c46f81f719da33ac353866120160af413340198422003426e85630ac2151c00c85090a5e266c014802706d22f3c5f980a91756353408340298a5e091c5f580d917ce1a9c330900b056e099a00cc00d0ac6158400c850906aa14bc46f81f71aae33b4013819d229a35d46108d6918fe0e5c0bc81748033003426e85630ac214241aa801901a6003426e80290e82354a014c0050b46043c14f80290e8231ea014c0950a5e091c0bc817d02ea0a5414b87471afa0e44178901d1af1006600285a3004e08fc11c80ab048e14bc46f81f719e2338c3a3852519ce05e4631400d89ba00142d18bdb01a635041af805300b2305400682391a6a149469c8c6f04a605e414b8747007a34f2006c00509ba2f6c6a08059182a034c0298cdf0ac6158400d802f00be03241c88019005234f40558d4522b21fc432d8d1d2166003200cc00517b600ec6a0835f00aa034c26e801906d234f417986a70cb6198c2fe85d1063a06dc0374019800a2f6c6a0835f00aa158c26e8371015635148ac82f70cb600646bf86710a3a0df202cc00501a6014c66f835f0ac615842d1808b047e006c017805f072208840984053800a158c2b08027037a06740e48d3d006a305410881ac807b02ac6a2402780ba06f200cc03b06aa137400c86130b8d00661aa8070802b23fc18a88f6800b00142b185610a0a15142a084eb000a158c2b08509002a006406f80cd0c5a09cc32b82ad014d006600c800500aa009c2b08565007a0d9c22b8d82807b0014011c35f00a90066002856100aa009c2b28beb06ba115c5f940058032009c2b185610aca00f40028023055a0bac65e82c3097e03cc02c805300b6017c295405b855a0d541c880c706de0da406b8d5717be1b546a94053804600f4156800505d612fc02c8ce305a632f41aa80270b4a168c029805b00be031c06280fb06de0da425381250752358c1da873280b7008c01e82ad197a0014639816d097e0a3c1aa80270b4a158c2a285a30a8e01b40538015049a13740f28d57127221d420c8d5f1ac60da41da849707520c140f5847080a70074029805b00ea07a460c8d5317be13746ab80cb0e81016602c81bc804700140f684f50046158403340238046095400281d3004e15943b681070b1a1b5c89181f90da2443401e8563004207b427a806313362e3c5b5828b0291018e0118255000a074c013876d0b46041c2c686d7224607e40fe803b00ca00f480a805f0ac600840f684f503ce063c1aa85a501a630e42e490c10bf2018c1b483b301ba09dc10880f103820b8415f851d111d018e0d1813f1add008e00281ed09ea00f401385610aca237c2b980230ac60084486851d1211008e2b280270ac615842d188ff1182242c480891502ee0f1c15e8e95114e23dc050824a800b023c067803d06aa158c12680150392008c1568004804700f4067808f0ac6093400a81c906aa008c002cbdf000e355c67181f30009008e01380cf0ac2063401e808f0b4a158c12681030aca1f5c2188015039209c41aa85a305ce046c05280210b1a017c36886d907224434889864d00fa03240318023065e19ea03ec52d179e33646578ce701a601f2052c5630392158401780a519b2339c1498c628207158c12680150392009c06381a1018a1eb2047c0cf007a009c2b1836f049a00540e480c70206158c01e80cf049a00540e4836f004e158408b808f013e0324062802f02e23342081c5630aca029c6af802116c1031e1568d5f018a338a04acbe30e82359a047c03d05ce292c1b78117011e32146688d151ade315c14980d7049e0302047c0270ac215942a381cf0ee10106275824c807b023c1aa85a50ac615942d181130d2e09e400d892b018e092c01e8103037a025410a8040807b15842b185010b46006c495824b03ca084434b80270aca06c4062823d007a049c3eb81bb02de30620ddc28f20ea046c6248cc117c60a6c63b416f97be10846a941279ade14946af403d804e08440d88561058600f40938846827f33440b78284824b16942b085650b460e4409241278b4a15842b285a3027e173c092c3b30fae30a40988bf2807b169401e81668227005400d4103995e338c5e78c09053e19cc6318ce7218205b4142408f811e00542b085630a02033e2a2854109d5023e04782730a82152451182aa818b)) (q (ReplayFast.packedGroup 6 0x2540458a80812b12b404581df034a023a045c095013e0254052808b0306020436886a3014d027e04f80a58c42023a04ac1830116025404086d10d4602940548223223902a604580950306020436886a3098a0be4698851d0c69029e69887bc814b022c04a818301021b4435188df037234c42a8409f8116050404a408b811e022c373404d890202840b2851900ca42fc026408b811e02540c180810da20284079829d0362022c0334095811e146404a8bf5012f26644cd851d133d02560c180810da21a8c0ea81b10d62266404784b11c7a0c1c2fd8762811f023c07d801b0042020436886a30ec234c2049c48100c9023e0478948812311bc006408f8036008404086d1057a1a8c04981d480fb02fc0064075851e1a9454840418b16025c10a4025861e015200ac59d0b42003403e8015004a417417682ef218e43f466e864b02c2045c24d401580fa022c05080150aea01d425385e4802b01f404580a10b3e154c38383990b4200540b0811705d60b0c0c38119216203cc2a5855502e635842158abd153a09242b9813901c1005603e808b014209b42a9859f0aaa43e40478707030e36141cc8041055a33944c380151aa9010685f85530a96079c020408fa1f216742a5855500ea047c2f282ad056605cc0a1842905f9022e2d0859f0f6642fc0b1407d8b4201f42d0859d028a0b7c82e82ed218e405423380a10456192c045857507a617642f090c521e632fc509408b8b420bb482e82ef022e327203ec22f01f2058a03ac59d20720d4a00ac1b100be2af43e581b9002901ce288806480e316e41b88054800b00141fe406f800a1bda036c005204101ae0028fba80d300143794067800a206202cc0050e31015e002872c808f00142af403f90ce148c42f4017802e0cac7cb8017089e055473485551222146440d40178dc2209c006902f008e00fc00b4047a05e0ae200bd02f002e087201fc03f0ee5005e1958fbf0cf611441958fbf00ae11f420383d9040a2cd428c801707520dc41ba81170186089402387cd05b1011e12682d8802f0cac228847d0a320ec407f8f43080d004e0238017009e17c4009807700b2345c3b140598b16061415a40578672015a00bc047002e135c02c4065800a16a2031c05520fe0afc1df87ea80b3015402c84490b710166017805500b2125c25983bf0461016602a83ad04b20d42009c017008e004c347806a8027016423f8047002e0414595816117ba0544009405980b2005a02dc0f31bc1011e00b8045008e0166074802f0315011e02a83bf005e1e6a01ec479001900be00b802f0b1603b433d402f822a005e0c18b73005e005c0108b32805f3bf436e401780422652006c219001a00f4007c3b900a9003600b8a85001e0034017803d056644840c880470512055c4dd405386ca015200bc03d001e13e40aa800d005e0acc3e684f303da072400b83d100a6064449681190b69014e10b89cc805f0034007803d0432012c02981ef150a003c01e8053098a01541dd802e80a700f402a805900a6003c006821900961374281892d0772273202cc00f001a00f410c804b00a61374281892d155a2a1402c8a950b22085a02cc00f0432014c01e8055025e19245504053801e35642798aae80970abc0aa81930096403c175403d956e00f4007818709fe13dc583851f160901461df8054801f00f40078a5e807b0adc4c9400f956e003c28f8ab3156a00f401081a500a5003e02d8051156a00f401080810da21a8c006805900be06c46988ba5173e2d54007812d16d1016602c8ab5007a008404086d10d621a8c55b8569001a0c2c558405b80b2014455a803d004206944fb4059956a00f4029c0530041014602888d680a7020436886a307a234c47b981d480a3014455a803d0042020436886a304462ac201ecaad007a086a028c67f156d00f655b803d001a03a4028851d16a901461de803d96222aca01dc3bb00a900d61898054805f2ab427c8ab2803313c402a400d90b60afc4c94005803210c400680050ac615142a085610b46151c01781170a66140421584eb018a018404f401980321f4400285a30a660d5401a80051a92091c642800d0ac615142a085610b460db46c18d7b0a5e03644cd850111be1374275829700c205e467a8127036a06e411c8972806b00bc08e800c805f00bc006836f178100be6ab8055005e0d5c6a9402f801a16942b185650b46014419f834505f61c1c1d7402986c20152013c36300a900360068019800a168c299400d801a00142b185610c66137401a802700322f6c68e8cff01a600bc3984019804e00d4319800d003200ec014402fa0be171c01780728077034c0e680550b4600142b181c914ae063c00e823b03ae367426e80730b8e417c3d3803c805300d42d180050ac600640e48a57031e08ec2b080270c6613740068bd30f4e1874284866306aa00a2013c0350c66137400685630ac2009c01d805317ae142402c8beb01b21a9c8508241178605b45e5405997ce0da43df8bf280a7168c00285630392295c00e823b03ae36742b080d303ea142401ec35509ba00f468487850b8e41343538d0c807b158c2b280ab037e343468880a122b2042c331803d187500ee01a85a3000a158c00680270392295c00e823b03ae367431984dd0ac215945ed80d30a120d5401d8d3d1a8202ac0df8d450142) (ReplayFast.packedGroup 6 0x55450a8053023233f201fc011224213e406480cf067e055416e80530e0e046400140098022061c0088009007e13e483f403f801202d483f80c9001200fc00789c8807f0044279803f0196055421880a50012032c80d8011056600240aa84311f9a1a0c30c8d71001e1f3449140b5802200fc06480090196055421888b3116e22d445d8fcd0d06186404884f30c2222f2048c05111bd00fe00480c9045204f2004c009007b033c02840098022033c0048015007a012c4968b18807b0044004809d2242033c240801f125a266a00fc011056605542cf801f201e031200ac01500cd002600881870012024406389948013014433d809100123bf44fe4009802202d433d80cb02aa10c427c800913d621145018a070a6e15dc245803d007e1a24332910d22261a6c0a38c68816b004404880c913b613e402889de814b279c4fd8a010ae202d2048c011019e034c01a81550862024433d85371332413c040409180220acc06780d3006a032c01e81c7012202947c240918022034c0aa8431019e00d401e913d0cfa1a443418619019a032c0e382b309e6131406486c707360e942168587090e450409580911e72065c3ad40d3819a004406482b30f9a2092067c18700210336008818700a2004406480cb02aa10c44f589df078e00d44da8998816b122c05a40cb8c920042064c2270021031600886c1218e1e4c06280810dc6126a063c4ef002103160bf8d808027097400940c389ee0042022c47f008902fe00881550b8a1a1c3f280a31f1102f62178cb51e8a116c76d40a5890e12244f740458402004201fc0a50839004600880450a3a00fa05dc257015636e2048c55900463e2c770845b1f0d011e7f5804707aa15fc223842a811b023404840b5814a1d22056c08b00c9021e0108087081101561ab805481570d7402a40a986b60152053c36700a902961a58054814710e402a409f887a015204ac459200900361c2800c811b0f8c006408b88f60032043c477001902062ce800c80f715e47f1404188fa0a82008c011008101e6188805480db3c242cc8f1a80b32044090404989fe00460088efd0091015e02b84f30091015e77e84f30021005e5888513002e0392008c011151d0126008894c808f004415c404580222b4a020c011159d00fe0088aca805f0184094402187ae003200cc0d50179005e38385f10351004e12d8a2480230064010801700261cbc0084017803201040108019002e162c186800d0026008400c8017038a0204368847f222600fc232808b038603a401783cf0602121c0ee817b06e61a3c08081ab08c60fea01fc00d0026006404086d1222604ac8a0802f8e5e2a9c555851d1549005e00b801900420a4400b8021005e0234022402f80320084046816a802f188c00680170026020436c864d051e006403682df0e5e041c8888c5502b2094c0244017807e2182009c01900da00842c580130662005c02281b1005e015c588808700f2162407a86d10c7607fc00a847f02121b6c24a84df0926011a02bc0210032004c57e80210032004c27d8058805f008400c84f100250066010802f0032008401784f1004201b402b8b11014601541dc8a8c80af015c017802100330efc00c4057804200bc2768b18805f015c010807b005e30b203dc057004200bc03d408f811e252203dc07b1581023e291894e80f7146c2918ad080f3266c4a8899880b3320c415851d0411015e02b862300f6015c3cd851d2239015e03d806d0042015c03c808b001a051416f80e9011e016203cc02109e2015400683bf028a01ec03682df00b32b4403c8a9a80af01ec010809509760044278805902f611ec05d80210b161454074833b07f22ca402b4095811603a40478ac915a2148c561408f811e0ef4548408f8a3e42aa045cc831632147c593407b80da0084588810d0cf501e621f80810da2444c886828f1fce4444302900680db01b4101802080db008400d8b790ec603a464380e9056e324202fc0b90551015e269858b0a0e349c804805700210106020808d0041010623b859d00421fa4010858b00820c3435a833103150106010816b008900860208021058101260c482cb22ee097a020c0211572008402480410a3a2aea024c021157d010602f8049034a0102024c51300420124136806d001a0bb455f82c32221017e010891c808300845b9402f89f600ba010c18301021b44351808b004201ec2e740218306020436886a30082023c23f805f0042075414e80f300f208d40b340218362027c461818301021b443518021008241c471e906500a9017e02f85550eea010203cc05f00820f5423f818301021b4488986a307ae00341e281d5053a0adc079809f14ba121c0ee405f8306022c05285cf0082041404a8041011602942e7805f01021b443518753060e38f403c8998814b017c04086d10d4601040d884cf060e3d2c3b1409581021b4435184cf060e0104698805f03aa0a744e287bc80bf020436886a30082022c02f81b1099e0c1c04a875303aa03cc14e409581021b44351808b00be01ee0d883348043029c05280208083060c04584c501021b44351910d012a01ec05481a702be056c1458041132102a603d80a78116053203dc09501021b4488686a3014a069c18a826502b614d4145807a814b022c02f808b01021b4435181b106f1027e045805e812b))) (q (q (ReplayFast.packedGroup 6 0x1e000805711be1c1c0188119002a00dc0038236802b00141478e711d463bac071816d048e09fa003c005020e455c16882a6800700141478eb91d0a39145de8f06800300c405680010006014c01880ad00f20cfc0a3817a800700c4056800100a6001401880ad000203cc1058079020e047c0498014800300140838001054a155c09f4001800200c4056870702320f040064001806202b40bd8113006202b40168707000a060448d8077003a00cc0f480070216046403c828f0a5a04a40b4800302fe065c000803d0422138406b82510182065201ec06d0196409c0578812806700c4056814709b6078c13b8515041e0102016c031015a0014016803300ee018408982a2806700cc01880ad007900b602e804f005900ce002803103ae041c68d802f015a01e401f402d806202b4029402980a2003c07a401f811601ba005c1e100aa00a2002c08d005a007c002800d006201e402b80510086031c019800b01b200dc79682b704c1010e02b817a8017013400586ef05f609a2019c9d5039100b60618004803f00c400f80790011007e002802d011a030c018801f01f6015c21880c700a203b401a81b9006500e6033801a805b001402b80e5006202b40284005806202b4002802d028e00c401c8079067d00e601c8052805b010c0f68006800b00140068481007200b2002c091001a00e40f6820b00ce001c0788031086203640738e7d024a048428184d703b200140a28f7101523dba01cc03100f2003405681190096051c38383c1067e003c078803880971c1c0f680070782010e007805111be2d740ec8a348083003c0578040807301d401c404180a2257a000ce870002010c74240399ef601547be40378ce207c2018c10d01a500b6105807280533dec7b782e51e0d009600c814d090e04f200cc019014e02ac6f440238096267a00ccdeb00463e4a008c03100e2037c06d8011028e02ec80b8039022e006403880b90072045c05d901701b602dc0168047010e424c24f86e500b204ac2e24011817602dc075803700e2036c06f80310072045c00880c7003304dc014811b004a027c7468f751e2e39440a78018805300a47c980551f21004601c8109006e0042014c02901563e3a008c0b9016e03ac04d849f0b8a046c0a4809f1f3a129c008403980e2036c02f80b9016e00e40698101093e025201bc02d016e00dc02080470172127c09d807c808300dc0828086806f0194082807101b600dc0208062812b044c09f80be80cb01c4022840f006e135406d806480b304d40558708806f02e40388045016e011c6d0803101b6007407b86c3012a14641ce80370612059c10981c90162016409140b183921d6c05e403780e2045c01b406580be019204ac071008a02dc016809501b6037c05881630cf503de0388045080e103c2a7811701a502ee083815080e302dc05c80bb02a601c402380f7202501d603a8139146d054e05b8153017202ee24f814d094e02ea0a9c047119a01c20a8c09901a502ee05d80a7004600420a6c14d1bf202ac6fd414d814e008c7ce406989ae01a200ac7d9002a09a2079c5110a2a140a012c11b006a049a009c009006a00940794005800a004a036c0051d2100460368010817702ec008414b800a2ea202cc00500b1017e002805e80eb001403a4149800a1f9207bc00501ed051e27c8010828b054c0084143800a44fa099c005026505060028348827f0e0c008413d800a1a1a09cc0050d4904c60028b66825f00145b9412d800a2de200dc005003504ae00286308253001416c4127800a09ba092c005043d048600281d0823b0014090411b800a189a08ac0050d2d044e0028a2282230014510410f98b60042086c4050021042e0028ff88213165c00841078b020042081c57f002104062be801081ff113c00840fd800a296207dc00514b903e60028aec81eb001457740f3800a2baa078c00505ad03b60028b0881d7001416a40e5800a26c2070c00511d503760028b0a81b3001413a40d58b320042069c59b0021033e0028850819b001450440c9800a2982062c00514cd02b622a8010814b0414006409d89fa004204cc2b1002102360028ffa80f3114c008404b800a27d44c4403f8d8e014a01ec4d700a500e66778010803f11340084017800a0c92006c0050ec50026692800580220acc00280090652004400b84f90019005e0088017030e007c002824d007200fc41480088073007c12687cd0391005e0088187003e001400480c905be06e4126803d0a5a012c0e48d9d0d8e005c1368ccf1d0a377c8088f6f0072090c003404b802200240dc8187007a3ccc79a80231b8624dc177403d8022061c0aa830700f200d401e804b02321c1c7758e711c621eac751404b804e370a01fc01f02b900f6008801f049a061c0e4801700a5007e00f801109ee00140fd4033a0923f3200fc01109e600143cd401589a203aa006c005007a1e6a002c01f019e05ec008818700220bbc00a9027013a1924240801f1fae09dc58b8cf30efa2e1404c80fd000a02540e4803f0a06127c0d78033001a023201fc01505de0a0c00fc011019e00fc240892d0096448404e801e807f0044177853109f205542ca80c9019e0cfc279803f00960c8c05680a5018a0a1c04a80b500a5032e78384a71f0903166368052816b1c1c5b240a580220bbc1389121019e) (ReplayFast.packedGroup 4 0x3fc2e2401180f200440788047002a071c2e2401581e2021c00080188023004405280868023011c09e8015008a071c243801d004a246c05980110365009602381c701e2009200ec047027a028c6c5810d00020ffc034814100d6123200ac04501e2011c203840f004200040e385c5027a028c2438dfb004e3e6a009c057000a04ca005c97f000f0adc06640058a46001400184dd22720442002c0050a462662002c2b7000e0014328808c800b001400384c50a3e0f140098009008e011407d8407079e0c1c04087ff001604b4037811c8027001c291851f078e03ec0868005095e066435080c50026132c0704013808e012401a800880171a8435587890c82016c04340078a3e0adc09781470189000608b8000800b03540004003813200060008031015a000c0638079000a001c3ec861700a5001e001811e800b00c4056800300a600c40568003000201e4063820b00720cfa001c00100ae00c400380c3018e01e408c8707022a02d41e080850a1a001400a81430016004c87f82110005005611b8040800f00c40568001018e00c408c8079000e0214015808301120d1c09b839307561c02003c00100ae001408a81fb000d001600281070062075c01740078e0e03bc000805711be00c408c8007000a0a3c7968e7f1dfe38fc75986711779)) (q (ReplayFast.packedGroup 3 0x1c06180dc800f0124002c0030052003c02b80f88007001c0028003019100160038005001a051c074809d0051001e15b8012800b023c15e80128007002c0048013000a000c003400580260014056808d095e19441e3801109961a8415b80fb02060662008c651078e0f2c1e681d9037215e413e84af06320fb46f08425053a18e430f864503f201ec20982990502034484c817900fe066a002c01309ba13142818005002e19441e48c8100220fba009c0970026267a008c081003d002e001800b008e071c008400b80160046010810f0019002e00880c3013a03c40238015027a049c09283cf00460504328800a802b) (q (ReplayFast.packedGroup 1 0x4bc0048003000200d4061814a8003001400d800700ce028437384a100021772003c013057e033a002c0fd000a00ec0018013018604c2002c003000a) (ReplayFast.packedGroup 0 0x406380030265000600982b70016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31612 : (runProg 6 (evenMask 217) (s31612,get4 s31612 0) p31612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h3 h28 h29 h30 h40 h48 h55 h64 h75 h76 h80 h84 h87 h90 h93 h99 h104 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u55 (R u40 (R u7 Z1987 7) 40) 55)
  have u112 := (R u48 Z2454 48)
  have u52 := (R u116 Z2666 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s31612 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4707 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1027,(R (R Z5407 u90 90) u127 127),Z1027,Z1027⟩,⟨Z2173,(R Z6036 u75 75),Z2173,Z2173⟩,⟨Z3445,(R Z6886 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4999,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1250 57),(R (R Z5532 u29 29) u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2394 126),(R (R Z6208 u75 75) u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3710,Z7120,Z3710,Z3710⟩⟩,⟨⟨Z473,(R Z5163 u84 84),Z473,Z473⟩,⟨(R u65 Z1703 65),Z5622,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6408,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z4080,(R Z7436 u80 80),Z4080,Z4080⟩⟩,⟨⟨(R u71 Z746 71),(R Z5315 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1897 u39 39),Z5791,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u121 Z3048 121),(R Z6632 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4376 u29 29) u93 93),(R Z7742 u28 28),(R (R Z4376 u29 29) u93 93),(R (R Z4376 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4925,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 Z1093 30),Z5438,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2213,(R Z6074 u99 99),Z2213,Z2213⟩,⟨Z3512,(R Z6925 u99 99),Z3512,Z3512⟩⟩,⟨⟨Z293,(R Z5067 u84 84),Z293,Z293⟩,⟨Z1378,(R (R Z5551 u29 29) u93 93),Z1378,Z1378⟩,⟨(R Z2453 u127 127),Z6262,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3775,(R Z7202 u75 75),Z3775,Z3775⟩⟩,⟨⟨(R (R u76 (R Z594 u75 75) 76) u80 80),(R Z5196 u90 90),(R (R u76 (R Z594 u75 75) 76) u80 80),(R (R u76 (R Z594 u75 75) 76) u80 80)⟩,⟨Z1740,Z5669,Z1740,Z1740⟩,⟨(R u55 Z2832 55),(R Z6454 u28 28),(R u55 Z2832 55),(R u55 Z2832 55)⟩,⟨(R Z4171 u84 84),(R Z7476 u80 80),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5340 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1959,Z5829,Z1959,Z1959⟩,⟨(R u126 Z3198 126),(R Z6756 u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R (R Z4408 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4947 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),Z5479,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u48 Z2259 48),Z6124,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3570,Z6984,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5086 u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2547 121),(R Z6314 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3824,(R (R Z7258 u75 75) u99 99),Z3824,Z3824⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5226 u29 29) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1760,Z5705,Z1760,Z1760⟩,⟨(R u121 Z2949 121),(R Z6506 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4262 u90 90),(R Z7548 u99 99),(R Z4262 u90 90),(R Z4262 u90 90)⟩⟩,⟨⟨Z889,(R Z5358 u90 90),Z889,Z889⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5960,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z3327,Z6793,Z3327,Z3327⟩,Z4470⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4975 u29 29) u93 93) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1200,(R (R Z5515 u29 29) u93 93),Z1200,Z1200⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6176 u75 75) u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3649,(R Z7058 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z387,(R (R (R (R Z5114 u29 29) u84 84) u93 93) u127 127),Z387,Z387⟩,⟨(R u30 Z1608 30),(R Z5594 u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u55 Z2630 55),Z6360,(R u55 Z2630 55),(R u55 Z2630 55)⟩,⟨Z3875,(R (R Z7355 u28 28) u99 99),Z3875,Z3875⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5267 u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u40 Z1829 40),Z5755,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6556 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4310 u90 90) u127 127),(R Z7615 u99 99),(R (R Z4310 u90 90) u127 127),(R (R Z4310 u90 90) u127 127)⟩⟩,⟨⟨(R Z942 u3 3),(R Z5380 u90 90),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u121 Z2125 121),(R Z5992 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3385,(R (R Z6841 u28 28) u99 99),Z3385,Z3385⟩,(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4730 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1049 u29 29),(R (R Z5418 u29 29) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2185,Z6046,Z2185,Z2185⟩,⟨Z3470,Z6890,Z3470,Z3470⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5010,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5537 u29 29) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u48 Z2404 48),(R Z6224 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3718,(R Z7138 u99 99),Z3718,Z3718⟩⟩,⟨⟨Z484,(R (R Z5179 u84 84) u117 117),Z484,Z484⟩,⟨Z1713,Z5640,Z1713,Z1713⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6418,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,⟨(R (R Z4126 u84 84) u90 90),(R (R (R Z7446 u28 28) u80 80) u99 99),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨(R u48 Z773 48),(R (R (R Z5327 u29 29) u90 90) u93 93),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R Z1920 u117 117),(R Z5795 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z3069 u127 127),Z6664,(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨(R (R Z4386 u29 29) u93 93),(R (R Z7750 u28 28) u99 99),(R (R Z4386 u29 29) u93 93),(R (R Z4386 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4931,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1106,Z5449,Z1106,Z1106⟩,⟨(R Z2238 u75 75),Z6086,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3522,(R (R Z6936 u28 28) u80 80),Z3522,Z3522⟩⟩,⟨⟨Z298,(R (R Z5072 u84 84) u127 127),Z298,Z298⟩,⟨(R Z1392 u75 75),(R (R Z5557 u29 29) u93 93),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u48 (R u40 Z2472 40) 48),Z6278,(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨Z3782,(R (R Z7217 u28 28) u75 75),Z3782,Z3782⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5200 u90 90),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1746,Z5678,Z1746,Z1746⟩,⟨(R u55 (R Z2849 u39 39) 55),(R Z6466 u99 99),(R u55 (R Z2849 u39 39) 55),(R u55 (R Z2849 u39 39) 55)⟩,⟨(R (R Z4199 u29 29) u93 93),Z7497,(R (R Z4199 u29 29) u93 93),(R (R Z4199 u29 29) u93 93)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5344 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1971 u104 104),(R Z5837 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6769 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R Z4415 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4951 u90 90) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),(R Z5484 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2272 76),Z6134,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3610,(R Z6995 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z335 7),(R Z5094 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1572,(R (R (R Z5581 u29 29) u93 93) u117 117),Z1572,Z1572⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6322 u80 80) u99 99),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3835,(R Z7268 u75 75),Z3835,Z3835⟩⟩,⟨⟨Z654,(R (R (R Z5231 u29 29) u93 93) u117 117),Z654,Z654⟩,⟨Z1764,Z5714,Z1764,Z1764⟩,⟨(R u121 Z2953 121),Z6518,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4274 u90 90),(R Z7578 u28 28),(R Z4274 u90 90),(R Z4274 u90 90)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5363 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),Z5968,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,Z6802,Z3352,Z3352⟩,Z4490⟩⟩,⟨⟨⟨Z160,Z4979,Z160,Z160⟩,⟨Z1207,(R (R Z5519 u29 29) u93 93),Z1207,Z1207⟩,⟨Z2332,(R Z6184 u75 75),Z2332,Z2332⟩,⟨Z3665,(R (R Z7072 u28 28) u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z418 65),(R Z5121 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5599,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u116 Z2648 116),Z6368,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3883,(R Z7400 u80 80),Z3883,Z3883⟩⟩,⟨⟨Z705,Z5279,Z705,Z705⟩,⟨(R u116 Z1858 116),(R Z5764 u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z3019 57),(R Z6574 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4322,Z7639,Z4322,Z4322⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5385 u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2136,Z6000,Z2136,Z2136⟩,⟨Z3412,(R Z6849 u99 99),Z3412,Z3412⟩,Z4590⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4908 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R (R Z5422 u29 29) u93 93),Z1076,Z1076⟩,⟨Z2189,Z6054,Z2189,Z2189⟩,⟨Z3489,(R Z6894 u99 99),Z3489,Z3489⟩⟩,⟨⟨Z270,(R Z5051 u117 117),Z270,Z270⟩,⟨Z1355,(R (R (R Z5541 u29 29) u93 93) u127 127),Z1355,Z1355⟩,⟨Z2413,Z6240,Z2413,Z2413⟩,⟨Z3733,(R Z7152 u99 99),Z3733,Z3733⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5184 u84 84),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1724,(R Z5648 u117 117),Z1724,Z1724⟩,⟨(R u126 Z2812 126),Z6426,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4142 u84 84),(R Z7457 u80 80),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5331 u29 29) u90 90) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,Z5805,Z1924,Z1924⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6716 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R (R Z4392 u29 29) u93 93),Z7772,(R (R Z4392 u29 29) u93 93),(R (R Z4392 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4938 u29 29) u90 90) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,Z5459,Z1115,Z1115⟩,⟨Z2242,Z6108,Z2242,Z2242⟩,⟨Z3545,(R Z6949 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u39 39),(R (R Z5076 u84 84) u90 90),(R (R u7 (R Z317 u3 3) 7) u39 39),(R (R u7 (R Z317 u3 3) 7) u39 39)⟩,⟨(R u76 Z1430 76),(R (R (R Z5562 u29 29) u93 93) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2512 57),(R Z6296 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3803,(R Z7227 u75 75),Z3803,Z3803⟩⟩,⟨⟨Z621,(R Z5206 u90 90),Z621,Z621⟩,⟨Z1752,Z5684,Z1752,Z1752⟩,⟨(R u116 Z2917 116),Z6480,(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨Z4214,Z7518,Z4214,Z4214⟩⟩,⟨⟨Z864,(R Z5349 u90 90),Z864,Z864⟩,⟨Z1975,Z5866,Z1975,Z1975⟩,⟨Z3318,(R Z6780 u80 80),Z3318,Z3318⟩,(R (R (R Z4420 u29 29) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4966 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u55 (R u7 Z1148 7) 55),Z5500,(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R u76 Z2283 76),(R Z6144 u99 99),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3632,Z7012,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1579 u29 29),(R (R (R Z5585 u29 29) u93 93) u127 127),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u116 Z2589 116),(R Z6334 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3859,(R Z7293 u80 80),Z3859,Z3859⟩⟩,⟨⟨(R u30 Z664 30),Z5235,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1790 u3 3) u39 39),Z5723,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u121 Z2957 121),(R Z6536 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4283 u90 90),(R Z7589 u28 28),(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5368 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2099 57),Z5976,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3359,(R Z6811 u99 99),Z3359,Z3359⟩,(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),Z4985,(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨Z1228,(R (R Z5523 u29 29) u93 93),Z1228,Z1228⟩,⟨Z2344,(R Z6192 u75 75),Z2344,Z2344⟩,⟨Z3672,(R Z7085 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R Z436 u75 75),(R Z5140 u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1659,Z5606,Z1659,Z1659⟩,⟨(R u116 Z2695 116),Z6378,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3931,(R Z7412 u80 80),Z3931,Z3931⟩⟩,⟨⟨(R u7 Z714 7),(R Z5299 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5780,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u57 Z3029 57),Z6588,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4350,(R (R Z7690 u28 28) u99 99),Z4350,Z4350⟩⟩,⟨⟨Z971,(R Z5391 u90 90),Z971,Z971⟩,⟨(R (R Z2157 u46 46) u58 58),Z6008,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3422,Z6859,Z3422,Z3422⟩,Z4610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4920 u84 84) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,(R (R (R Z5427 u29 29) u93 93) u117 117),Z1082,Z1082⟩,⟨Z2207,(R Z6062 u28 28),Z2207,Z2207⟩,⟨Z3503,(R (R Z6902 u75 75) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z288,(R Z5060 u84 84),Z288,Z288⟩,⟨(R Z1365 u28 28),(R (R (R Z5547 u29 29) u93 93) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2449 u112 112),Z6252,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3756,(R (R (R Z7192 u28 28) u75 75) u80 80),Z3756,Z3756⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5191 u84 84) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1732,Z5658,Z1732,Z1732⟩,⟨(R u126 Z2818 126),Z6438,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4151 u84 84),(R Z7465 u80 80),(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5815 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 Z3117 116),(R Z6741 u99 99),(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R (R Z4403 u29 29) u93 93),(R Z7800 u99 99),(R (R Z4403 u29 29) u93 93),(R (R Z4403 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4942 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1124 u94 94),(R Z5469 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u48 Z2247 48),Z6116,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3563,(R Z6964 u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5080 u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2525 57),(R Z6304 u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3818,(R (R Z7249 u28 28) u75 75),Z3818,Z3818⟩⟩,⟨⟨Z632,(R (R Z5222 u29 29) u93 93),Z632,Z632⟩,⟨Z1756,Z5699,Z1756,Z1756⟩,⟨(R u57 Z2945 57),Z6498,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4254 u90 90),(R Z7528 u28 28),(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩,⟨⟨Z879,(R Z5353 u90 90),Z879,Z879⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5872 u127 127),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z3322,(R (R Z6786 u80 80) u99 99),Z3322,Z3322⟩,Z4440⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4970 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1191,(R (R Z5510 u29 29) u93 93),Z1191,Z1191⟩,⟨Z2295,Z6156,Z2295,Z2295⟩,⟨Z3642,(R Z7042 u75 75),Z3642,Z3642⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5589,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2605,Z6350,Z2605,Z2605⟩,⟨Z3863,(R Z7303 u80 80),Z3863,Z3863⟩⟩,⟨⟨Z685,Z5249,Z685,Z685⟩,⟨Z1820,(R Z5731 u127 127),Z1820,Z1820⟩,⟨(R u121 Z2961 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4299 u90 90) u117 117),(R Z7594 u28 28),(R (R Z4299 u90 90) u117 117),(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨Z926,(R Z5373 u90 90),Z926,Z926⟩,⟨(R u121 Z2117 121),Z5984,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,(R Z6832 u99 99),Z3376,Z3376⟩,Z4554⟩⟩,⟨⟨⟨Z194,Z4989,Z194,Z194⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R (R Z5528 u29 29) u93 93) u117 117),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u126 Z2382 126),(R Z6200 u75 75),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3691,Z7104,Z3691,Z3691⟩⟩,⟨⟨(R Z461 u12 12),(R Z5148 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u1 Z1675 1),(R Z5613 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2703 116),Z6392,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨(R (R Z4066 u29 29) u93 93),(R Z7420 u80 80),(R (R Z4066 u29 29) u93 93),(R (R Z4066 u29 29) u93 93)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5303 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1879,Z5786,Z1879,Z1879⟩,⟨(R u57 Z3033 57),Z6606,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4370 u29 29) u93 93),Z7727,(R (R Z4370 u29 29) u93 93),(R (R Z4370 u29 29) u93 93)⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5396 u90 90) u127 127),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2164,Z6020,Z2164,Z2164⟩,⟨Z3428,(R Z6866 u99 99),Z3428,Z3428⟩,Z4674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4710 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1044 u29 29),(R Z5409 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2177,Z6040,Z2177,Z2177⟩,⟨Z3446,Z6887,Z3446,Z3446⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5007,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1251 57),(R (R Z5533 u29 29) u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2396 u112 112),(R Z6212 u75 75),(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3712,(R Z7121 u99 99),Z3712,Z3712⟩⟩,⟨⟨(R u76 Z477 76),(R Z5166 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u65 Z1704 65),Z5626,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R Z2715 u84 84) 116),(R Z6410 u28 28),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,⟨Z4086,(R (R Z7437 u80 80) u99 99),Z4086,Z4086⟩⟩,⟨⟨(R u71 Z751 71),(R Z5316 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1899,(R Z5792 u117 117),Z1899,Z1899⟩,⟨(R u121 Z3058 121),(R Z6638 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R (R Z4380 u29 29) u93 93),(R Z7744 u28 28),(R (R Z4380 u29 29) u93 93),(R (R Z4380 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4926,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1099 u54 54),(R Z5439 u117 117),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2216,(R Z6076 u99 99),Z2216,Z2216⟩,⟨Z3517,Z6928,Z3517,Z3517⟩⟩,⟨⟨Z294,(R (R Z5069 u84 84) u117 117),Z294,Z294⟩,⟨(R Z1388 u75 75),(R (R Z5554 u29 29) u93 93),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u48 (R u40 Z2459 40) 48),Z6264,(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,⟨Z3776,(R (R Z7205 u28 28) u75 75),Z3776,Z3776⟩⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u80 80),(R Z5197 u90 90),(R (R u76 (R Z595 u75 75) 76) u80 80),(R (R u76 (R Z595 u75 75) 76) u80 80)⟩,⟨Z1741,Z5670,Z1741,Z1741⟩,⟨(R u55 Z2836 55),(R Z6456 u28 28),(R u55 Z2836 55),(R u55 Z2836 55)⟩,⟨(R Z4178 u84 84),(R Z7483 u80 80),(R Z4178 u84 84),(R Z4178 u84 84)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5341 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1960,(R Z5831 u127 127),Z1960,Z1960⟩,⟨(R u126 Z3204 126),(R (R Z6757 u75 75) u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4411 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4948 u90 90) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R Z5480 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2266 u12 12),Z6126,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3572,Z6988,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1553,(R (R Z5578 u29 29) u93 93),Z1553,Z1553⟩,⟨(R u121 Z2548 121),(R Z6316 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3825,(R Z7261 u75 75),Z3825,Z3825⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5227 u29 29) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1761,(R Z5706 u127 127),Z1761,Z1761⟩,⟨(R u121 Z2950 121),(R Z6508 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4266 u90 90),(R Z7549 u99 99),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩,⟨⟨Z897,(R Z5360 u90 90),Z897,Z897⟩,⟨(R u40 (R Z2053 u39 39) 40),(R Z5962 u75 75),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨Z3328,(R Z6796 u28 28),Z3328,Z3328⟩,Z4474⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4976 u29 29) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1203,(R (R Z5516 u29 29) u93 93),Z1203,Z1203⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6178 u75 75),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3651,(R Z7061 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z389 1),(R Z5115 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1609 30),Z5595,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u55 Z2632 55),(R Z6362 u28 28),(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3880,(R Z7380 u99 99),Z3880,Z3880⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5271,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u40 Z1831 40),Z5758,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6558 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4311 u90 90) u127 127),Z7627,(R (R Z4311 u90 90) u127 127),(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨(R Z943 u3 3),(R (R Z5381 u90 90) u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u121 Z2126 121),Z5994,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3386,(R Z6842 u28 28),Z3386,Z3386⟩,Z4578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4904 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5419 u29 29) u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2186,Z6048,Z2186,Z2186⟩,⟨Z3471,(R Z6891 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z247,Z5023,Z247,Z247⟩,⟨(R u30 Z1305 30),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u48 Z2407 48),(R Z6234 u80 80),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3719,(R Z7145 u99 99),Z3719,Z3719⟩⟩,⟨⟨(R Z491 u90 90),(R Z5181 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1718,Z5644,Z1718,Z1718⟩,⟨(R u55 Z2735 55),Z6420,(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨(R (R Z4127 u84 84) u90 90),(R (R Z7450 u28 28) u80 80),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨(R u48 Z774 48),(R (R (R Z5328 u29 29) u90 90) u93 93),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R Z1921 u117 117),Z5802,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3071,Z6692,Z3071,Z3071⟩,⟨(R (R Z4387 u29 29) u93 93),(R (R Z7751 u28 28) u99 99),(R (R Z4387 u29 29) u93 93),(R (R Z4387 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4933 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,(R Z5450 u117 117),Z1108,Z1108⟩,⟨(R (R Z2239 u75 75) u99 99),Z6090,(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨Z3524,(R (R Z6939 u80 80) u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5073 u84 84) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1393 u75 75),(R (R (R Z5558 u29 29) u93 93) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6280,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3783,(R (R Z7220 u75 75) u99 99),Z3783,Z3783⟩⟩,⟨⟨Z599,(R Z5202 u90 90),Z599,Z599⟩,⟨Z1749,(R Z5679 u127 127),Z1749,Z1749⟩,⟨(R u55 (R Z2850 u39 39) 55),(R Z6468 u99 99),(R u55 (R Z2850 u39 39) 55),(R u55 (R Z2850 u39 39) 55)⟩,⟨(R (R Z4200 u29 29) u93 93),(R Z7502 u28 28),(R (R Z4200 u29 29) u93 93),(R (R Z4200 u29 29) u93 93)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5346 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1972 u104 104),Z5860,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u55 Z3231 55),Z6771,(R u55 Z3231 55),(R u55 Z3231 55)⟩,(R (R Z4416 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4952 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),(R Z5487 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2277 76),Z6136,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3611,(R Z6997 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z336 7),(R Z5096 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1574 u29 29),(R (R (R Z5582 u29 29) u93 93) u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6324 u80 80) u99 99),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3840,(R (R Z7274 u75 75) u99 99),Z3840,Z3840⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z5232 u29 29) u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1773,Z5715,Z1773,Z1773⟩,⟨(R u121 Z2954 121),Z6520,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4275 u90 90),(R Z7581 u99 99),(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩,⟨⟨(R Z913 u84 84),(R Z5364 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2091 57),(R Z5970 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3353,Z6803,Z3353,Z3353⟩,Z4494⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z4980,(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1222,(R (R (R Z5520 u29 29) u93 93) u127 127),Z1222,Z1222⟩,⟨Z2334,(R Z6186 u75 75),Z2334,Z2334⟩,⟨Z3666,(R Z7074 u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5123 u84 84) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5602,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2665 u99 99) u119 119),Z6370,(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,⟨(R Z3903 u84 84),(R (R Z7401 u28 28) u80 80),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨(R u7 Z707 7),Z5286,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1859,Z5776,Z1859,Z1859⟩,⟨(R u57 Z3020 57),(R Z6576 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4330,(R Z7669 u99 99),Z4330,Z4330⟩⟩,⟨⟨(R Z967 u84 84),(R Z5387 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2138,(R Z6002 u99 99),Z2138,Z2138⟩,⟨Z3413,Z6852,Z3413,Z3413⟩,Z4598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4915 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,(R (R Z5423 u29 29) u93 93),Z1077,Z1077⟩,⟨Z2196,Z6056,Z2196,Z2196⟩,⟨Z3498,Z6895,Z3498,Z3498⟩⟩,⟨⟨Z271,(R (R Z5057 u84 84) u90 90),Z271,Z271⟩,⟨Z1358,(R (R Z5542 u29 29) u93 93),Z1358,Z1358⟩,⟨Z2438,Z6242,Z2438,Z2438⟩,⟨Z3735,(R Z7155 u99 99),Z3735,Z3735⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z5187 u84 84) u117 117),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1726,(R Z5651 u127 127),Z1726,Z1726⟩,⟨(R u126 Z2813 126),Z6428,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4146 u84 84),(R Z7458 u80 80),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5332 u29 29) u90 90) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1925 40),Z5809,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6728,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R (R Z4398 u29 29) u93 93),(R Z7778 u99 99),(R (R Z4398 u29 29) u93 93),(R (R Z4398 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4939 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1118,(R Z5460 u117 117),Z1118,Z1118⟩,⟨(R u48 Z2243 48),(R Z6110 u80 80),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3546,(R Z6952 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5077 u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u76 Z1439 76),(R (R Z5563 u29 29) u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2515 57),(R Z6298 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3805,(R (R Z7238 u28 28) u75 75),Z3805,Z3805⟩⟩,⟨⟨(R Z623 u29 29),(R (R Z5207 u90 90) u127 127),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1753,(R Z5686 u127 127),Z1753,Z1753⟩,⟨(R (R (R Z2928 u104 104) u119 119) u128 128),Z6484,(R (R (R Z2928 u104 104) u119 119) u128 128),(R (R (R Z2928 u104 104) u119 119) u128 128)⟩,⟨Z4231,(R Z7523 u28 28),Z4231,Z4231⟩⟩,⟨⟨Z873,(R Z5350 u90 90),Z873,Z873⟩,⟨(R Z1976 u104 104),(R Z5868 u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3319,(R Z6782 u80 80),Z3319,Z3319⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4967 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u55 (R u7 Z1149 7) 55),Z5501,(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R u76 Z2284 76),Z6146,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3633,(R Z7018 u99 99),Z3633,Z3633⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1585,(R (R (R Z5586 u29 29) u93 93) u127 127),Z1585,Z1585⟩,⟨(R u116 Z2590 116),(R Z6336 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3860,(R (R Z7297 u28 28) u80 80),Z3860,Z3860⟩⟩,⟨⟨(R u30 Z666 30),Z5241,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z1791 u3 3) u39 39),Z5727,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u121 Z2958 121),(R Z6538 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4290 u90 90),(R (R Z7590 u28 28) u99 99),(R Z4290 u90 90),(R Z4290 u90 90)⟩⟩,⟨⟨Z917,(R Z5370 u90 90),Z917,Z917⟩,⟨(R u57 Z2102 57),Z5978,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3372,Z6814,Z3372,Z3372⟩,Z4531⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),Z4986,(R (R Z166 u3 3) u12 12),(R (R Z166 u3 3) u12 12)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5524 u29 29) u93 93),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2345,(R (R Z6194 u28 28) u75 75),Z2345,Z2345⟩,⟨Z3677,(R Z7088 u99 99),Z3677,Z3677⟩⟩,⟨⟨Z440,(R (R Z5144 u84 84) u117 117),Z440,Z440⟩,⟨(R u1 Z1663 1),Z5608,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2697 116),Z6380,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3939,(R (R Z7413 u28 28) u80 80),Z3939,Z3939⟩⟩,⟨⟨(R u7 Z716 7),Z5300,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,(R Z5782 u127 127),Z1871,Z1871⟩,⟨(R u57 Z3030 57),Z6592,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4354 u117 117),(R Z7705 u99 99),(R Z4354 u117 117),(R Z4354 u117 117)⟩⟩,⟨⟨Z973,(R Z5392 u90 90),Z973,Z973⟩,⟨(R (R Z2159 u46 46) u58 58),Z6014,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3424,Z6860,Z3424,Z3424⟩,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4921 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u30 Z1087 30),(R (R Z5428 u29 29) u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2209,(R Z6064 u28 28),Z2209,Z2209⟩,⟨Z3505,(R Z6906 u75 75),Z3505,Z3505⟩⟩,⟨⟨Z290,(R Z5062 u84 84),Z290,Z290⟩,⟨Z1368,(R (R Z5548 u29 29) u93 93),Z1368,Z1368⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6254 u28 28),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3760,(R (R Z7194 u75 75) u80 80),Z3760,Z3760⟩⟩,⟨⟨(R u76 Z588 76),(R Z5193 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1734,Z5663,Z1734,Z1734⟩,⟨(R u55 Z2826 55),Z6440,(R u55 Z2826 55),(R u55 Z2826 55)⟩,⟨(R Z4154 u84 84),(R (R Z7470 u80 80) u99 99),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩,⟨⟨Z833,(R (R (R Z5337 u29 29) u90 90) u93 93),Z833,Z833⟩,⟨Z1955,(R Z5816 u127 127),Z1955,Z1955⟩,⟨(R Z3120 u128 128),Z6745,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R (R Z4404 u29 29) u93 93),Z7812,(R (R Z4404 u29 29) u93 93),(R (R Z4404 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4943 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1126 u94 94),(R Z5472 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u48 Z2248 48),Z6118,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3564,Z6971,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5082 u84 84) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5574 u29 29) u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2535 121),(R Z6308 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3820,(R (R (R Z7250 u28 28) u75 75) u99 99),Z3820,Z3820⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5223 u29 29) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1757,(R Z5701 u127 127),Z1757,Z1757⟩,⟨(R u57 Z2946 57),Z6500,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R (R Z4258 u29 29) u90 90) u93 93),(R Z7532 u99 99),(R (R (R Z4258 u29 29) u90 90) u93 93),(R (R (R Z4258 u29 29) u90 90) u93 93)⟩⟩,⟨⟨Z882,(R Z5354 u90 90),Z882,Z882⟩,⟨(R u40 Z2042 40),Z5954,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3323,(R Z6787 u80 80),Z3323,Z3323⟩,Z4446⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4971 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,(R (R Z5511 u29 29) u93 93),Z1193,Z1193⟩,⟨Z2310,Z6160,Z2310,Z2310⟩,⟨Z3644,Z7054,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5590,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2611,Z6352,Z2611,Z2611⟩,⟨Z3864,Z7316,Z3864,Z3864⟩⟩,⟨⟨Z687,Z5252,Z687,Z687⟩,⟨Z1822,Z5738,Z1822,Z1822⟩,⟨(R u121 Z2962 121),(R Z6546 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4302 u90 90),(R Z7605 u99 99),(R Z4302 u90 90),(R Z4302 u90 90)⟩⟩,⟨⟨Z935,(R Z5376 u90 90),Z935,Z935⟩,⟨(R u121 Z2119 121),Z5986,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3380,Z6835,Z3380,Z3380⟩,Z4555⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4990 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R (R Z5529 u29 29) u93 93),Z1235,Z1235⟩,⟨(R u126 Z2384 126),(R Z6202 u75 75),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3696,Z7107,Z3696,Z3696⟩⟩,⟨⟨(R Z462 u12 12),(R Z5151 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1692 65),Z5614,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2704 116),Z6402,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨(R (R Z4067 u29 29) u93 93),(R Z7423 u80 80),(R (R Z4067 u29 29) u93 93),(R (R Z4067 u29 29) u93 93)⟩⟩,⟨⟨(R u7 Z723 7),Z5304,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1893 u39 39),(R Z5787 u127 127),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u57 Z3034 57),Z6614,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4371 u29 29) u93 93),(R Z7733 u28 28),(R (R Z4371 u29 29) u93 93),(R (R Z4371 u29 29) u93 93)⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5403 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2166,Z6030,Z2166,Z2166⟩,⟨Z3430,Z6878,Z3430,Z3430⟩,Z4682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4722,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1046,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1046,Z1046⟩,⟨Z2180,(R Z6042 u80 80),Z2180,Z2180⟩,⟨Z3447,Z6888,Z3447,Z3447⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5008 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5534 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,(R Z6218 u75 75),Z2401,Z2401⟩,⟨Z3713,(R Z7129 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5168 u84 84) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1706 u99 99),Z5627,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6412 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z4114,(R Z7440 u80 80),Z4114,Z4114⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z5321 u90 90),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1902,Z5793,Z1902,Z1902⟩,⟨(R u121 Z3059 121),(R Z6644 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4382 u29 29) u93 93),(R Z7745 u28 28),(R (R Z4382 u29 29) u93 93),(R (R Z4382 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4927,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1103,Z5440,Z1103,Z1103⟩,⟨Z2221,Z6078,Z2221,Z2221⟩,⟨Z3519,(R Z6932 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z295,(R Z5070 u84 84),Z295,Z295⟩,⟨(R Z1390 u75 75),(R (R (R Z5555 u29 29) u93 93) u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u48 Z2461 48),(R Z6268 u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3778,(R (R Z7208 u75 75) u99 99),Z3778,Z3778⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R Z5198 u90 90),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨Z1743,(R Z5671 u127 127),Z1743,Z1743⟩,⟨(R u55 Z2840 55),Z6460,(R u55 Z2840 55),(R u55 Z2840 55)⟩,⟨(R (R Z4186 u84 84) u127 127),(R Z7491 u28 28),(R (R Z4186 u84 84) u127 127),(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5342 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1968,(R Z5832 u117 117),Z1968,Z1968⟩,⟨(R u126 Z3205 126),(R Z6761 u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4412 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4949 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1137 7),Z5482,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2270,Z6128,Z2270,Z2270⟩,⟨Z3574,(R Z6993 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z5088 u29 29) u84 84) u93 93),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1558,(R (R Z5579 u29 29) u93 93),Z1558,Z1558⟩,⟨Z2560,(R Z6318 u80 80),Z2560,Z2560⟩,⟨Z3830,(R Z7262 u75 75),Z3830,Z3830⟩⟩,⟨⟨Z652,(R (R Z5229 u29 29) u93 93),Z652,Z652⟩,⟨Z1762,(R Z5707 u127 127),Z1762,Z1762⟩,⟨(R u121 Z2951 121),Z6510,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4267 u90 90),Z7561,(R Z4267 u90 90),(R Z4267 u90 90)⟩⟩,⟨⟨Z909,(R Z5361 u90 90),Z909,Z909⟩,⟨Z2083,(R Z5964 u75 75),Z2083,Z2083⟩,⟨Z3337,Z6798,Z3337,Z3337⟩,Z4478⟩⟩,⟨⟨⟨Z141,(R (R Z4977 u29 29) u93 93),Z141,Z141⟩,⟨Z1205,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1205,Z1205⟩,⟨Z2323,(R Z6180 u75 75),Z2323,Z2323⟩,⟨Z3661,Z7064,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z392 1),(R Z5116 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1614,Z5596,Z1614,Z1614⟩,⟨(R Z2637 u52 52),(R Z6364 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3881,Z7392,Z3881,Z3881⟩⟩,⟨⟨(R Z703 u94 94),Z5272,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1833,Z5759,Z1833,Z1833⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6560 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4316 u29 29) u93 93),(R Z7633 u28 28),(R (R Z4316 u29 29) u93 93),(R (R Z4316 u29 29) u93 93)⟩⟩,⟨⟨Z958,(R Z5382 u90 90),Z958,Z958⟩,⟨(R u121 Z2128 121),Z5996,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3388,(R Z6844 u28 28),Z3388,Z3388⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4905 u84 84) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5420 u29 29) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2187,Z6050,Z2187,Z2187⟩,⟨Z3472,Z6892,Z3472,Z3472⟩⟩,⟨⟨Z268,(R Z5043 u117 117),Z268,Z268⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5539 u29 29) u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u48 Z2408 48),(R Z6236 u80 80),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3722,Z7148,Z3722,Z3722⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z5182 u84 84) u127 127),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1720,Z5645,Z1720,Z1720⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6422 u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4131 u84 84),(R Z7453 u80 80),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5329 u29 29) u90 90) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1922 u117 117),(R Z5803 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6713,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨(R (R Z4388 u29 29) u93 93),(R Z7763 u28 28),(R (R Z4388 u29 29) u93 93),(R (R Z4388 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4934,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1109,Z5455,Z1109,Z1109⟩,⟨(R (R Z2240 u75 75) u99 99),Z6092,(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨Z3525,(R Z6942 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u76 Z1426 76),(R (R Z5560 u29 29) u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2507,Z6284,Z2507,Z2507⟩,⟨Z3789,(R Z7223 u75 75),Z3789,Z3789⟩⟩,⟨⟨Z606,(R (R Z5204 u90 90) u117 117),Z606,Z606⟩,⟨Z1750,Z5682,Z1750,Z1750⟩,⟨Z2878,Z6472,Z2878,Z2878⟩,⟨Z4206,(R Z7512 u28 28),Z4206,Z4206⟩⟩,⟨⟨(R u65 Z856 65),(R Z5347 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1973 u104 104),(R Z5862 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6772 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R (R Z4418 u29 29) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4954,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R Z5495 u117 117),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R u76 Z2278 76),Z6138,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3613,(R Z6998 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5099 u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1577 u29 29),(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6326 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3854,(R (R Z7275 u75 75) u99 99),Z3854,Z3854⟩⟩,⟨⟨Z657,(R (R Z5233 u29 29) u93 93),Z657,Z657⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5716 u127 127),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u121 Z2955 121),Z6524,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4278 u90 90),Z7584,(R Z4278 u90 90),(R Z4278 u90 90)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5365 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2093 57),(R Z5972 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3355,Z6807,Z3355,Z3355⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z4981,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1223,(R (R Z5521 u29 29) u93 93),Z1223,Z1223⟩,⟨Z2336,(R Z6188 u75 75),Z2336,Z2336⟩,⟨Z3670,(R (R Z7075 u80 80) u99 99),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5126 u84 84) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5603,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2693 116),(R Z6374 u99 99),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨(R Z3911 u90 90),(R (R Z7404 u80 80) u99 99),(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩,⟨⟨(R u7 Z710 7),Z5287,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u116 Z1860 116),Z5777,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3021 57),Z6580,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4334,(R Z7688 u28 28),Z4334,Z4334⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5388 u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2145,(R Z6004 u99 99),Z2145,Z2145⟩,⟨Z3415,(R Z6856 u99 99),Z3415,Z3415⟩,Z4602⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4917 u84 84) u117 117),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u30 Z1078 30),(R (R Z5425 u29 29) u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2198,Z6058,Z2198,Z2198⟩,⟨Z3500,Z6897,Z3500,Z3500⟩⟩,⟨⟨Z286,(R Z5058 u84 84),Z286,Z286⟩,⟨(R Z1363 u28 28),(R (R Z5543 u29 29) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2440,Z6244,Z2440,Z2440⟩,⟨Z3737,(R (R Z7189 u75 75) u80 80),Z3737,Z3737⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z5188 u84 84) u117 117),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1729,Z5653,Z1729,Z1729⟩,⟨(R u126 Z2815 126),Z6434,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4147 u84 84),(R (R Z7461 u80 80) u99 99),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z5334 u29 29) u90 90) u93 93),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u40 Z1928 40),(R Z5810 u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u116 Z3105 116),(R Z6733 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨(R (R Z4399 u29 29) u93 93),Z7791,(R (R Z4399 u29 29) u93 93),(R (R Z4399 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨Z35,(R Z4940 u90 90),Z35,Z35⟩,⟨Z1121,Z5461,Z1121,Z1121⟩,⟨Z2244,(R Z6112 u80 80),Z2244,Z2244⟩,⟨Z3547,Z6955,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5078 u84 84) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5564 u29 29) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2518 57),(R Z6300 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3808,(R Z7240 u75 75),Z3808,Z3808⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z5208 u29 29) u93 93),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1754,Z5696,Z1754,Z1754⟩,⟨(R u57 Z2939 57),(R Z6494 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4239 u117 117),(R (R Z7524 u28 28) u99 99),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨Z875,(R (R Z5351 u90 90) u127 127),Z875,Z875⟩,⟨(R u71 Z2018 71),(R Z5869 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3320,(R (R Z6783 u28 28) u80 80),Z3320,Z3320⟩,Z4430⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4968 u29 29) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R Z5502 u127 127),Z1182,Z1182⟩,⟨(R u76 Z2288 76),Z6148,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3635,(R Z7019 u99 99),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5587,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u116 Z2598 116),(R Z6338 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3861,(R Z7299 u80 80),Z3861,Z3861⟩⟩,⟨⟨(R u30 Z669 30),Z5244,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1818,(R Z5728 u117 117),Z1818,Z1818⟩,⟨(R u121 Z2959 121),(R Z6540 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4291 u90 90),(R Z7591 u28 28),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩,⟨⟨Z919,(R Z5371 u90 90),Z919,Z919⟩,⟨(R u121 Z2112 121),Z5980,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3373,Z6815,Z3373,Z3373⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4987 u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R Z5526 u29 29) u93 93),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2346,(R (R Z6196 u28 28) u75 75),Z2346,Z2346⟩,⟨Z3689,(R Z7097 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z459,(R Z5145 u84 84),Z459,Z459⟩,⟨(R u1 Z1666 1),Z5611,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2698 116),Z6386,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3963,(R (R Z7416 u80 80) u99 99),Z3963,Z3963⟩⟩,⟨⟨(R u7 Z719 7),Z5301,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1876,(R Z5783 u117 117),Z1876,Z1876⟩,⟨(R u57 Z3031 57),(R Z6602 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4358,Z7708,Z4358,Z4358⟩⟩,⟨⟨Z976,(R (R Z5393 u90 90) u117 117),Z976,Z976⟩,⟨(R (R Z2161 u46 46) u58 58),Z6016,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3425,(R Z6863 u99 99),Z3425,Z3425⟩,(R Z4618 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4923 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R (R Z5429 u29 29) u93 93),Z1088,Z1088⟩,⟨Z2210,Z6068,Z2210,Z2210⟩,⟨Z3506,Z6918,Z3506,Z3506⟩⟩,⟨⟨Z291,(R Z5063 u84 84),Z291,Z291⟩,⟨Z1369,(R (R Z5549 u29 29) u93 93),Z1369,Z1369⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6256 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3762,(R (R (R Z7195 u75 75) u80 80) u99 99),Z3762,Z3762⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5194 u29 29) u90 90) u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1735,Z5667,Z1735,Z1735⟩,⟨(R u55 Z2827 55),Z6450,(R u55 Z2827 55),(R u55 Z2827 55)⟩,⟨(R Z4166 u84 84),(R (R Z7471 u80 80) u99 99),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5338 u29 29) u90 90) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1956,Z5823,Z1956,Z1956⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6749 u75 75) u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R (R (R Z4406 u29 29) u93 93) u117 117),(R Z7827 u99 99),(R (R (R Z4406 u29 29) u93 93) u117 117),(R (R (R Z4406 u29 29) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4944 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1127 u94 94),Z5475,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u48 Z2253 48),Z6120,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3568,(R Z6972 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5083 u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5575 u29 29) u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2541 121),(R (R Z6310 u28 28) u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3821,(R (R Z7253 u28 28) u75 75),Z3821,Z3821⟩⟩,⟨⟨Z647,(R (R Z5224 u29 29) u93 93),Z647,Z647⟩,⟨Z1758,(R Z5702 u117 117),Z1758,Z1758⟩,⟨(R u57 Z2947 57),Z6502,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R (R Z4259 u29 29) u90 90) u93 93),(R Z7539 u99 99),(R (R (R Z4259 u29 29) u90 90) u93 93),(R (R (R Z4259 u29 29) u90 90) u93 93)⟩⟩,⟨⟨Z885,(R Z5355 u90 90),Z885,Z885⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5956,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z3324,(R Z6789 u80 80),Z3324,Z3324⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4973 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1195,(R (R Z5512 u29 29) u93 93),Z1195,Z1195⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6172 u75 75),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3645,Z7055,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5592,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2613,Z6356,Z2613,Z2613⟩,⟨Z3866,(R Z7322 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z696,Z5262,Z696,Z696⟩,⟨(R u40 Z1823 40),Z5744,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u121 Z2963 121),(R Z6548 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4303 u90 90),Z7609,(R Z4303 u90 90),(R Z4303 u90 90)⟩⟩,⟨⟨(R Z938 u3 3),(R Z5377 u90 90),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u121 Z2121 121),Z5988,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3382,(R Z6839 u28 28),Z3382,Z3382⟩,Z4566⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4991,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5530 u29 29) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2391 126),(R Z6204 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3707,(R Z7111 u99 99),Z3707,Z3707⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5153 u84 84) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u65 Z1694 65),Z5615,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2706 116),Z6404,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨(R (R Z4068 u29 29) u93 93),(R (R Z7427 u80 80) u99 99),(R (R Z4068 u29 29) u93 93),(R (R Z4068 u29 29) u93 93)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5312 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1894 u39 39),(R Z5788 u127 127),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u121 Z3046 121),Z6618,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4374 u29 29) u93 93),(R (R Z7734 u28 28) u99 99),(R (R Z4374 u29 29) u93 93),(R (R Z4374 u29 29) u93 93)⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5405 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2167,Z6032,Z2167,Z2167⟩,⟨Z3441,(R Z6884 u75 75),Z3441,Z3441⟩,(R Z4694 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4726 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1047 u29 29),(R (R Z5416 u90 90) u127 127),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2183,(R Z6044 u80 80),Z2183,Z2183⟩,⟨Z3469,Z6889,Z3469,Z3469⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5009,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5536 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2402 48),(R Z6220 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3716,(R (R Z7130 u28 28) u99 99),Z3716,Z3716⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5171 u84 84) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1712,Z5629,Z1712,Z1712⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6416,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,⟨(R Z4123 u84 84),(R (R Z7445 u28 28) u80 80),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨(R u48 Z762 48),(R (R Z5326 u90 90) u127 127),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1919,Z5794,Z1919,Z1919⟩,⟨(R u121 Z3060 121),Z6660,(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R (R Z4383 u29 29) u93 93),(R (R Z7748 u28 28) u99 99),(R (R Z4383 u29 29) u93 93),(R (R Z4383 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4929,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z5443,Z1105,Z1105⟩,⟨(R (R Z2237 u75 75) u99 99),Z6080,(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨Z3521,(R Z6935 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z296,(R Z5071 u84 84),Z296,Z296⟩,⟨(R Z1391 u75 75),(R (R Z5556 u29 29) u93 93),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u48 (R u40 Z2463 40) 48),Z6272,(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,⟨Z3780,(R Z7216 u75 75),Z3780,Z3780⟩⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u80 80),(R Z5199 u90 90),(R (R u76 (R Z597 u75 75) 76) u80 80),(R (R u76 (R Z597 u75 75) 76) u80 80)⟩,⟨Z1744,Z5672,Z1744,Z1744⟩,⟨(R u55 (R Z2848 u39 39) 55),Z6464,(R u55 (R Z2848 u39 39) 55),(R u55 (R Z2848 u39 39) 55)⟩,⟨(R Z4191 u90 90),(R Z7494 u99 99),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5343 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1969,(R Z5836 u127 127),Z1969,Z1969⟩,⟨(R u126 Z3207 126),(R Z6764 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4414 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4950 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u55 (R u7 Z1139 7) 55),Z5483,(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2271,(R Z6130 u28 28),Z2271,Z2271⟩,⟨Z3609,(R (R Z6994 u28 28) u99 99),Z3609,Z3609⟩⟩,⟨⟨Z334,(R Z5091 u84 84),Z334,Z334⟩,⟨Z1560,(R (R (R Z5580 u29 29) u93 93) u127 127),Z1560,Z1560⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6320 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3833,(R (R Z7265 u75 75) u99 99),Z3833,Z3833⟩⟩,⟨⟨Z653,(R (R Z5230 u29 29) u93 93),Z653,Z653⟩,⟨Z1763,Z5712,Z1763,Z1763⟩,⟨(R u121 Z2952 121),Z6512,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4271 u90 90),(R Z7568 u28 28),(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5362 u90 90) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),Z5966,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,(R Z6799 u99 99),Z3351,Z3351⟩,Z4482⟩⟩,⟨⟨⟨Z157,(R (R (R Z4978 u29 29) u93 93) u127 127),Z157,Z157⟩,⟨Z1206,(R (R Z5518 u29 29) u93 93),Z1206,Z1206⟩,⟨Z2325,(R Z6182 u75 75),Z2325,Z2325⟩,⟨Z3663,(R Z7068 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z398 1),(R Z5117 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1637,(R Z5597 u127 127),Z1637,Z1637⟩,⟨(R u116 Z2643 116),Z6366,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3882,(R Z7398 u80 80),Z3882,Z3882⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5276 u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u40 Z1836 40),(R Z5760 u127 127),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z3018,Z6570,Z3018,Z3018⟩,⟨Z4318,(R Z7636 u99 99),Z4318,Z4318⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5384 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2131,Z5998,Z2131,Z2131⟩,⟨Z3390,(R Z6845 u28 28),Z3390,Z3390⟩,(R Z4586 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4907 u29 29) u84 84) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5421 u29 29) u93 93),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2188,Z6052,Z2188,Z2188⟩,⟨Z3477,Z6893,Z3477,Z3477⟩⟩,⟨⟨Z269,(R Z5046 u127 127),Z269,Z269⟩,⟨Z1341,(R (R Z5540 u29 29) u93 93),Z1341,Z1341⟩,⟨(R u48 Z2411 48),Z6238,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3729,Z7149,Z3729,Z3729⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z5183 u84 84) u117 117),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1723,(R Z5647 u117 117),Z1723,Z1723⟩,⟨(R u126 Z2809 126),(R Z6424 u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4138 u84 84),(R (R Z7454 u80 80) u99 99),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩,⟨⟨Z811,(R (R (R Z5330 u29 29) u90 90) u93 93),Z811,Z811⟩,⟨(R Z1923 u117 117),Z5804,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6715,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R (R Z4391 u29 29) u93 93),(R Z7769 u99 99),(R (R Z4391 u29 29) u93 93),(R (R Z4391 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4937 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z5456,Z1114,Z1114⟩,⟨(R (R Z2241 u75 75) u99 99),(R Z6104 u75 75),(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3534,(R Z6943 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5075 u84 84) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1427,(R (R Z5561 u29 29) u93 93),Z1427,Z1427⟩,⟨(R u57 Z2509 57),(R Z6294 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3801,(R Z7224 u75 75),Z3801,Z3801⟩⟩,⟨⟨(R Z620 u29 29),(R Z5205 u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1751,(R Z5683 u117 117),Z1751,Z1751⟩,⟨(R u55 (R u40 Z2888 40) 55),Z6478,(R u55 (R u40 Z2888 40) 55),(R u55 (R u40 Z2888 40) 55)⟩,⟨Z4211,(R Z7515 u99 99),Z4211,Z4211⟩⟩,⟨⟨Z859,(R (R Z5348 u90 90) u117 117),Z859,Z859⟩,⟨(R Z1974 u104 104),(R Z5864 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3317,(R Z6779 u80 80),Z3317,Z3317⟩,(R (R (R Z4419 u29 29) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4965 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1146 7),(R Z5499 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2282,(R Z6142 u99 99),Z2282,Z2282⟩,⟨Z3620,(R Z7009 u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1578,(R (R Z5584 u29 29) u93 93),Z1578,Z1578⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6328 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3858,(R Z7287 u75 75),Z3858,Z3858⟩⟩,⟨⟨Z663,(R (R (R Z5234 u29 29) u93 93) u127 127),Z663,Z663⟩,⟨(R (R Z1788 u3 3) u39 39),Z5719,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u121 Z2956 121),(R Z6534 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4279 u90 90),(R Z7588 u28 28),(R Z4279 u90 90),(R Z4279 u90 90)⟩⟩,⟨⟨(R Z915 u90 90),(R Z5367 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2095 57),Z5974,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3357,(R Z6808 u28 28),Z3357,Z3357⟩,Z4502⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4983,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1224,(R (R Z5522 u29 29) u93 93),Z1224,Z1224⟩,⟨Z2342,(R Z6190 u75 75),Z2342,Z2342⟩,⟨Z3671,(R Z7078 u80 80),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z431 65),(R Z5136 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5605,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2694 116),(R Z6376 u99 99),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3915,(R Z7408 u80 80),Z3915,Z3915⟩⟩,⟨⟨(R u7 Z713 7),(R Z5288 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u116 Z1864 116),(R Z5779 u117 117),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z3022 57),Z6586,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4346,(R Z7689 u28 28),Z4346,Z4346⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z5389 u90 90) u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2151,Z6006,Z2151,Z2151⟩,⟨Z3417,Z6857,Z3417,Z3417⟩,Z4603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4919 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1079,(R (R Z5426 u29 29) u93 93),Z1079,Z1079⟩,⟨Z2204,Z6060,Z2204,Z2204⟩,⟨Z3501,Z6898,Z3501,Z3501⟩⟩,⟨⟨Z287,(R (R (R Z5059 u29 29) u84 84) u93 93),Z287,Z287⟩,⟨(R Z1364 u28 28),(R (R Z5546 u29 29) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6248,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3739,(R (R Z7191 u75 75) u80 80),Z3739,Z3739⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1731,Z5655,Z1731,Z1731⟩,⟨(R u126 Z2816 126),Z6436,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4150 u84 84),(R Z7464 u80 80),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5335 u29 29) u90 90) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z1937 40),Z5814,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u116 Z3106 116),Z6740,(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨(R (R Z4402 u29 29) u93 93),(R Z7799 u99 99),(R (R Z4402 u29 29) u93 93),(R (R Z4402 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4941 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1123 u94 94),(R Z5463 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2245,Z6114,Z2245,Z2245⟩,⟨Z3550,(R Z6961 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5079 u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R (R Z5565 u29 29) u93 93) u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u57 Z2522 57),(R Z6302 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3809,(R Z7244 u75 75),Z3809,Z3809⟩⟩,⟨⟨Z629,Z5216,Z629,Z629⟩,⟨Z1755,(R Z5698 u117 117),Z1755,Z1755⟩,⟨(R u57 Z2940 57),(R Z6496 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4242,(R Z7527 u28 28),Z4242,Z4242⟩⟩,⟨⟨Z877,(R Z5352 u90 90),Z877,Z877⟩,⟨(R (R (R Z2024 u99 99) u104 104) u119 119),(R (R Z5871 u117 117) u127 127),(R (R (R Z2024 u99 99) u104 104) u119 119),(R (R (R Z2024 u99 99) u104 104) u119 119)⟩,⟨Z3321,(R Z6785 u80 80),Z3321,Z3321⟩,Z4434⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4969 u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1187,(R (R Z5509 u29 29) u93 93),Z1187,Z1187⟩,⟨(R Z2289 u112 112),Z6154,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3641,Z7031,Z3641,Z3641⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5588,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u116 Z2602 116),(R Z6340 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3862,(R (R Z7300 u80 80) u99 99),Z3862,Z3862⟩⟩,⟨⟨Z683,(R Z5246 u127 127),Z683,Z683⟩,⟨(R u40 Z1819 40),Z5729,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u121 Z2960 121),(R (R Z6542 u28 28) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4294 u90 90),(R Z7593 u28 28),(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩,⟨⟨Z922,(R (R Z5372 u90 90) u127 127),Z922,Z922⟩,⟨(R u121 Z2115 121),Z5982,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3375,(R Z6829 u28 28),Z3375,Z3375⟩,Z4542⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4988,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z5527 u29 29) u93 93),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u126 Z2380 126),(R Z6198 u75 75),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3690,(R Z7100 u99 99),Z3690,Z3690⟩⟩,⟨⟨Z460,(R Z5146 u84 84),Z460,Z460⟩,⟨(R u1 Z1672 1),Z5612,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2700 116),Z6390,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨(R Z4050 u84 84),(R Z7419 u80 80),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5302 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1877,(R (R Z5785 u117 117) u127 127),Z1877,Z1877⟩,⟨(R u57 Z3032 57),(R Z6604 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4366 u127 127),(R Z7715 u99 99),(R Z4366 u127 127),(R Z4366 u127 127)⟩⟩,⟨⟨Z982,(R Z5394 u90 90),Z982,Z982⟩,⟨(R (R Z2162 u46 46) u58 58),Z6018,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3427,(R Z6865 u99 99),Z3427,Z3427⟩,(R Z4646 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4924,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u30 Z1090 30),(R (R (R Z5430 u29 29) u93 93) u127 127),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2212,Z6070,Z2212,Z2212⟩,⟨Z3509,(R Z6922 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z292,(R Z5065 u84 84),Z292,Z292⟩,⟨Z1372,(R (R (R Z5550 u29 29) u93 93) u127 127),Z1372,Z1372⟩,⟨(R (R Z2452 u112 112) u127 127),Z6260,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3763,(R (R Z7198 u75 75) u80 80),Z3763,Z3763⟩⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u80 80),(R Z5195 u90 90),(R (R u76 (R Z593 u75 75) 76) u80 80),(R (R u76 (R Z593 u75 75) 76) u80 80)⟩,⟨Z1739,(R Z5668 u117 117),Z1739,Z1739⟩,⟨(R u55 Z2830 55),Z6452,(R u55 Z2830 55),(R u55 Z2830 55)⟩,⟨(R Z4170 u84 84),(R Z7475 u80 80),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5339 u29 29) u90 90) u93 93) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,(R Z5828 u117 117),Z1957,Z1957⟩,⟨(R u126 Z3197 126),(R Z6751 u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R (R (R Z4407 u29 29) u93 93) u117 117),Z7837,(R (R (R Z4407 u29 29) u93 93) u117 117),(R (R (R Z4407 u29 29) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4946 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1128 u94 94),Z5476,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u48 Z2254 48),Z6122,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3569,(R Z6982 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5085 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R (R Z5576 u29 29) u93 93) u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2542 121),(R (R Z6312 u28 28) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3823,(R (R Z7254 u28 28) u75 75),Z3823,Z3823⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5225 u29 29) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1759,(R (R Z5704 u117 117) u127 127),Z1759,Z1759⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6504,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R (R Z4260 u29 29) u90 90) u93 93),(R Z7546 u99 99),(R (R (R Z4260 u29 29) u90 90) u93 93),(R (R (R Z4260 u29 29) u90 90) u93 93)⟩⟩,⟨⟨Z887,(R Z5357 u90 90),Z887,Z887⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5958,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z3326,(R Z6790 u80 80),Z3326,Z3326⟩,(R Z4466 u127 127)⟩⟩,⟨⟨⟨Z87,(R (R Z4974 u29 29) u93 93),Z87,Z87⟩,⟨Z1197,(R (R Z5513 u29 29) u93 93),Z1197,Z1197⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6174 u75 75) u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3647,Z7057,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5112 u29 29) u84 84) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1606,Z5593,Z1606,Z1606⟩,⟨(R u55 Z2625 55),Z6358,(R u55 Z2625 55),(R u55 Z2625 55)⟩,⟨Z3868,Z7329,Z3868,Z3868⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5265,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u40 Z1825 40),(R Z5752 u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u121 Z2964 121),(R Z6554 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4307 u90 90),(R Z7614 u99 99),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩,⟨⟨(R Z940 u3 3),(R Z5379 u90 90),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u121 Z2123 121),(R Z5990 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3384,(R Z6840 u28 28),Z3384,Z3384⟩,Z4570⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4997,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1244 57),(R (R (R Z5531 u29 29) u93 93) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2393 126),(R (R Z6206 u75 75) u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3708,(R Z7118 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u76 Z470 76),(R Z5155 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u65 Z1695 65),Z5619,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2709 116),Z6406,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z4074,(R (R Z7434 u28 28) u80 80),Z4074,Z4074⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5313 u29 29) u90 90) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1895 u39 39),Z5790,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u121 Z3047 121),Z6620,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R (R Z4375 u29 29) u93 93),(R (R Z7741 u28 28) u99 99),(R (R Z4375 u29 29) u93 93),(R (R Z4375 u29 29) u93 93)⟩⟩,⟨⟨Z1023,(R Z5406 u90 90),Z1023,Z1023⟩,⟨Z2171,(R Z6034 u75 75),Z2171,Z2171⟩,⟨Z3443,Z6885,Z3443,Z3443⟩,Z4698⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31612 ok31612)
