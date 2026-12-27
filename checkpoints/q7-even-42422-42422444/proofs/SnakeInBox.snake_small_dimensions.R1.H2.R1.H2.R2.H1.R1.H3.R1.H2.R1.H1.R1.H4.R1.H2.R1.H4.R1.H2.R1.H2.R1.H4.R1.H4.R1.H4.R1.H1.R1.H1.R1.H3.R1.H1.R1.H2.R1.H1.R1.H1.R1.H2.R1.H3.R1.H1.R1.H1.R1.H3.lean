import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s37409 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981890277923356683) (lf 972881985465417790) (lf 57349)) (node (lf 125905692565637) (lf 9150449850652492824628) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027628456416746422278) (lf 119860458373196) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7449960495) (lf 1130534361642156102) (lf 7449960495) (lf 7449960495))) (node (node (lf 221195) (lf 1117024658312331376) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 105565330604086) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 136354743648356) (lf 5302214727) (lf 5302214727)) (node (lf 8121139288) (lf 7231979435594699227144) (lf 8121139288) (lf 8121139288))) (node (node (lf 10403111059) (lf 8265006121918684200988) (lf 10403111059) (lf 10403111059)) (node (lf 12416622757) (lf 918836583665827898) (lf 12416622757) (lf 12416622757)) (node (lf 1117015867454554264) (lf 1130522262853320712) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3293463) (lf 7969885229540465754124) (lf 3293463) (lf 3293463))) (node (node (lf 837755303000948874) (lf 1080958476085690412) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4228341807) (lf 8486484164185122619456) (lf 4228341807) (lf 4228341807)) (node (lf 9003074083391570215076) (lf 134702523793446) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1116976279532273688) (lf 882795692287361060) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 1204359) (lf 1053954470104891403) (lf 999910180299456586) (lf 1204359)) (node (lf 127005875298467) (lf 8855355988668131672116) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120437257) (lf 8855464088253328293964) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584202800) (lf 630578719991365640) (lf 7584202800) (lf 7584202800))) (node (node (lf 112711552868493) (lf 8043645190834743672856) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446957) (lf 112162400469046) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192781) (lf 8634112174264247173210) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007277) (lf 909801896888844296) (lf 2007277) (lf 2007277))) (node (node (lf 12147990661) (lf 136349911810076) (lf 12147990661) (lf 12147990661)) (node (lf 135801968320663) (lf 9150539925943575281722) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020317460381850) (lf 134699570298892) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3309863) (lf 891813891356016662) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 8855392013067104190508) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 1008918473160097864) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143297191) (lf 138001997414442) (lf 131407143297191) (lf 131407143297191)) (node (lf 1116978477548142603) (lf 1071957877524906022) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 4630814725) (lf 15435874315) (lf 972881979022901310) (lf 4630814725)) (node (lf 1351817) (lf 8265123228703135580212) (lf 1351817) (lf 1351817)) (node (lf 120410416439491) (lf 8634058127770183745620) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023669) (lf 738665111048454152) (lf 2023669) (lf 2023669))) (node (node (lf 1187975) (lf 116558433779736) (lf 1187975) (lf 1187975)) (node (lf 16174686381) (lf 123157516910646) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 9150621013826612281444) (lf 1744981) (lf 1744981)) (node (lf 1157561459784024256) (lf 7010501415318493364236) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 819738705199775878) (lf 6863008545114027376684) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953526453) (lf 9150611983537613340730) (lf 12953526453) (lf 12953526453)) (node (lf 6510280784) (lf 1130534358420930582) (lf 6510280784) (lf 6510280784)) (node (lf 3342661) (lf 101165404864538) (lf 3342661) (lf 3342661))) (node (node (lf 123158188490904) (lf 8486511174787770613804) (lf 123158188490904) (lf 123158188490904)) (node (lf 13356277955) (lf 15301640264) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 1103512762401538096) (lf 61030076604459) (lf 61030076604459)) (node (lf 98960878764043) (lf 118759604551722) (lf 98960878764043) (lf 98960878764043)))) (node (node (node (lf 1122439) (lf 1053965465221333003) (lf 7969903275824812474438) (lf 1122439)) (node (lf 26941055082509) (lf 8855473082258443518004) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336164282380) (lf 9150639019429028773972) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007253) (lf 828759097586614280) (lf 2007253) (lf 2007253))) (node (node (lf 9731940489) (lf 8634103130781108699160) (lf 9731940489) (lf 9731940489)) (node (lf 12550840499) (lf 8634103147273783115830) (lf 12550840499) (lf 12550840499)) (node (lf 48933972287513) (lf 1130494775062216712) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326217) (lf 855785093665898508) (lf 3326217) (lf 3326217))) (node (node (lf 14563877001) (lf 8855274919476792344620) (lf 14563877001) (lf 14563877001)) (node (lf 34088820293658) (lf 8855355995265201438784) (lf 34088820293658) (lf 34088820293658)) (node (lf 15504007363) (lf 1130494776941264932) (lf 15504007363) (lf 15504007363)) (node (lf 3277145) (lf 855774093314965540) (lf 3277145) (lf 3277145))) (node (node (lf 55528894341157) (lf 819754093060210740) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 1080989262411497544) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906726093) (lf 138001460625470) (lf 15906726093) (lf 15906726093)) (node (lf 864793387331960843) (lf 999900284157935664) (lf 864793387331960843) (lf 864793387331960843))))) (node (node (node (node (lf 286727) (lf 1116998269764829248) (lf 909834889216999492) (lf 286727)) (node (lf 56628540137507) (lf 981883680853655604) (lf 56628540137507) (lf 56628540137507)) (node (lf 113263053914246) (lf 131955086458956) (lf 113263053914246) (lf 113263053914246)) (node (lf 132507192090799) (lf 134704670638160) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269899) (lf 8264916047727113371672) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 8633941017687197483062) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 131957099724906) (lf 7449731143) (lf 7449731143)) (node (lf 16712130745) (lf 8781505937789120135176) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161240211) (lf 1008892084880998428) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 1080966172667084858) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 1130534357481406472) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 7010456384819777716246) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 8043699245025388494892) (lf 1286173) (lf 1286173)) (node (lf 106115691372719) (lf 8634085138372831739968) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029808136231) (lf 1103490771497566246) (lf 61029808136231) (lf 61029808136231)) (node (lf 837755296490422283) (lf 972867685371740196) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 1335435) (lf 14228217940) (lf 999917876880851032) (lf 1335435)) (node (lf 11208532105) (lf 8412670159695316156468) (lf 11208532105) (lf 11208532105)) (node (lf 58829979623499) (lf 9150621000632472748108) (lf 58829979623499) (lf 58829979623499)) (node (lf 17248952559) (lf 7305586267904576503816) (lf 17248952559) (lf 17248952559))) (node (node (lf 112711552966797) (lf 918817891968155672) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124835161333678124) (lf 8633995060882726027318) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 101553901283135817486237712) (lf 9150639022727563657306) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986733119) (lf 1071931485487497224) (lf 7986733119) (lf 7986733119))) (node (node (lf 810733705035399300) (lf 8634112140179386712092) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 9076626847213796245654) (lf 126456320278586) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913153249393756454942) (lf 1130488178931875862) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244331) (lf 999900282413105174) (lf 3244331) (lf 3244331))) (node (node (lf 10537345169) (lf 125355869110316) (lf 10537345169) (lf 10537345169)) (node (lf 17248559295) (lf 1080976068271767624) (lf 17248559295) (lf 17248559295)) (node (lf 16711999717) (lf 138003608223786) (lf 16711999717) (lf 16711999717)) (node (lf 11543830572) (lf 882796791798988838) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 13221568645) (lf 16107044875) (lf 8781650082664010203198) (lf 13221568645)) (node (lf 1515657) (lf 8855419039062914973748) (lf 1515657) (lf 1515657)) (node (lf 8043708269824413548682) (lf 8486511196778003169364) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023651) (lf 7231871349203642138632) (lf 2023651) (lf 2023651))) (node (node (lf 1695883) (lf 119856968712216) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 131953610063926) (lf 12953460881) (lf 12953460881)) (node (lf 5704925252) (lf 8855491124144743727206) (lf 5704925252) (lf 5704925252)) (node (lf 3227907) (lf 7969741114352389636108) (lf 3227907) (lf 3227907))) (node (node (lf 48929945346057) (lf 8264961094718503436332) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711622837) (lf 8855491099955487916090) (lf 16711622837) (lf 16711622837)) (node (lf 17248821465) (lf 137999044395034) (lf 17248821465) (lf 17248821465)) (node (lf 3260743) (lf 882806692369694746) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 8486529189186280128556) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 16643981384) (lf 13624729795) (lf 13624729795)) (node (lf 60480320782378) (lf 134703463465030) (lf 60480320782378) (lf 60480320782378)) (node (lf 1053941278180196404) (lf 909831583300042794) (lf 1053941278180196404) (lf 1053941278180196404)))) (node (node (node (lf 1122313) (lf 1117015862219309152) (lf 1071965570347958342) (lf 1122313)) (node (lf 26391299260428) (lf 9150666023434607001652) (lf 26391299260428) (lf 26391299260428)) (node (lf 130305886871693) (lf 126458467762266) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147495) (lf 7453277314084833198088) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 8486276978811053899804) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 9150620988537844842550) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769369) (lf 134702523547656) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260685) (lf 101164465651724) (lf 3260685) (lf 3260685))) (node (node (lf 14564139161) (lf 8043645201829859950636) (lf 14564139161) (lf 14564139161)) (node (lf 137451705688242) (lf 8265096213702441074752) (lf 137451705688242) (lf 137451705688242)) (node (lf 8634112179769926238370) (lf 1130507971080994852) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244399) (lf 7010555471708161441828) (lf 3244399) (lf 3244399))) (node (node (lf 11611185315) (lf 8043600170231632674868) (lf 11611185315) (lf 11611185315)) (node (lf 125908377247941) (lf 1117019159478976584) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177901) (lf 1103490773510832196) (lf 16175177901) (lf 16175177901)) (node (lf 981886979388424203) (lf 7305793455477668479024) (lf 981886979388424203) (lf 981886979388424203))))) (node (node (node (node (lf 548899) (lf 1138760) (lf 1071964475802632260) (lf 548899)) (node (lf 10847144912192639614982) (lf 1053941275965325364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035941177349128326) (lf 8855419052257054507084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080995317913796782) (lf 1130534363252768862) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 42334217805837) (lf 7084369463003828371480) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 12214403126) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 8486511200076538052698) (lf 16040714443) (lf 16040714443)) (node (lf 9445854497302812229816) (lf 7969876220142187741192) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14295474323) (lf 9150503880653881835548) (lf 14295474323) (lf 14295474323)) (node (lf 105015777091751) (lf 8412634134196832010298) (lf 105015777091751) (lf 105015777091751)) (node (lf 51683154018330) (lf 1130494775330652172) (lf 51683154018330) (lf 51683154018330)) (node (lf 3178789) (lf 828752501456273430) (lf 3178789) (lf 3178789))) (node (node (lf 1946370060) (lf 8855355984270085161004) (lf 1946370060) (lf 1946370060)) (node (lf 105565935583406) (lf 9150611986836148224064) (lf 105565935583406) (lf 105565935583406)) (node (lf 16040911075) (lf 137999850012710) (lf 16040911075) (lf 16040911075)) (node (lf 954848888546885643) (lf 828759099599880230) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 1597603) (lf 1117009265149542484) (lf 7453367415764194721854) (lf 1597603)) (node (lf 1450151) (lf 9150539922645040398388) (lf 1450151) (lf 1450151)) (node (lf 99740291233317385855918090) (lf 123159530176596) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1153054011731837104) (lf 7305604282303086018568) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7527046286980976582794) (lf 1026904284635660312) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11216124835161333661712) (lf 8043735279319965663286) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6107603027) (lf 8634112177562782056544) (lf 6107603027) (lf 6107603027)) (node (lf 7919616062) (lf 675616912738271244) (lf 7919616062) (lf 7919616062))) (node (node (lf 954862087519223940) (lf 9150666010240467468316) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12416639157) (lf 8412697184591615311930) (lf 12416639157) (lf 12416639157)) (node (lf 123160269373646) (lf 1130500273559961622) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244337) (lf 882787995705966614) (lf 3244337) (lf 3244337))) (node (node (lf 15100780689) (lf 136350985551916) (lf 15100780689) (lf 15100780689)) (node (lf 1153027620231119024) (lf 1008922871206674504) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2040039) (lf 1130507971886301232) (lf 2040039) (lf 2040039)) (node (lf 1053936877918584843) (lf 972868784883367974) (lf 1053936877918584843) (lf 1053936877918584843)))) (node (node (node (lf 1351813) (lf 1008926169741606923) (lf 8191246189211708604484) (lf 1351813)) (node (lf 90067113590792198824411146) (lf 8634085131775761973300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478159274122) (lf 8486529211176512684116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056403) (lf 7969741112153366380552) (lf 2056403) (lf 2056403))) (node (node (lf 927837190414745734) (lf 131951596797976) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 8855301943827497320592) (lf 8486484158687564480566) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916741) (lf 1103458883646619656) (lf 14295916741) (lf 14295916741)) (node (lf 3293443) (lf 909804095509184524) (lf 3293443) (lf 3293443))) (node (node (lf 10268893321) (lf 9150404810258172526636) (lf 10268893321) (lf 10268893321)) (node (lf 16711622809) (lf 954868679756546112) (lf 16711622809) (lf 16711622809)) (node (lf 7181475939) (lf 1130511268944838682) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 972878684917268506) (lf 3195211) (lf 3195211))) (node (node (lf 6644129827) (lf 8634112148975479734316) (lf 6644129827) (lf 6644129827)) (node (lf 15235375299) (lf 1117012562409111624) (lf 15235375299) (lf 15235375299)) (node (lf 130307900334283) (lf 16845832272) (lf 130307900334283) (lf 130307900334283)) (node (lf 1116991672963498036) (lf 891820483057057834) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 79791760533807327459983364) (lf 1117018061242564708) (lf 1071967769371213898) (lf 79791760533807327459983364)) (node (lf 129754184655012) (lf 8043618185729653817398) (lf 129754184655012) (lf 129754184655012)) (node (lf 129756131049612) (lf 125359358771296) (lf 129756131049612) (lf 129756131049612)) (node (lf 7986798647) (lf 855785093397463048) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422740499) (lf 8486313007608072929308) (lf 3422740499) (lf 3422740499)) (node (lf 6863008549520194945170) (lf 7822284280641524072506) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709622493337) (lf 1130511267736879112) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211535) (lf 7231979437793722482700) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 9150449846254446313516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 119859653066816) (lf 1564735) (lf 1564735)) (node (lf 6778798116) (lf 1130514568150859812) (lf 6778798116) (lf 6778798116)) (node (lf 3187075) (lf 972878685588357156) (lf 3187075) (lf 3187075))) (node (node (lf 125906229436579) (lf 9150404814656219037748) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276964839618) (lf 116561923440716) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8855504637150434525356) (lf 1130522266879852612) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 1053944576715079738) (lf 7969885249331675054128) (lf 1053944576715079738) (lf 1053944576715079738))))) (node (node (node (node (lf 1204357) (lf 981896874993221643) (lf 999907981276201030) (lf 1204357)) (node (lf 12282290339) (lf 8265060178308352278580) (lf 12282290339) (lf 12282290339)) (node (lf 48933703852103) (lf 8634085144969901506636) (lf 48933703852103) (lf 48933703852103)) (node (lf 1076488969238724782) (lf 828739306377019400) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 95117487743109) (lf 8855256894083166552088) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040583343) (lf 1035927976699035702) (lf 16040583343) (lf 16040583343)) (node (lf 1071978770998051014) (lf 8486529214475047567450) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2105595) (lf 891787498379329544) (lf 2105595) (lf 2105595))) (node (node (lf 14295474329) (lf 9150539909450900865052) (lf 14295474329) (lf 14295474329)) (node (lf 105015642841239) (lf 8265096210403906191418) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 138001058463756) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 101165136429078) (lf 3162407) (lf 3162407))) (node (node (lf 10537361549) (lf 8265096202707324796972) (lf 10537361549) (lf 10537361549)) (node (lf 4362584112) (lf 9150666030031676768320) (lf 4362584112) (lf 4362584112)) (node (lf 16040911015) (lf 138000520839210) (lf 16040911015) (lf 16040911015)) (node (lf 1026906483658555403) (lf 909828290939273254) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 2483101701) (lf 15033491552) (lf 891817185193279550) (lf 2483101701)) (node (lf 12416589989) (lf 126455917625396) (lf 12416589989) (lf 12416589989)) (node (lf 129206509478091) (lf 131955623329876) (lf 129206509478091) (lf 129206509478091)) (node (lf 811091) (lf 6493992579054663139336) (lf 811091) (lf 811091))) (node (node (lf 253959) (lf 8265060162915189489688) (lf 253959) (lf 253959)) (node (lf 12953460911) (lf 8634031089679745056822) (lf 12953460911) (lf 12953460911)) (node (lf 14295916739) (lf 9150639026026098540640) (lf 14295916739) (lf 14295916739)) (node (lf 17249018049) (lf 693631311247785996) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256632915856673923078) (lf 8486313016404165951532) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 136902151184567) (lf 8412724206189379584058) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690018385) (lf 1130514567211335702) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309887) (lf 1071939182068891670) (lf 3309887) (lf 3309887))) (node (node (lf 15101075609) (lf 8634058105779951190060) (lf 15101075609) (lf 15101075609)) (node (lf 5033746499) (lf 1080980466318344264) (lf 5033746499) (lf 5033746499)) (node (lf 2040049) (lf 1130514568956166192) (lf 2040049) (lf 2040049)) (node (lf 1116987274916986924) (lf 972874282441244714) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 73735) (lf 1080983764853276683) (lf 999906875724660804) (lf 73735)) (node (lf 1417261) (lf 8634103146174271488052) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 8634112170965712289876) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 891787497708011528) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 8634058094784834912280) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 8412724203990356328502) (lf 3557187619) (lf 3557187619)) (node (lf 53332287332425) (lf 1130488177992351752) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211529) (lf 828759097855049740) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007063) (lf 7822257251347178405932) (lf 119309428007063) (lf 119309428007063)) (node (lf 34638576115739) (lf 7822338327135587500096) (lf 34638576115739) (lf 34638576115739)) (node (lf 15772459235) (lf 137999044706330) (lf 15772459235) (lf 15772459235)) (node (lf 3244369) (lf 972862187813601306) (lf 3244369) (lf 3244369))) (node (node (lf 12013854883) (lf 9150638997438796218412) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 1080987063388209224) (lf 46734412161093) (lf 46734412161093)) (node (lf 1126029664987136202) (lf 138004682702958) (lf 1126029664987136202) (lf 1126029664987136202)) (node (lf 1008906378532012043) (lf 999917870841004074) (lf 1008906378532012043) (lf 1008906378532012043)))) (node (node (node (lf 10268844169) (lf 1080992560946429963) (lf 10268844169) (lf 10268844169)) (node (lf 1433647) (lf 8855274924974350483510) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 136354475212896) (lf 5436465227) (lf 5436465227)) (node (lf 136356019617974) (lf 101164197216264) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1237139) (lf 9150404801462079504412) (lf 1237139) (lf 1237139)) (node (lf 3557179428) (lf 8486367067296275890234) (lf 3557179428) (lf 3557179428)) (node (lf 123159866671256) (lf 1130514566271811592) (lf 123159866671256) (lf 123159866671256)) (node (lf 3162391) (lf 8781505939988143390732) (lf 3162391) (lf 3162391))) (node (node (lf 102814874558611) (lf 981879282807144492) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362592311) (lf 128655746220096) (lf 4362592311) (lf 4362592311)) (node (lf 15369789605) (lf 1130534359360454692) (lf 15369789605) (lf 15369789605)) (node (lf 774702707851493400) (lf 855774094523088932) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 12148056197) (lf 864790089333997620) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172895966150788) (lf 8486457149184428113996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856929871) (lf 134703462613062) (lf 62129856929871) (lf 62129856929871)) (node (lf 1116994971498381370) (lf 882809992917844030) (lf 1116994971498381370) (lf 1116994971498381370)))))) (node (node (node (node (node (lf 155653) (lf 1008911876090232843) (lf 999903583229689918) (lf 155653)) (node (lf 125906229436549) (lf 918833285130944564) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 123158993305676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110620845065368920025317422) (lf 138002265931850) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 352267) (lf 702645109585575960) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 8043645207327418089526) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 128658296356966) (lf 6375989323) (lf 6375989323)) (node (lf 991320) (lf 7305766411889671651336) (lf 991320) (lf 991320))) (node (node (lf 12013723795) (lf 8412580074508629049372) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319140) (lf 12482838586) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1794139) (lf 1103503963624030216) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 972854491232206860) (lf 3326231) (lf 3326231))) (node (node (lf 981870491076804746) (lf 1116987273641525292) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 96111964126363120197550110) (lf 8634058116775067467840) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892455) (lf 138001058676774) (lf 1892455) (lf 1892455)) (node (lf 774704900767711243) (lf 7969876235535350530084) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1335431) (lf 1080976068271767563) (lf 118759604551760) (lf 1335431)) (node (lf 8486322024707295297670) (lf 9150503893848021368884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 9150611993433217990732) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129789599792) (lf 7969624018563054534664) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 95118293049477) (lf 8412580072309605793816) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695672337) (lf 8043699250522946633782) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192777) (lf 8855473103149164445786) (lf 62128917192777) (lf 62128917192777)) (node (lf 140754267570412) (lf 7969903241739952013320) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 14295474309) (lf 8634058096983858167836) (lf 14295474309) (lf 14295474309)) (node (lf 7010591510958326464662) (lf 119859250413626) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 137998105182220) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326247) (lf 909828289865531414) (lf 3326247) (lf 3326247))) (node (node (lf 4228112407) (lf 9150539918246993887276) (lf 4228112407) (lf 4228112407)) (node (lf 12953575609) (lf 1026932871938015304) (lf 12953575609) (lf 12953575609)) (node (lf 135805189808295) (lf 138002265882666) (lf 135805189808295) (lf 135805189808295)) (node (lf 1116978478823964700) (lf 7231979452087373643814) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 9463472261) (lf 15436177510) (lf 1071961172301447230) (lf 9463472261)) (node (lf 12416589961) (lf 8412697181293080428596) (lf 12416589961) (lf 12416589961)) (node (lf 129206509461699) (lf 8855419056655101018196) (lf 129206509461699) (lf 129206509461699)) (node (lf 2007267) (lf 7969732104954111623176) (lf 2007267) (lf 2007267))) (node (node (lf 1433745) (lf 8043735262827291246616) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 125356540198966) (lf 106114751766673) (lf 106114751766673)) (node (lf 48384216547396) (lf 8855491123045232099428) (lf 48384216547396) (lf 48384216547396)) (node (lf 3187075) (lf 7969732107153134878732) (lf 3187075) (lf 3187075))) (node (node (lf 100065759912070) (lf 7084369473998944649260) (lf 100065759912070) (lf 100065759912070)) (node (lf 106115288703129) (lf 8634112156672061128762) (lf 106115288703129) (lf 106115288703129)) (node (lf 141302345490649) (lf 1130493676758532122) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162439) (lf 909811792090578970) (lf 3162439) (lf 3162439))) (node (node (lf 123158188490896) (lf 8634085127377715462188) (lf 123158188490896) (lf 123158188490896)) (node (lf 13624713411) (lf 15435874376) (lf 13624713411) (lf 13624713411)) (node (lf 58830516477995) (lf 1130534360165761072) (lf 58830516477995) (lf 58830516477995)) (node (lf 918833285130780683) (lf 122058139484202) (lf 918833285130780683) (lf 918833285130780683)))) (node (node (node (lf 1237127) (lf 1053965467436007520) (lf 8191264204709729747014) (lf 1237127)) (node (lf 26391299309604) (lf 9150620987438333214772) (lf 26391299309604) (lf 26391299309604)) (node (lf 43985633050636) (lf 9150666041026793046100) (lf 43985633050636) (lf 43985633050636)) (node (lf 2007221) (lf 7010555456314998652936) (lf 2007221) (lf 2007221))) (node (node (lf 1187981) (lf 9150611964845915668504) (lf 1187981) (lf 1187981)) (node (lf 12148170915) (lf 8855464076158700388406) (lf 12148170915) (lf 12148170915)) (node (lf 66526426865689) (lf 137997836435464) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 882806691430170636) (lf 3178765) (lf 3178765))) (node (node (lf 14564139161) (lf 9150422824656682041388) (lf 14564139161) (lf 14564139161)) (node (lf 34088820228122) (lf 9150503900445091135552) (lf 34088820228122) (lf 34088820228122)) (node (lf 15504007331) (lf 137999715483684) (lf 15504007331) (lf 15504007331)) (node (lf 3244383) (lf 972867685371428900) (lf 3244383) (lf 3244383))) (node (node (lf 55528894275589) (lf 7527091336166825705524) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747289283) (lf 1117018059967332424) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906726061) (lf 1130522266477199422) (lf 15906726061) (lf 15906726061)) (node (lf 918836583665713163) (lf 1071957878195994672) (lf 918836583665713163) (lf 918836583665713163))))) (node (node (node (node (lf 286731) (lf 112159514787912) (lf 107764488208452) (lf 286731)) (node (lf 56628540203047) (lf 1008905279020531764) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035941177349128326) (lf 136353133035596) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411994831) (lf 138003608223824) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1663115) (lf 98966247473176) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 8855301946572114755638) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 136355146301546) (lf 7449862223) (lf 7449862223)) (node (lf 17249018073) (lf 7305793433487435923464) (lf 17249018073) (lf 17249018073))) (node (node (lf 12147957907) (lf 1116978477548503068) (lf 12147957907) (lf 12147957907)) (node (lf 65425170161703) (lf 1116994970222919738) (lf 65425170161703) (lf 65425170161703)) (node (lf 50033349713947) (lf 1130488178260787212) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 8191048005539336503318) (lf 3277083) (lf 3277083))) (node (node (lf 1946370060) (lf 8265060173910305767468) (lf 1946370060) (lf 1946370060)) (node (lf 105015911309487) (lf 9150593972437638709312) (lf 105015911309487) (lf 105015911309487)) (node (lf 65427854647335) (lf 1130512369261789222) (lf 65427854647335) (lf 65427854647335)) (node (lf 864776894657298443) (lf 792724797103882278) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1597579) (lf 981901273039798283) (lf 1071975470918910040) (lf 1597579)) (node (lf 1368229) (lf 8486457135990288580660) (lf 1368229) (lf 1368229)) (node (lf 58829979607107) (lf 9150639015030982262860) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175194289) (lf 675614716265152520) (lf 16175194289) (lf 16175194289))) (node (node (lf 6346382602072256233604) (lf 954846689523990552) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124826914795126800) (lf 8855355989767643299894) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901350691461298487312) (lf 8486529217773582450784) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7449862207) (lf 8191327221019652587528) (lf 7449862207) (lf 7449862207))) (node (node (lf 954848893111255172) (lf 8855473069064303984668) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 9076653869361651826838) (lf 131953878499386) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025195727) (lf 1130493676490096662) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309867) (lf 1071957876451164182) (lf 3309867) (lf 3309867))) (node (node (lf 12953297049) (lf 126455380754476) (lf 12953297049) (lf 12953297049)) (node (lf 12953526449) (lf 1117004865827602504) (lf 12953526449) (lf 12953526449)) (node (lf 1892581) (lf 138004682096682) (lf 1892581) (lf 1892581)) (node (lf 11543863340) (lf 7969876236634862157862) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1155205) (lf 16644104312) (lf 7453376426261984362564) (lf 1155205)) (node (lf 828759099600830600) (lf 9150566944242804670516) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8634004080183119200394) (lf 8634085149367948017748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023635) (lf 7305658325498614562824) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 123155503644696) (lf 1433735) (lf 1433735)) (node (lf 16174817457) (lf 136351656640566) (lf 16174817457) (lf 16174817457)) (node (lf 5906276420) (lf 9150639029324633423974) (lf 5906276420) (lf 5906276420)) (node (lf 3252619) (lf 101164465340428) (lf 3252619) (lf 3252619))) (node (node (lf 1253527) (lf 8412535047308448284716) (lf 1253527) (lf 1253527)) (node (lf 12953526425) (lf 9150639005135377612858) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668568) (lf 1130500273828397082) (lf 140752589668568) (lf 140752589668568)) (node (lf 3293511) (lf 891813891624452122) (lf 3293511) (lf 3293511))) (node (node (lf 2885984291) (lf 8634103141776224976940) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 1008926169741606984) (lf 14161600707) (lf 14161600707)) (node (lf 58830449360938) (lf 138001998348358) (lf 58830449360938) (lf 58830449360938)) (node (lf 1080962874132037643) (lf 104458973855786) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 40133852209157) (lf 1053967664244621323) (lf 8191327255104513048646) (lf 40133852209157)) (node (lf 130304007577741) (lf 837769591081353270) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 128657491050586) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147447) (lf 792708306576998408) (lf 8121147447) (lf 8121147447))) (node (node (lf 1450129) (lf 8633850931400998748188) (lf 1450129) (lf 1450129)) (node (lf 12282388627) (lf 9150639002936354357302) (lf 12282388627) (lf 12282388627)) (node (lf 66526426767385) (lf 138001058430984) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293453) (lf 972878683977744396) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 8412580083304722071596) (lf 1269787) (lf 1269787)) (node (lf 137451705688218) (lf 8412670166292385923136) (lf 137451705688218) (lf 137451705688218)) (node (lf 1876069) (lf 1103489671851704356) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 7969786163542802956324) (lf 3285391) (lf 3285391))) (node (node (lf 12148056227) (lf 8264961099116549947444) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289221) (lf 1080992560946430024) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676941) (lf 1130512371275055172) (lf 15906676941) (lf 15906676941)) (node (lf 981886982677020730) (lf 882802289357127728) (lf 981886982677020730) (lf 981886982677020730))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154362794056) (lf 909835988728627270) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 1116991671688036404) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453701) (lf 9150566957436944203852) (lf 44535120453701) (lf 44535120453701)) (node (lf 8855513644349823500462) (lf 6051162634893771505672) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 80999653353768227677749252) (lf 8043600154838469885976) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 981884780365283382) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 8634085152666482901082) (lf 14966972615) (lf 14966972615)) (node (lf 2056427) (lf 8191237149027105013768) (lf 2056427) (lf 2056427))) (node (node (lf 14295670931) (lf 116558702215196) (lf 14295670931) (lf 14295670931)) (node (lf 105015777091735) (lf 8855355991966666555450) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033282596890) (lf 137998104870924) (lf 50033282596890) (lf 50033282596890)) (node (lf 3195173) (lf 828753600967917590) (lf 3195173) (lf 3195173))) (node (node (lf 237580) (lf 9150503889449974857772) (lf 237580) (lf 237580)) (node (lf 105565935550638) (lf 8634112159970596012096) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504007367) (lf 1130525563401519142) (lf 15504007367) (lf 15504007367)) (node (lf 10470121500) (lf 855785095410728998) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 7158066364012550996100) (lf 14630838362) (lf 882809985938522174) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 119858847760436) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385788735498) (lf 125358553464916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 693629114774667272) (lf 974947) (lf 974947))) (node (node (lf 7527046286980775231620) (lf 1035911484024619032) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702701) (lf 8265096208204882935862) (lf 11879702701) (lf 11879702701)) (node (lf 6107586627) (lf 8855473106447699329120) (lf 6107586627) (lf 6107586627)) (node (lf 7382745150) (lf 6493929530858903093260) (lf 7382745150) (lf 7382745150))) (node (node (lf 954862087519273092) (lf 7527082324569524437036) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 136901614297269) (lf 8486484160886587736122) (lf 136901614297269) (lf 136901614297269)) (node (lf 15034212558) (lf 138001058545686) (lf 15034212558) (lf 15034212558)) (node (lf 3309873) (lf 891795194960723990) (lf 3309873) (lf 3309873))) (node (node (lf 15101075613) (lf 8265123224305089069100) (lf 15101075613) (lf 15101075613)) (node (lf 1597507) (lf 1026937269984591944) (lf 1597507) (lf 1597507)) (node (lf 16712081637) (lf 1103489672657010736) (lf 16712081637) (lf 16712081637)) (node (lf 1053936880133685292) (lf 8191327237512327004198) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 1613957) (lf 1008926172627337306) (lf 8781541999571487998020) (lf 1613957)) (node (lf 90068884478223274941366282) (lf 8855446060660679245876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 8634103163766457532500) (lf 1679437) (lf 1679437)) (node (lf 2056371) (lf 8781397851398063046664) (lf 2056371) (lf 2056371))) (node (node (lf 1187857) (lf 136349643374616) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 8634058111277509328950) (lf 1466419) (lf 1466419)) (node (lf 14564368581) (lf 1130480481410842632) (lf 14564368581) (lf 14564368581)) (node (lf 3318163) (lf 972854491231895564) (lf 3318163) (lf 3318163))) (node (node (lf 12416393367) (lf 7084387488397454164012) (lf 12416393367) (lf 12416393367)) (node (lf 9150449853405433594008) (lf 12885491776) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6778806339) (lf 1130512368456482842) (lf 6778806339) (lf 6778806339)) (node (lf 3293515) (lf 999900282681540634) (lf 3293515) (lf 3293515))) (node (node (lf 11208532131) (lf 8855473077860397006892) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 1026943867054456904) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224444023324234498250) (lf 134704671424600) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 837769595577647158) (lf 972885277557686314) (lf 837769595577647158) (lf 837769595577647158)))) (node (node (node (lf 9740205138888510980100) (lf 1053968763756265479) (lf 999917870841004112) (lf 9740205138888510980100)) (node (lf 129754184654988) (lf 8412553067204515938358) (lf 129754184654988) (lf 129754184654988)) (node (lf 1062962225558880396) (lf 126458870415456) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130791) (lf 882806691161735176) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570224147) (lf 9150395794262824747036) (lf 5570224147) (lf 5570224147)) (node (lf 1482805) (lf 105565599039546) (lf 1482805) (lf 1482805)) (node (lf 136903762026649) (lf 1103490769484300296) (lf 136903762026649) (lf 136903762026649)) (node (lf 3244303) (lf 7453340366678639755276) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 918828887084433452) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 123158187999296) (lf 35738356244535) (lf 35738356244535)) (node (lf 55531914428452) (lf 134701180911652) (lf 55531914428452) (lf 55531914428452)) (node (lf 3219847) (lf 999900283352629284) (lf 3219847) (lf 3219847))) (node (node (lf 12148121765) (lf 7084387492795500675124) (lf 12148121765) (lf 12148121765)) (node (lf 954875284410613892) (lf 8043735291414593568844) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1957999) (lf 1130525565414785092) (lf 1957999) (lf 1957999)) (node (lf 1080966172666970123) (lf 972874282441506864) (lf 1080966172666970123) (lf 1080966172666970123))))) (node (node (node (node (lf 1335429) (lf 1008918473160097803) (lf 1071965575314260038) (lf 1335429)) (node (lf 12282355879) (lf 8412634130898297126964) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 9150593979034708475980) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974385) (lf 7231754255613330292744) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787525) (lf 9150404799263056248856) (lf 112709673787525) (lf 112709673787525)) (node (lf 1071961176731410598) (lf 1080963973643829302) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 44535523156041) (lf 8634103167064992415834) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056429) (lf 7969885227341442498568) (lf 2056429) (lf 2056429))) (node (node (lf 12147957893) (lf 123155772080156) (lf 12147957893) (lf 12147957893)) (node (lf 100617327796375) (lf 8412670162993851039802) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331868874) (lf 1130507969470382092) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211559) (lf 909809593067323414) (lf 3211559) (lf 3211559))) (node (node (lf 1286285) (lf 8412670155297269645356) (lf 1286285) (lf 1286285)) (node (lf 532542) (lf 954875276826345544) (lf 532542) (lf 532542)) (node (lf 16577781959) (lf 16845832234) (lf 16577781959) (lf 16577781959)) (node (lf 1053928081825431563) (lf 101166210482214) (lf 1053928081825431563) (lf 1053928081825431563)))) (node (node (node (lf 4630585349) (lf 15033171979) (lf 7969885257028256448574) (lf 4630585349)) (node (lf 1450149) (lf 128654940913716) (lf 1450149) (lf 1450149)) (node (lf 120410282221763) (lf 136353669906516) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 828752500516749320) (lf 811059) (lf 811059))) (node (node (lf 385055) (lf 8412634115505134338072) (lf 385055) (lf 385055)) (node (lf 132504104607919) (lf 8855392018564662329398) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916691) (lf 9150666047623862812768) (lf 14295916691) (lf 14295916691)) (node (lf 17248952545) (lf 6493947545257412608012) (lf 17248952545) (lf 17248952545))) (node (node (lf 10256632915856606773254) (lf 8633886968994110799916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639129) (lf 8855446063959214129210) (lf 12416639129) (lf 12416639129)) (node (lf 53332622901328) (lf 137998776270870) (lf 53332622901328) (lf 53332622901328)) (node (lf 3350935) (lf 738675004102967322) (lf 3350935) (lf 3350935))) (node (node (lf 15101075601) (lf 8855419034664868462636) (lf 15101075601) (lf 15101075601)) (node (lf 5570617411) (lf 1117009263874179144) (lf 5570617411) (lf 5570617411)) (node (lf 136355549855972) (lf 134701986218032) (lf 136355549855972) (lf 136355549855972)) (node (lf 819754097556504628) (lf 107764488110122) (lf 819754097556504628) (lf 819754097556504628)))) (node (node (node (lf 188423) (lf 1080983766665396314) (lf 1071964470836330564) (lf 188423)) (node (lf 26941055131685) (lf 8855464075059188760628) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 8855473099850629562452) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056518695862450) (lf 74772159741960) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473609) (lf 9150566928849641881624) (lf 3288473609) (lf 3288473609)) (node (lf 3557187603) (lf 8855446061760190873654) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769429) (lf 1103472077786349576) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227913) (lf 7010555458514021908492) (lf 3227913) (lf 3227913))) (node (node (lf 1253513) (lf 8043618180232095678508) (lf 1253513) (lf 1253513)) (node (lf 34638576050203) (lf 112163071557696) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 1130525562596212762) (lf 15369789635) (lf 15369789635)) (node (lf 3293521) (lf 747687700915863588) (lf 3293521) (lf 3293521))) (node (node (lf 15235080355) (lf 9150666019036560490540) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 1117015860944044104) (lf 55530505183301) (lf 55530505183301)) (node (lf 1126030764498763978) (lf 1130511271360757822) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 1008906381418037302) (lf 882806693846089776) (lf 1008906381418037302) (lf 1008906381418037302)))) (node (node (node (lf 684626317392527492) (lf 1117021358502264843) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288719403) (lf 9150422830154240180278) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 126459138850916) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 972878683709308936) (lf 2039929) (lf 2039929))) (node (node (lf 1269907) (lf 9150422815860589019164) (lf 1269907) (lf 1269907)) (node (lf 434212) (lf 8633941019886220738618) (lf 434212) (lf 434212)) (node (lf 1117015867454554264) (lf 134699301863432) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3211543) (lf 7305793435686459179020) (lf 3211543) (lf 3211543))) (node (node (lf 120407060603027) (lf 1008900880974020652) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592303) (lf 131954281152576) (lf 4362592303) (lf 4362592303)) (node (lf 15906676933) (lf 137999849701414) (lf 15906676933) (lf 15906676933)) (node (lf 810731505138958360) (lf 7969849213937586257956) (lf 810731505138958360) (lf 810731505138958360))) (node (node (lf 15369412773) (lf 7822284277342989189172) (lf 15369412773) (lf 15369412773)) (node (lf 1026937276964839556) (lf 8634031101774372962380) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7584211047) (lf 138001997496390) (lf 7584211047) (lf 7584211047)) (node (lf 918839882200645643) (lf 891817192172601406) (lf 918839882200645643) (lf 918839882200645643)))))) (node (node (node (node (node (lf 286725) (lf 1026926277217255488) (lf 1071961177267748926) (lf 286725)) (node (lf 8412526040113556504708) (lf 954862082686779444) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736546106405347334) (lf 125358016593996) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 132507192090855) (lf 1130525565817438282) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 614411) (lf 774702703623634968) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 8412580088802280210486) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 131956831289446) (lf 7449731147) (lf 7449731147)) (node (lf 17249018103) (lf 855758701360300040) (lf 17249018103) (lf 17249018103))) (node (node (lf 14161207443) (lf 8633941003393546321948) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 981886979388538938) (lf 1499191) (lf 1499191)) (node (lf 52232909905995) (lf 1130525561388253192) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162395) (lf 8781623033578455236620) (lf 3162395) (lf 3162395))) (node (node (lf 981886983818403978) (lf 7822338316140471222316) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 106115691405495) (lf 8855419045659984740416) (lf 106115691405495) (lf 106115691405495)) (node (lf 56631493189671) (lf 1130507971215212582) (lf 56631493189671) (lf 56631493189671)) (node (lf 810733703893778460) (lf 891802891542118436) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 1597575) (lf 1117004865827602443) (lf 122058139484240) (lf 1597575)) (node (lf 11879637157) (lf 116560312827956) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852041) (lf 8634112166567665778764) (lf 48933703852041) (lf 48933703852041)) (node (lf 7583957040) (lf 828744803935240200) (lf 7583957040) (lf 7583957040))) (node (node (lf 112710479093893) (lf 8855301930079440338968) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446929) (lf 8265060179407863906358) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750363153) (lf 9150621008329054142554) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986864223) (lf 972852292208951304) (lf 7986864223) (lf 7986864223))) (node (node (lf 14295670941) (lf 8634085118581622439964) (lf 14295670941) (lf 14295670941)) (node (lf 9076653869361651925158) (lf 123157785346106) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1130525561656688652) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 101165136740374) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 119858310889516) (lf 6375596055) (lf 6375596055)) (node (lf 12953575601) (lf 1035940071326974024) (lf 12953575601) (lf 12953575601)) (node (lf 9076870067985174806694) (lf 16844980266) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 94567060275244) (lf 7969849215037097885734) (lf 94567060275244) (lf 94567060275244)))) (node (node (node (lf 1122437) (lf 15704612970) (lf 8191327250706466537534) (lf 1122437)) (node (lf 1515697) (lf 8486484157588052852788) (lf 1515697) (lf 1515697)) (node (lf 129207314800843) (lf 9150566961834990714964) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007219) (lf 747672307753074696) (lf 2007219) (lf 2007219))) (node (node (lf 1695889) (lf 8412670144302153367576) (lf 1695889) (lf 1695889)) (node (lf 132504104607917) (lf 126456051843126) (lf 132504104607917) (lf 132504104607917)) (node (lf 5906276434) (lf 9150639028225121796196) (lf 5906276434) (lf 5906276434)) (node (lf 3195139) (lf 747674506776330252) (lf 3195139) (lf 3195139))) (node (node (lf 100065692762246) (lf 100067101294636) (lf 100065692762246) (lf 100065692762246)) (node (lf 136902151184565) (lf 8855473085556978401338) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101321433) (lf 1130494776270176282) (lf 15101321433) (lf 15101321433)) (node (lf 3211591) (lf 84667764391962) (lf 3211591) (lf 3211591))) (node (node (lf 123158188458128) (lf 8855446056262632734764) (lf 123158188458128) (lf 123158188458128)) (node (lf 14161584323) (lf 15704342600) (lf 14161584323) (lf 14161584323)) (node (lf 60480320979018) (lf 138001461477438) (lf 60480320979018) (lf 60480320979018)) (node (lf 1026919677798285323) (lf 130854232637482) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 1368199) (lf 1080987063388209163) (lf 972886377069412422) (lf 1368199)) (node (lf 26391299309580) (lf 8855491096656953032756) (lf 26391299309580) (lf 26391299309580)) (node (lf 130305886871749) (lf 123159932829786) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023543) (lf 7231916385199915925512) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 6641602571436743295004) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 9150611981338590085174) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769417) (lf 1103478674856214536) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 891813890684928012) (lf 3195149) (lf 3195149))) (node (node (lf 12416393353) (lf 7822284272944942678060) (lf 12416393353) (lf 12416393353)) (node (lf 32438948806682) (lf 116561118134336) (lf 32438948806682) (lf 32438948806682)) (node (lf 15772442819) (lf 1103478676735262756) (lf 15772442819) (lf 15772442819)) (node (lf 3318163) (lf 999889283538305060) (lf 3318163) (lf 3318163))) (node (node (lf 10773132750418740527108) (lf 7822239241346715402292) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311491) (lf 1053968763756265544) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177957) (lf 1130525565012131902) (lf 16175177957) (lf 16175177957)) (node (lf 12482723851) (lf 7231979457584931782704) (lf 12482723851) (lf 12482723851))))) (node (node (node (node (lf 286739) (lf 1105992) (lf 972885284000301124) (lf 286739)) (node (lf 10846928735012479320070) (lf 1026919677798449204) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126457193447558) (lf 8412697194487219961932) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407411994799) (lf 138004682096720) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1155085) (lf 9150395792063801491480) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 9150449851752004452406) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 136355548954736) (lf 13893198023) (lf 13893198023)) (node (lf 17249018041) (lf 7453367386077380771848) (lf 17249018041) (lf 17249018041))) (node (node (lf 14295441555) (lf 8412634117704157593628) (lf 14295441555) (lf 14295441555)) (node (lf 531458844581576742) (lf 7822338323837052616762) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 51683154083914) (lf 1130493675819008012) (lf 51683154083914) (lf 51683154083914)) (node (lf 3293467) (lf 738672805079711766) (lf 3293467) (lf 3293467))) (node (node (lf 237594) (lf 8412634126500250615852) (lf 237594) (lf 237594)) (node (lf 864796144299327662) (lf 8634103152771341254720) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 531485236082262086) (lf 1130514568285077542) (lf 531485236082262086) (lf 531485236082262086)) (node (lf 85766739034123) (lf 101166210170918) (lf 85766739034123) (lf 85766739034123)))) (node (node (node (lf 1335443) (lf 1026937269984591883) (lf 1071978769453793374) (lf 1335443)) (node (lf 12416589991) (lf 8634031088580233429044) (lf 12416589991) (lf 12416589991)) (node (lf 99739700883462732043010058) (lf 9150666036628746534988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177905) (lf 7969669054559328321544) (lf 16175177905) (lf 16175177905))) (node (node (lf 7526974222789667537028) (lf 10201137176) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91882494649641645491191824) (lf 9150503894947532996662) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553901350691461298454544) (lf 8634103170363527299168) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7919747166) (lf 8781623031379431981064) (lf 7919747166) (lf 7919747166))) (node (node (lf 954862087519273106) (lf 9150620974244193681436) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 9076653868811560468630) (lf 136351925076026) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269373646) (lf 1130494776001740822) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178801) (lf 8191210135125922136086) (lf 3178801) (lf 3178801))) (node (node (lf 15100780697) (lf 128654404042796) (lf 15100780697) (lf 15100780697)) (node (lf 17248559289) (lf 14227767368) (lf 17248559289) (lf 17248559289)) (node (lf 16712081639) (lf 134702523875376) (lf 16712081639) (lf 16712081639)) (node (lf 1008900880973791243) (lf 891803991053746214) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 11074117765) (lf 16643981323) (lf 891820483728162884) (lf 11074117765)) (node (lf 58827831877675) (lf 8412724202890844700724) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456714) (lf 8855446078252865290324) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023603) (lf 7453232278088559411208) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 126454038577176) (lf 1695879) (lf 1695879)) (node (lf 16174686353) (lf 8265123229802647207990) (lf 16174686353) (lf 16174686353)) (node (lf 119311307530437) (lf 9150666050922397696102) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260675) (lf 855760899175432204) (lf 3260675) (lf 3260675))) (node (node (lf 10268893321) (lf 8633895976193365557292) (lf 10268893321) (lf 10268893321)) (node (lf 16711688377) (lf 9150666026733141884986) (lf 16711688377) (lf 16711688377)) (node (lf 1859683) (lf 138001058578458) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 909828290133966874) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 8855464070661142249516) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 1026940568519524424) (lf 15235342531) (lf 15235342531)) (node (lf 131407546245347) (lf 138002266783818) (lf 131407546245347) (lf 131407546245347)) (node (lf 1116991672695062580) (lf 972881979022753834) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 40133852274697) (lf 1080989262411497483) (lf 8781623065464292442182) (lf 40133852274697)) (node (lf 130303739076749) (lf 7822257256844736544822) (lf 130303739076749) (lf 130303739076749)) (node (lf 129756131049668) (lf 131956025983066) (lf 129756131049668) (lf 129756131049668)) (node (lf 974951) (lf 7969786148149640167432) (lf 974951) (lf 974951))) (node (node (lf 1204243) (lf 9150359765465805717532) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 9150666024534118629430) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210304249880) (lf 1130507969201946632) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326221) (lf 999900281742016524) (lf 3326221) (lf 3326221))) (node (node (lf 50031738724379) (lf 8633941012189639344172) (lf 50031738724379) (lf 50031738724379)) (node (lf 137451504287898) (lf 8634031095177303195712) (lf 137451504287898) (lf 137451504287898)) (node (lf 55531981545509) (lf 1103490771363348516) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342703) (lf 882806693040783396) (lf 3342703) (lf 3342703))) (node (node (lf 15369281699) (lf 8412535051706494795828) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311429) (lf 1117021358502264904) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676909) (lf 138001863278660) (lf 15906676909) (lf 15906676909)) (node (lf 1035930177937129530) (lf 7969876242132420296752) (lf 1035930177937129530) (lf 1035930177937129530))))) (node (node (node (node (lf 1106053) (lf 13690830859) (lf 108863999836230) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 7822338320538517733428) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 8412724216084984234060) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080995317913600174) (lf 630578717441228808) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 81000833945388945089052676) (lf 8412535036313332006936) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 1008906378532159542) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 8855446081551400173658) (lf 16040714439) (lf 16040714439)) (node (lf 2056411) (lf 8781532959386884407304) (lf 2056411) (lf 2056411))) (node (node (lf 10537345157) (lf 8412670146501176623132) (lf 10537345157) (lf 10537345157)) (node (lf 135802505339063) (lf 9150503897146556252218) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066907) (lf 1103478675124649996) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227941) (lf 747680006884605974) (lf 3227941) (lf 3227941))) (node (node (lf 1286299) (lf 116559775957036) (lf 1286299) (lf 1286299)) (node (lf 105015844192430) (lf 9150620994035402981440) (lf 105015844192430) (lf 105015844192430)) (node (lf 16577847527) (lf 1103512761730449446) (lf 16577847527) (lf 16577847527)) (node (lf 981870486713761803) (lf 882806693175001126) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 1089541) (lf 14630469643) (lf 7969876249829001691198) (lf 1089541)) (node (lf 1515687) (lf 123157382692916) (lf 1515687) (lf 1515687)) (node (lf 113813212455107) (lf 126458065109076) (lf 113813212455107) (lf 113813212455107)) (node (lf 974931) (lf 7969687068957837836296) (lf 974931) (lf 974931))) (node (node (lf 253969) (lf 1080947480969412632) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 8412670160794827784246) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586579) (lf 9150621011627589025888) (lf 6107586579) (lf 6107586579)) (node (lf 17249018097) (lf 828744804203675660) (lf 17249018097) (lf 17249018097))) (node (node (lf 84022336846697872777953286) (lf 8043591158634331406380) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953526455) (lf 8634058113476532584506) (lf 12953526455) (lf 12953526455)) (node (lf 14967062734) (lf 1130511268676403222) (lf 14967062734) (lf 14967062734)) (node (lf 3326257) (lf 7969885235038023893014) (lf 3326257) (lf 3326257))) (node (node (lf 12953264273) (lf 8412697176895033917484) (lf 12953264273) (lf 12953264273)) (node (lf 4765294659) (lf 1035944469373550664) (lf 4765294659) (lf 4765294659)) (node (lf 1974501) (lf 1103490772168654896) (lf 1974501) (lf 1974501)) (node (lf 1080958476085461003) (lf 101166881308714) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 13221798021) (lf 1026940568519524363) (lf 7969903274725300846660) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 9150593965840568942644) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921925) (lf 8855464092651374805076) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 792708304429465608) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 8412697165899917639704) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 8855419040162426601526) (lf 3691421747) (lf 3691421747)) (node (lf 1098997070630109380) (lf 1103464381204840456) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3350935) (lf 999876089398771724) (lf 3350935) (lf 3350935))) (node (node (lf 14563877015) (lf 837764093523214380) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 1026926274868215872) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 1103492969715548186) (lf 7181492323) (lf 7181492323)) (node (lf 3342667) (lf 8191210137324945391642) (lf 3342667) (lf 3342667))) (node (node (lf 12013838499) (lf 9150620983040286703660) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1035951066443415624) (lf 1613893) (lf 1613893)) (node (lf 1126030764565946594) (lf 138003206307928) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 12214951990) (lf 108857020432426) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 9740205143287027277830) (lf 1053968763756265483) (lf 1071975465952673872) (lf 9740205143287027277830)) (node (lf 129753983254668) (lf 8486340043499488362550) (lf 129753983254668) (lf 129753983254668)) (node (lf 129756131000460) (lf 128657893703776) (lf 129756131000460) (lf 129756131000460)) (node (lf 16712130743) (lf 891813890416492552) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422773267) (lf 7822239228152575868956) (lf 3422773267) (lf 3422773267)) (node (lf 3557179428) (lf 8043645209526441345082) (lf 3557179428) (lf 3557179428)) (node (lf 136904298930329) (lf 1130512367248523272) (lf 136904298930329) (lf 136904298930329)) (node (lf 3293455) (lf 855760900383555596) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897477251082) (lf 954857684640268332) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244511) (lf 125357211287616) (lf 35738356244511) (lf 35738356244511)) (node (lf 6778552356) (lf 137999715794980) (lf 6778552356) (lf 6778552356)) (node (lf 1105931) (lf 1071957877390688292) (lf 1105931) (lf 1105931))) (node (node (lf 11611185285) (lf 8043618184630142189620) (lf 11611185285) (lf 11611185285)) (node (lf 1026932878448541828) (lf 8265096220299510841420) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856929895) (lf 1130534361507938372) (lf 62129856929895) (lf 62129856929895)) (node (lf 1116994970222804999) (lf 8191327243009885143088) (lf 1116994970222804999) (lf 1116994970222804999))))) (node (node (node (node (lf 1597573) (lf 1008918476045942860) (lf 111063023091786) (lf 1597573)) (node (lf 15503581351) (lf 8486421107193269551156) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964745) (lf 8486529206778466173004) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856716849) (lf 7305541231908302716936) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 95118293082253) (lf 7084387477402337886232) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 1116992771199664182) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 8855464095949909688410) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105589) (lf 8191246156226359771144) (lf 2105589) (lf 2105589))) (node (node (lf 14295441541) (lf 125354795368476) (lf 14295441541) (lf 14295441541)) (node (lf 105015642742935) (lf 8486457139288823463994) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331868826) (lf 1130512367516958732) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227943) (lf 855785094336987158) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 8486457131592242069548) (lf 2080595991) (lf 2080595991)) (node (lf 4362584112) (lf 13690830920) (lf 4362584112) (lf 4362584112)) (node (lf 15503777959) (lf 138001460477994) (lf 15503777959) (lf 15503777959)) (node (lf 1080949679992307723) (lf 972878685722574886) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 2483134469) (lf 15033524320) (lf 8781541996272953114686) (lf 2483134469)) (node (lf 12416491657) (lf 131953475846196) (lf 12416491657) (lf 12416491657)) (node (lf 129206375243971) (lf 8412697198885266473044) (lf 129206375243971) (lf 129206375243971)) (node (lf 679987) (lf 7231862342004387381256) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590002182) (lf 8855355973274968883224) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460909) (lf 9150539923744552026166) (lf 12953460909) (lf 12953460909)) (node (lf 14698569923) (lf 8634112179761805312100) (lf 14698569923) (lf 14698569923)) (node (lf 17248952513) (lf 828747003226963980) (lf 17248952513) (lf 17248952513))) (node (node (lf 100615582834835) (lf 8855247897879028072492) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622839) (lf 9150593969139103825978) (lf 16711622839) (lf 16711622839)) (node (lf 6510329944) (lf 1130522263792844822) (lf 6510329944) (lf 6510329944)) (node (lf 3195205) (lf 6493992588950267789338) (lf 3195205) (lf 3195205))) (node (node (lf 105563586494608) (lf 9150566939844758159404) (lf 105563586494608) (lf 105563586494608)) (node (lf 5570650179) (lf 14630469704) (lf 5570650179) (lf 5570650179)) (node (lf 1925227) (lf 138000521101360) (lf 1925227) (lf 1925227)) (node (lf 837768496066019380) (lf 108863999754282) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 319495) (lf 1117012563684425818) (lf 8781623064364780814404) (lf 319495)) (node (lf 26941055131661) (lf 9150611980239078457396) (lf 26941055131661) (lf 26941055131661)) (node (lf 43985633099844) (lf 9150621005030519259220) (lf 43985633099844) (lf 43985633099844)) (node (lf 2040053) (lf 972852292208640008) (lf 2040053) (lf 2040053))) (node (node (lf 5435957257) (lf 8634085116382599184408) (lf 5435957257) (lf 5435957257)) (node (lf 3959873587) (lf 9150593966940080570422) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332377) (lf 1130493675550572552) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260681) (lf 792710505600253964) (lf 3260681) (lf 3260681))) (node (node (lf 1515673) (lf 8486340038001930223660) (lf 1515673) (lf 1515673)) (node (lf 32439015923739) (lf 8412634137495366893632) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789603) (lf 1130534358689366042) (lf 15369789603) (lf 15369789603)) (node (lf 3342673) (lf 828753601907441700) (lf 3342673) (lf 3342673))) (node (node (lf 1017911383462019235) (lf 6863008549512073887796) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 55531042054213) (lf 1035953265466703944) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177963) (lf 1130512370872401982) (lf 16175177963) (lf 16175177963)) (node (lf 1080963973643681803) (lf 101166881570864) (lf 1080963973643681803) (lf 1080963973643681803)))) (node (node (node (lf 1138699) (lf 1117021359777448042) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 864791188845625398) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 128658162139236) (lf 6376005711) (lf 6376005711)) (node (lf 8121139288) (lf 999900281473581064) (lf 8121139288) (lf 8121139288))) (node (node (lf 1466515) (lf 7527136358968959959068) (lf 1466515) (lf 1466515)) (node (lf 12416622771) (lf 8855301948771138011194) (lf 12416622771) (lf 12416622771)) (node (lf 136354006204568) (lf 137997836746760) (lf 136354006204568) (lf 136354006204568)) (node (lf 3227927) (lf 7969876222341210996748) (lf 3227927) (lf 3227927))) (node (node (lf 120409073885339) (lf 1026915279751938092) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576148527) (lf 136352327729216) (lf 34638576148527) (lf 34638576148527)) (node (lf 15906676901) (lf 1103478676869480486) (lf 15906676901) (lf 15906676901)) (node (lf 10201653272) (lf 8781505953182282924068) (lf 10201653272) (lf 10201653272))) (node (node (lf 15369281669) (lf 105565196386356) (lf 15369281669) (lf 15369281669)) (node (lf 1630279) (lf 8855392030659290234956) (lf 1630279) (lf 1630279)) (node (lf 7449960551) (lf 1103500669249847366) (lf 7449960551) (lf 7449960551)) (node (lf 12886007872) (lf 909831590682116158) (lf 12886007872) (lf 12886007872)))))) (node (node (node (node (node (lf 548869) (lf 1080969471201902603) (lf 891820490707484740) (lf 548869)) (node (lf 1368103) (lf 12080185396) (lf 1368103) (lf 1368103)) (node (lf 12027736546106338197510) (lf 128656551526476) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507192090831) (lf 1130534361910591562) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1155211) (lf 94568200896536) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 8486367065097252634678) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 136354877866086) (lf 6375989319) (lf 6375989319)) (node (lf 16712130777) (lf 7969849198544423469064) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013756563) (lf 10469572636) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 1035930175722291258) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909905947) (lf 1103512759717183496) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195163) (lf 828747003898052630) (lf 3195163) (lf 3195163))) (node (node (lf 981886983751221386) (lf 112161729380396) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691405487) (lf 9150566950839874437184) (lf 106115691405487) (lf 106115691405487)) (node (lf 65428391780423) (lf 1103489671985922086) (lf 65428391780423) (lf 65428391780423)) (node (lf 810733698323546123) (lf 7969885242734605287460) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 1204363) (lf 1117004867103031372) (lf 130854232637520) (lf 1204363)) (node (lf 12416508069) (lf 8265096207105371308084) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 8855473095452583051340) (lf 1663051) (lf 1663051)) (node (lf 16175194349) (lf 7231799291609604079624) (lf 16175194349) (lf 16175194349))) (node (node (lf 112711552835717) (lf 9150449835259330035736) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 8412634131997808754742) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553310987325458780586000) (lf 8855491117547673960538) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986864191) (lf 999873890375827464) (lf 7986864191) (lf 7986864191))) (node (node (lf 14295670917) (lf 9150611967044938924060) (lf 14295670917) (lf 14295670917)) (node (lf 9076653869361651925142) (lf 125356808634426) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338139) (lf 1130534357749841932) (lf 6510338139) (lf 6510338139)) (node (lf 3195179) (lf 972878684648833046) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 123156845821996) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744817) (lf 1053954470104891464) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175128805) (lf 138003205521450) (lf 16175128805) (lf 16175128805)) (node (lf 918828887084204043) (lf 7305793449980110340134) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 11074084997) (lf 16107233392) (lf 8781623061066245931070) (lf 11074084997)) (node (lf 1450121) (lf 8634058110177997701172) (lf 1450121) (lf 1450121)) (node (lf 129207314768067) (lf 8412724220483030745172) (lf 129207314768067) (lf 129207314768067)) (node (lf 2056439) (lf 828753600028393480) (lf 2056439) (lf 2056439))) (node (node (lf 1433739) (lf 9150539907251877609496) (lf 1433739) (lf 1433739)) (node (lf 132503030833297) (lf 128655075131446) (lf 132503030833297) (lf 132503030833297)) (node (lf 48384216547396) (lf 9150666049822886068324) (lf 48384216547396) (lf 48384216547396)) (node (lf 3219847) (lf 828753600296828940) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 8043600165833586163756) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 9150620990736868098106) (lf 12416622745) (lf 12416622745)) (node (lf 17248821471) (lf 134700509511706) (lf 17248821471) (lf 17248821471)) (node (lf 3227975) (lf 855785094605422618) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 9150593961442522431532) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 16107044936) (lf 15235326147) (lf 15235326147)) (node (lf 60480320978986) (lf 134703329247300) (lf 60480320978986) (lf 60480320978986)) (node (lf 1053941275965161483) (lf 882809985133166634) (lf 1053941275965161483) (lf 1053941275965161483)))) (node (node (node (lf 1630343) (lf 1117015860944044043) (lf 999907975236288582) (lf 1630343)) (node (lf 24741830492172) (lf 9150639001836842729524) (lf 24741830492172) (lf 24741830492172)) (node (lf 112713566560397) (lf 125358956118106) (lf 112713566560397) (lf 112713566560397)) (node (lf 991351) (lf 7305703361494888349704) (lf 991351) (lf 991351))) (node (node (lf 1187977) (lf 7527046286976412385308) (lf 1187977) (lf 1187977)) (node (lf 12550856883) (lf 8634112154473037873206) (lf 12550856883) (lf 12550856883)) (node (lf 53332287234073) (lf 1130500272620437512) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244301) (lf 909828289194442764) (lf 3244301) (lf 3244301))) (node (node (lf 14563877001) (lf 105564659515436) (lf 14563877001) (lf 14563877001)) (node (lf 105015911276699) (lf 8043735284817523802176) (lf 105015911276699) (lf 105015911276699)) (node (lf 15772442787) (lf 138001058660388) (lf 15772442787) (lf 15772442787)) (node (lf 3162479) (lf 828759099465662500) (lf 3162479) (lf 3162479))) (node (node (lf 10773348923200854310916) (lf 100067638165556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182403) (lf 1080990361923141704) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175177933) (lf 1130534361105285182) (lf 16175177933) (lf 16175177933)) (node (lf 12483387450) (lf 7969849220534656024624) (lf 12483387450) (lf 12483387450))))) (node (node (node (node (lf 548883) (lf 589835) (lf 999906881764573252) (lf 548883)) (node (lf 10847144907794593103878) (lf 1035926877187407924) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126457663250566) (lf 8634058123372137234508) (lf 126457663250566) (lf 126457663250566)) (node (lf 1080995317913796814) (lf 1130534362850115672) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 42333143932933) (lf 6863008534118911098904) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879702695) (lf 954863182198407222) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 8412724223781565628506) (lf 14966972619) (lf 14966972619)) (node (lf 16711884985) (lf 882780299124572168) (lf 16711884985) (lf 16711884985))) (node (node (lf 12147990675) (lf 8633995046589074866204) (lf 12147990675) (lf 12147990675)) (node (lf 105015777091763) (lf 8043699252721969889338) (lf 105015777091763) (lf 105015777091763)) (node (lf 51683154083866) (lf 1103473177566429196) (lf 51683154083866) (lf 51683154083866)) (node (lf 3326235) (lf 6493992586751244533782) (lf 3326235) (lf 3326235))) (node (node (lf 1946370060) (lf 8486421102795223040044) (lf 1946370060) (lf 1946370060)) (node (lf 105565935583414) (lf 8855464081656258527296) (lf 105565935583414) (lf 105565935583414)) (node (lf 531485236082262054) (lf 134701315129382) (lf 531485236082262054) (lf 531485236082262054)) (node (lf 918820090991050763) (lf 909818389160345638) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1597587) (lf 1026937272601968724) (lf 7305793463174249873470) (lf 1597587)) (node (lf 11879637129) (lf 8855392017465150701620) (lf 11879637129) (lf 11879637129)) (node (lf 99740291179273090748661770) (lf 119860995244116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17248952497) (lf 828747002958528520) (lf 17248952497) (lf 17248952497))) (node (node (lf 7527046280383705464964) (lf 1008889885857742872) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124835161333678096) (lf 116560447045686) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728595) (lf 9150612004428334268512) (lf 1728595) (lf 1728595)) (node (lf 7919747134) (lf 6051207673089068548108) (lf 7919747134) (lf 7919747134))) (node (node (lf 954862087250788484) (lf 9150638988642703196188) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 106115288719541) (lf 8265123232001670463546) (lf 106115288719541) (lf 106115288719541)) (node (lf 15034212570) (lf 137998775959574) (lf 15034212570) (lf 15034212570)) (node (lf 3211569) (lf 7305793441184017317910) (lf 3211569) (lf 3211569))) (node (node (lf 12953297041) (lf 131952938975276) (lf 12953297041) (lf 12953297041)) (node (lf 17248559281) (lf 981901273039798344) (lf 17248559281) (lf 17248559281)) (node (lf 1974503) (lf 138001058758704) (lf 1974503) (lf 1974503)) (node (lf 1035922481624170540) (lf 7969885243834116915238) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 13221601413) (lf 16644137080) (lf 7969885260326791331908) (lf 13221601413)) (node (lf 58827831894059) (lf 8486511179185817124916) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058123378647646346) (lf 9150593983432754987092) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2056419) (lf 747672310303211528) (lf 2056419) (lf 2056419))) (node (node (lf 1695919) (lf 128653061865496) (lf 1695919) (lf 1695919)) (node (lf 132504104607889) (lf 8412697182392592056374) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564368595) (lf 9150666053121420951658) (lf 14564368595) (lf 14564368595)) (node (lf 3285391) (lf 891789696731267084) (lf 3285391) (lf 3285391))) (node (node (lf 14563877015) (lf 8855256905078282829868) (lf 14563877015) (lf 14563877015)) (node (lf 136902151184537) (lf 918839882200711232) (lf 136902151184537) (lf 136902151184537)) (node (lf 6913040483) (lf 1130507970409906202) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 101165405175834) (lf 3162443) (lf 3162443))) (node (node (lf 3422904355) (lf 9150611975841031946284) (lf 3422904355) (lf 3422904355)) (node (lf 14161633475) (lf 1080983764853276744) (lf 14161633475) (lf 14161633475)) (node (lf 131407546245323) (lf 16443179088) (lf 131407546245323) (lf 131407546245323)) (node (lf 1116991671687872523) (lf 1071961172301299754) (lf 1116991671687872523) (lf 1116991671687872523)))) (node (node (node (lf 9739988966106397196292) (lf 1117018060974129252) (lf 999910174259544138) (lf 9739988966106397196292)) (node (lf 96768634421388) (lf 102266795671606) (lf 96768634421388) (lf 96768634421388)) (node (lf 112713499443340) (lf 136354072559706) (lf 112713499443340) (lf 112713499443340)) (node (lf 974903) (lf 8781442887394336833544) (lf 974903) (lf 974903))) (node (node (lf 1812127763) (lf 8412526031313100505116) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 864793387868880954) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930389) (lf 1103489669972656136) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162383) (lf 1071957875780075532) (lf 3162383) (lf 3162383))) (node (node (lf 50031738740763) (lf 8855301941074556616748) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998078618) (lf 9150539929242110165056) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6778798148) (lf 1130512369127571492) (lf 6778798148) (lf 6778798148)) (node (lf 3252619) (lf 101166076264484) (lf 3252619) (lf 3252619))) (node (node (lf 125905692565667) (lf 8855256909476329340980) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 1117024657037197384) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906480301) (lf 1103500669115629636) (lf 15906480301) (lf 15906480301)) (node (lf 1053944574500093963) (lf 891809488611885104) (lf 1053944574500093963) (lf 1053944574500093963))))) (node (node (node (node (lf 1138821) (lf 13691347020) (lf 972886383511928902) (lf 1138821)) (node (lf 11745419427) (lf 112162266251316) (lf 11745419427) (lf 11745419427)) (node (lf 40136939708425) (lf 8486511192379956658252) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080995317645164718) (lf 6493884492663606050824) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000834017446539126980612) (lf 8486322012608304431128) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 1026920777310076982) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 9150593986731289870426) (lf 16040845519) (lf 16040845519)) (node (lf 2056379) (lf 7453376393276635529224) (lf 2056379) (lf 2056379))) (node (node (lf 12147990681) (lf 8634031075386093895708) (lf 12147990681) (lf 12147990681)) (node (lf 105015642841255) (lf 116560715481146) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 1130500272888872972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309861) (lf 792716001010860054) (lf 3309861) (lf 3309861))) (node (node (lf 10537361549) (lf 8043735273822407524396) (lf 10537361549) (lf 10537361549)) (node (lf 1581121) (lf 9150639008433912496192) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 1130534359494672422) (lf 16040911047) (lf 16040911047)) (node (lf 1008892084880637963) (lf 891813892429758502) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 872488965) (lf 14630871130) (lf 8781532989073698357310) (lf 872488965)) (node (lf 1368201) (lf 125356405981236) (lf 1368201) (lf 1368201)) (node (lf 120410416455883) (lf 128657088397396) (lf 120410416455883) (lf 120410416455883)) (node (lf 974899) (lf 738665108498317320) (lf 974899) (lf 974899))) (node (node (lf 647185) (lf 7822338305145354944536) (lf 647185) (lf 647185)) (node (lf 132503030849709) (lf 8486457137089800208438) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698586323) (lf 8855491120846208843872) (lf 14698586323) (lf 14698586323)) (node (lf 17249018081) (lf 6051225687487578062860) (lf 17249018081) (lf 17249018081))) (node (node (lf 10256524826167014998022) (lf 8412526040109193527340) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115288719513) (lf 8855419042361449857082) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843297) (lf 1130512368188047382) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 972859988790345750) (lf 3244351) (lf 3244351))) (node (node (lf 15100747921) (lf 8486484153190006341676) (lf 15100747921) (lf 15100747921)) (node (lf 5033730115) (lf 1053958868151468104) (lf 5033730115) (lf 5033730115)) (node (lf 2040037) (lf 1130512369932877872) (lf 2040037) (lf 2040037)) (node (lf 1116987274648551468) (lf 855780690384781354) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 1105927) (lf 1053962166686400519) (lf 972885277557784644) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 8486529193584326639668) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 9150611997831264501844) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 882780298319052808) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 8486484142194890063896) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 9150566945342316298294) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 1130485978969063432) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 1071933684510441484) (lf 3178761) (lf 3178761))) (node (node (lf 119307280507017) (lf 7527109346167288709164) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576115755) (lf 1116998268757803072) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504023779) (lf 1130514567479771162) (lf 15504023779) (lf 15504023779)) (node (lf 3178833) (lf 891797393983979546) (lf 3178833) (lf 3178833))) (node (node (lf 15235063971) (lf 8855491092258906521644) (lf 15235063971) (lf 15235063971)) (node (lf 55530505150531) (lf 1053965465221333064) (lf 55530505150531) (lf 55530505150531)) (node (lf 1126030764565946570) (lf 138003608961118) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 981884780365135883) (lf 118753162035242) (lf 981884780365135883) (lf 981884780365135883)))) (node (node (node (lf 9731907717) (lf 1080992560946429959) (lf 9731907717) (lf 9731907717)) (node (lf 1062946280693858444) (lf 8633913996089433210934) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 131956428636256) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 909828288926007304) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 8043600157037493141532) (lf 5570256915) (lf 5570256915)) (node (lf 434226) (lf 8412580091001303466042) (lf 434226) (lf 434226)) (node (lf 136354476007636) (lf 1103492968507588616) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326223) (lf 7969849200743446724620) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897410068490) (lf 11543314476) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592315) (lf 126456722931776) (lf 4362592315) (lf 4362592315)) (node (lf 15369789637) (lf 1130525563267301412) (lf 15369789637) (lf 15369789637)) (node (lf 136348502523915) (lf 7231979450987862016036) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 15369347237) (lf 9150422829054728552500) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276495052932) (lf 8412670172889455689804) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211051) (lf 1130514570432561222) (lf 7584211051) (lf 7584211051)) (node (lf 1116994970222805003) (lf 8781623053369664536624) (lf 1116994970222805003) (lf 1116994970222805003))))) (node (node (node (node (lf 1138823) (lf 1026932871938015243) (lf 972888582535184458) (lf 1138823)) (node (lf 15503646887) (lf 8633995059783214399540) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852101) (lf 8634103159368411021388) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584202832) (lf 7453115184498247565320) (lf 7584202832) (lf 7584202832))) (node (node (lf 112710479126669) (lf 105563317338136) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416605713) (lf 7822338321638029361206) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843418185) (lf 9150612001129799385178) (lf 62127843418185) (lf 62127843418185)) (node (lf 2105581) (lf 8781541966586139164680) (lf 2105581) (lf 2105581))) (node (node (lf 14295670937) (lf 128653330300956) (lf 14295670937) (lf 14295670937)) (node (lf 135802505322663) (lf 8855392020763685584954) (lf 135802505322663) (lf 135802505322663)) (node (lf 1126021967331803290) (lf 1130514566540247052) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260711) (lf 882806692101259286) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 8634031084182186917932) (lf 4228112411) (lf 4228112411)) (node (lf 532528) (lf 981896874993221704) (lf 532528) (lf 532528)) (node (lf 127008828350631) (lf 138001863180330) (lf 127008828350631) (lf 127008828350631)) (node (lf 1116978478555529244) (lf 999900283486847014) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 4630618117) (lf 15301640203) (lf 7969903271426765963326) (lf 4630618117)) (node (lf 1515685) (lf 136351522422836) (lf 1515685) (lf 1515685)) (node (lf 129207314784459) (lf 8486484175180238897236) (lf 129207314784459) (lf 129207314784459)) (node (lf 64877763379250) (lf 7305649318299359805448) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1187979) (lf 9150503878454858579992) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 119858981978166) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 8855473108646722584676) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 828752500785184780) (lf 17248821441) (lf 17248821441))) (node (node (lf 83573018345606) (lf 9150395803058917769260) (lf 83573018345606) (lf 83573018345606)) (node (lf 136901614297241) (lf 8855464078357723643962) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510329936) (lf 1130525562327777302) (lf 6510329936) (lf 6510329936)) (node (lf 3227973) (lf 828753601236353050) (lf 3227973) (lf 3227973))) (node (node (lf 123155772539024) (lf 8412724198492798189612) (lf 123155772539024) (lf 123155772539024)) (node (lf 6644392003) (lf 15033172040) (lf 6644392003) (lf 6644392003)) (node (lf 61030076801099) (lf 1130525564072607792) (lf 61030076801099) (lf 61030076801099)) (node (lf 864790088797028363) (lf 12348686378) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 581639) (lf 1026943867054456843) (lf 909835981749305414) (lf 581639)) (node (lf 24741897609229) (lf 8634112153373526245428) (lf 24741897609229) (lf 24741897609229)) (node (lf 43985633099788) (lf 8855491114249139077204) (lf 43985633099788) (lf 43985633099788)) (node (lf 2007269) (lf 1071931485487185928) (lf 2007269) (lf 2007269))) (node (node (lf 5436219409) (lf 8855446045267516456984) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 8486529194683838267446) (lf 12282405043) (lf 12282405043)) (node (lf 66526426865737) (lf 1103473177297993736) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293449) (lf 7969786150348663422988) (lf 3293449) (lf 3293449))) (node (node (lf 1777817) (lf 8633913990591875072044) (lf 1777817) (lf 1777817)) (node (lf 34088820293674) (lf 8633995066380284166208) (lf 34088820293674) (lf 34088820293674)) (node (lf 15772475619) (lf 1103473179177041956) (lf 15772475619) (lf 15772475619)) (node (lf 3178841) (lf 101166075953188) (lf 3178841) (lf 3178841))) (node (node (lf 1351717) (lf 7084369478396991160372) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 1053967664244621384) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906726117) (lf 1130514569895690302) (lf 15906726117) (lf 15906726117)) (node (lf 1116992772475125814) (lf 972878686393663536) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 106507) (lf 1117024657037197323) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 7822284278442500816950) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 131956697071716) (lf 7449747535) (lf 7449747535)) (node (lf 991350) (lf 1071957875511640072) (lf 991350) (lf 991350))) (node (node (lf 1728659) (lf 8043645193033766928412) (lf 1728659) (lf 1728659)) (node (lf 12148170917) (lf 9150449853951027707962) (lf 12148170917) (lf 12148170917)) (node (lf 136354476007576) (lf 1103500665089097736) (lf 136354476007576) (lf 136354476007576)) (node (lf 3277079) (lf 891789697402585100) (lf 3277079) (lf 3277079))) (node (node (lf 120409073868947) (lf 1035922479140896812) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341815) (lf 8265123235300205346880) (lf 4228341815) (lf 4228341815)) (node (lf 15369543845) (lf 1130500274633703462) (lf 15369543845) (lf 15369543845)) (node (lf 10201686040) (lf 7305793448880598712356) (lf 10201686040) (lf 10201686040))) (node (node (lf 125906229502117) (lf 8855301945472603127860) (lf 125906229502117) (lf 125906229502117)) (node (lf 56629748359235) (lf 9150539935839179931724) (lf 56629748359235) (lf 56629748359235)) (node (lf 7449960527) (lf 1130525565549002822) (lf 7449960527) (lf 7449960527)) (node (lf 12885426187) (lf 104465953325118) (lf 12885426187) (lf 12885426187)))))))
set_option maxRecDepth 524288 in
private def p37409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x459c155515b80ba017c6c5512381060a0434b86950d26448c23f861d1992328c5a2824d05561cb436186ef0e3202f437f914b82de3512891c6951b2237ec37f84890e421b4c3a58403077244fc7014d67a246375a37fc1cd041d1b3e6b3915b01a61b3c03186ff0e3f010c8c646ff99ce03746de46cfa2b6034c05a8d6721e61ebc6bf828b00ba34c46cc81cd229246046a5820d01de1c7c36786ff026a051c6d783a32295460e1268b44a2eb0ee4203515b9ace1ebc6bf90f3231636648c780cb019e45d48ad9188a2eb07348ba828b00ba1a5434991191a96464410785830b1236dc86391831b7202f42e086f10d8e1d448a08dbf0a1210cc1d9840aa32344646a591750516017438e86cb0de602f40d091411b7d463e3d78d7f21e6359c6cc81cd010e462c8ba828b00ba1a5c34a86930ca6193c3238391072a0cd4182910901c60ca410680d122321c746a586cb0de602f40d08dbf0926123c2d28db71b7216242e08b4302de32828c6c15100f5462e0418d98a31345d4145805d017a1bcc365871d2302461e02e911b1b31460634b83052301456e8a4915aa30b06cc29851838d2a44646a581a10a6a36fa6b3cd670d2e46061c783a31b5d45fe024807a9acf1ebc8798d671b7945d634a8693090a12246dc90c71b6d359e6bf8d99039a0a2c02e8305041a1c7436586f31a2e01fc06c847f017a359c88c8d4b034245d46df5119811244628bac07f08fe1c6c36387512282123c2498db91b6e170422b83b9085d450634a85349acf34c48ad81a5226245046df47afa1e61a5c14a8d67228a45543d78391072a0cd418e821f1b5e0e5c14380831a32097434d86990c62275c30e8d3b033a08ac6ac8d75226206248ba49d78d26274c2fe89d68f5f43cc8aa8d67228a0a540328697225e0e441ca831d043e36bc68c83970d2a0974004847708fe122c3d780d1037614c470547af8d261ecc2fe87ae8013020c12e80d7001145f68638dfea2f703b407790f91a9145e66a990c71aad45de037800302690ab615680bca2eb035c01e917381260a9c8b8c6e522df1dcc397516d8ede1bf28b5c6fd22d31dbc3794d678456359a156c6f5055a459e3698732a2cb458c6ad81a51a51458e0ce81a11a7d4586003840280130a0434a8693054e445c396800900b6017c3618d2f1a6e1c9486382530b8234e28afc081010635228aec0df01b633f26b3c295010e0194879869707220e541cb8311063a038c06891491ace366c6998daf1a9a0a1c0ce808108ee016c88b80df1ba1455e8ab915904b6456e6a5819d1a6145666a4819d1a5d455e695819d1a85359e6d791571acd443e043819b221d455e12d8d9a8df31dc437c511180de02f488886d6a2ab08d46cd470b8ed61c2a8a9c69707420c441c7515184fa017434b80bd222e1bcc1cb86cb071e1c74182820ca29f446c1cb8305071d44068808718a29b067409a514b833606f28a4c1972261451e3b88718a28b1a6c139514381c609ca8a0c6970d2a14d429780cf03660e4289fc48f0a691d0e3b88742a27b11ec02f81a1227702f437986cb0e8e100289cc707226f1dcc37851358d2e44ce14883a5072144c634b8695030b02240c251098ca6191c031806506524422897c69707460e42896c13500de449637c91018ee21b5a879c697225a0e3c879912d224a36ac8808d40a25b0e8c6ec5101a25a03b40779100a15b022c856512d80b61a5c1c78391060a09e414a813b1b2e1c040e6820d22571b4c39051298aa21712893c721017a1b4c37a51198d2e1a5488c5125a24235740ce8d411bb2448e34b831307460e3a890c6970d2a447e044911d832a061205cc0bb0172446e0e6820ca23304040c35117854e445605e91138e5a44463b886eea21f012c055510d8d2a1a4c2438483221738048638e06a2131a5c0658394a20f1a5c882c0c30729440e26b867ca20343e46ae50ff93aa43f633686aea1f707ec86250f98d2e1a5487bc089030d43d624985348cd319a433f50f386263762878c69721df0a641c850ed89ca19f20edc1d903b6196a875c09f08e943a6334867ca1cf05b40c650e58cce1ac2871c29d073143861c890df819e14ca86ec6750cba1ae419c8690a1b719b435850d983ae00ca86bc66f0d61435635c865d069a1a421b5c69706d50b3e868865a85770b3c15d80d0a1a7189c35150d1805a00bc2b450cf8bd60fa423650cd8bc210fc23650cb803200bc1f950c99dfa09847f641d583aa0db2849c3c92125431e045848d07921142862c66306820c0a861c0f90251430638c90bf8ee21cb21b6c69706d942f6249852ca17703140df440980ce102285cc06101ce056c03d50b78ed61bfa85ac5930b36196a859c2e1060542c606480cd0065075e0ea81d70cb542be033848d081142b62478450a1571a3c0b48500a153039c0a881bca14f125c06850a588f212aa851c5270a7d42860738061213f059c03d509d81f204aa84dc0c10385426607582d0a12f1d0c3b88756a12b0a4c30b509381161234224509199f21424682508f837a06fc846c6bf0d45422e03383c10815080e10181f100651a0633584e90d014226214850ca10f17bc35150858852144a841c6670cfd04260848182a10331dc26d8c38a0ff19ac340507d897212ec019507b8542189283cc2dd06e60d7a131c2a104c541de24f84a31835) (ReplayFast.packedGroup 6 0x194c194838f072e43cc24286cf1b36002468c91491a9a43cc6cd85c1233e121404286cf05021a6c34c86311ba2037c30e9180a36b096c68650b9808a42e28cfc7af233e360a8d8c695033a06946a28d93230b4614898519fa1e61ebc3678d7b0b821a6c34b869307460e3c19e823f04e2358412d908313b1215e34b86530c8e44bc19483948e3f36342c48df68bff17fc88c90f30f5e457c42b919f235a1c7c6c685fd23051b963b986e4a22b445415551838f5e1b3c8c490f30bf6460a8c4c0df1b21460e87987af0d261a548638d8b0912456c36782810d361a648d882ab0e5a1b0c8c19188a363096c6b0823f1b051c7e87987af223217fc8cf91ad10ae457c36786950d2646c4863871f2367096c6b8823f1b9946c68798589039a017436782810d2e46c48d982530e4a1c9c36186c70e5a1c6c88d8305071e0e5c154861d1bf546ce2fe90f2a36343cc2c486cf05021a6c34c825b1ade09043188dfb22ba11fc30e85fd2303073402e86970d2a1a4c6538b49230205bc36180bd0e5a1bcc15786cb072e1c741c791af860a446a8d6c6950d2635146ab8589218e354a8cfc8570bfe43cc34d86990d2617042fd8631191146762c386b0a31318c465351838dde1c941298255039605bc6b080bd0482036c67051818dde1c9405e816f04ad45fe6fd892b1c15215e88c915f0bfe43cc36782810f5e1a5c34a86931af6352402e85891b42431c495917f1b4636a424281a10a1202f437786f10de61b0c36386cb0e5a1d4438e8857041a21ce182838f072e17ec15748578d261a542c48da1218e368c24280110bfa10ca2ffd11921e61b3c14087af0d2a1a4c2ff90c71256215c6bd8da91a92368c245808522fe01744958da90d2e068443980bd222e1bcc1cb86cb071e1c74182821290e724ac6d485090342021402e8873017a45fe06980db231a338a439c259010a017434b86f10de61b1c36587070ea21c74109820f060a00340089107072a05cc21680c70312114c04880b11a25215e2ff892b223243cc36782810f5e21cc38f85c122d2351442b8d92a2d3020c02e81cd0dfe094c38d914b8ee61c9a42bd0f30f5e1b3c2ff88730e3e1704242808305021a6c34a86930342142442b89b904e208fc120914b017a1bcc3658d830e3a1bfa8a5c0db19d51c7e041892b0d261a54863911900c6355c6c68e0503420734245915101a6036c06b8cf90e3e347a4ebc04300f521ce041892b0d261a548639119050221cc30e82a313ae355c6c68e050342017437f848b224d369e8b4871c93af1a5434985c11c16275c02e8da710ad275e2428e0b0106275c365871d0dfe36424ebc6f3017a06846ac48739256446414089d7090a170430187690d961c744398d9310ef017437f48738d2a1a4c43b85af10e6452c65048778d2a1a4c43b8ca722971bfc6d3c5091a89275e041892b0d261a5486391190502355c6c68e0500ba1bfc24581a10e3a1b2c37980bd01be380a495c493228117fe88c90f30d9e1ebc34d86990c9e191c2d28da70bfe2574318892a92bb0a0434a86930c3a468c151824d1942020c8ad8d911bf6356437f8489233e1c72495c6970d26460c66445ff9b4e1ebc8ad86470c9e169488c90f30d9e0a0434d86990bfe351437f87190d861cb43188d5901be18748c445ff8d36369c4eb827103be07dc4ae80830f5e456c323864f0b4a43cc36782810d3218c48bf91810bfe18746c881cd0dfe1c6c36387270bee094a2ffc08705021a5c34a8693125633246518b45013a463405485ff22ba1134067914aa303020c34b86951c0646846c680df0c3a07348a88ca302de2d128bfc6970d2a1a4c2e08be51686328465e816d0aea24a41ed80a91849275e3d786470c9e1694879869b0d3218c44eb495d8d9e43cc8bf895d08fe12246fd517f80c6034c06d80d722fe334a4aed1451b4e020c3d7915b0c8e193c2d2911921e61b3c14086970d2a460406180c5072225740dd825d0a6246728c0d1451b4e1ebc323864f0b4a446436790f30d361a64318918113ae097468e8d230836463466949d78d2627442fb89d6a33b020c6888d0b1a4a467437f495d85021a5c34a8693136e25744e885f72295465e37787710dc5369e6d38ce3232e36828d5c04f015d465e8cb91a9883636928d3c0d704c20aaa8d2c087008602aa8d1c6970d2617dc5a1492b8d2e1a546518b4502da24aa8c6c06322ff01148c64da7a1e63684244911922be1ebc8ad86470c9e169403186cf05021a6c34c86970d2a18c46d280df0c3a328c5a28be72296106420980c31b4e367c0ab917ea34312142448df6a33f1b2c0b791988dab1d3405e86d50ded458638c87210d861b4c36b874b22c1465e3d7915b0c8e193c2d2911921e6465c367519d8e3a06848cdc6cb23331bcc05e51978d361a643189195a2ba0a0434b869522be35246d08da519c6122430e8ca3168a05bc8c9c0bd0dde1bcc36186cb0dae1d1c8b0d16100e5464605e84030de6463e3b78746a297446434b8391072a0e5c18282af0e5a1b0c3778719017a084c8a5518b8e421d943a551818106456c323864f0b4a0a0434d86990c62448c8c086ff0e321c7436186cb0e5a1bcc8c4861d1bf635647058489034202f28c4c6970d2633245a2824d0555460604182810d2e1a4c6c88d451b2611fc30e81a119922d1405e824d0dea)) (q (ReplayFast.packedGroup 6 0x447c1228d76929b43c46a78d710ca6191c349837706fe25b44a683351aed44de1bf894ca23f0dfc3498377151143c612291191ae2194c3238693064e43c415e911f129943c63298647064e35c434990f11512447e1bf8dc4a1e335c41bb8dc49ae3194c32386930d2e257c15e8afb226a35c488c8245064e43c2883c37914ed43c653b83791b89427e157861b0c1d424634b8d610729350e6a18da7a24235226bbc2310649350e8908d43047e35326a1cd4304b6352c6b8c2451a9935be34a86972239358e88f8d4e9ac30a6469ec291001134de88c86530c8e1a5c14e8009053244bc1ca8329229208ac3634d3585ba0dfc1b04d3381c6443a695c2d706c1275e6a485c11aad1d4e258863e8db7424466c40b7853a1a5c0048299072a275c154829d00120a6432986470d261a5c182832907220e5c05b84950b2e186205bd11922be1ccc8ad86db01a602dc06b80df1b4a1d6c0648491092e45746c88d231ab2382c7018dfb2236010c05783b90a121c8422987650ea610b23adc69317251cce13d827d1af51b6e8ad9119054e1cc43b7871d0db61ccc88d8d828e67456c6bd820d039209046b146db854e1cc43b7871d0db6456c8af8733223608346718da1000a46a40394733854e1ccc3b2875b22b61a4c6a28d8b19c234ac30d861508ee125c88b81a11b2534ae6c8869508f6106c88a84ad034214dc6c982b1892e14c2154c29d00120a64349869721e20e5c1ca8305043e0c7430886190c36125424b822b046e457415482b10e621dbc36486fd1a5a09ec6954d2d80b636a48bd81a5027534ae02d82990d26186424b84950922020c1569165034a43e46ff8d051aee381407681cb00720ee400942a9a2ba34bc13d82a91a7634dc3988d2b19ae106c02f876f00721b6c03943138d2e0c4c1ca4d0d81c246924ebc9d719930a648974b938c3216bc30a42ad8d26184430c861b08ee0ab24ebc29d0011257616b82f490eb094c05e91370e4d21ce3b887248d8f1b1c8da8d128da71a543498da3218e3682367cda722351b2e3b7871c8d8f098412e8d628d871dbc36d45ff8d2a1a4c67c90c719e90a7e02d86ca80131ebc87986970d2a1a4c36782810bfe002414f8d8d1a5a462404590c700b6362c24486c31af6020c363838f060a44bc0678451005e43e46a2819d01de1b2e05e86f30d961bf409d46c7853e1ebc0048d8d21e61b3c2ff83a30d871a4c34a90c71b161224696805b23120a0434b86530c8e0ca41c78857072e033c8d88d7b010602f43778d910d86187439682ae853f17fc87986cf05021ebc34a86930ca6191c02e829f22120ca48838857018e033c36390c708a2007401783b3078643e44398d371a6a34bc24485890dfe1c84369874b0806105c20a8cd7213e34f2439d15f0d261a54863805d0502366c6e58d4d039a12242c4819d041e1c7436586f31ba21da606f80bc8d8f0a7c0048dcc853f08fc14f800921e61b3c34a869304921b1c8638d7119f207243b480db00ba0a04701861d05561cb436187190bfa083a3b4c25b1b451b1e12490f30d9e1ebc34d86990c9e191c2d286c71ade33742c486311aea187420d8be68d8f43cc367800900ba0a043d781c90d8e33e438f91a11bee036c10791610836380a363c08b22a21a6c34a8693225e0e8c06180cf037a1144226819b054b0f0c23a429f801217fc87986cf05021ebc34b86950d26194c323829f071e0ca415286c71a5a34e4863823f1a6e34ac2c4825b22d11b1e3d786cf0bfe002414f82a50106191c3298697071e0ca418290f30d361a54349864f00b61da404590c70b4a1b1c11f912f04e23584067825b08a22744017918321f23512363c7af0c8e1a4c34a90f30d9e002434b829f071e0c1432985ff06520a9402d8769218e020c14081cd22361c6c363872704a6096c12e8249047e34346b78cdd2292122406d915710e51da604182811b1a073488d871b0d8e1c9c129825b047e35c2152cd2f1b46016c34b838f060a43cc14086950d26193c323808b218e16944ae80cf08a235ec6d0802f0912162487c8b9310ea084c8ac871d0d961bcc3b480bd054a180a4aec69707210a7e14f83a31b350a7e00483a31b9a1ebc2ff83a310ae033c06390f30d9e1a543498451005e43e46c186470c9e1a4c34a90c70b4a1a6c34c863105021a4c6e58589199225748b4400980120e8c699919f13ae073487985c10012017404286cf05021a5c349838f060a0cf488d871b0d8e1c9c129829f21062e5a699d0f313ae17046998009233e121404286cf050221cc0ce914f04b6097411f8d43229234328a7c1cd00ba1a5c12987250e4e1b0c363872d0e36453c15351518d2e0d2c19d838e90e701741408697017a1bbc37986c30d961cb438e86ff10e6446a4ebd0f30d9e17fc0428485233e002469989d722a245ec02e82810d2e44bc1d180c3019e0e3c19d81bd031246148a48d1304c246028c2c0850d2a45646a480bd0de21b1c38381730a1214d46d449d781a6036c06b8ce31a2601840b289d6a2a345448909158a2a345440e49181847e358a8b7c23f04e134ce004919f21e617fc3678d2f010a0a042e081cd049208fc66b8d2b01b6096c8b482530bf63466393916f055500262ff8d330f5e17fc42b80cf0d2e191c3298329071e00240ce81a50d2a35348c28dd680131ebc2ff86970c8e) (q (ReplayFast.packedGroup 6 0xecc1e192170b06183c30d92291b7a37ec6f680db090e47da914c1a10102016406e847d243202f46f586ef08421dc4910c7570951485e0d08081242e36f46fd8ded01b6121c20b9192a42f0684040805901ba11f490c91dd1b1544be02c8e031b1a037423e81cd017a449c37886f30ee61dbc393871d04ae08342aa83068da70aec065912e85771d6c90b82bb0a120684040869708ee12446ef92211c060e5490480dd060a03bc14f827b226a36e215dc5090d2a1a4c34b92290c2a18646d1808b08a236946ce86d3004a0ecc1c882bb243236642cc8732a45312446d15217a45248bc142922b0a12068400f808100b21a4c9048e0301de037423e80bd0dde1bc437987710ee61dbc36b87570e0e1c9c3a3871d02e2485c30c8583245a37dc2d08d8d0612073410a52179c06037406480c5092a37dc20d91e1242e0942917c5090d2a1a4c6d1912f011612440128450a457018c00f912f050a48a428481a1010201643498e0301ba11f405e86f30ede1d1c38e922b0c32160c9168df70b421bfc6c6522d88fa016420d8404a45702042848e0301ba068402c847d017a1bc43b987270e0e1bbc3b887570dae018c06480c5092a37dc20d91e104a2485c0b880ed000601c4912c147027d478602c91e0a42f062434d8259242e02ac058804f08d9485e701847d1a3e024429384a6a25f142490b86d2803f007c8978299244a3792897d2251bca44bc6eb51f18c360aba89ed1810125007e00f80810d2a1a4c8f8808b092211441d9922b04f20a646f0913d240d48ae8f8922989221d6a90ec25b016d47c600f85091bbe0a648978dcc803f142434a869306b6487400f8025019a47c2913c3131bad48961ad8da8a443377c14c9220a447038c06852218626373290ec35b243a481290fc583224d48761ad92178a121a5434d86931b46022c248844d08a20ecc1e18475242e486e6d29219810244f606e841b2279485e13c827f01a203946cc52158b4237ea909d1cf1b514846703920f8d563812906cd411bce03bc1ad8176a3731aac8dc46f78dee02f2905c35b23cb170428591e504ad482669f85091a7146de8db8285050e37742d08de6a36f36746d085a1236d480e8db9202a2171a54349910aa40f1a543498ddd1bca431c2848ddea40b1b4c2848da8a40736741438de6a3eb11448fa83c31bb535de8af920302ee03bc6bb5203a3120d6c8f45201817a1bbc3b886d700e547fe229844ca3fb016401a8072a3cb1a9c8f251fb8552275c6ae51f98b8210ca8dbc285236d47de05e91f58dde1dc436b805923e700ec20b8072a3e311446d151efa38212b28f6d1531bad47ae36187588b431a4c2d0442b850a0d6c007801102ee10ac12b519380b2464a8f4c6ab1b51479e8638e04a3cb07440e7863e86bb1a941ae863ea343468470084811c0d478e37780bca3c3001403951dfa37609fc6ce51dd839a449a8bcc6950d26120c2439178a227444c15751db8b2e36da8ecc41b0959475e34a86930906121c6ef90c71bb947568ea828b051a36128eacd970512379a8bed17d1c0947462c486fea2ef16248bb430b86ba1a948e8430786160c1c31f51d38b822cd2893d127041d47461de83bf0c7d460e3499182a39f1aac6d551cd8426430415751cb848a375a8e4c1cd06b6096412851c786f229ba8dac3792369471634a869715060dfc57a51bf80b246fa8e1c6c30e6101d602c8074a38314dc29751bf807201ba8dec059222146ee142827b1b6116862d08618a373170470251b7851a36aa8bbc417080544b62cc86188e03016438087650e420834006800522591c0602c86df0e0245da886c48b221946d634a869706ee29c28d8c69705220e528d4d16d0e11467e3b2872aa31346246ae519780c604fa8c4c35b1b551ce60cf80810e711cfe3b7873e8e9b1cec3a651858526460e31586148e730e0c0b887390eca1c328c0d197017945ee37880bca2df0d6c89cc0bd227205c28accd9906b636c28abc6c30dcd454634b914f85220e4289bcc990852307288fc08304a1441e39587650dd543b633390eca17f44d46a54d779a7e1aac6a04d438dea02f24a6d1191a991ece16b82f68553350c4a687b3055135be2d78618999337141248cec8f671ecc6b74afb872e1a4c34b911f220d1c9639290bf054d25b630e8b4892bf0b5c1b242a9855225346a1895f15f635124afcd4f0d321a4c34b8cc91aee257c1bb896d22130cd41d84d778d3635da664cd4f0d3633246bbc271044e3532664c6930d2e44dc4af4afb929a0aa434c820715f60e5c66483b08f671a6c349808704e61eca664c94d1a960aa46a7827f1a8633246bb87190ee21cb415380df1ab143c66ae90918d56356a664ccc905520dfc6a74cc9929a350c34d86930d2e45bc4af4afb9a8a25346a582a91a9e09fc6a186930d2e33243f78afb06f235dc38e876f0e5209546a44cc9855233246a2894d1a96353c6a1909101a6036c8c68cd8a123447c182827f06ee42426bbc05d1aed424602e82a70e621dbc38e8d77a2363522664cd451a9e194c32386930d2e34a41968309223e29da154c94d1a8635dc6a582a91a8a09f405b9145010e00246b08cc92212038c06884911aae356404280df229e35226bbcd610ca6191c88c9091225e0ca41548dae9ae30e846a6494d9a8644d46b886530c8e43c46a7894d057a) (ReplayFast.packedGroup 6 0x1c03945878a6e12b20e8c35b050a02048f241cf8fe20ff46b382850102067c02c80bd0de21dcc39381cf1b1a1c7c8ee41cf8be6191c1fe864f0b4a0d6c14280810d261a5c28585c104ae2d0c0e881cf0b0d1fc600f869322a61fc47038497225b0a5c8965153a2a6359c1428081033e016405e86f10ee61c9c1ad91ed1b1a36e40e691b304a1454e6b382850102067c02c80bd0dde1dc43ab801f0d2a1a4c8fb828f0fe2381c24b86150a62186c701853723b11fc66b382850102067c02c80bd0de21dcc39386ef0ee21d5c36b835b003e1a5434986972396106c8a984530852115c8fe87f104aa14d412c80c5092e02bc69351f7803e1a4c8f68e07092e46128f6cd67050a02040cf8059017a1bc43b987270dde1dc43ab835b003e472c34a91530852095c29a81cd092e365a8e5c6950a6a470624b8e0ca2a71a5420d91c1094d359e00f8d670d2a44fa6b3c01f0576359c8a9828d033e007c04080590d2a02f437787710eae47b48e591ef8d2a08c46d28d990c3a106c8f751eda2a6464c00f51d1a1ea37da8c9c28d0102067c02c80bd0de61dbc3a386951b4635ec8c991cba1ea36828c9c589225e36928a9c01f057636aa6b3c92b23411c0618487009a7b09fc1448d7e85771a5424b8534803f1a54349801f057634f48638dff23da472c3f68de522a6359c8b151539c22454c1438489010201640e68589224d1fb68e58081033e0d6c708828723a21a4c34a90c71bfe12243f68dbf2326382c8f9c6990d361a4c34b861d0c6217f45a447ed8d261a5486391d11c2237fc244828700b202f437787710dae1bcc3b787470e3a08c470882871bfe122402c864f0c8e1a5c6c985a5039a162410a87ed08060c1418480071a7e01c40a38142a3db0aec6d451d18d261a548638dff0836382a69ec2bb1a7a472e06d91cb1b7d45de2d290978b122d0a69ec2bb1c0a34f484b8de4a2a7364c8f687aea12f007c15d80090d2e0a448fb83909a7b007c15d8e11090a020402c819f051a02f437887730e4e482c6d443138b7e18fa15dc01f1a7a45dc15d80dd212e378215dc313003e0aec69e91771bce0a1c88681a10102016405e86ef0de61dc43b787570e8e454c3d79207240a37828a9c01f221a02040d08313057634f48bb8de7050e016405e86f30ede1d1c37787710eae0a3c9188de122a637428bbc6ab046a376269ec01f23a247cc69e80db01ba37841488dbc9a7b007c15d91d123e6022c34a8693019e11441e183b304f244340d0808100b202f4379876f0e8e34f400f8de700b2481c6c291771bb547ce1b8829b0d5648628e8d1f323a248a606d80dd1bc244d46de51d18626007c8f986930d2a0aec86392292466443404081a11bce0a1c02c80bd0de61dbc38e91d100123612919c0091bb948a600f910d0102068418991f31bce0a1c02c80bd0de61dbc38e87470dde1dc43ab86930d2a0aec863922924631a4c34a90c70d2e4814917cddd07220e846e55229a45237ea916c697233736148cd8390a4570c141ca5229850e016434b8d911bc207342c48395060a08528f9c01f05760c4c0d0808106b61aac8f952278786486e0728474a3e747cc06e8e0ca3e7365c0e682850d261a54863808b221a016405e86ef0de21dc43b986d70e4e094490c8dc323e609741e18d2708ce113a902c0590836481290cc2451bb1481604586950d26149c20084a70766114c2274313803e486418990971b39466e1d08d829bcf43cc6f34313a432007c88681a1010201646d58d7b1b3a0a2c902922723360c4a902c01f1b5635ec14592050576022c34a8693019e11441d9921a86271bf434b8395060a34b469783131b3547ce02c8e0123e637d22c3c5870c7d489e06e8da4a433007c8e74df3806e025a6f6c58923250aee2848ded1be6142400f82ba9bdb007c2848e071b460a1c88681a10102016490c80bd01b636e489a8deca433007c2848e071b460a1c34b86f30ede1c7415d8ddf072a0c141838d8d212f44d43d74df39ac2377a6f6c6ab1bbd0c1e02c911a85771aac703401f8d2a1a4c15d801f0116431c248844d08a237fc22983b3078637cc01d8417060e382a3adc6c30e510c1e040805901ba11ec1838279053237940cf9200860f11ec06e86930c2a186430d85830952425c90b401f85763814285801f0102016470580dd08f21d6c13c82970532364c6f28da9039a067c05e86f10de61dcc3b787270e3a095c88d85c3060d1d6e6f6875aa1830abc860911aa25f11e402c83b9225d485e02c912f8836100a6f6c2bb1c0a382c06480c5092a37fc8978de51b5237b49139162a3e3446c38c916123571dc42c1872d23e218426f6c6970722106c15d8e05077211e406e801f0102016434991ab0806160c308861b1bda09ec6df91f78742375a6f6c479017a1bbc37887710ee61d5c3938deca357381423c80dd010201643a3876f0de602f413d91351b7d44be15d84951bfe106c1dc80c5019211e406e801f01020164349819f1b520a1405e86ef0de21bcc3b887730ede1d5c39387470806160c308861b1bdb12a4229842908aa115c12a8df31a4a1b4e12c91aa8a0f036c06a8d1685770aec14c8279019e031c28486950d26141c9038ddf1bc211441d992188a0f0aec14b829304f2033c06385070a12068400f808100b21a5434986d3225e431c226845108a6)))) (q (q (ReplayFast.packedGroup 6 0xeec6c58d8d1b2e0ee48fb43bb8102067c02c80bd0de21dcc3a88727091e124c00f8d7708360eec6fb8d1d086217046d04d778102067c02c80bd0de21dcc3a887270dde1dc436b8647092e193c24985a5091e033400f8d771bee34748d9842c9aef02040cf8059017a1bc43b987070dde1dc436b801f0d2a1a5c6bb835b02ee2ccc076800301de162403892251a8135de040819f1bda36aa1aec01f0102016434a86931aee0d748ed8e0f1bca36146ee81a100ce431c6ef81d123aa379c05e86f10ee61d448f091fca3b71a54349847d08f245f2707c35d1aee07448ea91c923e61a4c34a90c70102067c02c80bd0de21dcc3a8801f23b610949039213240a067c040801f0de21dcc383835b02ee03b4033920d23ba383a903c0670102067c02c91e18766004490f840aa3b71a4c34a90c70de21dcc3a887070dde1dc436b819f003e020402c91e124260d6c0ba81770312000c0388147240a376407591da9bd7016405e86ef0ee21b5c0398005224d0efe16380d0877b03ac0df435d9aee007c04080590d2a1a4c23b8deb1bca37740d090c7092a377c8ea8de7017a1bc43b987070ea247f400783bd077e05dc1ae8d9ca3fb47e46ce4deb88ee35dc00f808100b21a54349819f1bd6475405e86f10ee61d448e490c71bea47f48f49205a3f2483a8fecd7700b2007c6f584770102067c8ea80bd239247cc379876f0e3a03341d98011081a160c1074df58de21dcc3938707033e02048858dab085637d28f9cd9323cb1aac6cb4df58de21dcc3a88707033e11dc06280c9003e02048858dab085a0d6c229845508ae05d46fa8d270312013c05651e18dde1dc436b91b2a3b70eac0de51c99bfe1aac7004deb833e11dc0408491092a37dc6c58289017a1bc43b987070e4e1d4468e842d0856368268ec289018a0324040845308aa115c6f58d1d009e36848e480ae9aef020402c847b0836476c0e891d51aee37940d080bd0de61dbc3a391e09aef476c0e891d508f6007c040816b00b21a5432986470d26067c05e86f10ee61c1c8f2808b08a200940178d77028a04fc0a98324a3cb1bcc3b787470de21dcc3a883fd08f6007c04091e5242e47cc38f858923ef47e46bd51f3803e106c34a86971b5647b61ad8b04a3cb0ee490851e187fa100420283b30772448c38f8e06a3b7106c23d808100b2476c6f28d85034247846f391d50b1202f4379876f0e8e10128f0c0cf08f6020402c86930922377c8f0919d225d47863a3876f0de602f41418d9ca3b711ec1fe808100b2067c8ed91d5093202f4379876f0e8e1bc43b987070dde1dc43ab86d7033e0314064841b08f6007c04080590d2a1a4c20083b3000e003c227807102e6114c0a38189094e14dc0df51dd82aa04fa8edc491033e106c23d808100b2468c05e8285239b0a246bd51a380b21bc437987730ede1c1c3a381cf080146762c1862b0c21073e0cf801f0102003c1dc817706b6368a00fc1cf2452007a8b5c0bd22d604da10ac0590d261a5c14c8391072a185430c8397060a186c2c1859723b647346c5401f803e1a5410a8534a2a702f437786f30ee21dbc36b874722a610028cdc31d072945fe89a8de0a2471a543498b498116114210ac1cf003e124c24b82151bba00240678697039e007c249922f042b073c00f8497042a378400480cf0d2e073c10a8de107220e846e84215839e007c24b8de7091e11dc292808100b21a6434d86930d2e45fc14382150c62448c3d78ddf1b62170430e8b4902de02f4379876f0e8e46748975123803e125c34c869b042a18c40e78de722fe0a1c20d848f092611dc040816b00b2193c32386930d2e169489185c10b0e02f40b78b450bf62d22891c0591b721c7c89145878de61dbc3a386ef0ee21d5c20d8695225e16246bf852f0c3a161a10ac231039e007c8bf848f019e1a5c10a919b1bbe0e441d08dcca337007c24b86470926193c2d281cf1bce033c34986970b822d0c2c4919a842b073c00f84971bce45fc143848f08ee033c04080590d2e05bc05e86f30ede1d1c38e922d039a162489782152456377a8bfc01f092e073c8bf91a30f5e36728d1c01f092e1a6434d917f0c62106c0e78de7092605ac32786470b4a46525a2c69723462d128e8c281051635fa8cac05900d236646bd8589232945fe0e791351b392c1e2478da2839f007c0e780dd160e45da53bc3090b8229da8bbc52522fd37c62498dfa960f007c0e780d501ba348c04380db1b7a36941ad80d30d2a193c32386930d2e0ff48e8853123b207448bb8e0d0b4a11346c884670a8a16246f88b06a3b3019414780d0a3a3007c24791d0a2ef07447018e0d0b8245da8e8c1cf01ba036c00f84972382380c6de8da506b61704118917787fa193c32386930d2e45dc6c84df1883a105c6f841cf8d2a007c89f81cea30b10842534d6781161a54349845107860094226869b051e486c06841cf803e1a540e784770a69168614b85a083a31a4c8c241cf9ace0a140cf801f0102016434a80bd0de21dcc39381cf23b207448e851d9839e007c34a83bb0a6944b6349912ca3970a3c8c147f180b2487a1ddc493092e38020e7cd67050a02040cf8059017a1bc43b987270fe207440e785f30de61dbc3a386ef0ee21d5c36b835b003e1494701841b23c2095c1188db923e6187420184a9077642228d9c05922a7) (ReplayFast.packedGroup 6 0x73c09d87af0d321a6c318835d2406106c04080590d2a1a4c05e86ef0de21bcc3b887730ede1b5c3838747049e10cc1ad8de70c3a329c2fe84048867007c040805923b90d7634a86930d2e45646e18b35060f17dc59b424f8d321a6c31886950d2636746cc8dab0c3a329c35585fd1b5244bc583413b839e033c34b84970276464c8cd91628277124424b81cf019e106c00f80590d2a1a4c34b8307072a0c1418e835d027631ac1278b228277106c0408059017a1bcc3b787470dfa04ea1aecda31a5e0ee469687030e9a1002183c4910616020402c8307237602f4379876f0e8e106c02c91a31ace377a183c49108360c2c04080591b3a366413f91a30179073e20d83fd0616007c32786470d321a6c0e786310b4a0d74183819f1bce161c30e84331b61161e34a8693194e17f4651443380b235fc3f6858922c10c1e18581cf00120c2c0e7835d060e020402c80bd07fa191c32785a50d321a6c318841b1bb610cc6c98d851b2e123c1ad85870e3e2d126edc30b06ba10cc8f28d848867020402c80bd0de21dcc38386ef0ee21b5c00f816b1bd601cc2c480031bce46240bb435da3aa47448794307861605ac20d81cf07fa191c32785a50d321a6c31891951b55073e067841b061601643498697092e073c05d81a12326364c6df8391072a0e5c18291f11b51073e185835d039e1ccc156c2831afd073e1ae80cf0d2e073c1ca830507220e5c248841b0616020402c80bd0de61dbc3a3871d1bb60ab41838d8c855b020402c80bd0de61dbc3a386f10ee61d4400f83b9225e10cc2c182ad049a45d26edc0591b72359e1dc840086bb1a5c06781cf07220e5c20d830b01020d723f6c0cf0d2e0e5418291871afd0d7602c86931b3235ec13e80bd1bd646ac37741cf8836073c1ae46d38aaa171a0e7c491018a033c064841b0616020402c8693237602f437781cf0ee2160c3ab86110c3612a48d184531bbe36c422b8455222a346c3698dda86bb0314067830b010201643498d991b3a35ec13f80bd1bd61bbc2c187710c221b5c396861b00e60aac01b8259221e344a185c35d051e0c2c23b87ed1be248546fa8de7090a359a6fad10d003e45dc8db4df18fda11dc2408d679ace380a3f6c47708f611fc23c910b0b42359c6fb430b86161fb40cf917e8fdb44d43f6830b06ba0a3c00f8df1242a378470791e09be337c46fa8dfb1bc21aac8db4dfb9c1a37d624a8dfa8fdb44d4185835d051e020402c87ed2306480c05e8de123de0d74147830b0fda460c70747ed8616020402c8df5233a480c05e8de10de21dcc3a8830b233a0d7400f8081239e1fb424791c12366380a8cec4971c1537d6185801f00b237d46f0830b1c1d37d604086950d261a5c2488e031bc246746d240f586b603d2185c6951bea0c2c89a91cb8a6a464a185d1351bea0d748e5830b225a47846f2892b1bb9478600f869523a714d48dbc6950d261a5c6ff8da91c22431c1ad91d31c090c2e04080591bea0d7414791cb236e02f437887730ea2007c34a86930d2e47848f38d9d1bce3774863830b1bbd472e6fa835d003e020402c91ed2396480c05e86f10ee61d448f78d9d1bce46cc6b38ddea3df1bc43b987510d2a14d43f6c01f010238446d487ed236638128e5d1cb06b947b66fa801f0102016434a869323c2480c05e86f10ee61d448f38d9d1bce46cc6ef808b23e9479e6fa835d051e019400f816b0d2a1a5c07580d10fd61aac8c451e186ba0a3c8c18df5a26a37d28e4c4951b9546ce1dc91f88277100400783b9027634e28bac6950d2e2c8a6fad1b31bea067c8c984931bb937d68d991752406007c04080590d2a1a4c34b80bd0de21dcc3a88df51b3a37746f390c70926377c6f2830b8b8247f41858b349beb0d748ba92030102016405e91b3003e1a5434986971bea1aac8e4835b166a17042fe8b330b3a37fc2478df6a39336a42498da0a3670d748d9819f239146ce8ba9203003e020402c80bd23661bc43b9875123c237946f3848f1bbe0ee48fe51e186ba45d4901808100b202f437887730e0e1bbc3b886d72366106c00f91cf06b647760bb800300e5473e6d486ef0ee21d5c8f78daaa36745d41ae91b3239308b46e251b38836007c34a869723da473a8bac01f0102016434a86930d2e125c2488495232645d46ee8da11bfe37dc8cec35b050a03d659a80bd0b861aa437887730e0e03d40bb5193833e06846f25175810201648c980bd22ea46741428dc4a33b45d46cd5193a2ea124420d91a31b8945d6116835c839f1bcc3b787470de21dcc383912f242e073c6ef435da26a0d721ddc28322350d761ae8de10d2a0eec23b85350d2a1a4c8ba910d1c22122424291e7239145d623b81d087770eec1ae9141003e1a5432786470d26124c24b848f238237c46c88e030b4a162465085c123250eee1ae83bb03a245d21ddc35d077645d67058e0f8d5638326f6c35b166a03de0bb85c30d5203d607b80f50c7d0eee067819f06ba020402c8491092a380c6c88dfb051202f4379876f0e8e45d4349919c86bb0d741dd847722810eee1dd8d8506ba1a5429a801f0102124c24b848f1bba379c6ef8589077244bc8fe87451aef1dcc3a843bb877611dc23d847f08f2074488543bb86ba1a541dd85349a3b022c22643bb833e0d7400f808100b2124c24b848f23aa02f437887730ea2)) (q (ReplayFast.packedGroup 6 0x114491391d88d9f101400f86950d261a5c36787190116431c2288d53005e061a38cc30b0e07448437e41cf8d56073a37fd1491a251b3e20286950a6a0c2c202801f0d2a1a4c367808b08a200bc87c90f08d9f0c2c1fe91d5003e0aa48d083812426020c8dc86950d2e02240c380ed2232007c2058d411b2e0c2414f80d50d9d1b5634a86970da91bf600f91fa880b0c2c20286f58d2e032434a911c8d9f4524693442b9b5616246bd4405803e357415489d7091e42421c0c01f21e10c2e37a81d1085603d400f86950d2e032423b8491092e102c367830b1ab2380c88c8187010a34ec0768b2307021012367c49501921b3a185c01f092e102c2488477019210ac07a86950d2e0c2c6d18d5701060a1488c81871a7203b4591840586fe0a7a185c0c90d2a1a5c88e801f092e102c23b80c5019203d414986931a920a14202830b08a6115422b85831aa2342c308804f058202ba215c42b0deb007c8908d4e8dab02240c380210b0f03ac068442b81ea074400f84970816125424884770192161c14282930d2a1a5c367842b223a3562367c01f0d2a1a5c2d0d11d1aa510ae00f86950d2e10ac88e8d568b0f007c6d344338e861b5a215c01f055210a4202440b8346069c69f91191ab51016042841b00b21a4c18580bd0b061bbc30887710c364882185c059010a1b5489743079b0a379c34a864f0c8e1a4c2d28ddd0b12328200fc01f01eb037406d8dbd048a374200fc30b003e03d400442ad80b2430207ac0f5003e1a4c23b82991725007e07a84770d2a007c8eb85351bc908560c481bc803f08541ad8697003e1a54591424fa36a47120e7c6950d2645f20bac33b064903d61858175001205d40e780f50d2e0a641ca821504f6093c18280811b220c7469d80ef033a0a7a127c1cf042a09ec0ba869705320e541828391072e03d404080590d26446c39087190eca1dc437a872d017a0abc0d0861b233a18520bac0f51bc208540ba80f50616007c1ad86970d2a1a4c59a86990d3618c41838e0c82eb03d4156808100b2073c185824f23be02f437887730e4e1c1c6d28de101ea007c04086950d2e0d6c3f5817702ea00340c4825104b2097412d8d231aea44b402880c501550d7602c80bd0de61dbc38e86ef0ee21cb4349911b0fe20de484f42ad833e3782127c215061646ec0e780f5003e1a5432986470d321a5c6c88de1039a067c1ad82ad04b635d411f8325076246d457a421581ea36920e7c30b1b7a03d607a847b08fe11e48ed82bb221504ee1ad830914e103d618580f500120c2c34c869b01ea18c409d801f0d2a073c127835d042a1aac8e9421581ea480c0408059003e04ec18586990d3618c40e7835d033e02f437887730ea21c9c38386ef0ee21b5c0b586950d2e0852127c1cf06161a6434d80f50c6204ec00f920306ba067c127435d8d2a1a4c6f38ddd1b3a18748638404849f020402c80bd0de21dcc3a887270e0e1bbc3b886d706161a6434d80f50c6204ec00f816b0d2a1a5c1ae8493049d0d7634a86971c02368430e835b166d0ab60408059017a1bcc3b7871d003e445c10683052369093e8db86ab042b442c6d59189085610cc59b849f0859073e18580f5027636c46db8dc3039e450437e41cf8616124c37e40f582761a5c07a8299072a073c89683112391073e18581cf049e1ccc10a424f8d2e0a641ca83050102016424b84951b1637fc13e81a1017a1b3c6d041cf9b6e12542d08215055a366207ac13b0616007c04080590d2a1a4c34b835d039e44b48ef8497092212548c98df71bfe377407a8da0839f04ec1ae86950b0e472c09d835d0b0e007c04080590d2a1a4c0e78ddd1b0a431c13e8ddf1b3a02f40e686f10fe21dcc30c860f0e0e1d4406380c30c36445412c825d04b6346c6b4804d015e02ac2298189086209340ba41cf82760d742f9801f0102016434a86930d2e09fc05e86f10ee61c1c127835b166a05dc006840b166615540e7440b8b2e1fc46c5424f82760d7413f85871b42093c03385970842102c1e08d9e8b0f007c04080590d26033c24b84952326362c6ee8289017a1bbc37987710ede1cb438e85870b06184430d82af236a0c1488d8da08b0f362c02c86ff1b410d762f9830b003e020434a86930d2e36c46db819f218e12546dc85a11b3245646bf8d3d039a2cd43f885c31666073e336858c82770c2c00f86950c9e191c34c869b0d260ff40e7863102761ebc87985a50e06161c6bf85890bee328209dc13b0d2a472c0e79203003e0c2c34c869b0c620d7409d841b0102016434a8693017a1bbc37887710ee61d5c3a887ed1bce367430e91b310b612a48ff8dde8fdb073c901808100b202f437887730e0e1bbc3b887570dae007c18586990d3618c41ae813b08361fb41ad84328fdb1a546d5861d095a1aac29b85311b511c0e30e85868dfb1aac6df41cf8276106c00f86950d26073c14c86150c3216b48418bd0839f04ec89686952396106c185808100b2073c8dd9152839f0c2c0e786fd1a7a09f46c246fd839e04ec20d824f8102016405e86f30ede1c7437887730e0e1bbc3b8872d0dae007c3498d7b1b3a37ac0398583000600143078177041a186c1b982ae839f0c2c6cc413b8616007c34a86990d361a4c0e7813b0f5e18c41ae824f033e464c6f38d9d091e1874202cddf0b82329a127c01f0616) (q (ReplayFast.packedGroup 6 0xd6c09d800b19f2010c12181651b99090e073816f80c201ea09dcda31b721a6c34b82731a3e097406b82510e4e1dcc37880bd1c0611c44ab849b12a903de00f86950d3603dc09d8d7b06b6090c24b8531051e05bc138823d1b050a3e6bf8d7b1b221a6c34b827308e2344422b825d12ad090e6bd835b0486364a09dc01f01ee0aec09d41d188f21da20b7c04301ce01848d281ad00f504ee02e8d3d033e04ec0b7835b039a090c705847903a1090e284917483a302046df80df017a1bc43b9872704a20964699416f9b52142412481ce82771a5434d869704e611c409d835b03a205bc6de8e0b04ba14244ad41d18d3609cc34a86971a2e3494284895b0d8e08f40e7c6530c8e1a6419283b1049d05be34a869708ae255c587825d0a1236fa09dc69b04e61a5432986470d2e36646898da91b4a142422b8989161e1b1c1bf823d064a2a8a07bcd3d033e02040058ce119fa338c673805d01be11e41ad81cd017a1bc43b9872704a2096412e8d3319a502e60058d090d56341205ad181012d007e32786470d261a5c00f80b523f6067c8c98ddf1b0a36746f3892b0b8216946ee83070b1205bc5a140b5816a353c185840a816b0c2c8c9401f801602d405c91fb01ee073c00f86950276381c35590f51c0904ee32986470275073e005801f0c8e02e432785a501ee47ec32980b5065a1a5c1ad81cf1b1a34e4703871f061229d20e7c0f7017247ec3298647016a04ee196835b048e002c349869719c2335c53b8d0881ef02e48fd86530c8e02d419686951b3a368c6bd8d2f1b560c2407b90f523d103de6d586950c9e191c34986971b4216942158a7515a22b9c1ac850b0d4e0c4a05cc6530c8e02d419680b91a9e355c6a48d451a520c2415485c30d2a1a5c1858d5b14de2afc3548357089902e605a80b90ca6191c196830b01ee04ec1218dc482770c2c34b835b22ea48240e7813b1b19073e34b92090a12364c09dc30914dd03de3298647065a002c34a869719c2335c67686db027502e63298647065a36746d18d7b1a5e0c2434a830b1b52142455f40b5817202d407b91fa830f0ae406840f7848e002c34a864f0c8e1a4c34b8ce119da33e4684835b0b822cd436d892b0b4a425c67a40b583a2002c05a81cf19b102d624b800b01ee02d40e78d0481ef002c0e78cf8816b12548ad8477017202d48af80f70ee61bc43a2871b017a061c0e7c15100c6194c323814304860c920c3c509092a456c24b847700c6002c34a86990d2e33846768cfd19ea0d6c1dc8187165e152c0aa91af028503de2848495092e11dc06480eb0d321d4407b8151039e37846ee83b9085a114c22b8d1b008602bc85082bd0a9607120e7c7070a121a5434986971bd903de39387070a12002c6708ced039a0d6c07b8256830f129420040b98016338c1218d9a816b02d414282831b0902d68e68d9c803f091c676400b801644d405a801f06ba002a05ac00b016a0c448a491450742007c00583110f5e02d4044829500ca44c434b8391072a06bc0688497063a0a3c69881a51b7d02d6005801f0d2e0a541ca831d051e459407a86fc803f002c34a86930d2e02e4045801f2232061c0178451019e215a00fc01f1a92073c00f8d4b1a8a02e40058009051e02d405d800b0d261a5c14c849107220e5430a8397060a186c15640b98172073c0058381001102e60e7801f1a8a352c00f8d57051e02d405d800b0d261a5c37e8d4905320e441ca8397060a0ab405c861b0e4218543088765092a160c3a58d59225e354a185c49703a10a3e005828f06160c441aec5a10f5d0c2e147808b0d2a1a4c34b835d030e00bc22880cf06150d7614781cf0016007c6a28d4b04fa0d7400443a19a6e02da147d121051d0c4689a800a851f002c1478697052a0e54188801f1a990a3e00586530c8e0a3c2839119080a45448d883a10651141e06d800b003e42fa147c00b051e09e4283911910ad141e34b800b04f20e4400f8d4504fa35c46a543818016446414c8856851f002c1478d610617446442b800a851f007c6ab8d45051e11e46ac428f803e355c042800b00b21a5c05e86f30dfa35243b782990e3a46bc1ca41cf8016007c32986470d2e0a441c8839507422534194400b803e1a5434b800b1ac503d624b912c80170a3c00f869501ea002c18585a10a0e1a4c34a90c70116109c00f86970702442c6a98187005e114424781ce87031a540458697223a0e02367c61d09510e0600f80591a96457c6ae80db091202f4379876f0e8e0e0489183b30786354420b84008b431244896400b8d2a03d400f800b0a0f44fc205400b8d261a5407a90c70116007c34b85a1051e03d4349869501161a5c0058187005e1bd4228400b9a7a0d74213801f00b235746a58d45235a122406d838122460f0c6a884171bd64584005820e8703123c1c0435d8d261a54863801f00b21244891802f078643e46a88d4b1aa6457c01d841701b601cc36b87710dde02f423d8d5881eb1c0c07a912d051e03d48908d3d003e1a546ab8d450a6a007c6a481cd010a352c06d840b1ab645e41ae444d8a0a18fa202d1490a0d03d614786950d2e032488e80f4861746ec8ef8d9881eb007c24b840b01ea125423b80591a96355c6ac8d5304fe021420d83b922750a3e00f86950d2e358c18586950d361a4c20286cf051e1b5437e808b089a) (ReplayFast.packedGroup 6 0x36401f845b012d2bd62ef8af48ed7096c0e5876a9a1700e4039435d8ace0d72684c5030a593416682847d090e417a682d06f08f6418a680c5030a6933f62b4865a99f30f341e5865a99eb020c142916e99e30ebc3514ced839246fc880820c99d70b7c1814ce7806e108422d807122ae0252671c5e10bb1338603180d099bb153c2b94cd981aa00dc0374cd78bce1a8a669c39119930e4c5c9c2e706d92d16095813301fa0c0a5a1c6170c2a2cd62af85d8965f0ed42004b138c0e0342587c75107ed2c1e24b885695fb0a648534afb8926103a57ac5590bb12b9e2ee85d895170f0453cc493081129de22d809494df17ac23849d781860e424b6c26d0d45255e1e0840892ab00c41fa494d85ba0d82495c02d0409215e14c86168fe304dc8d481728fdb441c049475584ba00dc3aa421581b609ec041825d006e08523f5c1d704091ebe36180728ee70ed420147718e96175a3b7c5e304e11db60ce80ef026d1dae13d8d1904a51da62f086a28ecf0a64068476586e20e6a3b0c6c300e91d76361806e8eb70f041fb475584a61d6c03744058106096c0e584048ea30f1c1e2865a8e9f01bc89286ee8e970a641c9474785aa0bd23a0c1e50e2a1ca239ec27d0e4f035c01e82610e4d1cee1ed8737893e1172399c0f9232d0cb625883d909850cae025819b06590c8e191864d06551cae109918b0805101613d84048e4f01fc8b940b580fe02d2392c05d224d0ab613e82ac8e43017c8b0471f81ba461238ec47b242d1c6603f8df28e2f0a0c8b446db80161b6a039c05900e501be02c806e80e301640384171810205c2106c05d0419025e03f809684a7020c1294173810205ca0bbc08102ed100e02f8402812701fc049442f810a10ba200c05f0801101e02f840684230174108421380ba084a09bc05b026d04e602d8138826b016c09a442d810a10b2218c0850861025603f809484af020c12b425581060952364c76f0d911c563b787148e271dc48f1470d8ee21d9a383c7710e9d1c1639d876c8e071cec3ae46fd8e761d0237ac7650e2d1bce3b587608d8b1dcc36246f18ee61cf2368c7730e25004e36880128d9b1b3400946c98d92004a362c6c500250eee02e83ba8ddf03bc02d914c8893022c22440b3810e02ca057c087015d112e045844a889f022c22745d58d261752111c0650445147634a851c8bb31a4c2ec451f8d2a147a290c6950a41146e34a851a828b018c0a240ad810e02b2055c087015502c604380b08b03197c2c044d58cc213522ebc6930bad176e34985da8ba71a4c2e943038cc60c0a348c65d0d210dbe34b836e86d31a5c1b44109811204220c1c0890305060604481808a471a54291440d80ce1032207c067081d059621381648bff002c2ff46d58cc642ca363c3c9215d1aa602490a08d4f002c68445c3801634122d0c00b1a01142e0058cfc8a0f002c67c44a9801633d224dc00b19e111460058ce6889b002c671442b80163372208c00b19a5102e0058cec880b1c9412943a18bd61a8a1c0c55b07a50d762b280328283018c0a04359875a1a8c2f583410409050e0318142865b038c04380ad015606fc19681bc86af17bc138421584a61c9c39587730eca1cbc37582a701260e5c10a432d8d7e421a189c5ef08d90c462a486a2861715140df430780ce104215dc26103c90aa634784fe851f15142994251a17614ca119c0c50a6508b62f1827283a31c743b78736839f1cec3aa4165a26a007a0a9c6e3027f1dc4382401fa242007a09dc07f01ae098401e809281ef002c12e8ce281eb002c675401f8016007c07a8cd90466353207ac01f001603dc00f823702a60d6c09d801f001604fc07a8165044e33aa0b2c00b19ce1a5434d869719ba09c414740f5801603d436d413f8016339c67c86990d363424318813e82a7455400f413b803e08bc005822d19d503de67682331b89007e00f8d4d0016092466c401f803e02f2076c66f0c7d02f60058cc8803f002c00f813a8173039c03dc06100f5007e07b801f0d321a6c34a80b90c62149469e819f0102194c32380ed0576121415480bd064a073c0a98afb1b063744214805d01be18740e886ef0ee21d5c85284a90a6e14f429884190926372a0a9c1530d2e2bf41bf8a8a82a718746e840bd801602f4670806101ce059403dc04500f502f6040819f003e34f407b80b90d321a6c31880ed05761214154825104920174242800b0ca6191c34b915d19fa02f430e86f30ede1d1c18380e302a60cb466b830906ee29e20a9c00b19fa0174242892b02a633d40e283b90b12100c2a284191a010c1e0058cfd0d361a5c669847108ae0ddc58942a9855236ba15dc2bb1bb103b634c8d3d033e02041cb83b101da121415482518492002c670915d19fa017405e861d222508f6285863e827f002c349869719c633f41ad85c112d903b61cb800b1a12370c706823d08f2037c6bc825104b636aa05cc00b027602e407b801f001603b43558d050492375a076cd3d033e020400586530c8e34246cb8e1100c2017428481cf049e059411e8305065a35e485481c90312083439087650e1a05cc076813e81731a6400f80b907610aee00582491a110aa6005824919cd02e607b824901710a3e12d895a84a3365c02e9116841f0174107413b99f209246e640f7803e34f40cf808101ee36346d1805d039a))))) (q (q (q (ReplayFast.packedGroup 6 0x444e2f681ff1b17362c181472584fa1c92390c721041d443e173836ea21b0ed420a8400a2170724883c28b041d1ebe25387af0eb1440e02180e102dd44068588306a1eb125418350f3852a466a878c0c501861862860c467217f0f0c22450b384ba396a0bbc50902ed350e02d81a51a851c161e8865a8297052c8cb42a38b1202142e081cd0e4a083c38b872305461c1430150af8122064a853c6970d453f2633a833d0d213ede1ee84c70c7215ca7c5c3dd1ed315442b74f5587b615ba7a0c8450c72171276dc43f08e53ade2a7856e966b17dc89448458a4e143241bc5ef015209ca40bc37907351f9e0458b348fab0ec43d5c29d0c411e8e8088e7f082e406a3c9cf8d1f3217047d0436586ca089a296c0870bda07fc13a4365810e0af41afc1f304dd089e3f387d50a5a0d943d581b30f26089c35f835f02da1e8c3488831102e0934422481781123d023d1c089010e3af404884ef1d76205a1afc2270d7e0dfc1af824d108a20c43d1869090630324063808b0c9219cc34047a3906e022c04485450a3d0d7e16e835e86cb14b40d987d51d6e089c06480c70f721e8c41887d311020d9442e8f3b0f920e5430a881d10f90d963dc81b30f460b740b68edb06ca21f276dc7d301162bd42f085d90abe16ea418c08b010e022441380911eaa093443e8af510623b6c42e483190e2209c06380870056005c79d883107f20e541ef837f1de13d560438eca9db705b475e483d85ba20a61bf8f088eff0984765452d844e3d5476d852d107a20a429e84dd03561dfa296c0c9010e022479d87ab0a5a3bb47a98fc306b6097480183a51fc13b6e7aa82271ed23cec76d87929ed33da43c94edb8192022441b852d1db53da611380870056005c3d5882910223aec40b809107b20fcc7714f5581160224292851f1ea93d6e24f861e9eab20dc293883c9db705b47a94ec18946187a75dc08b010e00ac00b8a6f07ee11ba537c08b010e29ba75bc7bd0fa91f260458af5010e00ac00b85e10f9120761bf8db88fb70f7c2b747bb8bca1a8a340c5d90bb6177430b4227869a213c11386810f761eaa3e9c5e710c51f261fb84728f770af4043826f03be0d0433f866b12ba1eea3dec66b0cfd1dee04382c5214d089e11386818fa60d043de835985aa0bda113c34d109e214c7aa83411ed2089c3d987ba844f0d041d583a30f92021c1138359046a1a041308eb106123b12340cf1706123e2a1acc0871f6e0984766422786960d041d583a30f92089c11a8f5a844f089c4ae86810ef5089e0458259002e00a41028af50cbe089c0d983a3004e0d6440e812f1e761f6a3e4c2590116021c00b8029049a3adc1ad8edb0f923b0275bc24d04b2022c00b80291d763adc3e4c20515ea25743e44f6986820d2c78dc027002e04a276dc25f04b63b6a75dc0870112097c12d8eba9d833b0412e8f6890c7022c043847090a7031c0458395003d1f6e04587db10a63c6c4314f8f89b635427b0c4290b893d6e7b08f0d06123d6a79ec4dd1e593cee045808921513c6e12684291f923c6c1848f8e9d6f021c0448eb71e76097479e50a9896e14822c8c5910cb5429e2f4827286cb09341b2509f85ba427a852c5510ae1422625885272111428633186a2a13f05b41b050978a4e143a848c03700e2455c38c506386e60e6a7aac02702893cb625884c49e1717f487e4f09849a0d7a76ec08304f6350a731c0ef1bd538460e481e49c1f11943514e0da01a10848114e0b892a103a703c04702dd3816258850e9c0715442b94e0180aa2c3a6ffc08906d937ee15083988ed717043b54df7806e115c04a4df580a204ba0b8c19d01de05c26e5c03d1b951d763ae86e69be7455c0494df18bc217526f6c10721ed37ae02d916a9bcf072c12f911e9bcb15846f0c6770cb5377e06280c30c29377616185ef1bb702841394dcd84f6072c12d82529b97115c130809722e20aaa6e2c1010289366e2468d9a9b8719d419986909b7f02442314dbd86e20da2135c26b01ca02ba6dcc24d0bee3f3a6dbc3851b630b9c1b44daf8a9e15c26d5c1f3060536a635c86a2826703ec0c0412d826600640964da78bee1aba6d2c081010a14426d1c4b709a936862ee86a29b3f125c30b4d9d8d720d3e1a786909b370f241834d998d2a1a8a6cbc6b50d45364e03f808307f7078413343f187e200741fd4d9188ce0fea6c6c04f08ce0f0c1f94d8b8cae16026c2c2e106d935fe1bb83629af701fc04182649af3199c8814d758d7e152a6b8c6bb0d4535a61f485809acf135c2a545c98bee17226b1c43f0a3535760be851c9ab70b4c17b45118a4e14426acc081010a34da6abc6670cf9354e35e86a29aa3131431a867c9a9f15742ad8032877f12dc28d42b7856e0efa6a6c1b101a1099615082649a9707ec1814d498cc21a8a6a2c08500fe34f26a0c085010634e269fc2bd076134f6250845e9a77020403f818e9a7315442e54d378962144a698c085090a1c4a697c087244534b602780ac854b34741528b489a5334b40ce8d289a5b34b478481a51ea934b60d1819f034e3c2a694c1a1033e3cb2693c6e50e8910ce06e80d501b63b72201c403086601ca691cd231cc60a347374d258abe174a691c28104fe3a2268fc0430159346e2f784728a2b14540844d1983460c2409a475581b60a0c0e687549a2f03ec0ca81809a23) (ReplayFast.packedGroup 6 0x1b4210806300d6019c2c58f330076135c2838525019a009406d827d01e608542c1820f0e3644ac372829f1a86120c2458d0520d2173c225845308d23bfc04bc261012d0a7e341877681e7030403380150bce17a4313915901e5085606680cb0182019c01280150b7617ac2ef85ed0896184c079c0af20be41a47ea80f31dfd01b6035800b01e2162c283806700ca018c8038de91e5e3e9c0b181a5209a037423e868f00da15243518725048a08547f4827d053e083410783090b0640bc2dd83a30bda1ff2392c06700ca3e9c0e4823f1efd0a7e033805722563b747e8421580ce01947d380c1002a18b42f385e90c4e45647f480af20a6412c7e88efb039a03ce2e0821480db1a3c8b0406b81e2019c20d917701e601b420d84170a0e121c078806500c63cc47d481a50eea08fc122806a8413019c8bb40f3883603c403391770b16058c3be406b9f023fac0e4806b07fe1c92078c58b01e61a3c26b8683109501ae13e80db00ae37ac8cc806b231e03c4203800d04120a7a676c1c90419211e12690788b1b17ec2c648398bf60de487e40f38b16134c03080f50b16057c07985490d1614023bcc4172019162e283852500ca018c03088470ef2162c41c848719da39b47528e2d1ca2037c13e8775047e350c721912b0392083418283091d0e3a4c828854a9d2703040ae916e99db14947498cec9073019c03085251d323a6c29c88391d27152c346815d109613ac3be458b8ef2019c0318e930b161094799814902ba1df22c5c067224e149403190651fe23cd406e847d04fa069411f858b007245fc060806700ae152c35f815d037a06240cd8f0100fe098489e4e938ef201940318487083a106c7d88f371fe608fc0d280db1d263e243ba806b03921c941ff80f0a0a3032c35f83929d27121c02b81a50eea37ae06d827d0e2637ac36b800300dd33b60ae913a908f09143bcc06720a233b420e87018836408a2c2cdf9084237a2283c507108e1de420d841d0b0a09148114585908e1de42c285070e011ea60f082fa8e031c0420e84170836002c01280151c12415c8118ff30d4608fc2bd8f8907ea17bc23587a91e051de62c28507108e1c04005806700c6009400a8e930846109482690151e6637e411f81491f0a057435182450af63fbc1fa85ef08d61de41308efe9d27019c0058025002a405c8328dfd0842413c11f8f870d4615ec12283f51fe217bc23587a91e0121de14188768e03019c3808e9319da019c1228fef084a3fc2749c41b083a45e481147018e02106c20e854720e51c060338ced0e02449a676d0170f03109480a470199da09f482c80db00ce1c0411f8f868e030524212878103461c023c0c6b70d7e032c03390390726439419d878099db09f482c80db0d7e032c0338e9302921094676830506120e4c81c505980ce018c79a84251e653a4e2a3906a908f141c2c2806700c23a4c423905120b23a6c74c841f1d16151c0308067047e38fc6798025002a1a8c2bd824507ea399c23585ef0f52387282cd05100c23a4c4238025002a416467f8ea508263a4411f8e430a8e1a8c2bd824507ea39b423585ef1c461ea613087a8a0b341440308e93108e106420a8e8f0a8e018467d8025002a1a8c2bd824507ea39ac23585ef0f5242cc710505180ce018473a8e7b083239e2753c6d10e5d3a762f486a2908f03348a047fd908e1ff415087a89d27019c0308eab1d3a106475340f389a603ca283d05100c241642838ea71cfa104c0b1868f1d26134c27e45078a8a1612079c50701e5113690e844c85470a0c03082a29d2b11ec03080571cae020c14187130dc645448c1916b0547189c8ac862d1d2a3a341518e64a30703340608061004a00542f585ed0afa02bc2258e3d1c363a3412f8457012d45462ee85df22d5141e269915082cb059428350679d421164710505980c2414403385850a8a3a72828c58520a2105c21080670a8a419a828c5850a8a002c012801520a2106c2a4905902be134c1fb918307e541460338025002a414480c84d307ee0fcc0b18549230717ac07951818cbe0e828bfc0c100ce05740df81c50312066c1cb873d1e0144b631b82f6a24f019c0328faf225a3eb22c5cf87084a3e122c2c8390a6e449a079c021002a428409740f184fa015c8bd87250d8a162c2c280f101e618fa8bcc2451fe5452635e90a6a24f452489391790a7545de80a9163882e402a8a4d12700ce01848b191491cea10948a9901709a613da3aec75d012945260669177084a45fc0b19148a2ff45dc2129127019a13fc8a4c533229145f633386aca2f313944255177a2c60184033911d1d3945d628b8530a2e717bc0548474a2df0e8c0e2516b8b76091411f85831cca38f48b4c1c90e4945960b184d30a01458e20d8419224e033403085331d5639f48b0c16309fd4566066802522b145761dc842c9cc70674731486f8962130a3dbc7b70f9a0784437515b83c215d28acc5e70bba112a201d1531ce900160088005080545561ee84caa24f20348938839094616e44235153883610848035151804a00542bd83f6a29b17b4351514980ce0184755841b20d544b6033806500c210642128e4aa24f449c1a8912d0182071289dc77d1072139c40651358de20f82896c34d224f447481251258cda44862fd86aca23b0334299511b8bbe112a88cc37921ad)) (q (ReplayFast.packedGroup 6 0x12fc0bf851c95530d6455451fb88c2023413b91f983be15d28fbcf35099147d624e8540a3e70f7c26151f18d2e0b9c6f251e987921234225505f9c7a018a6edc1f704e133261e1905e8c83060c664406380c6009404586410d76429c322836923ce376a84dd07f13d11906031864121360dac1b682e70726477e06181c2a137018c8ef86418d2e1af4162827104e645d44b68b490c8a00bc032c18306d9018e045843723d2018c84d806481830b041394065811610dc435817f087647b2031c6bb0a96429c322864106d2376c03180650182032c0de839302d20ca26edc2b71bb60a6431851ef856e00cc0538272a3db0adc1388273014e07a401951e9886e1a5c6a9864506d20e1c6b7cd6f21f1376e15b8ddb01a1479e2489188a3cb022c83e84d50786478e0888032a3c303140e143eb87d6029c23a51df8386060c062802f1691477619a8322a3b703ec09451d98cc236628ebc3eb08e94756017801d025d474e2fe8c98a3a345e452a4c939f1e324a46cc63d0a25033646c866709c619f2012c0250199473e1b886b08553197415451cd853a0e7a8e5c6bb0a9547260b58d36a38b0b0413b51a194d2468452a51c18cde46ee1bc86aea3730f547b440cd819a2d228dbc4df1aad46d635d854b09ae13128d9c4df178946c626d8c74a35f32342e48c8aa35b0dc435751ab8202060a8d4c4910c2946968358f8f234745e465451a19d2a292a8ced12d0cfd466e8bc8ca6a32b12c42645021857a40828c9cc5f0bf631625f3c5f70bfa2f9a659c5f70bfa32ca62dc5f70bfa316a8c5c527185d3e0626e8f80a3130b04318518789ca2eb2523ca4722f229428c2c52718cd460e02a83f6a2ff149c88c5179896221128bbc52721ad38367068e7a9b2f19746cb50978962425a8bac4910ef945be26d84ca9b5319746d4516b87aa13228b0c5f722f945667c78c8aa2a3347c5f55141a106318289ed083191544ee02a8474a25713645e243ed87da08042c0512789ae132a88dc63b05ed441e2fd90fca1f30b143be48138042204a859c1df05f541ae8418cb8a0bf07dc2c0505982d60632829c4d909b62f8a828c4d909b62fb2825c3dd1c0540860fb82769fd3128c2a04fd589b2281a7e8c4d909b62f227c0c4d9115934ae1bb8d2a9eff0afc13b4f41898a3cd631e82f69df7136426d8a12911b136c26e888c8f5f03743d74cf5833e33d22c6c66d0b193b7634d832a9d3b0f6c75b42ad81b60ab204bc03d012d018602e80609d2b17dc7a04177834205da708c0391c2129de06c8a7699cf0a442c3485381b2339a38cc0d50e31203e17083688f831a5c42945cb809602b2133c5cb0bba203c2ef886d0f82178c3da81e104cd3a4e026820484cf01fc04182670f6939662d78306800b16240024e3d82fa21ae28e87c38cb20db23d8c0810106257a2e5c80f0f8201fc04185cb10f21ec42f283fb10d5172e3e0880f0f86021404185af108215542e547c38f86396422985f1010a020c2e585551c7939662f685e91a8221b23d8c8790bd21ec272bc1e10ae1203e40787c09c570f7c230480f8f86021403f8e2b101d364e0be88328f87021404187c30bbe17942f5881f9042172441147c38f86207c2f385e110da21ac3e5c085010617223e1cd930f96178c2f787c28f971e9c2f087ca9c970b9c19247cb9a821ec23e1cd4110411f063e087c28f8f13bc34847c1810a01fc3e087c71c561f2a71ec5ab108138ae24f845e8f8b135432586908f871f0c2f585e10f891f1e2ee85e50f8b1f1c6a087c48e4319641944005800a1c826f9c3df1c0537ae33b840c9bd336bc2b885511849347e2fd85f717c9341662e83df18511d1601b87449097038468f4833896e14723fec56300651df635e86308eef0db41ca47758b2e43d23a2c0d51be601ba392c48f22e91c562f08565087a174a308c6bb1d39183e30780cf0c211bde2fd86ae8db71b4438d458b809e02aa2c2c41f08b600fc06c847b076a44343a2918f0de21d641f084dd094d0126024816e8a0f0b5431f43118b12441a154c6b70d450a8e373871503cd0a7e38d820e802b0334012801508ca446c1fa42098a2e060a0b1c65d09ed04de81690210b823f0a079c1a5026d03c613081c904fa1c9c07883970dce1c543658e11041a0bcc182835281e30984049406b85420e7a030c083039a1b1202bc5e71ae1008603580f100ce01842c2858b02c60aa403580f10b16141c033806300c2015c07986db041200842548e8b1c5205a40d28e99065611f470e803f01b2116c1228e6704fa02d412e8e58804308240318061090e008414f8e2702c606941888e8f06561a3c70d807f01b23a5401e8e571c7a0a8c2be916a853f0ed42098021090e082406680cb00c2015c14f8163034a0c441958e21048a39ac37b874d080e160c2c48ea90c4e185a37bc07f04fa035c37b46db80d603c403380610b0b39d473984131cf10a7e03180611c4e08562098e2a804314940668061004a008434a912321f21b6c419420980420054331866102c604ba079c06b01e2019c032806100db392c72484131c9d01ae033806500d601b42108fad01e601b4210806b01e2162c03390150b0a058c34784ff00160c42079c06d084201ac033820901e6072411f8f84841301b421080f1041103ce2c5868f02c608fc122806d084201ac0338f851fde) (q (ReplayFast.packedGroup 6 0x45e44e18c1921c632b2230c08f08c1141e2a88507129111862d7846080c716e403140cd87be0f745d340c194b2287c52f8e9d1421018e04780c100c6263c06684b1236903366548923035a0332606cc931951263e0478063084e469249bc4d91f6d018e2dc80628fdb28344c7445d88ba1fb48448a0d19551fb66478bcd0fda326222ecc0d182a30742938a1a80c716d4047845d00c6354435d854b09ae355c49b4fb787ba130a6b7c8ed244e249a6a8c45d0d76109c2a584d71aae297652e85af246e44a2031c45d0d76023c6a8918909220a9405480629aa31aec8f38d1c88c3109c23084271f1e28346394a4d82d60db250dc5fd120719b435647ed8bfa0f6424e905a88bb16d422e474187b2136443746a5843e35ba22ec45d011e109c3f68a1b0962467448185512252143469b86a50e81286e213919d137a489c48147ed94364744258866722f229342a8863f05a61fb250dca411f1e292a4e4ccd306d51176060808f1436272412c8355084e420c6a88caf08ba306a6a8c2591aa245e422e8c129aa3327c8448c229437023c4e48a1b14ba288c5258a5509623bec8f94a1b9f1e28d24e4c06311cb0b0441b40c18b6a030404788e5147616e421389c9195212c48d191b51971272621389c91aa21ea44e5c9b922f2270a4e4cd5112f92396047818900c6113c0178d1d019e1244472497d993645e4656493b87be1322486c4b109b21312473c16b06d503062da80c088c3283465a91791949030647381890182018c230808f121a1aec2a584d70b7224de4999227247524ce7968c9e921b109c48691290bfa1ea4213923b0b5a27048bc89b6921b109c4818a0d0b5a32648bc8caa920732bc8bc8c9e91df038c05548e7a33a11823bec2e700c903060478d1d089e1244017877d019e062406048e5a1f20302320c0911dd9118623084270c8248d451b4641884e16e42d38a0d14c5118604784270c8215447c5866708c228243f6d1c906d91d0631f816b05a60db2320c427146e169c6ab8a0d22b11186169863f09622822060c1830c820daa047c08f0182179c2f48e3d08c22fec48b899f012248544354461a1061184060808f0bca109c3a092270bca17a4213922913451d0662b8a0d2455118606085e7011e17944818a2c811f03042138e3d011e247c2f385e50bd21182300c4e11f6d1186230893b0f5226b2230cc1f215e272a047c0c10bca179c71e8461011e1d04213890c88c31184857874088c3023c3a080c10bce17943d48427141a487433391fa88bb0f7c8948d390c0237cc230845d03c6379c06c87ec8e831d044729217011d239606085e90bce38f490d88e68e8303042f485e7011e1d042f2898d11ca16b44e748e58cce25f23a0c4270e8248442f385e92412263a3a0c5e50bd228344e4408f811e030471e84270e8248842f391268e83179c2f28a1b11de02442f385e51436109c3a0408f9c7a03042f4842706aa17942f388e5126e023c49952438cea0ce41925241943a488452b40c18b6a16e40605229933644a42fe922891d30b2c1d840c1818223a45128c37132a420c9138c5691d316d4474523f8cee0ca2919c4df177d246e28c865a91d3246c34b88e91b2e322a474c91b243603049198e3d11d123c656e9223138d23a621388f1244e23b489485fd0b5a23a2478c8f3225217f42d688f0a4671a5c6cb8c809237486c48d86bb2465246e71e868309b6246a91ec6bd0d6a2e5a3bec2cb0ef948ee7c58982a47336f435752378bfa298a91ad129246a3e2c2d68a12a46b17f47c58a0ea46735e42a5523183c20bd2917c6710cfd33760f08cdca45b0134059522b8b5a3142914c5ad1339489e0f090a49207240c50a522585aa03b2911c1e10e8d24364869221123924363d4890ca4430f7c69c846104be37ca382c3cf0e09487e50689d4a43b308c2d68c1ca437416443551fb8cfa0bec26f81e1174525f633e82f709be18f426483df12f9456626f8a0e941b15542fe85c48e8311841ec8a0c811f34e41ef9129050e11846f98091011e072c3a08de6a24f3e2c50150e383c20f7c2ba505f85ce0e141b74d6f8cee392a6b3c1ad025d24ee49d8a59143e0f7c5c4c09108c1244e02680ac818316e4060490185aa4812060ce3d0182244c82f8e3d018235bc480908316de2d7e907839f05a60a7490582f4920324044fd4903945215447aa8a049203483c173881713c923f61ac8adc8183417c8ac80c111fa417c71e8d6f16be2e2435d92030cbe2e341ef91270a9523f62138c752406191432f836906e235446628c2b07be438c8fd40c1a2b2417c71e8d6f0182359c47e89012406197c90889029acf246c90186450eca0da2060c86b02d6064404680c09aa31aec6b38d50a2b3417c71e8d6f0a6e486c8ac4d6f8d7a0b148ff827104e6013405680c31add486e1608ddaa41f0db41b4816b06e2063c1ce808d053a09ca8acd05f1c7a109c8ac920f195a3064528921787be47da907c91b241e0bec17b81df05a609d41b6808d242b05ac0c8520f949a483c50c5159a2b2417c71e84271f1e4854493920f1221485690a8b91241e2d8a90ac18d032605ac046836b04e6484e1b890e2a41f0f7c230920f1c0548462a887daa41f077c0468274a41b0b04905c1df04e148262fe9128a40f0f442b4520583be0bd2901c6bb214d47fe2488630a3fb) (ReplayFast.packedGroup 6 0xe761ce90ce91db197c34b85e50b4e2e248a48ca519523c2c1b88db111d9309e8418917073a32d429390cf1aa2305450d8429184e239e2fb86ad0d6618d41b888e70a1d309e61685a9184d35466448527224a428c2508c2b0b52309265ac5270cbe1a5c2f285a71712433c3518cb5182a286c2148c28996b149c665923d0cda44643588aeb06e20b9c1b7816b1e6a143a649c4291419323e2fa861e971317946cb491798ca31d448b839d219e31dc6018ad78bee10a431185c506e218e41b5816b21092aa62fb861e925310a41b483710c45247e2fd861e922f245c34b85e51b2e420c64b4917873a433c48b86970bca365c48f8429124b420c60d491f8d2e17946cb90830b4e272a48bc6970bca365c835439d873a123c298439d85e60e72482d1c1156123f632f85eb214d23ae1b88db08a27420c627439d8a26364c1ce842711d616a460a8a0d18d123ae2898d93084e30543be478584b618823bed08318dd144e0128d93073a1df46db842706b22b6c56685f70c4617141b886390a260daa3becd930b6e0d6432f8697084e1b0435185eb089e0f3c1e18785139647c456e46238bee171422fc6330d5d0e764d6839d0f5231f21cec8fd11d60f543be8025084e0e743118917191245bc22f4623938624945c48c18873b23ac1ea877d0bd62414012839d22560f54265439d8d2e317c4cf8bb7094643b46308ad705420e7429f86ab0c4524168fb8c4a91d723f43be8025084e31d4647891719123e3c22fc42711d6247c6db8aa908be26b2475c90511d5243e1b8910e920b064c4d68091180d23ae4758905125e243c15084a10c4617ec2d48928922f317c4cf8bfb122e117e250809108bd323e47e85eb123e064c0468474981b0a843114ad79b522db252fc2a10c41291e250862491fb38f4012877d18ea420c2138a4711fa468c2d48a5e91fb31842d488fc94bf23f48bc8c6a91fb310447e8c58948f466c62f4a1f83c236ba422c49f1b7d1df64228d93096e14740b5877c925b0f0c22748fd8a4e4492422cc7518d6109c79a88448a2705ac28948f1809602aa404c5270d61009601285b922791df60c6891e856f2764110d22315d5018e0f089b6804b16e403182b7004a1aec2a584f11012347422780cf005e0074523892d025100968418a3f056e0884227801d00620094031877d11b24792110d083147e1df4472822091b3046427f42218efa018c50f85e721060adc012808b11b2196425c8b49019e297c83e8221124523b656b8379170d088625c8b490922196425790c7084e088452685131819236650f842711b216d447e8a5d11e223b417c81e112e245fc4a84a5d95ae488c4de48fd993e32bc5c8917f15c923663308697084e0b9c52e85b50ac623f490f836d03c205ac17c88d9181b283465248fd941a33022b1c6770ac6196a3bed083056e109c3be8c0d11fa305629388450a2218d40b588050d6130361ac8ad696bf149c63c42218caa192c110477d85ce1df407d836c94bb179c01282e706da05e452e4a5f814a475a52ec08b024600cc1e18a59833211d2523c1b3037204a250fc661131f179c8a4492d832a272248ec49d0a7523b631e8844902718f417c48098bce1984901422184421692402c37106d51e1626a84d70f0918be32b8368856f018c33084b71b2614740b582b7229217a42f39083100a23cc511862f127d20168418063056e19848a485e50bd2364c40288ed124e078417c82d51b6e23e2402d08300c60adc4028661229217a46db835912a1201603182b72106489c25b851d0cc245242f385e50bd205ac4e7862f18451fb625b84d50f9b0f0c3cfc05307e91e16896867c856f16d40318d93056e12dc28e87850f9a1e7c6b747cd82d60634479478580c6364c3cf878512391e7e03184b720b214723c2c4b71af246e426a462f8122064215bc62f0fda10dc21d806323fa364c04587850f3e2e4440482b68f3f022c4c789270f3e0ade15b8a1e8f0b17a43e68a01125a23ca317c7ed086e10ec03184b70a3a05ac8fe8d930f0a204c2f48661214e20143178a1f8bd225f2483c2e707160da2402c5e9011620148f648138bd2198421b9203096e364c409898f1aae139448348138bd2022c6ab84d709aa119c40982b704e5263e2f48b5e8f0b10dc21d85e9011606343c291ec92fb09c40ef90a4925b47bc176920e8fdb17a403184b70a3a05ac8fe8d93084e25f44c7892d172244a42fe920d172a1fb43a38a8c925b24b40c6881711f124b621382e70fda483c506892c9397283465a47ed85ce12dc33086970cee47c432d844b0ac603143f690b0931f25f403185e90cce364c25b867d09ae13541e1844b05f603140ef85cb04e925f6213908314b91fb62e5805104e9018e2dc8063228216e43f649798cba1a5c17386750cb524ce2f490f88fdb16d43f680632106109c89485fd0b5e3172491c39306d11fb6031908318ad03062588c6e811f07844d6406380c6023c2f380c1089e00740178d67026111866ab893288bb0f7c43740c180c617a404785e70bca109c23085ad08ba03044be87ed07be456c4e547ed983245e4607445d811e018c2f3844f1a3a124423085ad0bd217941e18427124611743f6922112f228348bc89c092f326dc74e89788fdb489c3f64923941a490449c4461811e018c2f385e50bd2109c2308c0d148e)))) (q (q (ReplayFast.packedGroup 6 0x239c4d64a478542239c5238c06981b42a45448aa5134a30342fb8c6a981b30342508c00954b2dc45bc88e78a4e239a26ec4dd1e812a2634b90ed21522a244b389af1eca26b42fb91190d6623ac4a24a89951205ac854869721da2a940358c15223231b42878ac90c6a473c6d84c158a4e31b2552c69721da2dec8b58b710a1e2de431a8aa4951308f4854869721da2a248c28b7517262f5460a86b106f22b8260ad18517aa1ac41bc86ad0bee2b8a5eac66f15852a265c98805215214bc8b0919b0d2e43b411e8a8921ae078460a8bd522322b1a86bd0a91eca1ac433789449ecb149c4d24c15a3361a5c8768a89022a045c0f0836d05da08145ea8f6522322afc60a85c10d652f562938747157d2a268b58b7b17aa435c5444bd5a2d62f528cdcb93100a045c8bf91790d6145fe33789e6a2fb154431f48c98a4e23228b5c52716e145861b682e7171243ee06181c4a1db179c6cb50a982fa1f0c84dc17d1f6e3572844c33f0d21414621d90e29be7204c2874c9782460f8c8714c1b85ea18ec2b84c198aa2171a5ebc17d21512f462dc85f0975f0f744374ba18be21a8a50cc1e11be5272e67c83069253012c09748dda1362eb211ec23d11b91d068b08bbe847b08f4364c2e10b4f05f41b6439d89ba227a196c4b122d6160211ec5b7047a0b8487d85b714320e742d38c310b4e16dc3a086c9197230645eb91b106591d065e591b7192d1b262d385b7047a0b843a086c9236e306a364d1b7085224a436489ca8e832e841b6816b2371169e1ce85b7047a1d045d785a7176e43b463045a7a2fa169c21490ed17fd169e74a8a0d21da31742d38c628e8316dc5e890510e82355c6544741a0a2355c5f6874118552f462db908917a213646ab8c6ea11316dc293908909b214f2844d0891f1e2eaa5d7cbf3022e2eba8becd7917352f467c78bd0a2c31384465509b89ce2302840c393101d41ee26c8bc6984f128424e8bb8975f2ebc461849d184d24165b385f7120938f62fb91c09adf0b4c9024acd8cda2f0a487c5fb0c4123762db917f047a16d40be890f20be38f429288dd159a05f46458d6f1552426c5564d6f95da201486b4acd997232ec56e8aa98cde2a962fb86ac91bb08f44878e3d0a4a45fc2da88dd02fa417c1ce8aa509b614f2552caa5155245848408acc9553426c62f4aa597f645845fe48dd847a05f42da890f20be2a945548e3d0a4a4584333867d09c606ac46e4aa995b641fc27181ab11bd2a9611e839d0b6a312c6268aa51c79243e841890f22fe08f42da8e3d0a4a35bc5cb8b990bee1acc1b88aa89adf149477d907b1ade426e250853e9adf2ab41bc8d6ea0f744645764efb82fa2e4a6b7cc2b17ab17dc359490fa1062e2c11e85b5197632e40be8e3d0a4a17dc88c86b3121e2b7256bc48f08952b3683f8aba955305f41b54aa58bee14948be4a0b893e41ea4f1c4a115511b262d38cba8707072c3648729223d08f68bf823d073a282c1c18a23142628c41968a4a870708f48bf839d0706282c552909b13c60cb483f89e093c741fc4f14aa5847a0e741c18a0b20fe279211ec38322fe0e746b78aa51f1e08f45e88c130b7f13641ec84ca847b425c11e874121122fb211ecc2b155a3054337852705aa08f42df86ac954b0e746b78aa518362f6c8cd83d91df52a9655284df23622e845e5842915ae28345ec85a717a92a9683f8aa5152a0cb45664d6f8a2635bc5d790ed188935be8d291c8870745fc1c18d6e9bc3306c8cd8c97210a32e26b7c39d23a235bc173869706da0da40b58371212e304c5e891a107b213646f084af098535be60d8bdb192e32e421483d91396169c6b751d1988a313c8e4cc611af22ffa8dcc4b1210946d600d803107e50e0e1ce83829bc3197c6f051a59aae13945cd8baf1af22eda6f0c5571bc10e0e7e88d5683a307441c151a395ba136454e51a199523c2c652519d98c23c2c62e519b992e12c46274efb8992313a505ca0b1426295426c8a309417282c77d8a249417282c26f8a26a30f2acc26f8a94a2ff23f450c83a9032a0daa7e8d17f1fa2461c61d5189a1c60da2508ca1122ff30c49198c789b7f02240638b8987260daa50cc8fd0b6a1b02508cfd122b230ea48ed197064516a62ae81ed0b010e760928a1907d21a5c48e8b891b7e0e7451a85a922f2284429f491d824a2472406c0211019247650c891d1b7f12dc6c9817d0a42123c6df4a118942128c501491d873a28641f48a3514ca45e450b891d142235e45044a65940e139451f4a218aaa17d42e348d991b2135250cd059143116a62d48a20943316dc50c4a21944229245328c9314c145e62938a3294b328845248d7914c9286608c8a190cb2416a50cc5b5024a046452c839d22f245fc50c84e9111528665208a1914a224a4529517f8d0645e65338a4b144610a48d04a598b6a23f436081ab20b617ac32c8a5906d945be044836aa2b313a427288aca28302fc0e2512782f20db287cc8cb09d62efa6b7cd6f192d118e24f8462a1c70bb41778032a14719f43358ac0a0d70f4c019505b89fe13521cec39d20b312dc6c9817d1f6f148479ac48f0a6536fe1f483c3089535e62148c149adf32ec60d8bdb08521cda6a8c4291d29309e2738540922f355c2728bbc91db17f46de90fc873b309c841891711da0e746368c6b0bee300465ac4a10c3d) (ReplayFast.packedGroup 6 0x18fc52e84b110de0f7c6158aad0aa203b231fca2314ce24fc8d28a4a8a0b08f432c85471ab9054e6308abd18c631142a880ed0bee44a42828aa8822b268c4448a30819708f40d982e705c20b4c4d380cb022a1544645411594ba13a448b863e81970b9c17082ef0c8a196411e81890d2e0d540be8d5d0a42022c21d81451712032c08a90e306a600d405285470a8a3bac70790231e4e3d448068a7702a605c24d3ca0114ce29a471e89f092d30b841778659047a05f46ae85210a56112c00e8d6688d311a44b4498193f611744f2446988d2356c1708a3a88d308f40d9823d05ce0b844dc8469130227ac4d38a089303270c4d281e1209607843a38a9288d3191435b8a1b0d2e0aa417382e105de1934169865902fa357429084271c1e11a40d685451bea1a4412289e10aa23e2c4c085c493c326cc1ee923113c211744fc4a0990de0f744bb49eb975e281a4e1cf8b141126e617089950aa2395c51249b3a1923e0a4c0c5f71301117688c85250a950e761ce896908b9263e0d9823c88bb30ec2d38c6f08ba302a4b4c23d0d2e25265e882a8873b0e74645823d12921aec34b85e7214228fc91389b0929332342fb8aa51361245e3378aca873b0e7448b8c37175e2f1248bc69721da0e744a48917175e2f1a4a4c9171f1617dc5528976922f1a5c8768c390bee2a944ca439d847a06cc1ce49058b6230fa1cec69721da0e746d883710b4e245c4d28dfb18d90e7634b85a721da245c1ce89b915a6329c31ac3791bf50e762d389050d2e43b431a894715aa0e742d88ad08c6b1a5c8768917098a18d463683791b4d245e5c28b8317aa25a2482c69721da24146d883710b4e310c4cb8dfb16cd24162d38c43120a310246dc3dd1755141e1ef85069113488c55e47539b5e2e52283c3dd173d13a62588c3a873b17d4552423d873a08f463884e9073a08f46ab84e5178113a6526839d89d20b4c170839d0a0e294491889c28a0f0e7427486590a0e245c3a984d709aa04641ea88db128a2224275897a91b713a41ce82e114691d4e48b839d09d20b9c85145078ea6236c1ce84e905ce263c3d48999129226cc33584b10a0d1d4e46d8551073a13a417382e105a627ac513866b131e1d4c520499f945a2ae4911899e928b0784701439d922e13a417382d3073a48c47b28944873b245c27482e1073a29946ab498f931e13a248bc39d1362245c27489a785a648c248bc4e905c22e02274c4e9134e1ea448b47fd8ac21ff248bc4e9122e28d22b1c5630065245e092891694a705f41b7491789d228d408b891709d229545298c3094ab355c48bc4e9073a295409288da89d3300c6bc84e9122e149c6f08f6589ca25da6f0c66703c21ac41b8836f05ea143e0b5863d0a1d251683f894489d335e4274839d14c935e66ab8c02985f0cd4474c6bd11d1245e6179059122e300a617cc030cce169c33e84db185d300e7b288db073a416463744e9824a236c7c784e8975307ac0fc803289d3236c08b84e91aad236e46d8a4d873a08f464048db873a29344e388db14aa07848528cb897030e7451f4a4d873a26c4854839d1752236c52682d305ce08845c084b10aa218fc337923113e129361ce8c8b073a2ea446d90a906da05ac84b92271495263e32c909a91b70b84331839d11b62934364836d02d6300c65d898f1bc1300e1ce8cb9138e2f562fb8aa4949b0e7446d8cb917522e2c40b8add17aa077c70183dd17b526b62f3847491b72ea41708a4d073a2ea43648117135a236a526ca4d212d2f5619886d497530e7461d42218442299a5c0ca5d14952b1e9118aac954b4294310825b18312a8606f861d05024452529c4e3119513a627488c09437179c85349ad9e7a31ba473c3df07ba2ea21cec39d047a31c4473839d18e9239e1ce88e71b6e29644d38ac1244628d2473c39d135a239c4d38a351806078470183db177d239e1ce89ad11ce36c41b8869721da2dcc63b8dfb134d239e34b90ed16e6294c47385f723822b024d6c125073a42a417089ad18ca293461891b9180526b634b90ed073a2dcc50d89ad14a7252471e89c494370b8408b867506660db4181817921ad26b61ce8b73101e1a5c87683711bf631da473cadb2446294a08ac43b022a438a1cec23d11ce31f411e839d1b6e239c8548bd5230a319c34b8d790d5a17dc60290ed18fd239e1ce8a1b215236dc47389ad24462b1a473cdb70d2e2a944738d79170243b44c3922315412e064d7922315912a966db89a524462afa50dc39d0d2e29648549179154a43b451d8b81143616b45224b819af2285a552cdb722fe1ab451d85f714792a2629286b094b306546c24a4785de0db250ec05112550e76854823d15120e746338c051af231f21ceca892152291c1ce8aa5143a35e42dc8c88943b149c4c38c071436489c52c85ad14392a9652390a917022a9488c8abf0ecb1d946d84b81970a2e0c8b58a1b0b5a2e021ceca4715120e748d0919aa34b10a491051a1a342149c29e84d7223235e46448ac70d6a370a8d0c5b91811466e1ce811705c2291c8548aa522322afc33a83330606458608790d7a32e30361158328954b16e460a439d954a2a2408b8a47181a0e740928b64873b0e7422e4c0d8b722d82552d0a9148e16e45c24a47951242a45528a4718193d96293836906da0dc40b586b118d718d42874a47948e)) (q (ReplayFast.packedGroup 6 0x36a27dccfb91b4d462e83e84d48fab17ec3ea91069f730dc47dc5187857a1dba8bfc4470a351f561b887d4a2730cbc675507180aa3572001c5e9229100060408001000644e2241c48308fa122c838516b8a123cfa367c0df0d9d1b361db80410d99456602c92008e6b1c0c39a510d88f64432200c48107721002891c3a90d4544767ce8309200143e62af8fb2a1930b9c19450ad86760c8a854c4270ba5428e0d58180a0b3077c6d750518cae19241944ff59c8e162473a4fd985ba0dcc1864fd58cc2133c32d4fb9853a0ec27dac62f1f67178c2ea4edd8d423b72769c5dd1da5346e0548d1a87db17bc1f64d698bd635a204bc0d7012d3b6e2f08eda829703e40a54f818cea1adc19f8f8081e3035407842c3884200ec03842b585860ad40684f8f8cc213f46e94f8189ea1a427b5c05307e53d9614985868e7b3f7c7b88eeb0e7a3e72239c087011611ca09ec13d06513d8e04480c719a645ba070c0e1015d3d7e2ae81ed04320ba40ee4a958cae192419349b98cce26e2447c377111d232e54a88ca9e6304648a04f2f80a604ba77dcf091915114616f8de488232d9426f8b52816f114405b84109da718142ea4ec393ae07123bfcfb50efe3d7a72bcfc11fbe09747754e279ff2403c35590109abb022c6ae494192823ee476f825f1ed525064a0825b04c23b4a4a0cec304ba3d8a226c37906ee25021b0c37706c110ae228801f089a10aa6f0c117038936fe0bd898e9af314cc28f40f78526175205bc0f7016d29de01f8a769acf04040a042b798de0adc6454d5d878600ca533ca67127d3326891801e992f0f3c2244c41a32e0ca2315c5590c55300e5af8c6e952b461c2728a948c330a6430c4bd586ee0e6a5e8ceab1fb23fd41568fb2975f2b5c2904a95951e2a5426d8a9c8407043c1014a518cee299432d49e793ce2942535c37714d52e7e1e08aa49713456487c4b839fce3dec12d8fcc97032dbc1bb8b2096cf0ca4082c1050cb52b1e7ef8f7104b63f02533c9f7049a299a55cc10f00652aa64bd84db12e92a9617182e5006529961748a649527260c4e384d9134518ae31585d494cb0bac0194a5d896e29560cc852094a32bfc1bf8a8c949b462c6184a4b969617f45a34a419faa2892516c0a908e1286e73d87451dd527ce1bb91c69197468c55e48c99192232a46ecf8111b927ae33c865a93cf0de41bb8a7a93c319d44c049df81fa03fc32d49178cce245a4e1c0c5038926061758324835306a4068462b8ab2178c2ec849103ee09c43158980937b0ddc883499f893e1892443c49d110d263e25f851c930309c42d5909491a3277c1bf89f290d715642f185d510d623440be836b128b0a64669488787b2136482b486b8ab2178c2ea85d90116197c443886b11a323442f180a904ea15fc23a48d18ab2178c2ec85d50922332422448c1870e0342435c64502fa21ac1b5911d15f9221e2f186932119191604e82c304e518fe5b28b5309c2227a00ac98f0196135c11e801505ce3bec31f86bb0bce221c2a5463fa106032c26b80150c7e27ac645463fa106032c26b80150c7e27ac4d8463f8c8a005431f89450195191609280cb047a19144608c8b035a2342322d0830196005432289b1128b135c4f54645802a032c460864491a330dc27188ce8c8b191431fd2270c7d191608b8645128a138c5ea88d0928b2f5461c48c18196135c4f580148f6f1edc61b464589ae08f432288c11361236e61d88d309c22f22460c4d7047a1914646806b16f9191635b8dc2802b032c26b823d002a1aec2f38a1b0a9619142d3888786da065c22ec471054a10d48564015a1060052110c4df09d62302010d1b3186d005652c8015044200844b889db1c7a2542010c2210c7e488c5ea8aec802b032c22e888709ae008400a865909aa36fc64b4015847a1a5c15480150d6e270c2a5488788ba032c11e81ad110e265222ec23d0d6e1a5c15480cb09ae117400a89fb0cb20bb4177812309aa0f8c282d0b10a6a152a00ac4b70b4e141450c801509a9117611e8a590196236c22e81ad0f6d117611e86b709ae489c4f3845d13f9236e11e86b709ae267c91389809113196426a47b78f6e233a443c88709c225da3dbc4e11789032e11e81b301951e967988e2708363cba282c12302fa236a1cec3db22b5032e34180ca804300843d240cb873a032c330823d1112278435d8a1b13f6196417682e709aa046409183d50b7208141a98f710f6e14148f2901f143225144ec81e114cd25162148a4b128a26f250cc17d0a41282632584d493c30e744f089fb05a60bdc51f49fb832a0db24f0c8890196198411e869705521adc2f889e10cb20bb417784d502460f8c70790b10a960654290853493c308f435b88891f9227824f5c23d13cb1adc7e449e1847a1adc444836d0a9605f44e1c535019e248a4dcc66d190d22261ce823d019613bc51f8889134f4294645496981860e4a46dc6591e764144290488983c226c231fca6917aa24fa110c22113b114164c981e1144511a61e0840c873b049406542b78852302a0a9c2910725032e34180ca81db2ea418140cb873a11a407680ca822b0f7c46d40ed847a191435d8a1b05ce0b844b481150c7e0adc2a88153096203b4912895082a726f450c8c1281db21bc1ef8ac681970e7423482e705c219141698697019617c4351850502a6) (q (ReplayFast.packedGroup 6 0x1cae24485890e5549ee08d91a484d302441344edb887e48d425f812b00a6012c76d4c318d7e428246ec221115a138c5d6474191ba1d046184f0d89a63c5a43ac08310e93ac6029927a9d5f3c347578eb0a5d303ac0e252e7a4f233e2865c05309a6432c09752e5871e4002971c24b25c30a541114333866633aa030c1cd00c14b7e1a292dd8606193434852d98a9e1f6a96bc5e1214d4a3e2ef928e92eb25d426d92d725b226c296dc83912a14b662d8897f0bf6187c29c912492eb25d496bc4d913292ff61ae8ae691cf239c5dc83db17f941ae09184d320d52e7e957856921a2006c094406780ce2e7a746ce8f08ae3a3278bc05323aa0fda786c08d1d5e3c341308f16a5ab33e420452d3803600b40954a05818606f2501ca0307be2812968c121021e1ff2587c053161d4b3e1808df48163038c05852cd86860c0a965c9f316c928861268a20a59349c443580648c3318641b452c78bc636a22b1c3491b55114616f84510ac54b1607d8182a587038c2e552c199f2103295fc6bb256d4af64f98a80a183176413a849121814aee2ee85e305a13f6e7308fdd08423f6a95cc5e304e9474e8e98c9aa38b17a40fa91c4a56f1a4c6d046058c0a43e2589c60916254ad60289138a56707cc57c52b18bde09da957c02f003a04a2956c08b091e0342955c69f07614aa61408726a54f3acc2108e9aa54b23a42dd52a38abe15642dd52438d724954921511580fe09ec12e9114a5431b8c36b872d0e32488424f82aa9ac31a5c6b08390a53f17b42c0529d8d7a42823f8c0ef0fe14a6e1ea84271a354a662f185d8a52f10fc67152958bc217bc11e4a2d8d3e11b244ec5ef1459223e32b864906491c3e23e81a70e2510b6447837906fe22720b9c47d01b2115c28481730e1e1c2c0e786e9085a001c04a52938c1e185c24885d8a4cb10e488fc5e11a49434e01d842124c917e62cb8e0a86eb18a4869425b8106016401c825b039601cc36b86df10e6459c6e6911f1e1e0a9c1ba85f90e254a4612c82aa9e1f09ec78746f5883649920f3c1c9007249940f386f50dbd1dce23d84130ee50c6e0ec831b04454a3e2ac8580a31f165c84587750c2616ec1e685df0b01168e1e087748803463c200459f8b3e168c32d528d803a05ba945c703094d2cbe2098b2ea51303748ac4ce181d63382082c10302094a1e30e82aa841b05548cb400d801a0832932c0dd00e53c3e12d82aa8b2b037c145841b000916462ca85909d673acc748841b20ad3ace20984171d492a1e181805102552a1616e8f0894eb17a4160926492a7254c542837f15ed254e1bc837714e5250e543837906ee29d2226c44d12860dfc4a94eaf9d5e097c12d8eb29d5f3abc12e8f0e9a0b3414660525ba4b63822848c0d521213646027865f0cc23642942c05302614916027924491230f0c1fb488f911e2242298c5311af20342941c107030129ae1bc8a6aa503006c93fc03107ed3d862aa8f60a4fb17ac1f48472a04317b481043d78ef637fc11e865707ae1a026bcc0c9011602246bc4e53849a306271cc0870d3e09d270bc5e30fcd0d966c283649c2b077c1374b439686175a709ce151c72384c12d8e169c73097412f8e388d030324063808b0d01391672285c11ca549ee26983f69c6f03242994d858112361270ace151c6e098472a5279806200bc1784d978bd2365a93bc02f097a49d60c08520a4e70a4406852718ab200bc1778fb315ea0db4248817f089149be0458af4a4db1dbc935c27524d30394056526783ee35a2932c1f304e10b6e16d82f6a4c70a642ea52618922215a92cd2591461381e0738e069adb106c6b6525f8ef6089a92ec65d0cc213f40dc84f6a4b7106c6fe525987be288a92bc0dd01b636ea8e1d1c3055d08460e48210a4ab08c41d84dc1851609f46e052538392494613e820ea49f08fc674524d8dca0252925c223049549268418c7885870374161524788ae1eba829c65d0cc23f425d9cbd320a62eca922c65f0cc21d6a0e8c2890612074410952418cde0dfc357523d8abe175291dc34111d148de1a68d3e92fb0a744be4263849a098a5b3c32916ce465a91ac1330a41255600d8954a467036c8df522b81ce06fa914c4211fd945961f484d49ecb125c7b24ed3892e123c6924ea780b23a9a16cc2d905ed3a9e02d805f1c51332606d827b039600e412d82a71d4e0792070c68f22c9008e01880290046006c8c4404380860382582ccc90786007a48dc05309a9154e34b891b06d90f5e2af8ed28023098400880070e361b94368809703ce154c1eb856e931f03ec4c74af9866233aa543caf906fe2a1a002c48900092c061268b0108522c12910c0d500e5487e2938c6b0d590a8e01e82610546025a90ec02d0251486e01583f4a42f00dc049521193be04a2907c0ef02e548362818182a413097413d82a6a3fb15fc8d84071806e01c2335c66b1521258600c91fc927b24f43d98960a403020c0408eb880c30a0c03051fd805e0fd28fdc031005e0bc43a85117810609ec12d9116a3e709ec15751f18b06072410751ef8bc60aa28f6c101232d430e02290c2a3cf011409751d181ce071214fc3c315ad0186030829ea39f1a7c13851c98bd209c28e3c34b11d146e621f8520a36714ac2a551b180aa08128d2c10b0065468e34a8d96a343123c22444518cc611428cdc6930bc2) (ReplayFast.packedGroup 6 0x418c54e536796ae205c54e5105a20a06fa5dfcbbd0a4e2efa9b2c66b17912bbe8418bc892fb17dc4be4a7d8c1618340684a6b94d62bbc53e5363871e2a448008aef94d60dfc5775361869634fa335c66b0cfd263e4c786f4a0cf0acc15f80d09e33172c1374f11818a06f2773ceb51e22097c78c4ee3a6c2387e70f845708aa3b8a70fd00908b63b9a70dce1b20ce115422d8e1ea6c33ba480e845920152f5e3f68bd6a6bf2994194535d96161ecc509535b8fda0efa984d30914254b1e32a8659258d4c260f089828a0f141c5e641878592061a406c80d261112fe40684be8ee720343b941e9901a07a290bc80d242d4be640692f8a4f7203493d4bfd901a2ff2835c80d20d54ab640692ac8ffb20343fe52d1901a4b42228c80d08a12c4e4068b12a0e320348384767901a1d9a939c80d24e529464068a509a9f20346a74531901a14c20c3c80d030d462e406918aa31320348c442b5901a0ad28d2c80d23493d964068f64835320340d44d5d901a3572101c80d0405230640688c0a3c720348f14aa5901a2a92532c80d14c92ea64068ba8a1c7203487151e5901a47922c3c80d0b0d339e4068ce69a5f20346974d4d901a3532068c80d01a100ce4068032a0fb203483e53598bce4282065c611257e032a9abc3df11510c9e8f68326a6ab0b841a38daaa39b077c8e692b0a6a70d747d9534997de2eac99c934917b54b5e85392d70029489e9138976a6a3198c95b534f822e13e29a6c24d0b8d4d2e2f78da8a693128482b53478cc6015a9a2cdaf17d14d0e3319086a37317bc054827492fb25f43104d63885244a2613cc271761283e7e8867c92ff3adc4bf915b141d2bf632e85ba813720348dc817f1ac610fc2ee8bfd0bae2bf404d84708c5f18bc94c5341868e1b5299fc5e1087e4a5c2eb855f160d4cf66b18655252d4cee24b8532a6732eec08a8be2a2ff203425f917f00654cde32d835d901a0d7299ac10b01db2034076533387be2d42998c80d03d62ea42b29308a65f0274116532d8bc61a8a995c19503793a361f184d4957320340908ab8820b04148cb4e1b9d1a386a994c4171f514c9e1b88a88800b0a2c0025325876a0f82991c3a506454c860ff8276a63f1784618531d8d7a3522757c5fd1831384e709894102923aba98dc50308914c662f68d48a56302a495853178bda0aa288ed11d1e4d4c562a783dd0add4c4e3398690a6230db41b5865705ce1d2c7d9530f819e0e52844c67521114c3622b8718a2f345e451a506fa0de3ba406f8ed8a0df035c06c8fdc890b11fc245848520dd10462088b7ca61736141c85191a0ca18747f84489876a1222731c0811cc5122602f848923214c2634a865b097f12fc25e8032895b11fc30e84aca60f4a642488fb2a60b2d345ea8b989a4f13fc3f64d118bc6159c2ea4b2f965e349c6884c1d86ce4a0a5fccba517f20f7460e400581aa0012981c4550b8925ee01283be89b7137c26d897aa603276c97fd10713a94bf62b284470bb54bee32a85d10a414be61c790e306d94bde1208e7891df013447752f5810609ec8cc4007a0563dc48119017000e3e72979c99912ea2682767c08300fe3b3a975cb8911a62f242738c788b1711c42c5846c80f301e412552c7a5aa1692933d1650caa35a28d3c66d101138562ac9266991f128c647408d811a38528b8c09722e2469a90dc017243502d606c80b4a58712442244d3582da34d2098c02f003a04c2948c0550afe1d6a0f4c1e903ea00ca05ac45708f202d24eec37906ee27724a6c373129949de94182cf03014886118826e850b0a241428f8c995f16ac6574cd78cc2335a90bc10d023a00ca904d2d725d5480621d9276a2bb035c90446cf88fe1b3a00ac56b0029032e2b580ca8c9f12048ae46438c86193a1a7c6b9069d47be34992c6965f11ec59750c382c201ea05bd145016d0f5e0d983d6829b053486151758bce11b2897c69323dd01c606a8070a1b30b148e4504f806e48820a8c15123a141360cd92c29d6706549624e9980fe4802731c4871cc5372e2f48274954311fc55048dd81ae372a46dc8dd11b53a3e2f391749d171b1c2384d1981c634b23b9c05121b11bd6094812d00a6368a006d16d0d96003468c446784ba485a003c467000e3baa233c1c90622451c36b803d0dea39ec00882471fbd001e0e483110e461d342c48773201a1b2c398828b03be081c745901f08ce001c7ef824b01be187494880429d17072418887230e9a162489790b91cf51c7602783c308ce0fd2003c5892216451c36b871d000e1bd4745471d8b12442c391874d0e3a3a2e1238e7a874f0e9c351472b85161caa390c64b0e41376e6ed8eb3083a106420a8e8e9bb7376c7458423083e3a62745d04d084a3a2a6edcddb209d100e2019014a5e313bc977c6b70a95193e32486570c9e4b0296fc6b925bd4bb62f48d48a5d7429c11e508989e642223ddc65f0f754a9e3638312a4ff155c6b451dd843e47721a7c673069d429e2f790a6a29b197c8a651118bde352283cc5e921193f667ec871720f13f8e3308d709bb74a9c8324ccd8bda0af46ed4743a4fe0812362cfc51dde09747f1420b841633342fe8cce841717dc2fd8cca81e7035401b806f0dae1be43a1807f00b2069424380f32222003c09c820b080d00460e4805d04c200f403f871b00221b4436282db03c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17f460c8f0b049a0dc44078b2a89cb195c1e9434f869e139435f899509ae236c6e192df068a050c34886730c1e09042fa8be71e5639fc0a488ac8beb2ac42fa8e7e956317dc2fe8c84932b26545e48341132a13f45588bae950f2a1c33b89de956316ac6578c3a8eab1d5480649958b6226547dc8d1f068a16dc6a7937117822c0c7298976932b3ee42d885b715624dc44ca8f8b15862c9c63d837f1e1526569b88b17068a16c46a78c35144226524cdcb1b049a266a7dccbc7187216dc7c58c7e89cb0d047dc84e517923ee427284f90e82408c2518c7889cb1d0427c86b90d224b74339860f09ca347c8154fb9991a1d0427c86b90d224b74339860f09ca2f9c8154caf9f1632021a7c1b9069d2f3e12689a2869f0d0c1a78bcf17923ee46278f8b195d3ee664684f71fa2128c8114d9d893a30b25e7c34309ee3f445d7434f86861ae40af8d9d0cca0d3c7dc8c768beb108c20e901108d2406a1a7c34302be4b7c1a7860f179e17d468f902b02360d0c0da81f3047602ac36289748beb128c81184d9186a17d48134bcf86864b7c0ad811b069e2f3c5dc8be720f640aa5e7c343028e2f3c0da81f3047608ac0558b08979f136461c4b09a05639ec7ef8f9d1dd60a2c06d91c319b12a6e5848a9b26d62f3a895d153082639ca84ed30f0a6531d62b18a3a986f0c0c028909c975f082c9d9456396f21edc2b1811f037230dc8958c748ac7322c0af85628eab39ec20b90168ac70d0c6ce864d02364b7c0a381b50ac608ec115824101563f7c7ce8e7b1dd61d547e047b796f22ebc64584d7068a1ae434887b722a3191c63e4baf96f22ebc6454eb180a63ac4017812aa27f15f42bd888991120c0a5d7cc89175e2f126e5c67505be44e41a2822b26fd35a657d83d2975f2ebc7f48c7483ff444c0ff93a29a9f0af40f993a51689130e26186390add2ebe35c8345175e4b7c6ea86910ce6183c8158c7d09ca454263ec3450d721a4432592df21ba1354850857f06ca0d7c0f5845107c617c2272c051025600bc20690170b6e09041fb84e4975f13bc61b85b7178a455463e4ab1868a44e453fc2df0cea2a1c07c8c0c94db472c89f917488bb11748e548f5896e2ebc1e1852086c305ec01942c7858e02b46e5411d94fe23d45368ab102da0d82086d27d1ad2043408e8d4e8a5b14b40ff91130606046c9e053c789ee3e729e2c56f0c721322999c3db26650e0e25a8382a6830d1c9e286531b5535060fd9340870735048948d39050e0e0a9e2c6630bd207cc1608057023609dc16380aca7874b141b653c187ca2a925d7c4b7175e20ca9dfcd3b0f394ef66b493bb824604446a753b9a2e6357444e42c78bd20b1c1384eaf849a3aba8d3cab3156e469c55853b7998620e465e4c5f98be20e462c4bb798b22fec74e8bb6a76b4e2409553b38c1e40aa9d8c5011ba526a63318d70908f26a44238b268abb35a493e855ca71b10341e584d491470b84451531f8d7618c2256c0df0959119e06a8466a54313449c652738d264c7a91bc6b9246d49b634d8274a0d7133c83550c1a1821752921c3392485463e06c92a081e300dc078511581ae44528c4c495231d2a1e16f8a8684b709ec12d4aa9810e49ca549c5e324d9138e2718c8683a3068c0e846cd810a1b32315c5e30c55136e26d8a928ef345bc8c4420384062bc2272c7791cf5136e55484db09ca26629d1c05316890d7e15e93a306bd4ebe32592c6919f13ac46753ad8d8e11b29d5c245256102862f780a11efd4ea61ee83db17e14e9e1ed8bfaa74b012c022922104950d7e15e834103e60494093835f2442038c05653a383e60d5a1afc1f30496440c1af505da0ae3fb430e905ca70b4e04225813327094e863a883f980a60fe236dc6db041d22de1ee83db116d32de32d875109a23daa59dc7bd11952c361ee83db16192c7e58f8aba95b7271465b8adb107a2cea985c0c726152c3e3318b0e9f7317dc7dc8620a66b0d1c552933489770d0432c84bb273f12e40765335a34a00b40764b1f98be268441e8b1e91470d1c99a4269854209a244ac89506f2228a8e2cf1d029239c28c2cfff1ff63fe45978ee09aa7461463841739ffe3ff48018f4702e63b82629c0a323890096012851e96d72c6c55a8c531336211c5b54c6998d2149c63945e58bca197c6a94b6d95e207ac55c4af186060484552496592ca2bc441e8b6c9227244c138539d87ce00ca9cdc3e715ef0b8c228496b92d62e3441e8af6967f20f459f539993be04aa9cbc4bb03d94e5625f851aa72707ec57c539185ce23b20f6c1fd03da00ca9c7c38906454e3607f8f2ea64317b4990455d8ab61574228538b816e007a0b2c165003d244e4898272a71343444ef44e389c630d29a3c697268d138e27188cca26f44dc65e53878466162a617c385185d238647088d5192622ea9c2c833091e4e029c1c14b06454e0625b9234a6ff1ccc194537d8cc21a5425b865a82cb059405b537b82d20554194537987160342228c12708a14dde9bb84d507c6485a9bbc4b9242d4dd632a856112360fd426a432785ce0c9c1b74451822600ca19dc677043e0cec09e86630236114209ec2eb02791a961c283350d491c3e13f870ea6e703e4194537185c243140fc936f86da309e07d812a9737309c5cd536d888e4a629b5c37f22ed4da65f6883d1305418e3358b0b16ae) (ReplayFast.packedGroup 6 0x161470c50cd9d22388c22d8ea49eb30874795c1fb0b7522ce4598daf11613b9e75081fb01e60d040da81f918ea166493990cd0e8214bc9624ea183f603cc1a081b503f207cc63a859906161a4c33184fd09f21ae493983b10d0e02cc750832f865e3ad67718b9c800b393477381491e423ad40028f2a9dcf3bac80b8005205539367ce81491e2531d61f883f707862eb62f085650bb11666079821d153216646ed4a998d8e382c2e8c6430bb5166618581b5068203cc349866309fa1ae46e583b10d0e16647d7840d05c233e22ccc34108050cbe2e89398843b0c2c0da834101e61a4c2af832f15321b54125821d0b3248f41ca92aa953306d42d880f30abe1a4c19785ab03f22eb454c9364975b157c1f883f70786338a54cc1b50b6213f407984899bb61b1c2af90d486170d040da8fbf01e60b2c16482bd057208ec89c92d327460c0c36a928f0cae0b945a2801d00963d6472682230b764b7c27c9273072a0c2c0c092d51a523a642018977173a3b8c2e78ee7175a470c63a848906122a5c96c8a98a2b34a248ac80d51dd139362d884fd1c993d6636387750bb52e965d28daf174506d61a081b522724b341718f590d7a48a25ecc21d17b2034498792aaa0e71ae42d88d1e9eb303cc08d81b5259a195c17282e31eb23a6c89c907326ca16ec0af8ddb22a71b1c86ac5970bb541ce0da815f25bd3d669478d5d15e93bb636384029d370fc46ae8ce29cc73bb4692cf7304be3f0a0dac0f3036a1af49a84bd994fa0874692844301a106d60f581fb02360d040798693045606e45ec85bb09ee06d417f814b22a648fc1b2933514fa1c541f88e4d9bb64d925ecc341047606e411581fb023603cc35c85b11c9a0ec41b29335005e15940af90d517b24dc2219d2c51dc210cc79b8e351d36388c7368e2d1d56035c13e8e629e6f106c80b44339fe63a9479b90651eb241cc13e84331cc54dc62b293711f531b1c70585da9c93392472784231f513926212841f1c914dc6332864b0aca0dc46ed83d3088e2efc3584bd987e22f646715329959a1ac2616d077185a318c4438cba8e03405c3808e7aa5c73e5c20d8f9aa5ab4a4c2ea52c5977e40a23bbc34f212a4a4c2b290b0869f17542eb808b06b903ce85c80f30eee4b4c89c834f0d7a0d04914c2cb0b5e347a8e3ce431f12106c7c34b0980a60fda3bbc0f31c0e0d0458480f3069e07cc2dc87770d7a186c1d885b50b5e07e411593710266471c2f380b107e20dc446d8397025600bc07f840d1bb64d94182838917a206ec6ba8525255a3b8c872d0e517552f4685d85330a3a2efc5e851c7869e03cc46d85a125392c26079834f0b7213f23bbc2cb069d0d0e9148ff281e7056c1a1834f0d7a0b2c2d780f322720c0c158c2e31a3d03ce1a785b915de0d3c17f810b0236471c0f585b9037213dc7e885a10b5e16d433180f302660e1433c8b0f1cde376a079c34f02960bfc08d81b503e602ac8e3822b0b7206e427b8fd10b5e16d41658343028e186c1cb836d1612382c14c8ee11bb60fdc1f892010eee0ac41828bd11cf63c9c80b80f31dd52c26165861b072e2c22728ce511f5610847d84e5f9fa23832145c2830516397a8e1cf5d1d8e097c7c64fafa61e103a770ce511f5e106c7d84489a00a3b847fd8e711ff203542c484889cb7400c79483091f3d31d6141828b05123f3a615ce0b07a52a1e63083d9185500860108c8a80db396c036434f872e0bcc1a78c74865f0cbc543509f925e2d2c84f8ca8a2eb132c6304c75a10631d28b1c4751a39454e33182ff02163a8a8a8c02f003a04aa89fc0c3037d2cbe72b8eeb202e408c597900ca25717ac1f28d8aa0f7198c6c282e110190d3e8418397069d3efe0a182df186d05d633b81749f730b7c7d6c67726fd3e9e4d18f8b139d3a8e2cd8e6f99f242c496a4a878cc62a1a5ecd071078607c41fb4a9b95362f6272ace6f0b823952750c4f9037602ac05b91229cb7396c210841b1f4d396e9948fac9c9b437416f867526f5391672e8ead0b823a8a6b4ce451c99353e21084171e65347e97183b0996735a42914c79a20a0ec2593cea91d42170472d44a9869e17d41a08b268937142c24d841309513056093816e964f42e460a86bf01ea428463c913f1cf6408c2dd841b164e405a63ccc150d7e03d4850811f06be134c20186c71a6611bc2f885ab1c16082c6578e7f08424042201c4032256458c73c4c15823e305463c84e711a532be813901d0b823efa63ec4bb09aa0f8c0898af795ee03b23c0c7811cf2106473a4781883a1e0260ac341023e13fc5d78583023e2c9c80b87011cf6440c1208237048e3bac7b88f9d1fbe2cae0e4801124a12c9e3638597203e40ac2e08fc08beb047c1a286b90bea135c8a886908beb1ae41a28b270bea2cac34886730c1e40ac5f3cd1f178d2cae59385b1023e372c1b28be7178e347c548924116052c9e1a2811f09de375463e45f58d720d142fa92df0d2219cc3078241205608ac11d8e7b1c1a408c7ce8fdf0b2a11a480b45f58bea047c2d8860f1b960d945f3811f068a372c2d886b916560ec485d840f0b620d145934be78976047c1af85b7068a1a5c17086d506da07e40f584d3258a11446d485f10876146c237823301552cae08f9104964f091c26987a31fd232ca4cacc1518ed17d608f85b10b6e0d7c6428c7f135e)) (q (ReplayFast.packedGroup 6 0x2dc09281ab11b60ac42dd83410a0a38349b2444197de2eac2508bda856302dc0d582b10b721102158c2b1016e121435e83450d2216cc32390ed095304941f84485816e049405b85b505621af40d588db07e216849ac42b1856202dc0d58125036613e2220c0b7036613fa158c2b10d8e1af41a080b7024a06ac0d987410b4242842f38edd1c1a3ad2158c6bd068202dc09281ab03661d042d090a10c5a0ec4313866305624adc2dc80b7024a06cc6ed81af0e824d943998389021e3b745e28811115a2ea411580d1000a3b9c2208e4485631af405b81ab024a44e496f88db0b4242843168341218a16bc15840b7868202da1afd10b041e09f47fb428b916a22a425088ae836b12e422840f39d06104c74240b781e6047c05b80e7182902de33180b7043a06d20e9d1ed064506d605b80f3023e0d7c02981b52546074c089913906061b541b2864d05c6019c9cd84511aba16ec2ec828b04964aac2429104851716ec9518231059229f42d241d386be03cc0da84d3023e07ec2fa836503d611441e084a926c906d61af80f3036a134c96f41b586be014c2db80f3016e466c4b0921b06ba25546ae85b108d21ae408f81f3045608ec0e980b30762050c26986910c9a0a2c0dd81b523664c3c759836c8957109420d8f00851744fc85d82510c2e4d6c14584a98f021c021cac8b311be127c45c435f816e03cc1af92a3072a0c0c94786590b76135418182e322720d94228864d0cb21b54349811f09fe30c4242915307a6173c2d24485837608c45ec439586be03cc08f81fb0bea16ec07981eb03f20d94228802f047607cc3318d3305fe2f421afc0b70d2603cc2d8919b06be44e418192df06ca196432b82e3024e13bc228907323de36a41358fa907a6100c2238977177e14bc731435f81e602dc35c8693023e07cc0fc81eb0476074c113907d076211442b2835f09a90a2e5df828b000a39f21afc66309de1a1c32d82e122090a2e44288a90c82220a0e9c11f1b9502de079835f0ac61afc05b91390606089c32982e3186211440e983e3273648a42f841d38ac602dc18186531862074c125862d05720a2c8d4856306be02dc079830303a6092c14586c70ca630c43168d330cb2135427786570c9a16942dd855d08062f9c5ce90111dde116c813428b83a602dc12582b90ac603cc1818653186218b41af8d330cb2135427784d72272089c17184510cae047c1cb83d323120a2c34187b6851711bc6578e1f09522e720f8c92f169634d465441d38ac602dc36a91390d7e08c41d88295072902de079856306be198c0e981f1044e07e40f5923b059606ec22880ab016e0a2c2dc85af05fe19e43a8445da5c6391a157d08311a50a2e2b180f306be07c411384bb09aa13bc9b281d303e203cc1af82270976158c26a85af09de19e4079856305fe0d7c0e981f1044e0b2c33181eb247607e40dd80ab016e114467c8402842b1e946a7821483e3074c30d81df01e6158c35f835f023e4ad40898d3303e20f542698dc3051615fc4aa83f5243641c491d82cb03760f046db818102960e2405b80d11fc611dc31382af0aea2f02157c45d055e233c64542af9d4e3cdc71a8e5d1c4639b41578e2c88bb1e0479b8e448517179c8ec845c83e303cc16f811f0cc607c426a864b0ca219541158b6683e3158c07981d324760d7c69982cb016e3f8c2a28113041a047c28284ef09ae26b416f8305072e189c11583290cca07c45ce8ee3084e0a2c8418bec851719f414542af833a4452145ca0d17d107c64d6861b0a6e3bb40f88477090a103c3d141f183e23b8c60341f183e23f6c657879308420ab47dd41f1964e386c6b4828b03e2037c1578735095507c672a8e6883a70d7c07981d31112089c0f8835f1112089c079856303a6015426981eb037631f422880ad0be20f0c618801f074a02da444c1d30afe03cc0e9856309a61afc6e1811f0be9141610f8fb883a703cc2b1835f111213540e984bb044f361411341d38d7e135432584b90caa19446d182ff0226049c08f866316ce074c282488981e6158c1af8d3303f6047c277888905fe044c09386630b7607ac11d8bd198ea100c9b2488983f617d62dd822b1f71158e079811f0ac644e418186d50ca617d494e86bd0c5a31e22fac0f30ac60c0c171812706be44e436a822708a2194c08f86630bea134c9cd83e325be17c405992eb210626c467889408beb158c2fa888901e5085610a8e288ac703cc08f8f2b1d4213fc975856326ca047c0df80bf03d611441e087008ac708ac2b180f303d6047c0df80bf08a23cac1e0802f09763a8427f92eb0596186c1cb83051b6e06043808bd09e6f3cdc8114f2b81e6047c0df80bf09763a8482d4ee78a5e376c9624ea18b72158e75085631e553a8684185f50b322f24079811f0bea166497584a9a10612a263ac6c727163a8a45ec4d524fa41f20f8c1f107ce11421afc0f3023e0d7a2fac0f3023e13fc2b1c67b01e60e5c2fa85629167127425188bc8b331ae498944a9872e12a42b140f3a17203ca185c08b087a4cd20dac7670bb503ce0798663036a087635e92b6836b0c2c0da834101e608742cc913925a64e8c839928f0b75166610e830b068206d47df80f303be07ec0fc81eb03e62a6463a85991d423b9c05988b31eb21ae46e583b125c22e947719261000a433473c8e751ce6) (q (ReplayFast.packedGroup 6 0x7e40f5830b0bc2338c2b288632349136e6a7830305c6195c169865900ce046c085800519520e3c31285b520c619f44f38b3b03fe37a457883651a96455426d88cb09b220f459e4de987e202cc5ff8f771de240d46f48fc697ff0f641ee8c22967700144f390630236042c1c78ae7195a35a46ae843316163f4481a4b0b87b60f745ff467d8cce2cec33e46259a9e0c0c171865705a61964033811b021632a4002838f2106279c3128cc90f4a2c2c7068af10b5644ac1b2820b0c1e46947e787b9049a1fe2585ca9d26d22c2a312c00513ce0e3c83186250f4a07fc7068af106ca3e2c2194e0d816641dc7bc90411dea3f2c6f4c25f09b51896002906313ce0e3c6568d6907e202cc2198c2d1ef2410477a903309b6098431288e69b9720f46624d8b965a3bec4d84d69a4ea022c22393349a9f32a427b4d4b96823c244e741ff83fe268a699d0770881332694785df1aba1762656c30b19c532a608f8066994b43a44a14c7d922e1aba46fc60f11bd31e68e2900098631ac42b8854f18d1305631c854f098a202a603ca1120012fd632a868120f9019e85c8066908b13ac4d88c8d181621144904be597ce401244bc899220e225a033c067000a18fe502908080cf001403380bf0379060635b869080cf06040338005071e18fc2db81fb274616d42d5928f2106183c4f3820b11b6411a31fc06722a200140c08b0917ca16c42068bf525ca0e6c31f4bf5885a29ac3aa84e125952fae544854a97cb00140338181071e2d1646d908317c91ede81f8fcd0b82411a0ffcc611e122c820c0c067000a2fac33184d7030236ac0f981ff0cb2194c5a293a3003a012c7888a050a8a152468b826f0d464d0c28e82bf25762d2484187b70b62103475a838f16b203ca197d08313cd060603381810b6e3ac49698005140a2fac2a485b1044616dc788838f1a6617d4331832f00ae1da42379099240e092c0fc868727310cbe0028beb0a9216c47888663071e34cc2fa86a30b7200142db8f11081e100c9698a0504460e3c69985f50cc642642f8824b03f21a1c1974bd988de431c07947698d261da25acc95306e7250c2a7856f1d3a0f745868a9f06e62d6257bc9e711bf082c802418189fa019e002838f17d6237c6d581f30cb2049c0c084d500ce24448318af7085a305257bc38f182a279c4a4c66709d619f2488c6b725b9060646f8dab05ca194c32c800517d613bc2698f11030215142a4851d2686428482685e3210634747718bd91221237e46f8beb000a0e3c089812717ea135457b8c0707ea1fb41e383c3003e3c4429a8c1f1292420c1c789e7056e3ff260fc5d90d3e152a60ac78118274104743841b2075301e9cd8d4a97eb19649cf4af787c62bda46fcbeb09de00141c784d31a66420c4f3908320c603cc363846f11bd2fae00281c08fdb1fb49c04be593ce40025edc25f0ca12f6658a90e718252f466d78942844f089c7434ba580f6440c074826e969f09046ed4b3f96aa2d3c9998572967343d46cd85d6965f00bc4d64b279d0e105c81d4b1185a2492a583d0a51b5e332a582c0c109892a9632b888915492bd666790a5198d2bc69008d7900652bae85285751bd236bc1ef8c5895b3429421949c1874a092a4dfc975138126b622392748f6f3b8c5ff8f2d1825138e27187b6931b06947a94985899630ea46fcee31815233e27d881d8a5e207245cd107132922d697e8b0722fd22ce349860f04760022456c565069e42c430b4889887a338a442cd171105176e2b285da91073edc28e481d980640a2408cc551e5a3272405d1a7189245dc61f47b7994a3cb462e47a593b6333c5a6883d15d91e8e5f2910717d51e4e04580871dc6202a39acb11154e307c41e898c8c5b18b44e6470195b22ce4656881d137d18b63168ae28ca30f6c1ee89848c830f6c1ee8bf48c5b2cfc66145f58d2a1a6c349801f160a458a255c43d15e910ce4938c9f168234d45724365a13e2baa1a2c59d049507c60f88aea86873924728434189563c0a158c2b10682108c2128fea868339ac20f8e6485630d0c7364227a082108481a40f3844e03cc20b84212071089e8198e81083640ba05bc02f07ed001685c80b7036602dc0d5800503cf049427c400583ce0d1435c92df0d22191c002857d1b51001605b81e7068a06cc0d586b90d2204943a0864b1b86050c96f85990562198c115823b076206540cd8227233648243078faf213a14742198701177e0014755422783ce0d1496f8599047602dc0cd81b3035604943a081df09522cbc3638ee31c1a2e920f3c1e7016e0d0411383650afe0f945378af08ac70f1c01780311d350d9615880b703ce0d040d581b325d6089c2dd850500a60d9463e875b0e024d92242cfa713b1089e05b834103ce12a42bd857f0b56079c02980b7024a0fcc1e081ab227246d40d992eb0b4206241cb866305e6413467890210496088c13c894112ee471c13582270e4e12ac711426b9cda3fcc20d8ff0844f3a946648fd683cf12149c98485016e0d0488982270406156c0f3869f03f616020f3c0b7024a06cc7e885a1090a158c24280b70682444c1138203003a00c409281b31fa215ac2fa81fb0b56362c68f826b046239ec8118f711f823bac7ce825f03cd17d605b8341024a06cc72f45638bd642822aec663021e048417e81dd1cdd12ee3359348890b) (ReplayFast.packedGroup 6 0x474230811f000a0dcc26f84f51222077c29d8ac312d6211c9db453b97a213c685285750ae21e8c1ee854f18b1137e00285be88c3047c08d830b0f922eb499a43738b620014033811d06e6420c4f382dd023e420c4f3906308c2077c4d3446186060b4c4b281fe86e7046c185855f19c504760338005071e046c059811d0b6e07ec181810b0cae0b8c664908313ce16ac307820b1df23f3c7be825f21fd04760338365023a0dcc35b84f50d22199400289530d62149427a92ee88232d046638b91137a33021b9c005023a254c1b9908305b90dce002906300ce046c08e811f082207ac1b9853b10e246dc417441180ce047c08d811d060613c41b9c3731636245461e8d3515690dce23084df190104760338365023e00141b9811d082216fc488862583be2baa2dfd0830416279c87e87de8a77199c99a4411823a0dcc033811b06ca047c1f884110d6e244434881df0c9619244188fa9266a0f4c21385750ae2239c2a78bc30e762fe226dc9e709be4b2a208c5bb023b019c08f8005023a16c484189e720c62c2c8fc830305a64f140ff437380ce0d9408f800509ea0dcc08e85ba86e7418c8418b0b1ed2322a08ec06706e6047c2d8811b000a418c1f8841103d6047408584db216210240ad8dda89e319641728d68823b077c27885710c76047426f81150ae9104600283730b62418c033811f02360c0c085865905a635a429d811d09be0454060c0c109910476002811d000a104458b87bd129a31140b689188a770fc4831838f1aae279c585903489e3355c585857486e70014033836509ea418c27884d71aae2c2c4c2436586ca16e4002836506e616dc2d8862512a62b6465483650b6e0dcc312862d000a254c033811b0b7e19042d8860f071e18cc0f58a870e02128c5b584d9208e14ec29391d28c670e3c181810b05c62bc438084a30c3e2dac48691d28c4b0dcc1b28067023600142df85b10c1e0e3c3128a6b17ce18cc0ef89748c670c0c4bb8f7d02160b8c5788a9b0f0a3f3a312c067023632a400283650b7e0dcc2d8862503be07ac31946258606042c16982e315e218944b2c3dd278919061b28373000a16c42db864112a6259456ccbdd1e162f7a4b2c3650b6e0dcc320862d000a019c2df85b10c1e135c1c78ad903d607e4543896495b30d942db83730c8218b400280670b7e16c430784d7071e0c0c085811b05c62bc44b2c7010946354c29d464180ce0d9400285bf0b6219040ef81eb03f218ce54386328e6b2efc5f390488c6736bc4a186328c830d941b9800500ce32a42df85b109ae0c0c085811b05a60b8c578862522aa3cb45de4625963e04744b28e3d18bd16fe1b285b706e632a4002838f07e219040ef86250b7216c430788110b7e18b43808b6b0e6a221c2508be7208516fe2df8975a14a1e8a2dfc5711b5e15446588bb70b7e3092312c3650b720d9426b83730c82077c2db8ca9000a2b6431289750c5a441c63d49758c1e2b641f8838f12ea2f9c3d19043206e15449818b9c95b329ac4a989758ae215442ba9155274d19061b285b719520fc41b98005071e019c181811b05a602cc2dc8ad90b62183c4088b3b0c8218b438084a31ef2410477a8fcb04be25d2320cb590c822b6c9798bb7163e3c246478b1c9677183c5f389771efa3f3c12f8ef895b72d6426c864195b6190459d8ef11d6e40cc7b4845718492d667bd8ef71f9a2f6c81a4ad986ca0c0c2dc86530b6e0dcc331868b1741283e32b86590d8e32cc206481196b229aa312c5b106c90dce03383730c4a0c0c08d865719590dce1b2806706e620442dc85b117fe103456c81eb03f246940448027018e1a0450792fb11592ffe1b288110b620dcc2db8ca907e215947d48c1517fe283e0ef83650b6216dc65483f1000a18cc5a78a0e982b00142b28365102216e42d892dd0d3e477c96a4b3b8e76190475b8c1695b30c0c085811b0cae0b8c340803290230dcc1b285b719520fc4033800510222cec0f581f9234a03242048d790b622b62408c36506e616dc65483f1000a159440885b11f522b645ffc447097a0f4a56cc1df071e18cc56c8a0f977e2a5c88c8b548c6715c43198c3090230dcc00e83650b6e198c6548a0f005e019c26b83030cb235a45ff85b118f6441c4084bff8b6e16c459ecc150ade239c883880b0fb62fe21b9cca906ca16dc0028a6b12a616c41b94b3b8606042c08d865705c600cc2d88680941f1ad495b47dfa106082c5ca91c115d10b765a08ae5198a0b746a544db805e00ac26d4667805e136e22384bf24e90d9626d81f903f607ac0ef80051952019c831866713ce1f7c5078365150f2bc4900802723490d961b284332096313c55e8c4526d62c82507c4db0fbe199c00289e7195207ec831838f07e2353c7e8899ba06a266c7e6485d9b5e380c66547df8cce2a1c26d81f903d6019c507830b15ce19542b291a5246a1f7c43487f926d62172507c667000a279c6548a8709b607e40fd81eb03be0e3c0338b3b0a9a15948d2857110e1199e3338ca9141d2cee0fd83f10b5e00148318ae71b362b6612080f2950f001426d81fb20c632a40fc81eb03be0e3c033908313ce2cec3d28a8702162bc456c8364950f0fc483b90331f96266e5438b0b17fe266a59dc0052106279c26d81fb20c632a41c780670c4a0fc46a78c2d206619f65858c808c4b)))) (q (q (ReplayFast.packedGroup 6 0x411a220c07703fe16c42db8021078604942138629000a18cc220811d089b0e3c5f3846104d244a481b83df174d11060108125000a11345358ddb048e0904021866712810f46278826883ff0f0c1e8802100ee18a4002908313ce0e3c0ff820b207a410c81b8413088118a603b86290bb5190625481fe8c53159431485b10786111c01086330c82090408b92dd00f61a7c06192d48c8300840928005071e376c53586410ccf045c3a046419bb614bc5df90448c67008409286328a0f03cc28384608c674d3c010462980420f0c1bf80770b760f0c2b281ff824a00142d5906303fe169408b82370a02376a0ffc64d060613dc0ff40778042001403b845f96da079e08b914080ef01dc0f384950b62103a0f3c02100ee04941e580a1000a0e3c84189e703ce0b721bfc1fb251d028604583c916d901de002838f00ee028400f845f0bce0dfa239cb4115ca372c4e7445f814201dc010845f08e616c43074625949a1aca239c5b708e6014c09283f7078e338a239c5e108e62db425dc5651111117e002838f2106279c01081170042049427d8c06814301dc05085b90042045c010800500ee420c09289e70142179c1c785011422378c1bfc62921410286010800501162db421e8ddf1bc101de03b85b90141079e99d851a8143008408b80770b6e008425480770b6e16c42e6807b0c1e001405085f3004204941bf81e70606376c0ef8a6b08be12ea2e6c0c3018a185a296c60f06ba173406388ac86ff196432b837e83ff001425481fe899315d4208437f87a61a045b640778042045c01084ff06fe01da219c56515cd0dfe00281250b6a0fc408e9062868b447463c889680ef001401084ff024a02845089363068a090403d8303017e01dc6ef810f0cb2195c1718b6d19923a6c1e94345800a0e3c1978c128143008408b80a083ff2d3c83140a18042022c5b680a107860494002874126c6047685c8dda8143079c0104067a57a0dfc4f98af28043008421984c8804307fc08e80a11b0a019c451802f05c2046c00284c9268e019425e851b068a14b438a852500421adc2d886910cca1ab42dfcab1190617ec644453b8a7610642128e9e8a773aa420e90688043420c6a085bb0a4a361445184bd0daa077c0188d41023e158483d83d30cca0f5435685bf0a7600822dfd1750a7717dc57a452d8e960da2264c1ff0142361403388a3000a00bc1708065097a146c29980cf210107fe08e80a11b0a019c451802f05c210ec032411d83fe0474219c0a105c21a5c3318d8500ce228c67c802f0b3610cc33c86b7081e46cc032443389ea19e208ec06703fe04742dc80a11a82047c1f886d503be198c2d782410866376c95f908315d62f8a08ec0670142350408f83f103fe1b540ef80050482047427a85b1099109a65ee8be1152e20e45aa411d81421b5412080671a82047c1f89355023602cc0ef8d85114600bc01882e1000a198c2dd8433023a19ac4c1890b17562d5c1348bee8867135c21944db888e0192219c3f1086507fe0ff85b909b5141e2b284c509963cb425783d3088e141a26dc0a11b0a019c45182e103fe16bc6a0811f0daa077c34b86630482136c33c8cf889b7136c1f884f71bb5136e29684db11962ecc3de93448a5b2ed45dd922f151d10ce219840309b7355c5f18115822a132a219c3f108062eec83f8a8e83ff019c05081ff000a1b546a08241086647842074433823e0fc436a81df086613266ed8461097618e42648bc11b5e0f7c5fc44bb967e15c45ee8be110722a5a230cbb517722d4441c8a8e8867047c36a81df09ae0fc42198403098a18e42b88bc088670fc42018b9b0a822ec21b2c44707a507fe2d880a11b0a019c4518d4126aa046c059802f00621b5408f82e10cc60fc427b8fd101820476120823b18ea376a060c3f109750286033811b023a07cc05085ed0a5a0d92050c067023a07cc06081ff0866028400281c2886b0f744a98eb7128510ce033811d03e6030408d834525ba1a7c1b2434582be019a117ce89206e108482141ff89ea24420f8c68b214107964a992cb14d64c544a140c180ce04740f9811f0cc607fc6d5865303ca015c9a1811b1c724cd49008345000a420c21989e7071e418c11781f1200a03041b9c5f718c503061ee80c0845f420c4f3822e868b0014033811d03e6047c6d5865303ca4d0c08d8e39266a418c1638715045f17cc63e41e583fe04740339341023a019c08f8005071e0fc483182c7210619f42dd81f30236051c1798583045e07947bb422f868a09ba0f2c25924d23bc47e3803d0396079438886d1228e1b6443b8cd91f4608bc740434590960d140794365a4d609c20ffc11d00ce047c6d582e3000a0e3c08d81ff150e418c1b28005058d0d9684182dd89ee3f442978c0320890b1e4a992cb09b645520ffc067023a07cc08f8005071e046c84182c713ce0fc4831867d2066057c616411d823a16e42da811d06ca00141c780670236198c0ff87d300ae11842f393350d2a007c8418435054a279c686840a83ff0014033811b023e0dcc83183f101660e3c29d908305ba279c5858ef10c4a2c2c1818f7705a607fc7e3825f1f16276229dc365023a137e33192be86e716bc08e42dda106279c16e411d80ce001408d811d08c2420c1b985b703f644ac4f38303266a0b4c43e87f91e121ee21b9c06706ca) (ReplayFast.packedGroup 6 0x7ec0f981ad000a16e41c7908313ce049408e4173800a0e3c01080770cc6028495f9083035a1aec18181250ca6184402b87bb0b72279c08ec3f120c613f446d899a8143028417089fb00410286010807701422db400b87c1035a049406480bf03e20014841838f023a0c1c03d81730b6e0aa41fb806703ca07fc079879283cb3aec2f8417393ce0e3c46f40a1800a047414d85b7014200840928067071e05cc12c8dab03fe0fc40cd8195141e46120b9c1f1053616dc03b86630d6e02846cc8021097a17c421d8268814301dc01081ad000a0e3c03b829b0d6e42e408e80a100ce102c331817315f633e4343854a82e7008403b829b014200141c786b7023a07c403381730d2219945f541738b6e42e420581250d0e2c3c30780f317c9028603b8021053642e4092802f028216dc018811d03e200141c782ff014207fc87b81b11622033c29a81e50312066c59d8bd9078605ca050c07705361adc32686910042194c1548125005e05042db81f1000a019c2f8819b032a151412c83f1000a0e3c0c49185014205ce6948f1d1e8e03bc0b9429b823a07c4307800521060e3c57b41f1800a0e3c08e807700421a4c1718303022e07ac0fd81f9021e04940f882a90bc20fc4033829b16da42c4183808b017e01ec172429b800a0e3c01082e3024a01dc0f8830303f61a4c154811d0aca3ea403385e107e208ec120822b05360b960cd80f31d690a6e01584430b9e0a6c6a641f185c60c0c0fd81f085c70bfc010811d0cae1a045b6801d00ee001409282e30b6e24445528fa900ce42e41f884d7071e141a171c02105ca047432b868116da00741718cc903e109a60ca852083e316ec08ec02114b2008403b81ad0239033630a80cc823b00842d88005024a0e3c27e8b4480ef008433180770d2e36141708b6d1b5608f42b281f1023a17742e987050b5e16e433c411d80ee00841708dab047a36145b681f10e2a045c36a81fb024a001412082690b620fc427c8741023a0cbc20786c91dcd0cbe067839284d301dc36a824100420b846d5823d1b0a2db40f88715021e07e40fd81eb022e049434b85bb0cc63a8c1f885011422376c060422f96de470455e41f1800a1d2c010807705c204760ca836e80ef0084002807708bd03361c7887d0f721fe444089e71b7101de0668077000a0e3c01085b90b5e16d4831811d14ea07c484182690bce08bc1ea83c3078211cc238809f068a0cbc5258eb713aa332c41e8ae8868b045c024422f819a09a42f3802114ea001403b81f1210604742da85b920c616bc1c7812508e60d141e683dd08da0f2481780f3045e162411b8fa2879b31842fe8c5c868b40dc7e783dd068909a601080cd14ea001403b81f10b6a16e483185af04d10cbe81e904308363a22134d083024a11cc5858eb7045f3da466541f1803a00bc2ee834e823b00142dc832e819b033401080770e2a07fc0f88005071e04741f2826900ee033438a802103e204941178005071e40145f382dd0cce45521a2cc61179e2c8208ec021019a01dc38a81ff03e200141c784f10b6e0474134c62d0e0209a4251861f0bee2e349db8ae0823b08bc002838f1ff204741e58021014201dc0f880cd0e2a04941178005071e2bec28d834507ba1cd21a2c62505bb316c8c9411d800a0e3c0108125045e07c4017811d08820c0c08b82410456050427c87410689047603b81f1019a1c54117843b00ee00141c780210a5e1cd4092811709f20472117c0050042420c4f38a6b0b6e254c0f88125086a4b2a0ffc1f3237107c606685ab0042001403b871521060e3c2d8906313ce07c405083c11a3604947e884f708e61edc81a83dd18c107c6002802100ee033438a90830b62279c83186c1071e198c0f881250786007c84387a51fa213dc3db9041094632e20f8c5b10ac200740158031024a07c41e984bf05b907c62d8843b05b90336010807703fe0f04092844d000a0e3c1e583cd09e216dc066881103e2028408b81f3174a16dc09284f925ba1a7c13a81990a421394117822723a6118425484e111c113965e98bdf17462f846a88bcc895344dc65e8cbf1d2a32aa230cc510bf631520f8c005004207fc1e5812500ee028422683cd09e216dc066811710220e3c0f98ba504b207c496e869f04e209d411881990a422f941e0838f045e0d0c23083dd1f163f1c75b871688c32edc2fe880a83e3204426b8afb0a362cf2066c02103fe02841e08125089a0f341e581f1000a0e3c010807709e216dc0928811019a077c1208aeb04d218b43808b6b09b2089a066c38f024a0c0c08b82d3019a118431687010946410426c8b6a819b0e3c0668a55167511862309037206640d48188fc7072a139c2e084e1189507c6010807703fe0284092844d000a0f3427885b70be20e3c00f81f088c30f7458683db0ca23c245fd43cd879a3ea2226c3c1000a0e3c2d88fd109ee418c84189e7185a41021e8c64b0c920f4a0ffc62900ee008422684f10b6e12a4314802100ee113427885b703fe00140928441060618cc0ef82411bb629ac1e844418cb21392066c38f17ce110482190371f9e118413480cd08aa2c044b944f1800a420c1c789e70416049408b85011422411a226c5b10ac216ac320444194d611320ffc07703fe16c401083c3024a18a4002838f088207cc08b8ba50e8213e46ed8a6b17ce)) (q (ReplayFast.packedGroup 6 0x19c4357411583e204943318697007a17746b88021068e0d245088d5700420d240f881ff000a033408e85f3045e0454660806d21f907fe104800505c200f43048922823b07c43318697007a1774066802105c236141a48121021e04741ae81ff0ba5082638a811c83ff19e438241f1800a00841a3863e83cb2fb42fe8be883a3366c57d83be81e3198c95f81c0819b16bc01ec03d00420d2400280cd210603c45cc8aed04164702078c00503a200841a480cd2106279c07841d185c236f401080cd000a0d24078c03d220e1f7a01ec5ab007903360028021069203340788143a1064c12078c00500420d240669083007a16ac1bf8559048a49bc0a1939b01e1050e0a189e70ab2177c0e893211b1a17620e8cdfb25fd050e4f39107172903c6349866303fd03360028021069203348418b99102e2bb2066c021069200f42d580f1210603340a18a5f00420d2401e85ab01e2420c06692db13a9050e2fd8142819b00140108349068e00f42d5837f03f6156417080cd210649bc2ef8b950cda17ec0e886c9024a2e1c1968b6e83a3014c17086af06e20dbc07d939d184d06d660c8cca82872ba431a89d4823b0b846c28021000a0c04090810f15720d7406640f185c200140f9876f0566248a066c1dd042e248a060d083172e2a344b8883d15fd00f60108349007a16ea059c0cf044500f60108249018207cc059803d004204949d583f0818302cc01e8021068e0d240028245047e198c17e812502422c241e283c30856158c2c884fd11b6420c4fd838f13ce1edc5c189d8816700f400280210166420c0f98259024a160c1a482f3048a08d495880c1071e418c4f3867d1d023ddc7d18fe51c22072413e86da8183008401e82fd13f502ce01e8021000a02cc1a4823505fa0c0484189fb071e418c06689e708164b44079859b0ab902ce01e802105fa1a4c092800506920d1c33189fb071e418c27e88db1bb6089c2cb90b50d8e254c96584af223e4ea4263406d97220de4572406583e2162c0718470807b00f4010800506920d1c17e84fd09a601941c790632106279c20580f30b26166c7ea406580420d1c060803d000a0d24122823f046a13f426784d30226049c17e85830cc61a5c6c287fd1faa166c078908300ca4d9c0368dbd01e625a478c406da1061a5c0a184cf09a617c4351806d042a150c059830911f22bb44a88ae5155a02441ed84628167420c036835501e602cc28d8427072646bc13c8877039a1c6c8a58257023a2cd464640b3a1060adc0594065800a160c0108245047e08d401e8349068e13f417e8697024e044c6c287fd1faa166c1ab908309a6044c0328bc921060d540a1806d042a06d418481d115da01ac4a841b59b0a049c0798969015611bc21d81dd08a103c6010811305fa077413584db07a502ce0a1806d042a02cc18488f912a242bc55640b3823a32344d8873b1bf62d8a01ec021046a08fc12280c1068e0d2400282fd041202cc1c7906301e2420c4f3803d0062255415d403d800a02cc1c7802106920d1c060823f046a0bf4122820901e206d484189e70816044c83181270b06198c1798ea303ca13442c8803c836b4dd43f69063071e08840da803112aa420c4f382ba8443022c0648535183d06d63498663036a114413485910786176a078d063071e049c089866301e2420c4f382b10ffa0884018840b057613442c8865b0b360a6c60942bb83ca3c4420442b186ae0332078c55f0bc21f9c15840b3800a00841a483470182091411f823504120bf415d80b312aa03c2059d083024e044c6c287fd0d2e160c33182f3036a11441348ea30b220f0c1ea80b326ce00f668c829b007902ce3b785d301661a7c2a58525058e0d045ab911915390d06422803c858f226c40b88a6857700140108349068e0304122823f046a0bf41048127022636143fe82b183ba088214dc53b191a17dc6454221836a3a3422842098412418c14d88db0575082614d82fd0cc61a5c11093670412122433e829b06860ac46ed827d0b26165c2cd91e92732196c02584af06820b1c47188c7127622fa1a0d0571f063bf482e88dd20a90826110936705360822163c4e1157a205c5b742098d2e376c2c9859b058e4e644ef869f0096152c1b6820908dd088633582210d050b1e9d68dda8183008412480c084d7361422840f185c2044c13540c180420d2400286c1068e198c122823f046a030416380f1214e1b0433182c701e20b843b486c124122844280908306da309c0258941090a260a078ca110a021684360838f20c607040c490a12106279c7d28fe71ef63a1c0788ef708d6089a163c125038109ae6d18064818300841a4834704d6284428083f101821a0c616867d20ad0aee1c782c7044d09ae0928021000a0d1c0e0403da38e09ac77081c906be1c6c3688307007a0aea183c3411c450c0e23a88910b150bfe6cd843316710b961df88c885c722ac9ab88b08537454458440778ace01da134c1272315079613481e5164d09a68178e81083a40d20ffc4d113d507c61e18f111691033684180c7019203320f2c423082a3a0a08ecc23198e273c5058b9081432d0412689ce80ef14b41a7402180422964010800500ee198c05081ad0d760e3c08e85e700ae1f4c6cc801f16da16e41e1812509fa29b20b9ccf92162272a08ec0770042198c05092bf02e6) (q (ReplayFast.packedGroup 6 0xf49598331022e4e4c57c8121021e077c0f582150196179c07881e714222db408584bf087614840cc847082172c140f840f18bce043c57c811705be0cc44d4822b0c8e3102065c20b01962d344ed8cc71ca6333a065c0cb0416042c0788daf036903c607883772602441c1268cca82172d044e78263198902ae092806580ca042c002803d2566420c010811b03e607ec0fc80ab1fa20452055c5e70155045659681f116fa0ddc262863d1b1502ae08a80ab0605046e032810b007a0cc401090830cc61a4c0f980571fa2095c76d88ce80cb042c010866303e607ac0fc811300ca1a5402b8af080cb047c0f981f9023a00f4959810b0042179c002811b0156019423a411b823e00f4198908325d613fc40e410ba106042c00281f303be07ec5838410821700842f08005007a4acc841811d024e042c08d80770d02222499a41279db6323427185fb1362297c5be411d804200f41988005023e044c093821503d62be2078cb471b5e2d02065c753172100860108a5901950086065806d00420b7c08b8af9021e047407841d1845209ac0b740f18196420c078806d00424acc9c98117024a2be40ef81d083e32e048ce41d3817e05ba0e8c3f111b60d1427e8fd310ba0282078c0cb00da420c00280f103a2008416f9393022e2be4090810f03be07fc1ae8b6d03a616e42198a11088e2c1462e8daf18ad074e1f8874109f23ea45a7811d2691074607880cb00da420c0028663257e008416f9393022e2be408781df065a047633a90d681e708ac57c40f1824a032e07982e1210603c41b6816b023a16e406588ed190d04760e880f300da1b5417080f106da07e46138d85023a05fc5d4802103f61a5c841866303a619d49d08db119f20dc41af8b4f17ce079656686ae83a7082c4dc923883a3001408f81c101e201b407986d505c236ac08e836d0042047c40781fb245a077c34b908303a2074c2dc86bb03ca368c8d983d50c3242e41638575184633144938cc117c602442fe853b060d07962dc81d106e205fc26990d70cca42e4357840303c9074e2f882a90b7503c6079811d00da1b540fc81fb05c2361433181d303e2177407888a30216111c998834f0c0e0fc420783d081e307c400280f083e3074c03680f30daa07e46c281eb023a0b849b788a3021622d440741d380da03cc36a81f91b0a07ac08e86630226074c95f826883a7047403680f30daa07e46c281eb08a2047c08982e1004222d411581d2823b03cc17093c281e701b401081f10cea16dc08e869505be198c17f82cd03e607ac0fc93b51f0235e425f80f310190bfe036802103e2047400282ff061607ac0fc834285ff008425b8f3b165e044c5d48af8841319b463d41f1a10601b401081f1023e4e4c1a2820903e6077c17f420983e2042c841806d0042047408f9393023600140f981df03d60cb4427820885ff217464041f1a10607c446d82ff068a26120f8c11d0d2a01b401082df0cc6044c09381f1059a19940f9822b096e04cc48e93270a3907c679d802103e22be217fc06d272600820b9c02105be30dc194411d86820bfc0368021023a16dc33a82df0cc60fc41a3811b02163e040f981df03d60d947e48699045609040b98aeb064a376c6a9837126510d960f9806d004204741a0834705be19d41afc14f18190d1e53f8332868301b4010811d0cea0b7c089811f188208ac0f9411da1060bfc0f981fb03be0d0408e8bc907b6302a1a2c67d26710d0642e811c85ff0bfc0368021000a07cc0f581f906820d0e53f822b021619d434982df0cc60ca4192814f26163f2493d835d0d3e1c142ec434183e6077c17f806d00424e4c0029083065a0d0435d8c031fa22c1429e8c4e8683198c03680210d260014841939305fe07cc0ef8da1065b13246828daf08210bfe3498005023e0bfc2ee8fe303810bfe093800500da008408f811303fe0d749c9869305be198c18581eb17ea0bfc32d430b95f2008217fc6750b750bf610d92d4814302846624227844e00ca166d3850e0a4e02163c9d91ed2273a15dc5d50bae159422442b79526012c95c428b872a0a2a158cf051dbe388c7818f010b2a3b2214dd3870a3509ae4eb8324822b0b3408a40ab8156039408a421583fe08520e9c1d306dd09a62ee834f22fe181c299425783f207ac002822b02160c2c10a8ae72616223a117d37906dd089e25f83648443086c1c8421586ba222401942098066111c5fe407980f203420ffd30b0d02465c54a41f395f200f20f8c1eb097e26b45d4418d878e15a2079d20724690386103854f0b1d03362fd8a5e81832e24341406d866200f600280c100da00f4010834913ce0d1c21685af20c613ac65240c1873600f453a80cd007a137c0028021069201b406040cd819a0014010834900da420c4f3839a819b0014010834900da0334841803d172e038453a897081c3279c5468a8515fd0336010834706924bac002806d00420d2483180f3019a279c01e85dd05fe0382079c00500da00841a49063068e2e2401e85dd00da033417f8005194a0386002806d071e00841248c1301c203ca036c06d03e207cc01e82c10bd2066c13b411d998a308c6608c93193d0456878931e81970634497406d807a16d40f88125007a07c43318697022a08f400280210692033403680cb068e236a036d083198a3304572806d0bfa) (ReplayFast.packedGroup 6 0xbe48bc41cd9f3e3f0c09b805d03990826297860f17ce2efc81641f9866a437427c81af00f6158c262416da1ba13e419a85e30ac62702087c133080a0e241b890dd09f20cd433a85b1098e043c0b682bd217634bc104842b04dd05b620283a5026648ac19a856d049504ce202838921ba13e419a8675072a16e42d886b90cba0c5c11b822b04624b0409981af01a205b40fc860f25820d8429784cf0cb6481c24c416d866a43741cb85bd233605b486e84f9098e05ca0b6c52f2196100c5df8fe1068205b2099d0bb0cea19742d88405046208ac263838921ba13e409982291a5e09bc2734229896e08a2273c5b9080a08ac118865d0266437435c84e7174104ce2de838901a2034c29985b90b62437419a84c7072e05b41b884f9026622e463444e5880625dc5f38bbf1a4a3bba202c33509c905b67f08fc3080a3dca050d14f04e5027e4938b41193e027c050816d1e85170627b86c126310a0e99d81e6839b0734141887484ef34bc13b45a9a286244a2cac6952695164e0f4826e8b230fc46388c331782221c602411787d2045a093c52f024d08266a982090d610f2e57d8d9b081a0f2c28d458f9b3611a4236458b8cea14b22bac3e90bd606ec478847483fb1ccc0fe43d183be4a3a0fec2fd271e4b52086c5ab0ab20fa408685a903fa41f41e892168ae308bc933939722c907b61e081ec8443122454a822120a115b633a83950881158e33a8395024608122b0cd5d08e115762fb89e30c42209c14e85ef0859150e07b87768a77159429d453d833208b229dd36d278514b635b87c68a0f17dc7ad45059ed24a6c2e243619b320d842f842bf85ce0da41b6838b09e207c415f932e89e315940bc835d03d2028c95c44eba46e00249a5445f820a43448cb42298452117a273c021255e0e2485d8d2f16923c3423744c785ce0e1492141338266117a087c4c7021d139635c92550991138e382844e89bf17740688b1323fe175a26dc1af01a113264f0891c898f195482891ed11050d8625b8123090a220c1f18360898b4c8c12544af8cea1974254c6550cb22d9a244d1ed08bd121625b8123022200cc21d8521033211ba239c3dd1429089e091811106ba089a224c22f05bf048c8f140f985d603e422441d78032246c32c8c40811f0fc427b84728087008402188e705be153c9d48571121e25dc0f082a113f1010e2b583f1004216ec4bf86750d221a7c0478b4f1bb6010c12384851d6e075c8ad8a41149d12164d991551d6e2672047c6c70c86382c2e9808e88e70d147e8846120ad023e5758f69011d0b7e2b58bf907be0b7a231c5e701a23a3c2c544619a6632ec6ce8bee811f023c51d44519ed215d475b8a3b03c22742226c451089a11446d7846113260f6c4c1445188a23adc4ea446183c215b45118f551425117e25b888288a3456c75b8a62889b2fa41ed8c288893087c91f444180a2081221aca7d1be110ce1a785d909221d9a17fc69305fd10b60438272885719840fa81df0ae2153490844118d264cb21f2c24704824ac214dc21f0cee0a6a1e9c22b21b10f461f18715087a30aa1e6d0a514750f261c480d083f3066c0fc4395805a0ba410c8c40814b029489d437f887a00ca1b2d157209d0d7e116823b25710d262f0843908d90d1e875816e86870d0c4c68f06868706740d08f288683037c06d8e78867746a444e4333887e2862198c645118105066b3814105de0dba196c76f257212ec053877901cb0cbc072432585a6077c181409b887e4a64317865501350c461b493071bba2302185d0f90c1a248a184c051125604a2183c9552361096e176825a86070da4909876e85ff157c52842e386e2202216fc3db17690b3645d88c507b222c2163c8b705c50a6e8ee8981232d09ae957840d089e1262134c91b09aa25840944263881a100a12dc56703b9095e1f488bc801b0c24006424d8cc21da2117c4b91d1908a68989276842b044483541ff80421faa0fdc037231d026e04d933f267907e61159220801b0a2400641f381b6096a072c0e5155107c62f18fb314fa4b520f5c4030f25079e6ae939483af26fc4e941b59eb61cdc2f990a882eb033c1c84173896e2212093c469125a1262090c91b23b5043e25b810f26f9047e4c0891c823b14bc8149017204639ec20d8bbe8237177c349865f2119002615e8008822f4eec94f40e981d209da08ac1bb1625044e9579384821f4a0c441410b9526013c95c40f38392004418840f198d217ec4ca40ed8d264cda036c75100d9032e014802b0ad102ae1a2900c813f308c64f8429198901b60eb8cfc807b19542e94021804201b4170803d0662087c0a5923e80db0084002866300da00f416f8677043e05d49858d6107220cec0678299258d01b603680210a0a00f2032c4ef1f9100860328349004200f416f8675022e45841994021807a02ac04f80f300ca19d42dc82df069216dc01080050cc633ac194832503d6053c98588b324f62c3c6e187051459027e01e80ab013e0192055c0650cea0b7c1a48113023e31041158332813f19d41a480f302e50196032803d06624acc1708d85004202ac9a385e701962db411e8715087a181c2388199013e08ba065c03d0662019495980ab0042179c9a38af903f207ac1708d8527860db425f80fb01da10ec14d40ab807a4e4c2dd4065815600840329083000a))))) (q (q (q (ReplayFast.packedGroup 6 0x6020ebc38f003d061635f9180830300844f840d781ae4bd20b6c47908aa1c7a0a6c36705e104de1b38dec82672a9c1bc8b5c823f17340e2411d8b4e14d207cc697071e019c20540b7803202da076c40f081a031494640db8cea0602060d2af081902ae0608042802309f40084043808602c418280ab01b6160c33b85b1072a4bac7ce881d1ba604cc07c8fad0dea0b9c0c480ed1e2e04bc6fa8929201a00d47b88eeb068a114c08e91e71cf5047610880d5249a1c6a076c91b02da236206dc0ab008602c406d92eb0b76070440e8dd302660f2c84d81371e2e40341a285e726ba1d54022834681b702ac02180b1095e42e406d85b90cea0e5408e8741202e3c5c80683b51f3a04b418280ed0eaa1cac815860f057e43bc08f411d8cea1a4434f81d709aa047408891e323ca3104173816d217205320b6c48903ce4384191414d878e07cc2ec8208823b4abc0948a6526e502ae27f85b1008613fc33a84f9016204740a68045022205bc62080c305ce02aa0a6c11d09fe19d4021814d008a4abc9af411d8162010c27f84af01b619d42dc84f902da3c34076811118820b9c08e813789123b0c191411d8cba1a2c208813681db19d41ca84410496132439990c9229d036e321840f12f2033c055c3910991010e021867b09fe2e2411b8e7b04563dc401c82311fbe036c10f85bb0c3608640b680ab1e2e4754206875500e61b7c8b38f0f1f8102ae73d80db024604448c591e508d2407c08e828320561dac7e04043808602c405582370b7213fc97582c11fbe17a412c881d0c36087c10d82191cf6036c0e08c53079612fc84d8391200209fc15587310d8603b478b900d0eaa00ec03940ed8432479452e8272815708dc02185b901624bac27f881d043e086407681c1030a0fc4055418589fe12dc6938bd71a2e1482076d2eb09fe0f2c0e0844908823c5c7b8875526122f8a021c04301da08c4115904d04dd04de201820881db02c4118822b25620702021c1370162087c07684f90086164209bc21f0b7619d411b8231045603b427c87410d221a7c2c78f170eaa2b1c4bb40ed843203b483e812302d903b610f85bb043203b44bc816d047a159416f40ed843e16ec058818502da03b42f8813703f207f46d141f99a2e23d209bc21f0cc216ec33a80b102da03b40fc860f043208dc2978209024600cc0f984031b3633e46ad813683e711a47868781023903b610c821f0b7619d454c80ed044e088417e869f1e1a1a42076c219043e2a642dd8675045608c411b86610a5e048c08880ed06ba0c5c17e869f0d223c3410a84030b9e2efc73e8fe11f863dcc80181f3205907f634591d8830b086410f85bb0cea08ac11b8661016205b4091818503f200cc1f1848507c614bc30789c30336103c27241f985d60b3a0c2c21f0b760864224868b049905b605881c0826f28ec8bc81368163420c02b816d016206cc09640b180ae05b405881bb00f505b62db833509fe4bac2d585b5045220745d78559252d02c619a805702da09442db8ccd0b5616d40d985750162061411d85790afa07f41354185866a16ac2da81b3016216dc12582b9030a07e20b6c0570b6e084c841805704a206cc0b6805683f3183c1058fc51eea07e4777416d866a094466685b7043e086c2da8231045615d4058826d0af615dc0fe929302d909b6947826b8c1e05b2128c5b7066a13fc97585710b6a08a623090228427236c34185b711b613f410f821b066a16d45d781858ab2177c96a4173857a07dc9584011802233b20b6c20b0d8a26c2099c64b0951043e841820a813f420c6014057a1720cd40b983a500ae19dc1ca821f0266092c22081f50366052c91f82eb0251015e85c813302e60e240dd80d1021e015c2dd8385013e05b44998497239505b61d2833504960e240dd85bb036623bc6ba846315f60c1c201816d11b6395c4bb416d84d2044e3998720813f16ec0d986bf09fa151492e8fe319ae4adc313811304d5015e11b810f0b760f4c0b98385071204cc35f83a50376043c0d980570b76137c0688d7508c64ab42959083030a113404f405782e60e1418f8317074a04cc0dd81b30d7e043c19a84fd0a8a497496085bb0c36015c95b90790162044c837818502d905ce19a829b021e05cc0e6c2cb0b7505ce09986bf221105b619a8397043608ac068908308ee05cc0e6816d1ece3b640fcc25f13610736190845e82db3a9c1a1816c82e71dfc4d8416da22e445475f4133821e0cd427f92eb026606240b681730b76160c33b821f072a0cd47ce8397060a0e947ef827d04261b2c39881cd2206381c39e41cd9f3a3f7c13e8e7b0496036c15382591d26395a0b9c38903120cd41cb82cb035e3f7c06881731cf6440c7038eeb1ee21c9c13d8fc082e711dc7ef861b070a0e5c7e080db00b206241828083055a09ec8f98f9d0e5e1cb487986e50e263c9c233819d1dd6065c7a8416d866a049c9524133a456043c97584ff066a04cc27f92eb21760944207898f023904ce19a8fc1066a087c7ce8397060a0eec3658731077a06fc0718fdf22ba3baa093c3350535043e08781b3066a162c096410f866a19d42dc85b1098e1ae486e865d09f210141c48133021e35240d780d100f605b4307845f065207e412c82bd09d6092c0ef826d02e641bc169860f08ee14bc6f68127068608242018d9b039a) (ReplayFast.packedGroup 6 0x39340248e4682070c8c0a3805f074a0a449958cd281a7114c1f840bb80e63e540a3805f0092391c12a80731f2a092c2bf8021028e3c32039cec701b2051c02f845b00e6104c2108f971c8e09040b782471eba00747c88261012e1dd43758fa122ce0a0494340739d8e116c01f80d3020601cc05d808b1f320edc1f080210982009c00b8147025d02ee723845b007e051c05d90d30f5e1b6429b86e514ee06241de407381a6391c76386fd00e5040e0698e471f223b1c1a9845b0dce071c38c40d7a16a1032069cec701a600740238f5d08b600fc06c8147048e3e4404b86e70dda1cfc38186cf1f421dd47cb847b0b0a4c942538f9d098214dc27c40d3828e017c0b740bb88fe11f47d08f651f3d024e010812c80e71b84827405f80be04147cf8eb31e7e068406180c51a5e3b1c03f80e71c8e00dc0758f911f3604147cf847d06660d1c8ac405f820a017c32c85030a3a0d1402f807303123e340418c1d1f260a140828f9f034e0cec7cd81051f3e11f41998037251101ce7cd81051f3e017c19980d301c63b1c03f80e701d6391c7c88059006e01cc29c8f9d0176035c78981fb241e3cfc0e3810301263e4c38786e283f70d4c384410380be065460e40d78206083205dc1051f3e017c0d081a5034e3cfc7898f9306323712039c0e701c63b1c0828f9f03f602ec03983431f2e035c7cc41fb9f360ccc0828f9f08fa038c76380e71c8e14a41a98762820b017c32b864d1b02360c0738e4704a63e540fd8147020a39342a284d309f107ee1298f95017e031406185871f2234bc76380e71c8e017c326865906663e6c6c08d8300e21b5c43981fb08a6115c7cc83c315ae16f407e87731eba37347c64253818603146978ec701ce391c05f85871f22071c7cd845b06c9017e02f834483f70ccc0fd405f80be02fc06280c30b0e3e440738e470666094c0fdc1c72121017e05f80c500be030c2c38f9101ce391c03f80590a4a0ccc7cd80d308a6115c22d8f991f2a0f0c14f829b0b7a3cfc0fd8fa108fe0a0430e825300e21b5c38687130c06067c86d425381ce391c1298255828e1ccc72641fb88a6017c7cd84571f32116c7ca83c305363cfc14f85bd017e031406185871f22039c72385cf1f1a09ec12e835b04aa21cc0fd435b9b02360c1aa835b1f26448c877425380be0314147405f818a36046c1805f1f2e17e420793af2169017e06180c51f3e34bc76382531f32017c06180c51a5e3b1c0758f91038e030c0628d2f1d8e039c723836586660d9438c42539f3603ac7c880c3018a34bc76380e71c8e0ccc0e3930d08021b9a0e3c25d1f19035e0738e47006e3e6c23e83330f5e017e0758f9101ce391c03f805f1f3611f419980d3018a114c22d8f951f1a0f0c13d844b0b7a035c394914b233e1b0c8bd8d4300e20684789814723da3cfa06bc25d04f6017c1298dcd038e3d74838835301ae06840d28f3f02023c4a1b0c503217d0d4e361904e868f09ec7c6434581c63b1a039cf9b1f3e11f419980d3018a01fc0398f1300b606943898757094e116c1a240739f363e7c23e833301a6031406180bf01ce33847238f91006e01cc3d786e108b61c0c7ca84ad0b463e821a1ce47006e3e6c23e924706670ccc0628343068b255c7ca43439f36108419dc0e71c8d0cce073845c86431544282430f866a06bc1e483b0861b16c462442fd887e2272178d2ad113900262d885b9246e183c00442eb82fa4c42152c68f1fe10a4e41b8293067507e61bb81f882e710943d741178c5616dc0b983e5022d05ce0fb93aa822f0a940d685b514de051c0b980a903120964175811701ea17047e88a1a85d715fc8b942a5854a00c4017801d27710a960fb80a90bda11c41758863054a1234248917307d2197c958926d07424c5c2a488db048a08c400342a58bda197c1528d990a8e36fc108827485d716d40b989c30152197c2db86c12412421c76185f4844321ac11042df8d5614fa167c69f013a3dfa15fc95d03be0e6414e91c88573198470742ada236171a155c7e714f90a5e307829725a90a9e2bf83f08537145c8d0421789a63cba0ecc21703b2248a141c4cd07ed09b600d921c84d7420c57642518a0614ba03cc18700f108a619a85b50b56177c2ac82fd25aa0e249c1422780421a4c0dc80b10372008400b8027036604a2110c55907da197c04d8fb3253212ac3bc90e324c20db4188830b02120bfa085c5ed0ab221ac94790c1252e042a0f3c33d0b1507961138221178607943348bc883cb07942db8bc083cb08845e18acd03ca2c0c0f3825104522f1a128c3770ded08a684185b91791079e1108acd16a608a41108acd17861ae42dc8bc70bf636bc0f0834d12ee46b469f41e583ce2f1491381e704a22d4c5e29083179248dc1b88221178617f40f2425183ce2f141108bc30bfa2b3412891bb1521094611093911785079e1108acd03ce08a633f8bc883cf16e40f38b5304422f0c5e385fb14be25dc3d5822117861dbc0ef8747220e23ac54841e784422f0c8418bc90b7236bc0ef81e112ee36dc0f3876e844f008450342218b622bba10ac66f0619074e00b81d284270c3c1a94211840207bc019420b80be02142409198841339dc73e85091c5d07f61b68657253107e62fb86230d66142469541f3887e0ccc32a8ce283cf178c15982bd25aa195c491418183c2)) (q (ReplayFast.packedGroup 6 0x14047758f711fbe4aa481540cb843203d4065818d09a202c496081ea831b196c0c684d48197086407a84d3099e196c5cf80cb240e076c18784991dc6100c29290e486cb0a4451a435b8116031c0648b4283af1a5c0eb42c58bd20b142d443438062178c2b3834286a7438c1b643478d7a4bb2023c697008e03d20edccf903b6167c2b4434581160dfa1a1c5d525861762074d10301d205ba19dd083136102ee02280ba8243145409042c3869a0b0a199c57f1c010b0e2dc82c2863316dc51b42c386320b0a190ce9d03c90b0e161802114790b0e2dc831905860c840f28c390b6e31fc1ee854f232a1ea463687db135e1654604432186421ae43e243218b720c8418c85b718fd0c8618c90dd06b216e419087a9129d0c86161854f0ad60f5419081df0ae50c8635c86910c8e4d2c15e86b90b3243744aa90b91a3d0c6618c82c30bf61eaa18cc6b9058617ec3488665235a1ae41d8427b84f62582186d06520ea16247d840b3881a103c01880b28587166416190dd06b22b12181c7a9197d0b0e2cc829f804228e214dc02104090a463d98b2480bf03ec68b819500bd0a1678a85891e6507fe02a81fe85070084515427b805a009c9bb80b6808719d433d833d0b6e010c34c869084bb0fa493380510175095619e80210155094e1cc895d053a482a094c5270d6503fe02992af025203fc3cf412fa4de04ba004c693001105361e28282820f041c0a64243a4fa15c2102d08314d107463059264808f011c0e84203807246f203bc55f00ed07ee19a8d3e836b3d541ed854d036904be097810a83df135c8aa41ed86ee2e620c7c4270b8906060c08950811b02340c741c78996069e1ec81e4833b156c2c0418183022b920c5c5f7064105b601089ee827f29f487c41098a320422097c559253207bc1009271088e00ca095c38706d503f6018801d040903567fa8e7e815f144c0578b690b7203f2057c3970256144c06a8c49004202bc513412b8b62144a07ecc4d0d720c341a687d481af15542fe934c81ab16dc62340af815e313433485b9189d02be5b48c1b03be07844cc8359156626f458c82e7060623b4625402f98360f3200cc019005e1de204ac503169101ce06a875c80e310940f2405f825a04ac02886d4807f00fc7ce8f9b04f6079201fc071007e017c7ca805309a60f043ad8f6b0bd63a2a02fcf9b00e2017c8618e47012a11e40e3403f80be00fc2e588f100e201cc26992a680e7017c01f85cb11e201c4953803f00e2035c0b6407180be02bc8618e470a6e3e5c7cd845d08f6037404a8f9509a601c422984a7025e1d62038c0951f2a037401f80af0a6e01cc02f8d2d1ed63b1c1e180711f321b8422b928a812b00fc057853700e603f416191eb0e3d00fe0c5803f031202bc0ca81b31e7e07ec72380d500b201fc7cd813f012a11ec23c81c71f2d04fe7cd8e4701aa01cc37186d71bee01c47cc86c708b902560ce80730df204fc38986ef02e209e41be830506aa0e347c9403f807e3e54057805f035a012201fc0af007e03547238045035a090a01fc05f007e3e74861818900e6391c4298f9a807f07ec01f818900e607b43a486e9034e02547cb845308b23e648498503032a3cfc0ce87f083db01cc85b876d032a3cfa0d3d10d1f35062e0cd8ec6825f391c039876081fb017c229845b0b963b1a057c0af025e03f20b9c41f03c903f67ce80fd1f2a42e4723815f8846079207ec0fd1f2e094c057812f82be13e207fc57713bd03f602980af1b02360c3ad812f02da11a42ab89df0ce63f449e340d781fe03f41e08d811b06035a0b6c021250904be057805307820fcc3ad8a6f025e02bc029875b0aee0f046c08d8313be166c206412f815e014c3ad83c104060fcc097815f217207b42d18f5d1f3a0f042298e47007216ac53c8d9b1f3e3e6c241853902e502be03984c11f3602bc7ce825d1e2609ec85c8e4702da22bc08c890909da1d7c37986f90dba1db4038818a82db09547cb816d07823e6c0578f9d0a7229e47cf416da172391c7cd80af1f3a09547cb8f951b46069c03982c30dc21c0c0b681c684f7109485c8e4684bb02bc7ce8f9b00be0974212918d1c8d09760578f9d1f3609547cb827b1f3e14e403988af02321b1c12e427b9516368c85e425d9f323e7c1df8bcb235645aa12ac0af04a73e747cd820d883207920fdc14b1e25069e29c90bd1f3d02be0d38453015d069e7cd84d31f2a069c2608073041a05840fd420d9f36134c7ca81a7098201cc02f807b03f7391c01d82c30db21bc499283e11f2e0edc0e3c6c71f31069e02f84212186391a057c4d31f2a3e6c260807300be02bc7cb90c30d8e391c7cc842100760b0c22a83b7034d02be2698f951f36104c0af80ae834f44d436c40af80e6017c6c188a909fe0a2c22d8ec70096365c0574105882a079205dc12d025203fc26a40739f3601cc0a391031c8e02ec7ca81038842079205dc07300be36046c18147209a066c235908e80e7052c0398f95028e017c08280bb0296040c789805b1d8e03640a3805f03423e4c0e381bd25d24cac0c485451e7e3e7c07781a6838f051c0398f9509a6071c0d98092838f02ec0a58f1300be051c0398f95020606847c9805b1d8e03640df8189032a3cfc07781c71f3e069e23e81a6838f03645458f9708f6069e67a8f8c83430a441d28392820b) (q (ReplayFast.packedGroup 6 0xf9c0ce429389720e02101cec1015d000e001820284cf000c8de426580062a82131c00322d108ce00191988027000c00941f3991a01ac4d841bba47a321a0cbca0307b611ca0c6c4f30585018e0318a4482f716dc46a415389b2455209bc4ef058504be2d88a4481ef4b3c1808a1c80af008402b40a5926217dc497408194420202051cdaf0b5e321a050c63705a602766de8da68137282c0f2408585ee0c9417d408386e20c9a040c5ab190d01fe51188f3012224fa001d083000501f609792c8800734ec04e80f7000602743c5807d0f06020403e809d0f0601fc04185b507f61e62040cd7b0f3901f6050807d013a02040428d3b0a221e5203ecd3b0142028c04e807d010a01fc052809b0f1e04dc69e879c826f0274051807d01361e3c09787990c0a210474e878c81ef00843c340a18146178c050809d060e0aa469d8796814b0274001808101061e246bf878a8147028404e83070146029407b87cb031a218207bcd4505890296050809d060e02946cb8878814b027405080851a761e7450685ad1081028e050809d060e43b405187cb1a761e6a051c09d277d028604e8d3b0f41027642680030376028404e80a501461f5c2d885b9108220e442c40a39b4a20ea050c0a1067a0b9c1b6807f0106065c765409d8042028404e823d01ee0cf405140f78142027411e81f3014a099c8d180f70f5a219431a87d881ef099c8d180f70f4e35143da40f784ce468c03f808304ca205c3ee40a5813a028411e8803014a20040f987fb0042099c8d18d45100d02966d2880281470b9c040808500fe294c0be838b1e9a3af42228d2e81431f9407b808101060d8a04ec09d02f6028c04e80a100fe020c87780f71d99028604e8e9900fe020c68980a301421974052914f071e04dc41b822d0cea138a052c07f013a020c76b8263014214ba051c09d010201fc0418eb901460274052883702a60a4c97440a5804605e40519295277202948dc40a3814608ca149c07f01060cfc76542639daa1aac7664233813a05ee03f808501063b42051c69701420274051817b1b2e0cc41be830e82f701f498384f11d31028e03e8d1d20ce08b2050c09d010201fc04180a102fa3ae2050c02101460bf4051817b013a02820bdc08101061fbc4af8a3a81431a546cb82930bde045c050808500fe020c07b8ef90bee34e443640a3813a020403f80831d720bac1c486951b2e0cac051823302f6098c28d844700fa197420881e9059d098e04e85e30142021403f85191de603de3ff83770fc9028e03e809d0d2a365c051801d01ee3ecc2f1807f0106157c420827504e62ce47678ed7044a162476240f78bc6021403f808305563b442f18445212a09ca051c5e302f601dc051803304e6344407b82ab25a9028e2f1817b00ee4db204ec19722be02a40408085013a1ad42f492ed234616cc051881b0a222062051c0a30102021413188511a6e02ba131c08500fe3694715882a814702041ba885e813b02040418263013a0e1c1b38802813b065c131838d013a028c054883b00fa0e841b685e30cae0bbc219836a874302146a288191d2a20821c6c081010a2194288885884c7065c054838d04c6208c0f2849d0741098e05480810106098c1758f450102020c2508d7f0fc50e8604080831e890bae04080830fc2257c01087be84c70bac04280831a8a098a1c6c085010621941c682eb0b9221821c6c803071302040418366870f02040418da5100235fc3f4437f80ee4a621becd4510910cae1878081010605f41954375905a425c42a43679afe2c921a1c09d014602a417581790ede04fc1a180770a850cc6042808310c21724432432b9a8a201c6bf87f2861f0214041881e84c7172441041bb80fe020c0c686ff22bd063601081ba8007000c0d98003109a098c183818d0586135c187934b038e0b12187c08100fe06443c14307a262457a162c08100fe06443c742638006213416184ef010201fc131418d858613bc040807f031a06cc131c1910f2106360028d3b031a06cc3c3418d80fe020c1fd818c8377099c154418d8586135c6ac865d0d7e071c0c641858d2e06120c6c835107e20542f58d98822b4c1c012c5e30661000e41d80031b4a20d2001c11500421f3c0c681bb10f6008469d87a10102021411e817d025606bc3e5887f000600946aa848f0a6106ee0108d3b0f42219c0dd81f3104a099c1318d4510fd098e0be80810106351c8a441bb80421f3c0c6c7b10fed045601082670d2a36a207ec77b06b5032e2f187710c5d02ee0a380bb028e032c34b8c2f037606cc2da82cb0d7a16bc07e85e904da01ec2208d1e81fb3f8c09640cb8596032c07e822724be177435e81150c6103f60a380bb831a032c05d869303d502ee0a385b9031a03f4073804909fe02ea0c6c5b90d7a032c34985dd0366051c0c686a28197051c2dc90b90195076e8418920819703d42d785b50196076c0d980fd81fa0636330818c81fb16d49b288e901ea16bc16586bd2246179c2f480fd1a3e00c44aa826281fb03f4183826283b70b2c35e826d025a347c66b82c50881032e07a82cb0d7a076c06592ab0d4507ae78d80b083b7198409681b3031b3f449d840cb81ea16d406591230bd2110401480b0819703d419582cb04960c5c18f837101ea16bc2da86bd072e448c1ba85e7019604b40c481b31fa2) (ReplayFast.packedGroup 6 0x29241bc866f060a0e5c101818b14760d140654253811a02a405e8183004229241828397031628ec49182b30459080e01081f5065a06666d38a3a81d317dc51d40bd902e1df42dc8c6d017a2afc0cc80e9073e0a843be8f8103ca080c129856f0c72095449b8c6484ab24143be4253811a0f541ed83dd17e645cc4cb42038bf63adc1ee820281d3046404640bd83321ea405e8397011a26948a0829d0efa0aa4187825303be03a427c425392ba2c8c34b830f017a0e5c8a0829d04a503a619e82550d3603d409180e885530aa4187c817157d0aa605e839705e64504021877c84a709543be40bd853a02f44da877d0d6e0d344db81831376079403a85fb011a441c7ad837713124b5c4ad40bd8efa0a742d88075017a0664127877d0d6e10442dc81e50efa1adc7e48ca709de3e2c621424f80ea07943be86b70822186c3078fc909de093c6508f8b187d093e03a81e50efa17ec7ad830f210e303c7c58bf2817b01d43be86b7011a0e5c12982a9210e4b5c127838f01790aa603a877d0d6e10442dc81e5102e2b54551850715a5094e03a877d0d6e104464d8acf04a617a471e8c9c84a72b3c1bc877d0552094c59842bf86ee0afa1b1cf5b03c906660cc877c869b16c43be429d8b6e1df2148c3db03c9079e31b86ae837717cc2fd81ba82d3127c0f2408da10631bc1a6829102d202347c08183053a2b5435b85b100d60794568899f03ce251a1a6c29102d202347c08183053a2b5435b82a1128e16dc56785b103ca2b4474e81e7937a2a8c0c68a708307420c2dc8c6e82d305a484188d302f6060c0b488a103ce205c44941e782d2420c04688d303ce05a4461802111160ce68fb832587ba07920b4c1e5129231bc0468339064a27940b442a38546064a19cc08d09de051c049408d8efa16e40468339166e060c5ea8b848673060c5b8829f030602345928bd516fd04362ef810c811b023414ec183102e2dc2046c34d0672060c01089e915062b54035839b073e251c1b8829d06d20dac169816b011a0bd21a6c33911ee060c40b88fe86731d94148c18316e1063603a90a683071df40108a33067206340f282c309ae0a440c1856b0b720d8a0c1c183098e0a443d98b310b662cda148c34d0306131c14881e509460b0c26b854086c7310c8aa8c9c867316e40c181e5069a0b0c26b84c7067216dc1b180211fd20d921b1c52f10b626546eb8254869b060c16184ef1f02024a192c021146506662db8c6683070084519816986b22afa0b1c567005a0bac94b818281ef062c00a407582c6373c0f280750832107c6e480f71b8d01d603a824906c601d412481671ba5058e124807482b30664098407580ea058c0f28159083a10946fc415982b2058e1be816300eb01d41a6869d0d4217e4318416382c637f4330865d09ee15140b4416383ca05a420d8e090a8a19840f2841b02c638220acc1590cba198446d416986ea01d41a6869d0d4218c432e866103ca17e41c3832502d2496a1c3c37506fb19743308cff19d205a60b484fc86eb1a7426b854b20a5098e8418b9882b30574674407583ca01d41ba865f0cba0df467d8cdf02b233bc1318cdb0b7607242c1925116561c8c668874d248a36446798cf708f60ee4203426386fa493a0acc37d249e0df467d841319e6197c32e85bb0b2e341c23f8583083e33fc03a80df06ea337c1a686610496336c0ac826319aa0694681854521550df603a8375069a197c32e86610cc6495c1c38d8f0b76160c6e7823f1ae6494c59591471a421b5c8df814706f90e1e03a83750cbe1984210841b070e361c6c483f1248a4a442d184531a1e357c6ca82810c3a45c21c3c41b08420e1c11f8dc70cc24a446e4438780ea108432f865d0cc216ec1c383891ad60f0458443878b06106c2128421069a495c32e866124a6451c36b91bf028e0e1c27e8dee870f051c32e866101ee13f46fe40f78cc2197c1f886a1070d01d61ba834d0cbe19743308dbb19ca35f492b80750dae451c0f28421083636cc6da92910b4616ec6b28dc123e101d61a6865f0cc2198c8698db30716342c82780751aca34540a38dad01ee475409680a907f10e2e1a690d31b66197c33086a108360fc46da8387a48a3a2a1bec19b02590dd61ba837d0b3a08d41c343899ada35ca1c3c32503c90e0684189c686fb08d467441598cba19840ac84fc86eb197c57e4367882e07921a6c34d06ce1a8436383751d16491423643758cbe19841f882451b8e079412284211b9d0d9e1228dc9048a079420d8dce86c719747c74301a1060c021a6c245048e33a2198cb4d0bee2d2a193c5fd064d0cae65e85f7197d0c9e2fd8cc2864b373c20d8dc881630084058430f867a3762154c69705510c1e36385d90abe190a180c1ad11a50bf60458ce285d70bb41b64285850a3ce216fcb4103c227da0f7c2cf008f0bf41678301008e30d40f788cd1f0231cc0a9c15303c907be180833d008e30d40108a3909ba31cc06d81ef03c9011e180804721121ad46428f8118e60bac5bb829f83ca128c1cd82df0c3d011e180867505d600842b5829f10860cf42c580ab0d36194c02380f5220609d2180c2eb16ee205c562429f853e26ac18087a918f50c062db82ce85fb16dc63d42eb804228e417b802114720b3c16a82d7158a131c59442cfa106321a162c34d01750aae19f813c833b)))) (q (q (ReplayFast.packedGroup 6 0xee20e6c359073d046e0e6809305960b3425c811b021d12e625c8245204e091c2bd8e7f0206404225cd219025d0b3630786930bbe032a0e6c09303990b1e16382cc812706cc09b8092896f13d4161445f923e0b3a1fdd0250a123d3a1fcd01f1cee05240a58f2285af008422f83f90f520fea074c0e905ad0ffe1ce838a83cb0ffc0f2441388260792252c4a503c9106e20d81e4883b10740f244af89c20792251c4a303c912b626c81e48957140c68e444f8a06113a004c51d001112a628f8008894f148400444a18a46002221bc437001110fe21f8008888b11140044447888e002221dc43b0011127e295800882ff05fc004417d82fa002224ec4bd00110f1634a8008821b49bc086413f9c2e04fa1b2c3c506c90a4e1f38292855719d415540bb804202ea07ec5e301f9076610c81d8862337fc18842c78ad60b1a110d26f0441126682c8454889b4e4422b42d7889a44f424c913d089a16ac16b449b89fe112224cc5bd01d21b4c16742b58ede4c1c15a40cd819a0b3a1deca5f0be648f216bcc1908a90b1616290f485ab0b5c16a83bc8913058c04580a7006603ec5234485893a0792241c2ef224d11ee1cd8b6487db0e6c1f642c19ed244f2051c2c1239216d40ef80a308a911e66d782ce88e7429422a44678ede44f20fbc6bd0bd207dc05e44638aa2118c0f2409f8a4a25ec04f44639eaa0fca196c32d080d118640b83c888bf3d540f2445d83d2419c8e7445b9b26002222cc5b50f52115222bc5ab059d11568418c808377420c0dd4331a1060cc216fd08305bd0206841808080ff420c03f41f3a10607ca052d083014907b684181ec8303420c0c0444da106299a225d083175d023e841808e8883420c2ae4435a1064962219d08308c10dce84183728857420c2744425a1062d7a211d083104d108684187d0883f420c4344419a106220220bd083187510568418c8c8823420c565440ba1062cb2203d083147d10168418afe8807420c5c54401a1062ab21fdd08313250fe68418a2287e7420c60543eda1062d8a1f2d08314010f8e84189f687c3420c4f843dda10628c21edd08315190f668418abc87a7420c4d143cda106276a1e5d08312e10f268418adc8787420c58a43c1a106258a1dfd08316990ef68418a7a8777420c59043b9a1061fe21dad0830fe90ec68418950874f420c47d43a3a10624fa1d0d08311e50e7e84188f8802b420c00a88fd1901028e84180a281d303a4102432b9b7e0022193c32706550e7625b8008871b1a5c173808c83331a4c04693072532325c0cc929885fb157c17e80c308690aee27d833281e31a4c07882ba868f07dc1a3438b8a3600221c4c833001109de673827683ef07dc34d8387857a09c20fbc24101ea1a5434981f70746007c86381e5070e1c7424d4387857a45121bec5e70d7a02f21bac52718d620221b2c4d116110d3680790090a123d221a2ceff1fde09847c243339bb607920ffc3f100aa02dc2f7856080230d64008406580ca2dec2dc81fe80cb07940328b73094607fc2d881b5923e07ba032c1ff0d6e00844fe81b516b60ccc5ba80651f0216c454081ef24460d140c6896680cb07fc35b81e5004227f40da8b5b06662dd444f834d12ce07849118601150201945b2434d83fe16c40f786b703ca2dd41a68fc909de4c545b2434d83fe1adc0c685b103de0d160339106836b0ccc5ba802113fa07941ed8f6916f20e740da85e312cd0cce2db81fe865b25740ef91b883ff420c5be407580ea07fa187c07527110bfe03a833280db01d403642c580ea4b9a07fc07501fd0aee03a82fe856701d4208421d80ea0872154c075196d0a7603a92c0853301d43b4425580ea4b5a129c0750c21093e03a9208840701d41d3419980ea154a0c5c07523f5060e03a908682f701d4901416f80ea277a097c075211903c603a8de481c301d470740d780ea25b2065c07519e102f603a86a2811b01d432d404785ce01f2004c0bd0196319400481e5093a02343be80050b620b14023891f18d9023604681ab00121df40f285b111ae3a740bd40cb83660232004c08d03660022031c40303c90026046877d00120b0c0d584f8801301d43be86b9011a00249048c0080131df404681191802466c2db85b1035e16e4065934b18ce002459b8ca71946035c4dd4009800a002403180e1224a2b444db8ca116660b5441440e198d236bc0f089a481970234091852f0c1e05bc2e180f10d4d018e004818313d100263be80bd098e00842d885b7001232645228b330196018c4ae40cb817a1df42d880090b72328c2db8c990586135c0f2824f1fd23242004c0750efa02f42dc85b70586135c35c802103ca02340658c9d149203840049087036630448fa8c9481c3287c4dd40cb817a1df42db86b9004228cc6339107143e0dc40fd89a4817b2dc405e802101960a7452140cb804202f43be85b91492032c2fd812e819702f43be812f0cda038405e80cb13d21df42dc8a49067a441c3be8675017a0dc41bb8e4b13e9060e49a8a3b107a27d2065c021017a060c52480cb0c6a24d2065c021017a060c52483790cde066401080bd019627d40c18a4904b219bc2de88391fb1032e18283970196062c10186571f6617cc8e042038bc60da4491832f05320aea0c5c021017a060c5248e3d1475032e12982ed05de023405e81830042) (q (ReplayFast.packedGroup 6 0x438c010803d0d2e0dbc08c81110e660aa410b82af217204546f58677063e0c54167860f089603a40a480d4828304ac09181df033a009403093bb0b020fbc87193bd007a1a5c0a0836f0222045411e812f25f1050634b80250256048c0ef819d00c24eec2c083ef277a00f40bc8115047a04bc01990e303b20772091c0210d2e048c097804502d600f42128df3080d048e09585b501920bec1f282051bf60dc46d881228257008422a80c902531ea42034125946a22341ee412387c20de41f24115869e1764248931a81ef07cc03240ef82fa0db2068c49f0a95032e2fe866d100a1aba00ac69f004a178400a40c9804a0cea063c0250d2e0f4c01083dd019230e406582cf018e04bc5b280d108aa07843a383d905ce36f40128dfb07a5034622b80cb804a0f4c0648c390d2e19b42fd80cb025e297c5b240c9804a0f4c01083dd007a05ec2da80af08aa149c064850f2461031e012823d0abe00f40578527004a08f406384270ba617cc35686b3243e19bc1b8816b221e0f62063c03d015e149c06340cb815e00f429391208193009401e83d324620b4c31b82e306dd02a62128e04807b05f401e40458192009434b80bd008a417c1cb823d01520bac01e818906aa0ea40d580cb075a0dbc0a086570ba6182c24b8223084a3ca47f090031ea6396c077827f0e710116012823d088612341d481ab0ef2014c022812305750326012823d0152018426d40c788561432030c6971ec604bc1eb835b047900f634b803d011602fc06380c91ec606040978530807b1a5c05e803d0f86151c004403d8d2e02f4012823d015201842228181094e125c01e40a986da0dac32b926280c3136c3608025047a136c03081a901520bac06880330a660caa068c053008a396415d40a9893a111c25340619e6205f41ce84a705d6048c22391e2804b01841b880250366023e1cd806480c336c401281b301a21a5c129808f02fa03dc20a80a9227a17dc0c2845500ca12cc25a863d08220de4092910718320854203806103c61d1a054c02503661a5c129808f1b62203c05484111202101a07bc0250366023c7b1818508aa0da4169865705ce245c8be913d260e419c29e40d186d2023c0be802503660b9c06884b116ca205c1ec40d1830a0b84203808f05ce0b4c0be816b08aa034489e855105ea42140ef91b9244a1002068c02505c2101c169808f03661a5c12992050153178c7b183432571023e047836a812710540328e3d0821023e01281b30126023c5c9832f1a01024e01281b3030a115404981230152044407b913d01a20a441f940f79ec625149a940d1804a024c08c81b3024602a40888021055e023c2de90b906da0b9c109832f07e612ac21483f9042e0d32054d1b903aa04449dc4093804a024c2f780a9004206b423a84831e5d024e1b880250366024c23d8025030a06cc22a83df07d9024e5c98025036606c47b1818508aa0db419786570ece3ecc1604091859e043c87e408f86d600940d9808f262203da047c02500420242012c093004a17bc12788e50d820ebc21680d0804b028c049817d004a417c48b811506e2023c5448180811f0454049817d004a06bc0c2808b1182123c1c4808e822b0094049817d06de19640954025812605f4012836f0cb2129c79a8008804b009404980f7a27a05f41b686590c9a195c17384a7084e47a44e4874b141a0a542d282ce804b024c0be81fd05660dac04584450146009436040938146105430d8093049e07343604093830a1154049913d0bee03dc6b1892481ef07ac89e40938c3603dc2f1836d06b60dac0dd865705ce0dc408a8129012503de92480a303ce07ec12786c10146079c0fd80a90bde1a5c07b8023040609ca07bc18508aa05ac05181e7227a07ec044821101ee149c7028c38842306ac24d41fba27a10540f5cd5107e5079e0b581e702d60dc41ba41e78c5e109c288412b825606bc25392ad0011073612783af106d03460be812b035e0bc40688437030106162d581850b6a21ac89e8117059e043c7b083f2832744f4167810f0da506162da8ccd0d2e06148a685470d81061e1fd901c830b05f40c0832b0012022c32a83cf0bda0d4c10880530b0106060be84a8824f17bc238409388c2100a048c18d02fa06b42a38009254245ca03fc1b90033024c00c81b30302049c0c380911b6e01fa093c0930042101c0498019030a0d640934185812606140d9802100320abc19a80bb0326043c3078dd903d5064e6db802105f61ecc1e085ab05bd061635f82990309061e049811a830b024c0108407044e024c00c81b3030202461ac8193076202442004181812600841d087b3074e36dc0e6401981261afc00c822703f60e141b88021080e07dc3d982f70662079a00cc0930032008420381f706b20bdc17d839f04d60b4c31b81df013a119a093c2fb05ee06040c282d482370084203407f8f660f041e190af074d00660108093057a006408d81b3074201fc0c9411b81260af408d83590f660bec2d5845503021ea435283c081d33894793841d1e4100661d282c90042024c16680e91aea0eac00c80b1218603d200cc02101260b2c16680e9057a06cc6ba811b030e074400c843707160e7427e40e98236008404982cb059a061c0e882bd093e049c0d9801981d20dac00c920c81d303a41cfc2d505ed0b36210916f0f66) (ReplayFast.packedGroup 6 0x4bac6ea402f802a218c10f8335007a19dc09e804100420af422a802f03be0d5a020c1d105fa01e425d81e8807b115419d8021025100962d78015802600941a3833b002a16d401240158042005403f8025059e44f422a80130cda17f43568eaf013e102a012c015021e01fc89e82cf004a155400984250a4a063c1ff4025802a043c48182ce802b00942ef8014804b004c012869326390096009802500fe00f427f82430b7500f60128013021a16ea012c025007a06e40128433059e247c20a403d859e006401e8414804b16d422a82cf0a9e004c1a382d6802b17742dd40138042101c02080131b6e011c00a83590791005603e913d002600946db8015122e028422085f70d5a149c040c2f903be002203ec013004a36dc00a80fd0bc6245c0dd86ad0a4e42cc00440258676010417d81df03c211540128015082e01f430d81db0b56032a03ec047251e0f547e884ca808f01fc009403d8bf601f2012c03d004a01063d9840a807b004c03f803d011a011c89e8041002a186c01e8081028102362d5845f0029011e0208015007a004c2ef8229008e128c04684ad0a81023600a80e907b1011e07483c8808301dc205403d8082023200ac415004200f40238077002a004c0fb808f07460f8c04c833707c220f410e913c8133008420a803d011e28d41ee8013055e049479e84cb078a17941be843508a9023e00a8013066a00f40238077073d011e00a801300420d2c096403d802a06040094015882a16bc01e82cf0932005201ec5b508290056009841501760abc0dc8013082a16d422a8021002a0f740fb83d303c23f4427b8f70802b00f47e88014807b105400980bb01a9005620a85b5002a1152009c08f082a00f402383cb02362d9400991f70f520bec1ea83d108a9011e08d803d011e1ecc0238404807b00f417d811a811b306c22a404188aa078419d403d83be046c01e801323ee0f54947808c807b00f40478098802b0c94261401380ca023c00a809b013a046c89e80a30bee0bec052837706f60ed417b91f705b60b64156863b008217141db86cd00261c2c8cf8de70c6e06440bb86ac814b44b435740a3a27a0e9c05283771a5607e431186b302d6109c0bd409d811e011c035833a813744f40478373007a011c5b28a5f07a50266023806b07a500f61dd8bd516c9005600a80c908162f5400a80c9080a00843d983e4802b019404e8015018e00f489e4015813a0054150839906ee026c1e1403d8bee297a00ac08f01ee00841968021002a023c04e803d0782026400a833114be101204cc0150782005420280cd0bc20ef201ec01507c6026400a91cd0809005600a803c813b023c14d808f04c630e404e83bf03da0e6a04ec077030a0c02049c43f0bc2129c32a85d8811f0194010809307ba023c1e9804b057e0eea047c09300420f742da8455011e456a049c021080e47dc047c093011e2d9204cc95d0815024e047809300420f4c22c83dc8127012c0478bd50775023e2da808d864a115203ec4330c3d01de0638025047901d62678195030e0e2a036c34d0206082202ac187009b082420d90191e96142480940458afe01342d88044809b0154010869f0bde42243a140458afe08ac1558055067e03d433a80450caa195c03b806c808b01142bf822b05560ba48388675067e03d432c812700e901162bf833f01ea19d41b2808c803b01142114009809601fc010804b009a007415e82e70cae012c03e82b505da196401282710d3e0264004810726c206fa004c4a715ae002200ec093003a00940478099015a09ba04cc0e304dd024e15e804a811f012c2f7838680fb17bc87180a704e90136026804b03ee1052026c04b230e44f4025809d1b6e245a025c0a3008f01f4025822d257208e403e804b045a011c48392b90bc60d6c02680eb03e20894828404d80fa012c95c804705ce0db4012810103ea0132025c07d008e0094025404d85ce0db448385e306b60d741bf92d5021203c2025c2e706da241c2f1835b01f614ec025803306ba058c96a86770331011e049808f12d20094023807d0bc60d6c22a80990ede244c0ef804d0976438c18584788133024c072808e8127023c03e81a10459023e012807d06be178c1ad808f06d20bbc7da862f09220dac2f1813f241a425421f8912811f0da4177836b0c5e0264906844721c5021621e848880fb024c173836906e2023a023c11b00fa011c226913c80fb0bcc2da8084808f0bcc2da8221008e101c049822100fa19340544093812644f2042c40706b20bdc13583db0142021489e4185895e3d02065d13d059e064c065825f242906061a5801882f7149425441799c0644f20a0c3cd09460e02097cf2520460524095d0b91cf1048e016920d03a9045608a8e1d00e23bfa08ac20d083a3882030c0611eae01c47184061841a0182088c953064e40f4821820d208d042e8058e7906ce4052074c1bb248103560dc82ae818f04ac2ef803c815315640cc8d6f0215018620e8e32808b106465a841e807b1a5c06a812f007a0184063804502d602a206ac0d501d20f6c010835907c903a607480d50222205c1354111825603242d580cc81d316d409540d5825600942da8db701ed018601280610256048c0ef819d277616041f7814101aa05e47af803281ab04ac01280610246077c9de93bb0b0216d40a0819d07de))) (q (ReplayFast.packedGroup 6 0x1445240a5800a27fa051c68f0011027e3488008813b00144b740878d160022039c4f30011017e277800880b3149c638404f86a2002201dc005038900e600289dd11a100ce002838f065e0472008c0091ba20084008809f09e600cc03980390b720274085868b0b6e0a9c94091b101ae011201cc03325ee00240438fdd009e00e401f827d0066004404f84f300be16c4948840f15f6402c23b90250076099c04f8011034a0162039c0330482002404380730066004404f84f31ba2008434586870b6216dc2078063054e0bfc94091832362063493c4087847600ca039c00508ee3f74039832f1ffd01ce0278039007e09f402e809f0022017c0398233001a0162039c09f0022068c02cc1551e49013e04f801102ce0d0201cc22b006700242dc8009000a004404f84f30066081c04e824b0b6216dc01c85f9081e11a481380cf018a013a01cc009000a00cc103809d013e3dbc73c80390496004427a84f300c603ac03981c2809f402c16880a10bc60c1a019c03f046e00247b78011013e13cc02f8e7900b21a1c11885b10b6e3f741a092330dae1b6438386e50146405403180b707e24a0422980971dd2021c027871d08d600cc80e83b3078e12042178297195d028e6e88e0b0d8e02cc14e9027203a086c18d8317050234c479281a31ffd027e00485b10012027c04c85b90146029c8138469201616dc05280a0814f125430b40a59b361742051c0cf081d0286193832505b9027e80a9023083a04aa04ec15b002300240089023003e027480a841d020a39e480591030092091c77485b9046e09042e68fdd007e3dbc0799026813b007c04e80ed1cf1027600f80112046057c234900a80e700243548e790312374402f868b0b6e0fc4229809b00e63ba204dc46b0179004600480211ba201d480586870022017c2db85b115f6366c812809b09de0b9204dc2c708de11b42f0830f12510046010805f1116374403a8063220609041238ee9046e3dbc7ee8011007d017e01081471ba2026c0a5812f00be1b1c0858075842e3c3400486870aee05ba02fc009029604bc0a3807509de151402f8187095101d6002814b025e051c27c81c11386133c03a81951a12129a04dc0e7028e01ea04cc469271902460028f111a01023e00281c0811b14b40044079804201e2042c00516ca205c55b8321153d01fe19e800880f3002403c80af00323e040964079800a00745b2829f187100660028b65102e2aba002c009000a01fc00c80af0586135c03c8005003a30e400cc0090b6e002400e8019010a023463f83251ed247bc6444085810a007c25181b4810b002403f8005015e0b0c26b8084811b31fc3d489ae810b132c1928c7081033db471d81031edd01f61928eb6803300240108005003212dc51a8a2502a60c6200cc009000a0b0c00c84f8800b002416184d3000901e6251854080ef12140b489c4802b16dc004400580120b0c2798005002a04dc9154005801216c4161868f002a001427980c100c5005600482c309e606bc03d801480db16240f74051a022409c209901a802b002416180510d1e16c402b801500c61b1c0ca806d00e9015e57d8062802b002409b801480a3002426982c280971034031404182fa0dba01ece71200210740af8ffb08d23fe2017cac1107231da00fc5b1001100762dc8008802700242778333001213bc09b86b700420acc00985ed04ba45341f383c5089e007c2bf8a051e2209da009c00909de04dc35b802100261a4400e833d01f1007600486b7222203fa009c0090d6e13bc3258647222209a2004c021007a16ac004803d0b6a00bc0258143059e26e42fd8013003a1aba009c02f0bf6004c004804b06c60f0a009c013007a00bc70a802f080e0024025803d0b6a15ac89e804108a6045c20a85f705f60ab43d9862103960a8c1d340418012019401e802f0012012c2da8041077e0f0c1988362808300f42da83770b560242017c02f03e616d401ec03d00120102023cd1707110106025802f17aa102a017c00900c9009613f80df04150076004837700c9002603f8008802b0e740ca81af0712129c86f92ac801300bc0048021073e101a004c025002a004c03b8041003a17bc431804700a2015c00481df219e0c4c22a83d502f1015e89e85ef0026015c93f845512fa105202bd13d00ee077c0918473002617bc43183e90402095c9d684ff0526485a028c013002a01dc020801d0bde218c0238021080e09641aa84270d8e01441d9822f255e10ec0b0814f084a3a9c02b90b324fd015e89e845500f214340f1838280a3109c009801500ee010400e85ef10c6011c01084070d2e014402b8437084a01f43bc820306ad01f60ef80799026143202bc0130bde218c34b9111012a14cc1c4817f08b901462f783ea808f17bc2af9299062212ec871808523ad007600e8041002a157c94c90f90be603f403b82b7005e245c35686af084a0dc4223836900a2438a00ed13d00420104203802f004a105448b85f7014200743568425010100be6db802f0082178c89e85ef002a16ac23184548083008400a85ab08aa101c3d4833a805f00940178433066a00540098041008e0ffc2998ed3092e32bc89e40478026005419a80410cee022c023821f027a428c79a8388808f01041e280b080830cd42128251204900be00a85ab10c60cd4017805709fe) (q (ReplayFast.packedGroup 6 0x1400b802f007639f40aa80051c16006473a8487002a007430785bd00e6051c1828e25034a04e40f786fb22da07946bb802524c239dc03180d3085d009600c801d1ce242b410d82310c2e39840088491004a39da01dc0190192007400b800502ae08dc828872106460e34019c14110ad00be0178241005e005c73e8e7f047639840198155000900be0028017005e08c40aa8019019241443908323071a44ca017c005002e00bc0b08e7e805f00640178e7d04963984019831d0d5639c2019c017028e38940d2805b0502122c00c8305027245b41a08232805f005c0b38004805b0b9c11b8328805708dc856402780ee00b200bc03d002200ec2b58019019200841ca802f015600cc0448017004e00ac04581d32202013201ec0b901e900ee00a8019004200bc0198109015601646eb4033800a13e400c8021078a0e2404480aa805f006401082511c6e0f14055402980aa128200cc0150052007c00c801d03de00bc0198c7f09460042019c07d03dd00be0178064803300640028073003e00a401080f7081e3c3485c8062805b262c25189908053008400280df217200a407c8074805342e400f800500be037c01091d50095008e35480048037153c75b83d50b1a0ff41994013a0360284803400d824a3402004d0df1b3d001600f8005019e002407480db0d3e003400d8023002200a400980710b1e405a00dc005019e002406d800d003600541f880238022008c0b980711ce5008e80681031cf5003606482370202001a004c005003e007400683d50012183c1a4803300210026006800500120474092801b002a007c00e801102e600cc0118d9b087200b2019c01b0012003401d8173000a049400a801f006604ac800403b834e12140574033864a0212011c3d508da4a542f080450142411a006c005024a00340118011041a401c24a84931c4d008e0068011003e083403890b9002711a473a400da01a00140929001019e007c00a801b2502088c01f828900ba02dc00480f7028e11dc0a28f27223a068c0068ac10466129400840098036005401080090026008c78b900c8047001406a80c50022152c10680710926401c0248e748027008c002801b0012035404f864d024a005480080130089008e0b980108013008400a801b004642e400f81ad00120cca011c0b71e2e06b4942401b800a006c06d80228053083420d8e7a8037001400f8125217200f40338023011a006c504402381ee046408e401b800a049400a808d0c9a004c13d811900520db2009c0c502360dba002c005003e00440ad80131cf6040c20d900d2116405a009c17300e20834739908b1ce9001e194832305ce02ea002c01f081e00140038015004203fc78b8332800f001400f840f002a008406a80db013e1934003854b1a0200cc0208f170035001e00f840f000a036c003810f0446005401080a91a5e03ac073824b066607fc8fe4005803e103c00a80210046023c08780db015202fc00280eb01ce004c11183090495008e00a802301aa045c04681b11a02192c32384d50236129c07087cc8047008401181090085008e011812f003e103c02380e70075011e097807b0077019c0184023803e103c00a80210d2e011c07e8095015614cc01180fb0075008e22d80fd004611240ca836f0cb213541b090b900a9025608b808d1a02193407740478042023c087811701b6023409080ad0c9a0dba004c02102621032003c009000d00c6023803100e2083474140479d0a40e420e904080633a1c20d903a800f0ccc1208015046e001c12d80b30035001e1998249002208dc00e860f005a001c1069006805b183c2098173014241b2014c0d5241a034200dc067003640ec82084132069006e00d9039020a40ca00dc173041a40ba004c015250100160738031018a050c20483330036007c00a83f5003a03ac07185cd000a1a7c06a80d7019611c4299802904320e54004824a8053031407d8031005a006c1a78779012a011a002c0e70062031420483330036007c00a83f5004203ac071802d0052164c0a88005036e09b2002c02101ce005400e80e901f6173419983d50186023c027809f0c9a19246f8812301d200120a8c0e301d600b401480310286031420480e7003e0ccc00d801507ea0074074859301f617341ea81b1049e053e010801d003e0054074824d000b1144002414381ce0314018801525021024199411f803a0ccc008804f023e04ce01092a1003e04cc2e684971a02046c253411f8022013c00f811e82233e2420e8f84821b3fcc20e8fee821727340c18c20808b042c192810c801301140044005800a04420a0c00502e904fe1528008827b001487d4137800a075a021c043001104ce9778008825f0014761411f800a047a095c005026504a62c58008824f001444a40f9800a03e206dc0db00110496002832e80cf00140334123800a248a08ec00523c1046e002932a822f4bc4004410f800a2812086c00512a5042e00292ca821300148a04107a25e0022080c00502a103fe00291d081fb00147b140fb800a25a207bc005138503c64bc800881d33f2400440e5800a438206fc4f50011035e346800881ab1adc00440cd8d120022065c6850011032633a800880cb001403240c7800a2d92060c00516c102ee0028390816700141c740b1800a2e3a056c005072502a600281bc814f) (ReplayFast.packedGroup 6 0x108015003e001400180650012205c000400580120014001800706b22b7a003c339000900060008ab68007000400a8009000a0034001801d2172002c2d08007001e2b8c55d854f064a1f6c66e8aab0306253a007c007001a42e400585a1003a000c00a80050022003c058922303060272008c001000e002c00e8015002231540e38c2080230004003801d0a9e003c06387db0181003e01191c0800f001c0088001018e00540048583010a003a008c00b1e820012003c00d2172006c01180150006019452f8009137a47040038a72801700740028011095e004c00884af002a0024005807d024e441a009c009001600a444c40118002007400180150012160c063801118aa2aec91189a105660b748e040118002031c85c800d002a002400d800f90722ad2002c01f001e0004002800b002a007444584af145228bc75b8173123d003e00080050506002c257888a800b003403280050012007400f8011007202cc7f3800f002624e41508a608027001400480390049003e00280090072003c00680b31f4a004c7bd81c900223f9c13e90b91d0e168400f801704b238443889147041e008c82382c50061001600e801f002a0024032800513da006441c8a56800b007c004802d00560014013402d8002000c192819704aa01e2015c0010026003c00890b9002a0194001800d00560fc412a84c300f100ae7f68e911f563e0c150827d0392384438891471d6e083a014c817014d009e5308025804643f2002c16d06f20292000c00d003e026485c8005001a007c04c80008047002401185fb003a2b22011c359004217ec00e8a3c8033005400e8a5a8007035c0014017819a000a009c23f0005003605180028003014c01090b9001a00041f483e7209a004c34983c5089e0592009c05300420034000800301ae15ec05e400d800605740ca91da8003000c06b800109a200341e282b9094d003600190b901ae0004006842708ca35242d0850b041a17fa006c0030002057400685e70026066c238400d8006007c85c80d701d204dc000815d07aa004c0c1809b08e21784307800d022e093c097814e801b0034018836b00cd004e0478091022d004612280028003000c00782450001003e11a80028003007400190b901ae13440ae802104d21f348268165047e03340ca84a703121e7c0a580e903160d540078011022e0034680803108ee004c00c8001083601c409f906d1f0e418413f919111b9000606c80311d4e348c00b802300c208340cf8001016a3a5a011ce2d1cda3ab40d18264803304541584017802e083471f82611ccd005e73682611c85004e0098345002e39ac7278e411d5203cc7104017868a0434088841d04c23c0a009c01f031207bc1868285022a01840b8870b0dd2004c735813b1c81004e0a487448023000c06681650042035c074818b04de176c11e400f80061f3482690b902ba007c08f8133027a03dc30992b90516384c013400b809e000a004c07f0005001e0c6894a800b000c0518332800700740058003000a001c4c380210f52285a003c005002a000c6024005800a002426b81c680070084002800301be0064094812d0032000c00f800501be003c11b8023000e005c191905101e200cc0088012802f001406f8732802700640018129003e001406f80ed002a004c11b803f00da0142008c00301aa0a62007c0030012035400783250532005400f860f064e39fc0818010801f006407a8009000a000c00a84d7001e21bc00b85fb004a00a40018019000a037c00f860f006610fc0498ce323da2a52014c00501be00847869010804b0b9c0774017803e07ba007c003003e002c00a8021001e296c75b8a60801f114c06a8021001e042c12a893c801f0c0c66e8c7e801700240018015003e041c307800b064a16fc00c812901aa3764808818307e1002e00180d50032007c083860f0012005409483271bb2060c1f89011034e3012004c0090006035400c801f02520054083860f05ba37640c183f12022002c62a836317ed002e1488bf08013000c00c81291872007c00c8129018e001406f80c900d62f544ce89590106441a003c1130031000e00f8019060a001400b814700e600740038015004a004420d80dd000611a41f88f2108a600a480d80090c1e406400585bd08fa069403782670dae09e437c87070c2e04d4248800f085e404a014c005002e001c00a8073004a000c05b928108d2004420d8021005209440158035006e0fdc0a68d5d1dca0564253402b802e001c00c8005002a0094001846900520944008847f00e60fc4229841b1e420374081801d028e0c14037874f0dae3d2c3838725202610c42de8f69064d00a6008847f000a106c79080dd00e6051c80c81a50016099c1438fbc801702dc9408011083601a40028021006a00dc1fb814d1aba3b940ac80288007004406e8103003201a400581470192018c78f840f0bf20a7457d847720220b9c8078141034a42b47fc822b051a000c0404025800a055400b4007800a005c039802504a2437c57d83c5005e123c0158e7500ae39dc00a83f108a6193c0e786ed02aa001400c801500e60fc422980870192001c04d822b0462386471d80971cc100ae0128017000a00640648157005600b4072402b800a005c0ab802b003100be1478004804b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37409 : (runProg 6 (evenMask 217) (s37409,get4 s37409 0) p37409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h74 h79 h80 h84 h85 h94 h100 h104 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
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
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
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
  have good : Claims4 f s37409 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4439,(R Z7737 u28 28),(R u1 Z3 1)⟩,⟨Z909,Z5350,Z909,Z909⟩,⟨(R Z1787 u43 43),(R (R Z5717 u43 43) u107 107),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u63 Z2840 63),Z6652,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4724,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5434 u43 43) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R (R Z5805 u43 43) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6848,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z424 65),Z4984,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u74 Z1328 74),(R Z5521 u100 100),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R Z2294 u100 100),Z6016,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3428,Z7018,Z3428,Z3428⟩⟩,⟨⟨(R Z646 u79 79),(R Z5255 u100 100),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u63 Z1568 63),Z5627,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2611,(R Z6410 u28 28),Z2611,Z2611⟩,⟨Z4042,(R Z7541 u104 104),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4539,(R Z7756 u28 28),(R u65 Z25 65)⟩,⟨Z958,Z5370,Z958,Z958⟩,⟨Z1831,Z5740,Z1831,Z1831⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z6726 u104 104),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z289,Z4830,Z289,Z289⟩,⟨Z1197,(R (R Z5455 u43 43) u107 107),Z1197,Z1197⟩,⟨Z2044,Z5828,Z2044,Z2044⟩,⟨(R u126 Z3204 126),(R Z6869 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u74 Z483 74),(R (R Z5027 u43 43) u107 107),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1387,Z5549,Z1387,Z1387⟩,⟨(R Z2346 u110 110),(R Z6082 u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3505,(R Z7250 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),Z5274,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R Z5656 u100 100),Z1637,Z1637⟩,⟨Z2658,(R Z6468 u85 85),Z2658,Z2658⟩,⟨Z4115,(R Z7596 u28 28),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4603 u43 43) u107 107),(R Z7787 u104 104),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5390,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1908,Z5764,Z1908,Z1908⟩,⟨(R u121 Z2949 121),(R Z6801 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4859 u43 43) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1221 84),(R (R Z5474 u43 43) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2136,Z5855,Z2136,Z2136⟩,⟨(R Z3315 u127 127),Z6950,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z543 u107 107),Z5208,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1431 84),Z5575,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z6232,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3641,(R (R Z7333 u28 28) u85 85),Z3641,Z3641⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z5293,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R u65 Z1689 65),(R (R (R Z5674 u43 43) u100 100) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,Z6530,Z2735,Z2735⟩,⟨(R Z4267 u100 100),(R (R Z7648 u28 28) u85 85),(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4659,Z7819,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,Z5409,Z1088,Z1088⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5784,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6829 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4890,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1268 121),Z5495,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2257,Z5980,Z2257,Z2257⟩,⟨Z3359,(R Z6992 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u74 Z587 74),Z5232,(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5605,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2547 121),Z6352,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3729,(R Z7503 u85 85),Z3729,Z3729⟩⟩,⟨⟨Z882,(R Z5315 u100 100),Z882,Z882⟩,⟨Z1734,(R Z5695 u100 100),Z1734,Z1734⟩,⟨(R u126 Z2806 126),(R Z6584 u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z4371,(R Z7694 u28 28),Z4371,Z4371⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4462,(R Z7742 u28 28),(R u1 Z10 1)⟩,⟨Z932,(R Z5355 u100 100),Z932,Z932⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5722 u43 43) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2855,(R Z6674 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4777,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),Z5439,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R (R Z5811 u43 43) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z3106 116),Z6855,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4995 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,(R Z5529 u100 100),Z1358,Z1358⟩,⟨Z2310,Z6028,Z2310,Z2310⟩,⟨Z3445,Z7179,Z3445,Z3445⟩⟩,⟨⟨Z652,Z5260,Z652,Z652⟩,⟨Z1584,Z5634,Z1584,Z1584⟩,⟨Z2632,Z6422,Z2632,Z2632⟩,⟨Z4067,(R Z7557 u104 104),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4556 u43 43) u107 107),(R Z7763 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z999 84),Z5376,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1879,Z5745,Z1879,Z1879⟩,⟨(R u116 Z2909 116),Z6757,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z293,(R Z4838 u100 100),Z293,Z293⟩,⟨(R Z1204 u20 20),Z5460,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2053,Z5833,Z2053,Z2053⟩,⟨(R u63 Z3230 63),(R Z6877 u104 104),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u74 Z487 74),Z5047,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨Z1391,(R (R Z5554 u43 43) u107 107),Z1391,Z1391⟩,⟨(R Z2423 u43 43),Z6172,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3521,(R Z7254 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u80 Z795 80),(R (R Z5279 u43 43) u107 107),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u80 Z1642 80),(R Z5660 u100 100),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 Z2694 116),(R Z6484 u85 85),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R (R Z4218 u43 43) u107 107),(R Z7607 u104 104),(R (R Z4218 u43 43) u107 107),(R (R Z4218 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4611 u43 43) u107 107),Z7795,(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5394,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1919,Z5769,Z1919,Z1919⟩,⟨(R u121 Z2955 121),Z6810,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4868 u43 43) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1225 84),(R (R Z5478 u43 43) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z5863,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3321,Z6967,Z3321,Z3321⟩⟩,⟨⟨Z555,Z5215,Z555,Z555⟩,⟨(R u84 Z1435 84),Z5581,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u80 Z2499 80),(R Z6248 u85 85),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3647,(R Z7354 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),Z5298,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R (R (R Z5678 u43 43) u100 100) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6542 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4300,(R Z7654 u85 85),Z4300,Z4300⟩⟩⟩,⟨⟨⟨Z141,Z4668,(R Z7826 u104 104),Z141⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5415,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1960,(R (R Z5791 u43 43) u107 107),Z1960,Z1960⟩,⟨(R u57 Z3020 57),Z6833,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4932,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),Z5501,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2261,(R Z5990 u28 28),Z2261,Z2261⟩,⟨Z3376,(R (R Z6996 u28 28) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u80 Z591 80),Z5239,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5610,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2556,Z6368,Z2556,Z2556⟩,⟨Z3821,Z7513,Z3821,Z3821⟩⟩,⟨⟨(R u84 Z891 84),Z5319,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1755,(R Z5700 u100 100),Z1755,Z1755⟩,⟨(R u126 Z2813 126),Z6602,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4391,Z7705,Z4391,Z4391⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4480 u43 43) u100 100) u107 107),(R Z7747 u28 28),(R u1 Z17 1)⟩,⟨(R Z941 u20 20),(R Z5359 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1817 u107 107),Z5729,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2873 u127 127),Z6708,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z267,Z4800,Z267,Z267⟩,⟨(R u71 Z1163 71),(R (R (R Z5445 u43 43) u100 100) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),Z5818,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3120,Z6859,Z3120,Z3120⟩⟩,⟨⟨(R u74 Z473 74),Z5010,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1372,Z5536,Z1372,Z1372⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6052,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3488,(R Z7205 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z5265,(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1603 u79 79) u127 127),Z5641,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u116 Z2640 116),(R Z6432 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z4083,(R Z7578 u28 28),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4584,Z7770,(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5380,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1895,(R (R Z5754 u43 43) u107 107),Z1895,Z1895⟩,⟨(R Z2928 u104 104),Z6772,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z297,(R Z4843 u100 100),Z297,Z297⟩,⟨(R Z1208 u20 20),Z5465,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 Z2089 57),Z5843,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z6905 u85 85),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u74 Z491 74),Z5054,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u84 Z1422 84),Z5560,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6192,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3547,(R Z7267 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5283 u43 43) u107 107),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1654 u94 94),(R Z5665 u100 100),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6500,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z4239,(R Z7623 u104 104),Z4239,Z4239⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4623,Z7800,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1044,Z5399,Z1044,Z1044⟩,⟨Z1923,Z5774,Z1923,Z1923⟩,⟨(R u121 Z2959 121),Z6814,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4873 u43 43) u107 107),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1232,Z5483,Z1232,Z1232⟩,⟨(R u74 Z2171 74),Z5954,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3325,(R Z6976 u85 85),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z577 80),Z5220,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u84 Z1440 84),(R Z5588 u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u57 Z2512 57),Z6264,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,(R Z7358 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z830 1),Z5303,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1704 65),(R Z5685 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2751,(R (R Z6552 u28 28) u104 104),Z2751,Z2751⟩,⟨Z4308,(R Z7660 u85 85),Z4308,Z4308⟩⟩⟩,⟨⟨⟨Z163,Z4688,(R Z7836 u104 104),Z163⟩,⟨(R (R Z1124 u85 85) u94 94),Z5423,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z5796 u43 43) u107 107),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z3033 57),(R Z6839 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4947,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1282,Z5511,Z1282,Z1282⟩,⟨Z2281,Z6000,Z2281,Z2281⟩,⟨Z3384,Z7001,Z3384,Z3384⟩⟩,⟨⟨Z620,Z5245,Z620,Z620⟩,⟨Z1553,(R (R Z5617 u43 43) u107 107),Z1553,Z1553⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6380,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3866,(R Z7527 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z899,Z5325,Z899,Z899⟩,⟨(R Z1759 u100 100),(R (R Z5708 u43 43) u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2821,Z6616,Z2821,Z2821⟩,⟨Z4408,Z7714,Z4408,Z4408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4523,(R Z7751 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z945 84),Z5366,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1823,Z5734,Z1823,Z1823⟩,⟨(R Z2877 u127 127),(R Z6721 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z285,Z4810,Z285,Z285⟩,⟨(R u71 Z1175 71),(R Z5449 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2024 u104 104),Z5823,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3195 126),(R Z6864 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u74 Z479 74),Z5019,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1379,Z5544,Z1379,Z1379⟩,⟨Z2339,(R Z6064 u28 28),Z2339,Z2339⟩,⟨Z3498,(R (R Z7228 u28 28) u85 85),Z3498,Z3498⟩⟩,⟨⟨(R u74 Z683 74),Z5270,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5650,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2646 116),(R Z6452 u85 85),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z4099,(R Z7591 u28 28),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4594 u43 43) u107 107),(R Z7777 u104 104),(R u1 Z38 1)⟩,⟨(R u84 Z1007 84),(R (R Z5385 u43 43) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1900,(R (R Z5758 u43 43) u107 107),Z1900,Z1900⟩,⟨(R u57 Z2945 57),Z6795,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z311 7),Z4852,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u84 Z1213 84),Z5469,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2117 121),Z5848,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3303 126),(R Z6920 u85 85),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z518 u43 43),Z5203,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1427,Z5566,Z1427,Z1427⟩,⟨Z2459,Z6212,Z2459,Z2459⟩,⟨Z3611,(R Z7286 u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u80 Z803 80),Z5288,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u1 Z1672 1),(R Z5669 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6512,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z4248,(R Z7639 u85 85),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4639,(R Z7809 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z5404,Z1076,Z1076⟩,⟨Z1931,Z5779,Z1931,Z1931⟩,⟨(R u121 Z2963 121),(R Z6822 u85 85),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4879,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1244 57),Z5488,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2253,Z5968,Z2253,Z2253⟩,⟨Z3352,(R Z6982 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z582,Z5225,Z582,Z582⟩,⟨Z1459,Z5598,Z1459,Z1459⟩,⟨(R u121 Z2538 121),(R Z6276 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3691,(R Z7388 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z851 65),Z5308,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,(R Z5690 u100 100),Z1723,Z1723⟩,⟨(R Z2770 u85 85),(R Z6568 u28 28),(R Z2770 u85 85),(R Z2770 u85 85)⟩,⟨Z4343,(R Z7682 u85 85),Z4343,Z4343⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4711,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1129,Z5428,Z1129,Z1129⟩,⟨(R u7 Z1981 7),(R (R Z5800 u43 43) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z6843 u28 28) u104 104),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4964,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z5516,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R (R Z2290 u100 100) u107 107),Z6008,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3422,Z7008,Z3422,Z3422⟩⟩,⟨⟨Z631,(R Z5250 u100 100),Z631,Z631⟩,⟨(R u63 Z1560 63),(R (R Z5621 u43 43) u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u116 Z2590 116),Z6400,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3982,(R Z7534 u104 104),Z3982,Z3982⟩⟩,⟨⟨(R u84 Z904 84),(R Z5340 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1763,Z5712,Z1763,Z1763⟩,⟨Z2828,(R Z6634 u104 104),Z2828,Z2828⟩,⟨Z4416,(R Z7733 u28 28),Z4416,Z4416⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4443,(R Z7738 u28 28),(R u1 Z5 1)⟩,⟨Z910,(R Z5352 u100 100),Z910,Z910⟩,⟨Z1788,(R (R Z5718 u43 43) u107 107),Z1788,Z1788⟩,⟨Z2848,(R Z6656 u104 104),Z2848,Z2848⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4739 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z5435,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R (R Z5807 u43 43) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z6849,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z427 65),Z4985,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1336 u94 94),(R (R (R Z5523 u43 43) u100 100) u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2295,Z6018,Z2295,Z2295⟩,⟨Z3430,(R Z7027 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R Z647 u79 79),(R Z5256 u100 100),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1574,Z5628,Z1574,Z1574⟩,⟨Z2613,(R Z6412 u28 28),Z2613,Z2613⟩,⟨Z4055,Z7542,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4543,(R (R Z7759 u28 28) u104 104),(R u65 Z26 65)⟩,⟨Z969,Z5371,Z969,Z969⟩,⟨Z1833,Z5741,Z1833,Z1833⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6727,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z290,Z4832,Z290,Z290⟩,⟨Z1198,Z5456,Z1198,Z1198⟩,⟨Z2047,Z5829,Z2047,Z2047⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z6870,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u74 Z484 74),Z5032,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1388,(R (R Z5551 u43 43) u107 107),Z1388,Z1388⟩,⟨Z2347,(R Z6084 u104 104),Z2347,Z2347⟩,⟨Z3506,(R Z7251 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z722 7),Z5275,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1638 80),(R Z5657 u100 100),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2659,(R Z6472 u85 85),Z2659,Z2659⟩,⟨Z4116,Z7597,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4604 u43 43) u107 107),(R Z7790 u104 104),(R u65 Z62 65)⟩,⟨(R u84 Z1013 84),Z5391,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1909,Z5765,Z1909,Z1909⟩,⟨(R u121 Z2951 121),Z6802,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4860,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R (R Z5475 u43 43) u107 107),Z1222,Z1222⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5857,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3318,Z6955,Z3318,Z3318⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),Z5209,(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨Z1432,Z5577,Z1432,Z1432⟩,⟨Z2486,Z6240,Z2486,Z2486⟩,⟨Z3642,(R Z7337 u85 85),Z3642,Z3642⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z5294,(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R u65 Z1692 65),(R (R (R Z5675 u43 43) u100 100) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2738,Z6532,Z2738,Z2738⟩,⟨Z4271,(R (R Z7649 u28 28) u85 85),Z4271,Z4271⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4660,Z7820,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5410,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5786,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6830,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4892,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1270 121),Z5496,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2258,(R Z5984 u85 85),Z2258,Z2258⟩,⟨Z3372,(R Z6993 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u74 Z588 74),Z5233,(R u74 Z588 74),(R u74 Z588 74)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5606,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2548 121),(R Z6356 u85 85),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3753,(R Z7508 u85 85),Z3753,Z3753⟩⟩,⟨⟨Z884,Z5316,Z884,Z884⟩,⟨Z1743,(R Z5696 u100 100),Z1743,Z1743⟩,⟨(R u126 Z2807 126),Z6588,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z4379,(R Z7696 u28 28),Z4379,Z4379⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4472 u100 100),(R (R Z7743 u28 28) u104 104),(R u1 Z13 1)⟩,⟨Z935,(R Z5356 u100 100),Z935,Z935⟩,⟨(R Z1814 u100 100),(R (R Z5723 u43 43) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2863,(R Z6680 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4790 u43 43) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z5440,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R (R Z5812 u43 43) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z3114 116),Z6856,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u74 Z469 74),(R Z5000 u100 100),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1359,(R Z5530 u100 100),Z1359,Z1359⟩,⟨Z2313,Z6040,Z2313,Z2313⟩,⟨Z3446,Z7185,Z3446,Z3446⟩⟩,⟨⟨(R (R (R (R Z673 u10 10) u16 16) u30 30) u142 142),Z5261,(R (R (R (R Z673 u10 10) u16 16) u30 30) u142 142),(R (R (R (R Z673 u10 10) u16 16) u30 30) u142 142)⟩,⟨Z1590,Z5636,Z1590,Z1590⟩,⟨Z2633,Z6424,Z2633,Z2633⟩,⟨Z4071,(R Z7567 u85 85),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4559,(R Z7765 u28 28),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5377,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1888,Z5748,Z1888,Z1888⟩,⟨(R u116 Z2911 116),(R Z6759 u104 104),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z294,(R Z4839 u100 100),Z294,Z294⟩,⟨(R Z1205 u20 20),Z5461,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2054,Z5838,Z2054,Z2054⟩,⟨(R u63 Z3231 63),Z6878,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u74 Z488 74),Z5048,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1392,(R (R Z5556 u43 43) u107 107),Z1392,Z1392⟩,⟨Z2429,Z6180,Z2429,Z2429⟩,⟨Z3524,(R Z7256 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z796 80),(R (R Z5280 u43 43) u107 107),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u80 Z1649 80),(R Z5661 u100 100),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6492 u85 85),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨(R (R Z4220 u43 43) u107 107),Z7608,(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4614 u43 43) u107 107),Z7797,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z1017 84),Z5395,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1920,Z5770,Z1920,Z1920⟩,⟨(R u121 Z2956 121),Z6811,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4869 u43 43) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1226 84),(R (R Z5479 u43 43) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),Z5864,(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3322,(R (R Z6972 u28 28) u85 85),Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u74 Z573 74) 80),Z5216,(R u80 (R u74 Z573 74) 80),(R u80 (R u74 Z573 74) 80)⟩,⟨(R u84 Z1437 84),Z5582,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6252,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3649,(R Z7355 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z817 1),Z5299,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R Z5680 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6544 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4303,(R (R Z7655 u85 85) u104 104),Z4303,Z4303⟩⟩⟩,⟨⟨⟨Z156,Z4679,Z7827,Z156⟩,⟨Z1118,(R Z5419 u100 100),Z1118,Z1118⟩,⟨Z1969,(R (R Z5792 u43 43) u107 107),Z1969,Z1969⟩,⟨(R u57 Z3022 57),(R Z6834 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4933,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1277 121),Z5504,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2262,(R Z5992 u28 28),Z2262,Z2262⟩,⟨Z3378,(R Z6997 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z599,Z5241,Z599,Z599⟩,⟨(R (R Z1497 u85 85) u94 94),Z5611,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2560,Z6370,Z2560,Z2560⟩,⟨Z3823,Z7518,Z3823,Z3823⟩⟩,⟨⟨(R u84 Z892 84),Z5320,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1756,(R Z5702 u100 100),Z1756,Z1756⟩,⟨(R u126 Z2815 126),Z6604,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4392,(R Z7707 u104 104),Z4392,Z4392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4486 u100 100),(R Z7748 u28 28),(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R Z5361 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1819,Z5730,Z1819,Z1819⟩,⟨Z2874,Z6717,Z2874,Z2874⟩⟩,⟨⟨Z268,Z4805,Z268,Z268⟩,⟨(R u71 Z1165 71),(R Z5446 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),Z5819,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6860,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u74 Z476 74),(R (R Z5012 u43 43) u107 107),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1373,Z5539,Z1373,Z1373⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6056 u85 85),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3489,(R Z7217 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46) u142 142),Z5266,(R (R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46) u142 142),(R (R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5643,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u116 Z2642 116),Z6440,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨(R (R Z4088 u43 43) u107 107),(R Z7588 u28 28),(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4590 u43 43) u107 107),(R Z7771 u104 104),(R u65 Z34 65)⟩,⟨(R u84 Z1004 84),(R (R Z5382 u43 43) u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1897,(R (R Z5755 u43 43) u107 107),Z1897,Z1897⟩,⟨(R u57 Z2939 57),(R Z6774 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z298,(R Z4844 u100 100),Z298,Z298⟩,⟨(R u84 Z1209 84),Z5466,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2100 57),Z5844,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z6906,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u74 Z492 74),Z5197,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1424,Z5561,Z1424,Z1424⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),(R Z6196 u28 28),(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,⟨Z3550,(R Z7273 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u80 Z800 80),Z5285,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1659,(R Z5666 u100 100),Z1659,Z1659⟩,⟨(R u116 Z2703 116),Z6502,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z4240,Z7627,Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4624,Z7802,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1046,Z5400,Z1046,Z1046⟩,⟨Z1924,Z5775,Z1924,Z1924⟩,⟨(R u121 Z2960 121),Z6817,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z334,(R (R Z4874 u43 43) u107 107),Z334,Z334⟩,⟨Z1235,Z5484,Z1235,Z1235⟩,⟨(R u74 Z2177 74),Z5956,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3326,(R Z6978 u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z578 80),Z5222,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1443,(R (R (R Z5589 u43 43) u100 100) u107 107),Z1443,Z1443⟩,⟨(R u57 Z2515 57),Z6268,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3668,(R Z7359 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z840 65),Z5304,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,(R Z5687 u100 100),Z1706,Z1706⟩,⟨Z2766,(R Z6554 u28 28),Z2766,Z2766⟩,⟨Z4316,(R Z7663 u85 85),Z4316,Z4316⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4693,(R Z7843 u104 104),(R Z164 u20 20)⟩,⟨(R (R Z1126 u85 85) u94 94),Z5425,(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R Z1975 u110 110),(R (R Z5797 u43 43) u107 107),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3046 121),(R Z6840 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4950,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1288,(R (R Z5512 u43 43) u107 107),Z1288,Z1288⟩,⟨Z2284,Z6002,Z2284,Z2284⟩,⟨Z3385,Z7003,Z3385,Z3385⟩⟩,⟨⟨Z621,(R Z5247 u100 100),Z621,Z621⟩,⟨Z1554,(R (R Z5618 u43 43) u107 107),Z1554,Z1554⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6382 u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3868,(R Z7528 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u84 Z901 84),Z5327,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1760 u100 100),Z5709,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2825,Z6620,Z2825,Z2825⟩,⟨Z4411,(R Z7723 u104 104),Z4411,Z4411⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4527,(R Z7753 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z948 84),Z5367,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1825,Z5736,Z1825,Z1825⟩,⟨Z2878,Z6723,Z2878,Z2878⟩⟩,⟨⟨Z286,Z4811,Z286,Z286⟩,⟨(R Z1177 u85 85),(R Z5451 u100 100),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2031,Z5824,Z2031,Z2031⟩,⟨(R u126 Z3197 126),Z6865,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u74 Z480 74),(R (R Z5022 u43 43) u107 107),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨Z1381,Z5545,Z1381,Z1381⟩,⟨(R Z2342 u110 110),Z6068,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3500,(R Z7232 u85 85),Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u74 Z689 74) 80),Z5271,(R u80 (R u74 Z689 74) 80),(R u80 (R u74 Z689 74) 80)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5653 u100 100),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2647 116),(R (R Z6456 u28 28) u85 85),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z4107,(R (R Z7592 u28 28) u104 104),Z4107,Z4107⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4595 u43 43) u107 107),Z7778,(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5386 u43 43) u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1902,(R (R Z5759 u43 43) u107 107),Z1902,Z1902⟩,⟨(R u57 Z2946 57),(R Z6796 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4853,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1217,Z5470,Z1217,Z1217⟩,⟨(R u121 Z2119 121),Z5850,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3304 126),Z6921,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z519 u43 43),Z5204,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1428 84),Z5569,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6216 u104 104),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3613,(R Z7308 u85 85),Z3613,Z3613⟩⟩,⟨⟨(R u80 Z804 80),Z5289,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u1 Z1674 1),(R Z5670 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6514 u104 104),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z4256,(R (R Z7644 u28 28) u85 85),Z4256,Z4256⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4640,(R Z7811 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,Z5405,Z1077,Z1077⟩,⟨Z1937,Z5780,Z1937,Z1937⟩,⟨(R u121 Z2964 121),(R (R Z6824 u85 85) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4881,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),Z5491,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2254,Z5974,Z2254,Z2254⟩,⟨Z3353,Z6983,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u74 Z583 74) 80),Z5227,(R u80 (R u74 Z583 74) 80),(R u80 (R u74 Z583 74) 80)⟩,⟨Z1461,(R (R Z5599 u43 43) u107 107),Z1461,Z1461⟩,⟨(R u121 Z2541 121),Z6284,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3694,(R Z7489 u85 85),Z3694,Z3694⟩⟩,⟨⟨(R u65 Z853 65),Z5310,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,(R Z5691 u100 100),Z1724,Z1724⟩,⟨(R Z2771 u85 85),Z6572,(R Z2771 u85 85),(R Z2771 u85 85)⟩,⟨Z4344,(R Z7689 u28 28),Z4344,Z4344⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4715,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1132 7),Z5429,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),(R (R Z5802 u43 43) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,(R Z6844 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4977,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),Z5517,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2291 u107 107),(R Z6010 u104 104),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3424,Z7009,Z3424,Z3424⟩⟩,⟨⟨Z632,(R Z5251 u100 100),Z632,Z632⟩,⟨(R u63 Z1562 63),(R (R Z5622 u43 43) u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u116 Z2598 116),(R Z6404 u85 85),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3988,Z7535,Z3988,Z3988⟩⟩,⟨⟨(R u84 Z905 84),Z5342,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1764 u100 100),Z5713,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u63 Z2830 63),(R Z6636 u104 104),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4427,(R Z7734 u28 28),Z4427,Z4427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4446,(R Z7740 u28 28),(R u1 Z6 1)⟩,⟨Z915,(R Z5353 u100 100),Z915,Z915⟩,⟨(R Z1790 u43 43),(R (R Z5719 u43 43) u107 107),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2852,Z6664,Z2852,Z2852⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4772 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z5437,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R (R Z5808 u43 43) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z3102 116),(R Z6851 u104 104),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4987,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,(R Z5524 u100 100),Z1341,Z1341⟩,⟨Z2306,Z6020,Z2306,Z2306⟩,⟨Z3441,Z7033,Z3441,Z3441⟩⟩,⟨⟨(R Z649 u79 79),Z5258,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1580,Z5629,Z1580,Z1580⟩,⟨Z2629,Z6416,Z2629,Z2629⟩,⟨Z4058,(R Z7547 u104 104),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4547,(R (R Z7760 u28 28) u104 104),(R u65 Z27 65)⟩,⟨(R u84 Z997 84),(R (R Z5373 u43 43) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1836,Z5743,Z1836,Z1836⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z6754 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z291,Z4835,Z291,Z291⟩,⟨Z1202,Z5457,Z1202,Z1202⟩,⟨Z2048,Z5830,Z2048,Z2048⟩,⟨(R u63 Z3228 63),(R Z6874 u104 104),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u74 Z485 74),Z5038,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1389,(R (R Z5552 u43 43) u107 107),Z1389,Z1389⟩,⟨Z2401,Z6092,Z2401,Z2401⟩,⟨Z3517,(R (R Z7252 u28 28) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5277 u43 43) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1640 80),(R Z5658 u100 100),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2665,(R (R Z6476 u85 85) u104 104),Z2665,Z2665⟩,⟨(R Z4206 u100 100),Z7601,(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4608 u43 43) u107 107),Z7791,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5392,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1911,Z5766,Z1911,Z1911⟩,⟨(R u121 Z2953 121),(R Z6806 u85 85),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4862,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1223,(R (R Z5476 u43 43) u107 107),Z1223,Z1223⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z5858,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3319,(R Z6959 u85 85),Z3319,Z3319⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R (R Z5213 u43 43) u107 107),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1433,Z5578,Z1433,Z1433⟩,⟨(R u80 Z2487 80),Z6244,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3644,(R (R Z7338 u85 85) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),Z5295,(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R u65 Z1694 65),(R (R (R Z5676 u43 43) u100 100) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6536 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4291,(R (R Z7651 u28 28) u85 85),Z4291,Z4291⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4663,(R Z7823 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5412,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1956,(R (R Z5789 u43 43) u107 107),Z1956,Z1956⟩,⟨Z3018,Z6831,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),Z4921,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),Z5497,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2259,Z5986,Z2259,Z2259⟩,⟨Z3373,(R Z6994 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z589 80),Z5237,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5608 u43 43) u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2550 121),Z6358,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3756,(R Z7509 u85 85),Z3756,Z3756⟩⟩,⟨⟨(R Z885 u20 20),Z5317,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1744,(R Z5698 u100 100),Z1744,Z1744⟩,⟨(R u126 Z2809 126),Z6592,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z4387 u43 43) u107 107),Z7697,(R (R Z4387 u43 43) u107 107),(R (R Z4387 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4478 u43 43) u100 100) u107 107),(R Z7744 u28 28),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R Z5357 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5726,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2864,(R Z6688 u104 104),Z2864,Z2864⟩⟩,⟨⟨Z247,Z4797,Z247,Z247⟩,⟨(R u7 Z1149 7),Z5441,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R (R Z5814 u43 43) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z3115 116),Z6857,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u74 Z470 74),Z5006,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5532,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6048,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3447,(R Z7203 u85 85),Z3447,Z3447⟩⟩,⟨⟨(R (R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46) u142 142),Z5262,(R (R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46) u142 142),(R (R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1600 u79 79),Z5639,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R (R Z2634 u52 52) u179 179),Z6428,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,⟨(R Z4075 u100 100),(R (R Z7568 u28 28) u85 85),(R Z4075 u100 100),(R Z4075 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4567,(R Z7767 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z1001 84),Z5378,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1893,Z5750,Z1893,Z1893⟩,⟨(R u116 Z2917 116),Z6760,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z295,(R (R (R Z4840 u43 43) u100 100) u107 107),Z295,Z295⟩,⟨Z1206,Z5462,Z1206,Z1206⟩,⟨Z2055,Z5839,Z2055,Z2055⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z6880,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u74 Z489 74),Z5049,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1393,(R (R Z5557 u43 43) u107 107),Z1393,Z1393⟩,⟨(R (R Z2449 u79 79) u107 107),Z6184,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3545,Z7262,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z797 80),(R (R Z5281 u43 43) u107 107),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u80 Z1651 80),(R (R (R Z5663 u43 43) u100 100) u107 107),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 Z2697 116),(R Z6494 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z4227,(R Z7613 u104 104),Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4615 u43 43) u107 107),(R Z7798 u104 104),(R u65 Z67 65)⟩,⟨Z1032,Z5397,Z1032,Z1032⟩,⟨Z1921,Z5771,Z1921,Z1921⟩,⟨(R u121 Z2957 121),Z6812,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4871 u43 43) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1227 84),Z5481,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2164,Z5866,Z2164,Z2164⟩,⟨Z3323,(R Z6973 u85 85),Z3323,Z3323⟩⟩,⟨⟨(R u74 Z574 74),Z5218,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u84 Z1438 84),Z5584,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2507,(R Z6256 u28 28),Z2507,Z2507⟩,⟨Z3651,(R Z7356 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),Z5300,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),(R Z5681 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2746,(R Z6548 u28 28),Z2746,Z2746⟩,⟨Z4306,(R Z7656 u85 85),Z4306,Z4306⟩⟩⟩,⟨⟨⟨Z159,Z4683,Z7829,Z159⟩,⟨Z1121,Z5421,Z1121,Z1121⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z5793 u43 43) u107 107),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6835,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z387,Z4935,Z387,Z387⟩,⟨(R u121 Z1279 121),Z5506,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2264 u43 43),Z5996,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3380,(R Z6998 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z609,Z5243,Z609,Z609⟩,⟨(R (R Z1498 u85 85) u94 94),Z5613,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2570,Z6374,Z2570,Z2570⟩,⟨Z3825,(R Z7523 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u84 Z894 84),Z5321,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1757,(R Z5703 u100 100),Z1757,Z1757⟩,⟨(R u126 Z2816 126),(R Z6612 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4402,Z7708,Z4402,Z4402⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4519 u43 43) u107 107),(R (R Z7749 u28 28) u104 104),(R u65 Z19 65)⟩,⟨Z943,Z5363,Z943,Z943⟩,⟨Z1820,Z5732,Z1820,Z1820⟩,⟨(R Z2875 u127 127),(R Z6719 u85 85),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z269,Z4807,Z269,Z269⟩,⟨(R u71 Z1172 71),(R Z5447 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),Z5820,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6862,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u74 Z477 74),Z5015,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨Z1374,Z5540,Z1374,Z1374⟩,⟨Z2334,Z6058,Z2334,Z2334⟩,⟨Z3491,(R Z7222 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u74 Z679 74) 80),(R (R Z5268 u43 43) u107 107),(R u80 (R u74 Z679 74) 80),(R u80 (R u74 Z679 74) 80)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5645,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u116 Z2644 116),Z6446,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z4091,(R Z7589 u28 28),Z4091,Z4091⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4591 u43 43) u107 107),Z7772,Z35⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5383 u43 43) u107 107),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1898,(R (R Z5756 u43 43) u107 107),Z1898,Z1898⟩,⟨(R u57 Z2940 57),Z6775,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4846 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,Z5467,Z1210,Z1210⟩,⟨(R u57 Z2102 57),Z5845,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3301 126),(R Z6907 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z514,Z5200,Z514,Z514⟩,⟨(R u84 Z1425 84),Z5562,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),Z6204,(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,⟨Z3551,Z7274,Z3551,Z3551⟩⟩,⟨⟨(R u80 Z801 80),Z5286,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u1 Z1663 1),(R Z5667 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6506,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z4243,(R (R Z7633 u28 28) u85 85),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4627,Z7804,(R u65 Z71 65)⟩,⟨Z1047,Z5401,Z1047,Z1047⟩,⟨Z1925,Z5776,Z1925,Z1925⟩,⟨(R u121 Z2961 121),(R Z6818 u85 85),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4877,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),Z5485,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u110 110),Z5962,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3328,(R Z6979 u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u80 Z579 80),(R Z5223 u100 100),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1447,(R Z5592 u100 100),Z1447,Z1447⟩,⟨(R u57 Z2518 57),Z6270,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3670,Z7367,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z845 65),Z5305,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5688 u100 100),Z1712,Z1712⟩,⟨(R Z2767 u85 85),(R Z6556 u28 28),(R Z2767 u85 85),(R Z2767 u85 85)⟩,⟨(R (R Z4336 u43 43) u107 107),(R (R Z7668 u85 85) u104 104),(R (R Z4336 u43 43) u107 107),(R (R Z4336 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4695,(R Z7845 u104 104),(R Z166 u20 20)⟩,⟨(R (R Z1127 u85 85) u94 94),Z5426,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z5798 u43 43) u107 107),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 Z3048 121),(R Z6841 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4956,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5513,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2287,Z6004,Z2287,Z2287⟩,⟨Z3388,(R Z7004 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z623,(R Z5248 u100 100),Z623,Z623⟩,⟨Z1556,(R (R Z5619 u43 43) u107 107),Z1556,Z1556⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z6384 u104 104),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨(R (R Z3939 u43 43) u107 107),(R Z7530 u28 28),(R (R Z3939 u43 43) u107 107),(R (R Z3939 u43 43) u107 107)⟩⟩,⟨⟨(R u84 Z902 84),Z5332,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1761 u100 100),Z5710,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2826,Z6628,Z2826,Z2826⟩,⟨Z4413,Z7727,Z4413,Z4413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4528,(R (R Z7754 u28 28) u104 104),(R u65 Z23 65)⟩,⟨(R u84 Z950 84),Z5368,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1827,Z5738,Z1827,Z1827⟩,⟨Z2888,Z6724,Z2888,Z2888⟩⟩,⟨⟨Z287,Z4813,Z287,Z287⟩,⟨Z1182,(R Z5452 u100 100),Z1182,Z1182⟩,⟨Z2041,Z5825,Z2041,Z2041⟩,⟨(R u126 Z3200 126),Z6866,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u74 Z481 74),(R (R Z5023 u43 43) u107 107),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨Z1384,Z5546,Z1384,Z1384⟩,⟨(R Z2344 u110 110),Z6076,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3501,(R Z7248 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),Z5272,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R Z5654 u43 43) u100 100) u107 107),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2649 116),(R Z6460 u85 85),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z4111,(R Z7593 u28 28),Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4596 u43 43) u107 107),Z7781,(R u1 Z41 1)⟩,⟨(R u84 Z1010 84),(R (R Z5387 u43 43) u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1903,Z5762,Z1903,Z1903⟩,⟨(R u57 Z2947 57),Z6798,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4856,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1219 84),Z5471,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2126 121),Z5853,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3305 126),(R Z6922 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z522,Z5205,Z522,Z522⟩,⟨(R u84 Z1429 84),Z5570,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z6220,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3633,Z7309,Z3633,Z3633⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),Z5290,(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R u1 Z1677 1),(R (R (R Z5672 u43 43) u100 100) u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2719,(R Z6516 u104 104),Z2719,Z2719⟩,⟨Z4260,(R (R Z7645 u28 28) u85 85),Z4260,Z4260⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4644,Z7814,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z5406,Z1079,Z1079⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5781,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6825 u85 85),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4885,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),Z5492,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2255,Z5976,Z2255,Z2255⟩,⟨Z3355,(R Z6987 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u74 Z584 74) 80),Z5230,(R u80 (R u74 Z584 74) 80),(R u80 (R u74 Z584 74) 80)⟩,⟨Z1464,Z5602,Z1464,Z1464⟩,⟨(R u121 Z2542 121),Z6292,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3696,(R Z7491 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R Z859 u85 85),Z5313,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1726,(R Z5693 u100 100),Z1726,Z1726⟩,⟨(R u126 Z2800 126),Z6576,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z4359,(R (R Z7692 u28 28) u104 104),Z4359,Z4359⟩⟩⟩,⟨⟨⟨Z194,Z4716,Z194,Z194⟩,⟨(R u7 Z1135 7),(R Z5431 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R (R Z5803 u43 43) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z6845 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4980,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u74 Z1317 74),Z5518,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z6012 u104 104),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3425,Z7012,Z3425,Z3425⟩⟩,⟨⟨Z635,(R Z5252 u100 100),Z635,Z635⟩,⟨Z1564,(R (R Z5623 u43 43) u107 107),Z1564,Z1564⟩,⟨(R u116 Z2599 116),Z6406,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨(R (R Z4014 u43 43) u107 107),Z7538,(R (R Z4014 u43 43) u107 107),(R (R Z4014 u43 43) u107 107)⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5343 u43 43) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1765,Z5714,Z1765,Z1765⟩,⟨(R u63 Z2836 63),Z6638,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R (R Z4434 u43 43) u107 107),(R Z7735 u28 28),(R (R Z4434 u43 43) u107 107),(R (R Z4434 u43 43) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4459,(R Z7741 u28 28),(R u1 Z7 1)⟩,⟨Z917,(R (R (R Z5354 u43 43) u100 100) u107 107),Z917,Z917⟩,⟨(R Z1791 u43 43),(R (R Z5721 u43 43) u107 107),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2854,Z6672,Z2854,Z2854⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4775 u43 43) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),Z5438,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R (R Z5809 u43 43) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z3105 116),Z6852,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4993 u43 43) u100 100) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,(R Z5527 u100 100),Z1352,Z1352⟩,⟨Z2308,Z6026,Z2308,Z2308⟩,⟨Z3443,(R Z7178 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z5259 u43 43) u107 107),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1581,Z5630,Z1581,Z1581⟩,⟨Z2630,Z6418,Z2630,Z2630⟩,⟨Z4059,Z7548,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4548,(R (R Z7762 u28 28) u104 104),(R u65 Z28 65)⟩,⟨(R u84 Z998 84),Z5375,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1871,Z5744,Z1871,Z1871⟩,⟨(R u116 Z2905 116),Z6756,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z292,Z4836,Z292,Z292⟩,⟨(R Z1203 u20 20),Z5458,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2052,Z5832,Z2052,Z2052⟩,⟨(R u63 Z3229 63),(R Z6875 u104 104),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u74 Z486 74),Z5045,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1390,(R (R Z5553 u43 43) u107 107),Z1390,Z1390⟩,⟨(R u63 Z2404 63),Z6100,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3519,(R Z7253 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5278 u43 43) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1641,(R Z5659 u100 100),Z1641,Z1641⟩,⟨(R u116 Z2693 116),(R Z6480 u85 85),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z4211,Z7605,Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4610 u43 43) u107 107),Z7793,(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5393,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1914,Z5768,Z1914,Z1914⟩,⟨(R u121 Z2954 121),(R Z6808 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4866,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1224,(R (R Z5477 u43 43) u107 107),Z1224,Z1224⟩,⟨(R (R (R Z2160 u10 10) u58 58) u170 170),Z5860,(R (R (R Z2160 u10 10) u58 58) u170 170),(R (R (R Z2160 u10 10) u58 58) u170 170)⟩,⟨Z3320,(R Z6961 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z546,Z5214,Z546,Z546⟩,⟨(R u84 Z1434 84),Z5579,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u80 Z2490 80),(R Z6246 u85 85),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3645,(R Z7353 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z811,Z5296,Z811,Z811⟩,⟨(R u65 Z1695 65),(R (R (R Z5677 u43 43) u100 100) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6538 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4299,(R Z7652 u85 85),Z4299,Z4299⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4667,(R Z7824 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5413,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1957,(R (R Z5790 u43 43) u107 107),Z1957,Z1957⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6832,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4926,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1274 121),Z5499,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2260,Z5988,Z2260,Z2260⟩,⟨Z3375,(R Z6995 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z590 80),(R (R Z5238 u43 43) u107 107),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1485,Z5609,Z1485,Z1485⟩,⟨(R u121 Z2551 121),(R Z6364 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3818,(R Z7512 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5318 u43 43) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1746,(R Z5699 u100 100),Z1746,Z1746⟩,⟨(R u126 Z2812 126),Z6600,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z4388 u43 43) u107 107),Z7701,(R (R Z4388 u43 43) u107 107),(R (R Z4388 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4479 u43 43) u100 100) u107 107),(R Z7745 u28 28),(R u1 Z16 1)⟩,⟨(R Z940 u20 20),(R Z5358 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5728,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2872 u127 127),Z6700,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z265,Z4799,Z265,Z265⟩,⟨(R u71 Z1161 71),(R Z5444 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),Z5817,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z3117 116),(R Z6858 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u74 Z472 74),Z5008,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1368,Z5534,Z1368,Z1368⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6050,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3449,Z7204,Z3449,Z3449⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5263,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5640,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z6430 u104 104),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,⟨Z4079,(R Z7572 u85 85),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4568,Z7769,(R u65 Z32 65)⟩,⟨(R u84 Z1002 84),Z5379,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1894,(R (R Z5753 u43 43) u107 107),Z1894,Z1894⟩,⟨(R u116 Z2922 116),(R Z6769 u28 28),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z296,(R Z4842 u100 100),Z296,Z296⟩,⟨(R Z1207 u20 20),(R (R Z5464 u43 43) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2083,Z5841,Z2083,Z2083⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z6903,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u74 Z490 74),Z5052,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1421,Z5559,Z1421,Z1421⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z6188 u85 85),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3546,Z7265,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z5282 u43 43) u107 107),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u80 Z1652 80),(R Z5664 u100 100),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6496 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z4236,Z7614,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4616 u43 43) u107 107),Z7799,(R u65 Z68 65)⟩,⟨Z1038,Z5398,Z1038,Z1038⟩,⟨Z1922,Z5772,Z1922,Z1922⟩,⟨(R u121 Z2958 121),(R Z6813 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4872 u43 43) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1228,Z5482,Z1228,Z1228⟩,⟨(R u74 Z2166 74),Z5869,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3324,(R Z6975 u85 85),Z3324,Z3324⟩⟩,⟨⟨(R u74 Z576 74),Z5219,(R u74 Z576 74),(R u74 Z576 74)⟩,⟨Z1439,(R Z5587 u100 100),Z1439,Z1439⟩,⟨(R u57 Z2509 57),Z6260,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,(R (R Z7357 u28 28) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z828 1),Z5301,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1703 65),(R Z5684 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2748,(R (R Z6550 u28 28) u104 104),Z2748,Z2748⟩,⟨Z4307,(R Z7659 u85 85),Z4307,Z4307⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4686,(R Z7834 u104 104),(R Z162 u20 20)⟩,⟨(R (R Z1123 u85 85) u94 94),(R (R Z5422 u43 43) u107 107),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5794 u43 43) u107 107),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6838,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4946,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5509 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2280,Z5998,Z2280,Z2280⟩,⟨Z3382,(R Z7000 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z615,Z5244,Z615,Z615⟩,⟨(R Z1499 u85 85),Z5615,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6376,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3854,(R (R Z7526 u28 28) u104 104),Z3854,Z3854⟩⟩,⟨⟨Z897,Z5324,Z897,Z897⟩,⟨Z1758,(R Z5705 u100 100),Z1758,Z1758⟩,⟨(R u126 Z2818 126),Z6614,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4407,(R Z7713 u104 104),Z4407,Z4407⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4520 u43 43) u107 107),(R Z7750 u28 28),(R u65 Z20 65)⟩,⟨(R u84 Z944 84),(R (R Z5364 u43 43) u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1822,Z5733,Z1822,Z1822⟩,⟨(R Z2876 u127 127),Z6720,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z270,Z4808,Z270,Z270⟩,⟨(R u71 Z1174 71),(R Z5448 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),Z5821,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6863,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u74 Z478 74),Z5017,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1378,(R (R Z5542 u43 43) u107 107),Z1378,Z1378⟩,⟨Z2336,Z6060,Z2336,Z2336⟩,⟨Z3495,(R Z7227 u85 85),Z3495,Z3495⟩⟩,⟨⟨(R u80 Z680 80),Z5269,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1606,Z5648,Z1606,Z1606⟩,⟨(R u116 Z2645 116),Z6448,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z4095,(R Z7590 u28 28),Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4592 u43 43) u107 107),Z7775,(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5384 u43 43) u107 107),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1899,(R (R Z5757 u43 43) u107 107),Z1899,Z1899⟩,⟨(R u57 Z2941 57),(R Z6794 u85 85),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4849,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1212,Z5468,Z1212,Z1212⟩,⟨(R u121 Z2115 121),Z5847,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3302 126),Z6918,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z515 u43 43),Z5202,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1426,Z5563,Z1426,Z1426⟩,⟨Z2454,Z6208,Z2454,Z2454⟩,⟨Z3609,(R Z7283 u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u80 Z802 80),Z5287,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u1 Z1666 1),(R Z5668 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6508,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z4246,(R Z7634 u85 85),Z4246,Z4246⟩⟩⟩,⟨⟨⟨Z88,Z4633,(R Z7808 u104 104),Z88⟩,⟨Z1049,Z5403,Z1049,Z1049⟩,⟨Z1928,Z5777,Z1928,Z1928⟩,⟨(R u121 Z2962 121),(R Z6821 u85 85),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4878,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),Z5486,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z5964,Z2242,Z2242⟩,⟨Z3351,(R Z6981 u85 85),Z3351,Z3351⟩⟩,⟨⟨Z581,Z5224,Z581,Z581⟩,⟨Z1458,(R Z5596 u100 100),Z1458,Z1458⟩,⟨(R u121 Z2535 121),Z6272,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3689,(R Z7378 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z847 65),Z5307,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1718,(R Z5689 u100 100),Z1718,Z1718⟩,⟨(R Z2769 u85 85),(R Z6560 u28 28),(R Z2769 u85 85),(R Z2769 u85 85)⟩,⟨Z4339,(R (R Z7678 u85 85) u104 104),Z4339,Z4339⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4709,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1128 u94 94),Z5427,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1977,(R (R Z5799 u43 43) u107 107),Z1977,Z1977⟩,⟨(R u121 Z3059 121),(R Z6842 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4958,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),Z5515,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6006,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3390,Z7005,Z3390,Z3390⟩⟩,⟨⟨Z625,(R (R (R Z5249 u43 43) u100 100) u107 107),Z625,Z625⟩,⟨(R u63 Z1557 63),(R (R Z5620 u43 43) u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u116 Z2589 116),Z6392,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3967,Z7531,Z3967,Z3967⟩⟩,⟨⟨(R u84 Z903 84),Z5338,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1762 u100 100),Z5711,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2827 63),Z6632,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4415,Z7729,Z4415,Z4415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4531,(R Z7755 u28 28),(R u65 Z24 65)⟩,⟨(R u84 Z952 84),Z5369,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1829,Z5739,Z1829,Z1829⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z6725,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z288,(R (R Z4829 u43 43) u107 107),Z288,Z288⟩,⟨Z1196,Z5454,Z1196,Z1196⟩,⟨Z2042,Z5826,Z2042,Z2042⟩,⟨(R u126 Z3201 126),Z6868,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u74 Z482 74),(R (R Z5025 u43 43) u107 107),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1385,Z5548,Z1385,Z1385⟩,⟨(R Z2345 u110 110),Z6080,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3503,(R Z7249 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),Z5273,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5655 u100 100),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2655,(R Z6464 u85 85),Z2655,Z2655⟩,⟨Z4114,(R Z7594 u28 28),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4599 u43 43) u107 107),Z7783,(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5388 u43 43) u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1905,Z5763,Z1905,Z1905⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6799,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z318 71),Z4857,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1220 84),(R (R Z5473 u43 43) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2128 121),Z5854,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),(R Z6949 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z5206,(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1430,Z5574,Z1430,Z1430⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z6224,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3635,(R Z7322 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z5292,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R u1 Z1678 1),(R (R (R Z5673 u43 43) u100 100) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2731,Z6524,Z2731,Z2731⟩,⟨Z4263,(R (R (R Z7647 u28 28) u85 85) u104 104),Z4263,Z4263⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4651,(R Z7818 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,Z5408,Z1082,Z1082⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5783,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6828 u85 85),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4886,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1265 121),Z5494,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2256,Z5978,Z2256,Z2256⟩,⟨Z3357,Z6988,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u74 Z585 74) 80),Z5231,(R u80 (R u74 Z585 74) 80),(R u80 (R u74 Z585 74) 80)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5604,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2544 121),Z6350,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3725,(R (R Z7502 u28 28) u85 85),Z3725,Z3725⟩⟩,⟨⟨Z864,Z5314,Z864,Z864⟩,⟨Z1729,(R Z5694 u100 100),Z1729,Z1729⟩,⟨(R u126 Z2803 126),Z6580,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z4364,(R Z7693 u28 28),Z4364,Z4364⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4723,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),Z5433,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),(R (R Z5804 u43 43) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z6847 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4983,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u74 Z1322 74),Z5519,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R Z2293 u100 100) u107 107),Z6014,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3427,(R Z7017 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z644,(R Z5253 u100 100),Z644,Z644⟩,⟨(R u63 Z1566 63),Z5625,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u116 Z2602 116),Z6408,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨(R (R Z4016 u43 43) u107 107),Z7539,(R (R Z4016 u43 43) u107 107),(R (R Z4016 u43 43) u107 107)⟩⟩,⟨⟨Z908,Z5349,Z908,Z908⟩,⟨Z1768,Z5715,Z1768,Z1768⟩,⟨(R u63 Z2839 63),Z6644,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R (R Z4435 u43 43) u107 107),(R (R Z7736 u28 28) u104 104),(R (R Z4435 u43 43) u107 107),(R (R Z4435 u43 43) u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37409 ok37409)
