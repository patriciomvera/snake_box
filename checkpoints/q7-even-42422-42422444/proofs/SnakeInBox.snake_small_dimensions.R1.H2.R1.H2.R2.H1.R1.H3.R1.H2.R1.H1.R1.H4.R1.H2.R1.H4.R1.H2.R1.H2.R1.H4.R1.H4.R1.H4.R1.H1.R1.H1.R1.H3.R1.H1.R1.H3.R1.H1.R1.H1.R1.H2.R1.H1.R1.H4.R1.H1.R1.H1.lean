import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s36416 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107044871) (lf 57349) (lf 57349)) (node (lf 4228128799) (lf 105565196386356) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 1130514566271811592) (lf 15235375299) (lf 15235375299)) (node (lf 62129454243941) (lf 828743704692031500) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 614411) (lf 1117018059967332363) (lf 614411) (lf 614411)) (node (lf 8338730055520019054755) (lf 131953878499386) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886871693) (lf 1130514567211335702) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859763) (lf 101165002719252) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 1026904285038542872) (lf 12013756563) (lf 12013756563)) (node (lf 26391299309604) (lf 8486511182484352008250) (lf 26391299309604) (lf 26391299309604)) (node (lf 16577667223) (lf 1130514568285077542) (lf 16577667223) (lf 16577667223)) (node (lf 3318163) (lf 7969849213937586257956) (lf 3318163) (lf 3318163))) (node (node (lf 119307817394327) (lf 1035913683316555804) (lf 119307817394327) (lf 119307817394327)) (node (lf 1098979476296204436) (lf 1026937270387376212) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6376087631) (lf 1130522266879852612) (lf 6376087631) (lf 6376087631)) (node (lf 3178841) (lf 1071975465952804952) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597573) (lf 105562176831552) (lf 1597573) (lf 1597573)) (node (lf 14966579351) (lf 8043645206227906461748) (lf 14966579351) (lf 14966579351)) (node (lf 14295867589) (lf 1103475376589717516) (lf 14295867589) (lf 14295867589)) (node (lf 15906676909) (lf 828750301761896460) (lf 15906676909) (lf 15906676909))) (node (node (lf 918820095555379332) (lf 94568200896536) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15369347237) (lf 131955086458956) (lf 15369347237) (lf 15369347237)) (node (lf 1827023) (lf 137999044624410) (lf 1827023) (lf 1827023)) (node (lf 66528373178456) (lf 82468070096918) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 86321931657363) (lf 9150359765465805717532) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 8486457142587358347328) (lf 3154468903) (lf 3154468903)) (node (lf 16711885013) (lf 1130514568553513002) (lf 16711885013) (lf 16711885013)) (node (lf 3260687) (lf 972878685991010346) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 102266124582956) (lf 50031738724379) (lf 50031738724379)) (node (lf 34088820293674) (lf 9150612001129799385178) (lf 34088820293674) (lf 34088820293674)) (node (lf 6510280736) (lf 134703731245130) (lf 6510280736) (lf 6510280736)) (lf 864774695634010123))) (node (node (node (lf 4630683653) (lf 981901276059746388) (lf 4630683653) (lf 4630683653)) (node (lf 106113677910173) (lf 954862084163272756) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613961) (lf 1130488178797658132) (lf 1613961) (lf 1613961)) (node (lf 1080995317645164718) (lf 909828289194442764) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695889) (lf 105563317338136) (lf 1695889) (lf 1695889)) (node (lf 1035923583015338118) (lf 126458870415456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1974497) (lf 1103489671583268896) (lf 1974497) (lf 1974497)) (node (lf 2056413) (lf 7453250302382673575962) (lf 2056413) (lf 2056413))) (node (node (lf 6641530511650192507012) (lf 10469851164) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695672337) (lf 8855473088855513284672) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232909840411) (lf 134704670638128) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 130849266253872) (lf 3244321) (lf 3244321))) (node (node (lf 837756402579759250) (lf 8043645201829859950636) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362592287) (lf 9150666047623862812768) (lf 4362592287) (lf 4362592287)) (node (lf 15369789635) (lf 5534689829625983565832) (lf 15369789635) (lf 15369789635)) (lf 981879282806915079))) (node (node (node (lf 1122439) (lf 1117012563415990362) (lf 1122439) (lf 1122439)) (node (lf 8265006124671490523280) (lf 8855464075059188760628) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 120410416455883) (lf 1130514567077117972) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 7010456383720266088468) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 8043735262827291246616) (lf 10805715085) (lf 10805715085)) (node (lf 90067113590792198824411146) (lf 8265006138411358617658) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 1103489671851704356) (lf 1744981) (lf 1744981)) (node (lf 17249018097) (lf 87967910117408) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143619768341) (lf 9150503880653881835548) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824099) (lf 9150611993433217990732) (lf 12550824099) (lf 12550824099)) (node (lf 9224362949183415074970) (lf 138003608961118) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260721) (lf 7969876249829001691198) (lf 3260721) (lf 3260721))) (node (node (lf 121506840682651) (lf 981879283881033772) (lf 121506840682651) (lf 121506840682651)) (node (lf 141300197744825) (lf 1103469878763061256) (lf 141300197744825) (lf 141300197744825)) (node (lf 1099008066820014244) (lf 7969741112153366380552) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 12885426187)))) (node (node (node (node (lf 548869) (lf 16643981323) (lf 548869) (lf 548869)) (node (lf 6375596059) (lf 123157382692916) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150531) (lf 134699302060040) (lf 55530505150531) (lf 55530505150531)) (node (lf 1621357445551800420) (lf 7453151215494289850380) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 80999653353768227677749252) (lf 131950455947370) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 29140078338053) (lf 119859653066816) (lf 29140078338053) (lf 29140078338053)) (node (lf 14832738445) (lf 1130534358420930582) (lf 14832738445) (lf 14832738445)) (node (lf 2007269) (lf 8781532965983954173972) (lf 2007269) (lf 2007269))) (node (node (lf 29138736029715) (lf 9150620972045170425880) (lf 29138736029715) (lf 29138736029715)) (node (lf 130303739125901) (lf 9150611983537613340730) (lf 130303739125901) (lf 130303739125901)) (node (lf 135254427451542) (lf 134701315325990) (lf 135254427451542) (lf 135254427451542)) (node (lf 3227913) (lf 855785095410728998) (lf 3227913) (lf 3227913))) (node (node (lf 119307817394325) (lf 1116978477548781596) (lf 119307817394325) (lf 119307817394325)) (node (lf 16711622837) (lf 8855473099850629562452) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195727) (lf 138001863475268) (lf 123710025195727) (lf 123710025195727)) (lf 3342687))) (node (node (node (lf 1335443) (lf 1080969471201902603) (lf 1335443) (lf 1335443)) (node (lf 35736342749213) (lf 9150449850652492824628) (lf 35736342749213) (lf 35736342749213)) (node (lf 14295801989) (lf 134702523580428) (lf 14295801989) (lf 14295801989)) (node (lf 62129856929895) (lf 738667311682322444) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 139275) (lf 8264916047727113371672) (lf 139275) (lf 139275)) (node (lf 99517413499013) (lf 125358553464916) (lf 99517413499013) (lf 99517413499013)) (node (lf 16040845519) (lf 1130525562596212762) (lf 16040845519) (lf 16040845519)) (node (lf 141303956299993) (lf 101165136936982) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 117108525670547) (lf 7822230220953321111580) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 8412697187890150195264) (lf 7449468967) (lf 7449468967)) (node (lf 15101272217) (lf 138000118644778) (lf 15101272217) (lf 15101272217)) (node (lf 3195157) (lf 855777392386883626) (lf 3195157) (lf 3195157))) (node (node (lf 85232590831888008332066826) (lf 119858310889516) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276715) (lf 1080983764853407834) (lf 105015911276715) (lf 105015911276715)) (node (lf 17248821471) (lf 138003205652568) (lf 17248821471) (lf 17248821471)) (lf 1035911486239457304))) (node (node (node (lf 11074084997) (lf 1026937269984591883) (lf 11074084997) (lf 11074084997)) (node (lf 106113677893785) (lf 8412697181293080428596) (lf 106113677893785) (lf 106113677893785)) (node (lf 1663051) (lf 1103473178103300116) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 855760899712466956) (lf 1974385) (lf 1974385))) (node (node (lf 1433759) (lf 123155503644696) (lf 1433759) (lf 1433759)) (node (lf 12416491657) (lf 126459138850916) (lf 12416491657) (lf 12416491657)) (node (lf 1080987069697327248) (lf 1103503965234642976) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 2007277) (lf 7969732118148251156512) (lf 2007277) (lf 2007277))) (node (node (lf 7822230220957683957892) (lf 7527109337371195686940) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91882494649641645491191824) (lf 8486457149184428113996) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 51683154018330) (lf 16845176880) (lf 51683154018330) (lf 51683154018330)) (node (lf 3211559) (lf 909831590682116158) (lf 3211559) (lf 3211559))) (node (node (lf 981886983952621714) (lf 8265060173910305767468) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 864796144299262110) (lf 1117018059967381604) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1035953273856082082) (lf 5903633718300100444168) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 864790088797028363))) (node (node (node (lf 9739988966106397196292) (lf 1035951068658057312) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2886000675) (lf 9150620987438333214772) (lf 2886000675) (lf 2886000675)) (node (lf 113263389532354) (lf 1103512760522489876) (lf 113263389532354) (lf 113263389532354)) (node (lf 2056437) (lf 720657311219318804) (lf 2056437) (lf 2056437))) (node (node (lf 1319057) (lf 8855392002071987912728) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 9150449853951027707962) (lf 102815948431523) (lf 102815948431523)) (node (lf 46734747664404) (lf 134701181108260) (lf 46734747664404) (lf 46734747664404)) (node (lf 17248952513) (lf 1071944679627227168) (lf 17248952513) (lf 17248952513))) (node (node (lf 48930482233367) (lf 9150539909450900865052) (lf 48930482233367) (lf 48930482233367)) (node (lf 29140480991253) (lf 9150666036628746534988) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832853197) (lf 1103489673596534846) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 1071961172301365310) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 8855446056262632734764) (lf 88521223348365) (lf 88521223348365)) (node (lf 140750441922720) (lf 1103473177297993736) (lf 140750441922720) (lf 140750441922720)) (node (lf 65427989127239) (lf 972878683709308936) (lf 65427989127239) (lf 65427989127239)) (lf 14228185172)))) (node (node (node (node (lf 548875) (lf 1080966172666970123) (lf 548875) (lf 548875)) (node (lf 10805829787) (lf 131953475846196) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021381) (lf 1130485979237498892) (lf 55531042021381) (lf 55531042021381)) (node (lf 60480320979018) (lf 8781316788803793485836) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 95117487743109) (lf 1117024658043895920) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611185315) (lf 12885770304) (lf 11611185315) (lf 11611185315)) (node (lf 1695823) (lf 1130494776270176282) (lf 1695823) (lf 1695823)) (node (lf 991351) (lf 828750302432985110) (lf 991351) (lf 991351))) (node (node (lf 46731190542357) (lf 6641602571436743295004) (lf 46731190542357) (lf 46731190542357)) (node (lf 129753983303820) (lf 1116994970223198266) (lf 129753983303820) (lf 129753983303820)) (node (lf 66526963769429) (lf 134701583302698) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 7969849215037097885734) (lf 3178765) (lf 3178765))) (node (node (lf 119309428072601) (lf 7822230229749414133804) (lf 119309428072601) (lf 119309428072601)) (node (lf 136902151184537) (lf 9150666041026793046100) (lf 136902151184537) (lf 136902151184537)) (node (lf 14967070927) (lf 134704670638150) (lf 14967070927) (lf 14967070927)) (lf 3285391))) (node (node (node (lf 1089541) (lf 981896874993221643) (lf 1089541) (lf 1089541)) (node (lf 53328528777233) (lf 8486421107193269551156) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377182341) (lf 134699570216972) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584211023) (lf 8191120057635816423436) (lf 7584211023) (lf 7584211023))) (node (node (lf 647185) (lf 98966247473176) (lf 647185) (lf 647185)) (node (lf 8412526040113556504708) (lf 136353669906516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1974479) (lf 1130493677161185312) (lf 1974479) (lf 1974479)) (node (lf 1153058410315284664) (lf 999881586957139990) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117108525703317) (lf 9150395794262824747036) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 9150566950839874437184) (lf 16040452267) (lf 16040452267)) (node (lf 15101272277) (lf 16845832240) (lf 15101272277) (lf 15101272277)) (node (lf 3293463) (lf 8781559999676346351658) (lf 3293463) (lf 3293463))) (node (node (lf 120407194837147) (lf 11543593004) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126004372998078634) (lf 1026943867457142880) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272225) (lf 1130534363252768862) (lf 15101272225) (lf 15101272225)) (lf 810733703893778460))) (node (node (node (lf 13221601413) (lf 1117009263874179079) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454621) (lf 9150566944242804670516) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829174300739) (lf 137998641790996) (lf 58829174300739) (lf 58829174300739)) (node (lf 7584202800) (lf 1071933684510670860) (lf 7584202800) (lf 7584202800))) (node (node (lf 1187857) (lf 131951596797976) (lf 1187857) (lf 1187857)) (node (lf 12349390984) (lf 15435907174) (lf 12349390984) (lf 12349390984)) (node (lf 14698586323) (lf 1130534359092019232) (lf 14698586323) (lf 14698586323)) (node (lf 7986864223) (lf 855785095008075808) (lf 7986864223) (lf 7986864223))) (node (node (lf 10256524826167014998022) (lf 837755299711893532) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3959857203) (lf 9150566957436944203852) (lf 3959857203) (lf 3959857203)) (node (lf 121510733439179) (lf 138001461477438) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326247) (lf 1071961177267748926) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 8412670155297269645356) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935485086) (lf 9150666050922397696102) (lf 105565935485086) (lf 105565935485086)) (node (lf 57181383442468) (lf 7969669054559328321544) (lf 57181383442468) (lf 57181383442468)) (lf 1026919677798285323))) (node (node (node (lf 1188963496839159814) (lf 1117015861950873696) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11476967587) (lf 105565599039546) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 1130493676490096662) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 738671709728833556) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 981868288764755992) (lf 1812127763) (lf 1812127763)) (node (lf 102266259734699) (lf 8486457139288823463994) (lf 102266259734699) (lf 102266259734699)) (node (lf 9003002018649834406084) (lf 1130496976098770982) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3187075) (lf 972867685371478052) (lf 3187075) (lf 3187075))) (node (node (lf 48929945329673) (lf 8412724189696705167388) (lf 48929945329673) (lf 48929945329673)) (node (lf 3557064724) (lf 8855419056655101018196) (lf 3557064724) (lf 3557064724)) (node (lf 15101304989) (lf 1130514569895690302) (lf 15101304989) (lf 15101304989)) (node (lf 3227975) (lf 909834881834991684) (lf 3227975) (lf 3227975))) (node (node (lf 720662262378037388) (lf 9150611975841031946284) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033730115) (lf 137997836484616) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 8781623031379431981064) (lf 131407143526567) (lf 131407143526567)) (lf 15033171979)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954868679756480523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 8486340042399976734772) (lf 10671579287) (lf 10671579287)) (node (lf 15369543875) (lf 1130491476795719692) (lf 15369543875) (lf 15369543875)) (node (lf 16175177957) (lf 7010456379322219577356) (lf 16175177957) (lf 16175177957))) (node (node (lf 112710479093893) (lf 7526974227183351070744) (lf 112710479093893) (lf 112710479093893)) (node (lf 125905692565667) (lf 123158993305676) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 134702523695130) (lf 6375989319) (lf 6375989319)) (node (lf 2040055) (lf 828753600967917590) (lf 2040055) (lf 2040055))) (node (node (lf 46732801187861) (lf 7822194192156302082076) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 9150503900445091135552) (lf 3288719403) (lf 3288719403)) (node (lf 1549304248956297300) (lf 1130507971483648042) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3293453) (lf 972870983906361386) (lf 3293453) (lf 3293453))) (node (node (lf 7969822190145161576584) (lf 8486313016404165951532) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638576115755) (lf 9150593986731289870426) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690018337) (lf 134706147213382) (lf 53332690018337) (lf 53332690018337)) (lf 702645113813434392))) (node (node (node (lf 4630585349) (lf 112157300195339) (lf 4630585349) (lf 4630585349)) (node (lf 87046200935750735069642768) (lf 8043735278220454035508) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1468229558381068294) (lf 134699570495500) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 132507192058063) (lf 972854491231944716) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 81605370723245044590002182) (lf 8412526029114077249560) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1324114368627269638) (lf 14630600794) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1679505) (lf 137999447097376) (lf 1679505) (lf 1679505)) (node (lf 2056411) (lf 972859989864153110) (lf 2056411) (lf 2056411))) (node (node (lf 99516339626117) (lf 116558702215196) (lf 99516339626117) (lf 99516339626117)) (node (lf 1071961176664260774) (lf 1026926275271098432) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16711950553) (lf 138001863180336) (lf 16711950553) (lf 16711950553)) (node (lf 3277083) (lf 12348882992) (lf 3277083) (lf 3277083))) (node (node (lf 102815008776339) (lf 8043618180232095678508) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564735) (lf 8855473106447699329120) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 6124949611188743929864) (lf 6913040483) (lf 6913040483)) (lf 864776894657298443))) (node (node (node (lf 73735) (lf 1008926169741606923) (lf 73735) (lf 73735)) (node (lf 8264866511433774596240) (lf 8855446060660679245876) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 99740291179273090748661770) (lf 1130507970007253012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 5903633724897170210836) (lf 974947) (lf 974947))) (node (node (lf 2214731785) (lf 864774698452910104) (lf 2214731785) (lf 2214731785)) (node (lf 58827026571307) (lf 16643981418) (lf 58827026571307) (lf 58827026571307)) (node (lf 1728707) (lf 134701180649508) (lf 1728707) (lf 1728707)) (node (lf 7919747166) (lf 101165808025632) (lf 7919747166) (lf 7919747166))) (node (node (lf 10671562903) (lf 9150449837458353291292) (lf 10671562903) (lf 10671562903)) (node (lf 3959840787) (lf 9150593979034708475980) (lf 3959840787) (lf 3959840787)) (node (lf 120410684874907) (lf 134703731900490) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309867) (lf 972888582535184458) (lf 3309867) (lf 3309867))) (node (node (lf 15944663597068) (lf 9150539918246993887276) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362584112) (lf 1103463281693196296) (lf 4362584112) (lf 4362584112)) (node (lf 1099008066820260036) (lf 7969714090555602108424) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1116991672695062580))) (node (node (node (lf 1253513) (lf 125351439925259) (lf 1253513) (lf 1253513)) (node (lf 12013854883) (lf 123157785346106) (lf 12013854883) (lf 12013854883)) (node (lf 5167939596) (lf 138001058545686) (lf 5167939596) (lf 5167939596)) (node (lf 2056419) (lf 101165002260500) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 1008889886529028120) (lf 14161191059) (lf 14161191059)) (node (lf 26941055131685) (lf 8486484160886587736122) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834291348) (lf 1130507971215212582) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3252619) (lf 101166076461092) (lf 3252619) (lf 3252619))) (node (node (lf 101715094462613) (lf 8486529180390187106332) (lf 101715094462613) (lf 101715094462613)) (node (lf 1098979476296319140) (lf 1008922871877861460) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8265136760400524181660) (lf 134702925938750) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162443) (lf 1071967769371164742) (lf 3162443) (lf 3162443))) (node (node (lf 990879889489035404) (lf 1080958476085968940) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624713411) (lf 1130507969201946632) (lf 13624713411) (lf 13624713411)) (node (lf 130857387704486) (lf 6051198665889813790732) (lf 130857387704486) (lf 130857387704486)) (lf 15435874311))))) (node (node (node (node (node (lf 90117) (lf 16107233392) (lf 90117) (lf 90117)) (node (lf 6375612447) (lf 112162266251316) (lf 6375612447) (lf 6375612447)) (node (lf 1017928978064244931) (lf 1103500665089097736) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 66527500755045) (lf 7010429357724455305228) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155085) (lf 1080990363466727526) (lf 1155085) (lf 1155085)) (node (lf 1351717) (lf 136351925076026) (lf 1351717) (lf 1351717)) (node (lf 14832738501) (lf 1130525562327777302) (lf 14832738501) (lf 14832738501)) (node (lf 1728691) (lf 1071957876316946452) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 8855464059666025971736) (lf 14161240211) (lf 14161240211)) (node (lf 24741830492172) (lf 1008908578226700346) (lf 24741830492172) (lf 24741830492172)) (node (lf 135254830153938) (lf 1103500667102363686) (lf 135254830153938) (lf 135254830153938)) (node (lf 3350935) (lf 909817289648947236) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462601) (lf 8855473069064303984668) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526453) (lf 8855464092651374805076) (lf 12953526453) (lf 12953526453)) (node (lf 6376087583) (lf 1103503967650562116) (lf 6376087583) (lf 6376087583)) (node (lf 3277145) (lf 1071978764487688286) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1204359) (lf 105560230330379) (lf 1204359) (lf 1204359)) (node (lf 14966841503) (lf 8486367063997741006900) (lf 14966841503) (lf 14966841503)) (node (lf 15369609413) (lf 1130496974353940492) (lf 15369609413) (lf 15369609413)) (node (lf 15906480301) (lf 7010483400919983849484) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828891648401540) (lf 7527046284777389129752) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148056197) (lf 136353133035596) (lf 12148056197) (lf 12148056197)) (node (lf 1958095) (lf 1103492969715548186) (lf 1958095) (lf 1958095)) (node (lf 8121139304) (lf 855785094336987158) (lf 8121139304) (lf 8121139304))) (node (node (lf 99516071190675) (lf 98966515908636) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 954868681233039424) (lf 4228243499) (lf 4228243499)) (node (lf 14564368537) (lf 1130522265135022122) (lf 14564368537) (lf 14564368537)) (node (lf 3293455) (lf 101166479114282) (lf 3293455) (lf 3293455))) (node (node (lf 50031738740763) (lf 105564659515436) (lf 50031738740763) (lf 50031738740763)) (node (lf 34088820293658) (lf 1035947768177016922) (lf 34088820293658) (lf 34088820293658)) (node (lf 15101321437) (lf 138002266128458) (lf 15101321437) (lf 15101321437)) (lf 954846692946640920))) (node (node (node (lf 4630814725) (lf 981901273039798283) (lf 4630814725) (lf 4630814725)) (node (lf 123705863954589) (lf 8855392017465150701620) (lf 123705863954589) (lf 123705863954589)) (node (lf 14564237449) (lf 1130491477332590612) (lf 14564237449) (lf 14564237449)) (node (lf 131957436039342) (lf 972878683977744396) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1302663) (lf 112160387203096) (lf 1302663) (lf 1302663)) (node (lf 12416508069) (lf 15033253984) (lf 12416508069) (lf 12416508069)) (node (lf 1843345) (lf 1130511269347491872) (lf 1843345) (lf 1843345)) (node (lf 2105589) (lf 855785094605422618) (lf 2105589) (lf 2105589))) (node (node (lf 7822122132367603810436) (lf 131951865233436) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446929) (lf 1080969471202246720) (lf 62126769446929) (lf 62126769446929)) (node (lf 50033349713947) (lf 134705073340464) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277089) (lf 1071967769371164720) (lf 3277089) (lf 3277089))) (node (node (lf 981871590655615122) (lf 864785693569187884) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11732417495893935505438) (lf 1035953265735155812) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15369789603) (lf 5903624711100845686792) (lf 15369789603) (lf 15369789603)) (lf 94565113888779))) (node (node (node (lf 1237127) (lf 1117012562409111563) (lf 1237127) (lf 1237127)) (node (lf 1335331) (lf 9150611980239078457396) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 1103503964429336596) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 828750302298767380) (lf 679987) (lf 679987))) (node (node (lf 1187981) (lf 8412670144302153367576) (lf 1187981) (lf 1187981)) (node (lf 90068884478223274941366282) (lf 8486367067296275890234) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972254741) (lf 1130514568150859812) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018081) (lf 1071944679626948640) (lf 17249018081) (lf 17249018081))) (node (node (lf 13745439023113) (lf 8412670146501176623132) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824083) (lf 8855473095452583051340) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956382669815962) (lf 16443179112) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309873) (lf 8781532989073698357310) (lf 3309873) (lf 3309873))) (node (node (lf 86322065875085) (lf 9150566939844758159404) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624272032) (lf 1130491476527284232) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892455) (lf 765686706665242632) (lf 1892455) (lf 1892455)) (lf 13690830855)))) (node (node (node (node (lf 548871) (lf 981886982408585274) (lf 548871) (lf 548871)) (node (lf 4228112407) (lf 125356405981236) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021443) (lf 1130534357481406472) (lf 55531042021443) (lf 55531042021443)) (node (lf 61030076801099) (lf 7969660049559096819724) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81000833945388945089052676) (lf 131948912394251) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55528894341157) (lf 123158187999296) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906480269) (lf 1103469879971020826) (lf 15906480269) (lf 15906480269)) (node (lf 2007253) (lf 909808493555925012) (lf 2007253) (lf 2007253))) (node (node (lf 29139004465171) (lf 1080947480969691160) (lf 29139004465171) (lf 29139004465171)) (node (lf 130303739076749) (lf 1035930175990972474) (lf 130303739076749) (lf 130303739076749)) (node (lf 135254830153878) (lf 137999850209318) (lf 135254830153878) (lf 135254830153878)) (node (lf 3260681) (lf 101166210400294) (lf 3260681) (lf 3260681))) (node (node (lf 101715094446217) (lf 9150666010240467468316) (lf 101715094446217) (lf 101715094446217)) (node (lf 136901614280857) (lf 9150621005030519259220) (lf 136901614280857) (lf 136901614280857)) (node (lf 123710025195679) (lf 1130534361507938372) (lf 123710025195679) (lf 123710025195679)) (lf 3211625))) (node (node (node (lf 1597587) (lf 1116998269764829248) (lf 1597587) (lf 1597587)) (node (lf 35736342732825) (lf 7822338320538517733428) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369543813) (lf 138001058463756) (lf 15369543813) (lf 15369543813)) (node (lf 7584211051) (lf 7010528436916257636364) (lf 7584211051) (lf 7584211051))) (node (node (lf 139271) (lf 774702705905336344) (lf 139271) (lf 139271)) (node (lf 125906229502117) (lf 126458065109076) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695949) (lf 134700510019610) (lf 1695949) (lf 1695949)) (node (lf 141303956299961) (lf 7969849206241004863510) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 117110136283283) (lf 8412526031313100505116) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 8486484164185122619456) (lf 7449600047) (lf 7449600047)) (node (lf 2040025) (lf 1103512761998884906) (lf 2040025) (lf 2040025)) (node (lf 3162391) (lf 909820588183830570) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897477251082) (lf 123156845821996) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911276699) (lf 1117012562409242714) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321377) (lf 1103512765085892696) (lf 15101321377) (lf 15101321377)) (lf 1080947482513244184))) (node (node (node (lf 13221568645) (lf 1035944471588290644) (lf 13221568645) (lf 13221568645)) (node (lf 123705863938201) (lf 8486484157588052852788) (lf 123705863938201) (lf 123705863938201)) (node (lf 58829174317131) (lf 1130494775867523092) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856913457) (lf 7453340366678639755276) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695903) (lf 125354526933016) (lf 1695903) (lf 1695903)) (node (lf 101166211170440) (lf 15301689444) (lf 101166211170440) (lf 101166211170440)) (node (lf 1728595) (lf 1130525562998865952) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 828753601639006240) (lf 2007261) (lf 2007261))) (node (node (lf 7822230220957885309060) (lf 8043618171436002656284) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11216124835161333678096) (lf 954875278302806092) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 50033282596890) (lf 134706147213360) (lf 50033282596890) (lf 50033282596890)) (node (lf 3227943) (lf 972881985465417790) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 9150503889449974857772) (lf 1286173) (lf 1286173)) (node (lf 105565935583406) (lf 9150666049822886068324) (lf 105565935583406) (lf 105565935583406)) (node (lf 1876069) (lf 6124994647185017716744) (lf 1876069) (lf 1876069)) (lf 954862086109429812))) (node (node (node (lf 9739988966106397196292) (lf 123154362876000) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3422904355) (lf 1080962874132480052) (lf 3422904355) (lf 3422904355)) (node (lf 119860593524939) (lf 1130534358286712852) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007267) (lf 6272631656766815633428) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 9150539907251877609496) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 9150503897146556252218) (lf 102816082649251) (lf 102816082649251)) (node (lf 48384216432660) (lf 137999715991588) (lf 48384216432660) (lf 48384216432660)) (node (lf 17248821441) (lf 7969741127546529169444) (lf 17248821441) (lf 17248821441))) (node (node (lf 48929945346057) (lf 8412697168098940895260) (lf 48929945346057) (lf 48929945346057)) (node (lf 3557179428) (lf 8265123246295321624660) (lf 3557179428) (lf 3557179428)) (node (lf 14832853149) (lf 1130511271360757822) (lf 14832853149) (lf 14832853149)) (node (lf 3178821) (lf 8781560010671462629438) (lf 3178821) (lf 3178821))) (node (node (lf 121506840682645) (lf 9150593961442522431532) (lf 121506840682645) (lf 121506840682645)) (node (lf 140750441873568) (lf 1130494775062216712) (lf 140750441873568) (lf 140750441873568)) (node (lf 57731273252903) (lf 101164197412872) (lf 57731273252903) (lf 57731273252903)) (lf 14227767307)))) (node (node (node (node (lf 286739) (lf 1116994970222804999) (lf 286739) (lf 286739)) (node (lf 10805829783) (lf 136351522422836) (lf 10805829783) (lf 10805829783)) (node (lf 11953940561512599404548) (lf 1103466580496564236) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 60480320978986) (lf 675616914617319436) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 95118293082253) (lf 1117024657037197323) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148056227) (lf 131954281152576) (lf 12148056227) (lf 12148056227)) (node (lf 5302214727) (lf 1130496975293464602) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 7010483406417541988374) (lf 8121147495) (lf 8121147495))) (node (node (lf 29138736029701) (lf 94568469331996) (lf 29138736029701) (lf 29138736029701)) (node (lf 1062944631225090188) (lf 9150666026733141884986) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287332377) (lf 138000118186026) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195149) (lf 909818389160575014) (lf 3195149) (lf 3195149))) (node (node (lf 7969714099905612644488) (lf 8043591158634331406380) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711622809) (lf 8486511200076538052698) (lf 16711622809) (lf 16711622809)) (node (lf 14967070879) (lf 138003608223814) (lf 14967070879) (lf 14967070879)) (lf 3252619))) (node (node (node (lf 872488965) (lf 1008918475777507404) (lf 872488965) (lf 872488965)) (node (lf 53330676293661) (lf 918833287144243252) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172895966150788) (lf 137998105100300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449960551) (lf 765688909446594572) (lf 7449960551) (lf 7449960551))) (node (node (lf 385055) (lf 7527082313574408159256) (lf 385055) (lf 385055)) (node (lf 1324083581831888902) (lf 123159932829786) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 16175079631) (lf 1130494776672829472) (lf 16175079631) (lf 16175079631)) (node (lf 9445854497302812229816) (lf 82470351978518) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 99516071190661) (lf 102265050841116) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819226791) (lf 8486511185782886891584) (lf 12819226791) (lf 12819226791)) (node (lf 123709622493337) (lf 134702925594672) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162395) (lf 104465953177648) (lf 3162395) (lf 3162395))) (node (node (lf 102814874558611) (lf 131952938975276) (lf 102814874558611) (lf 102814874558611)) (node (lf 1126004372998078618) (lf 8855464099248444571744) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17248821409) (lf 134706147213416) (lf 17248821409) (lf 17248821409)) (lf 10469212171))) (node (node (node (lf 11074183301) (lf 1117009264881107028) (lf 11074183301) (lf 11074183301)) (node (lf 106113677861009) (lf 8412724202890844700724) (lf 106113677861009) (lf 106113677861009)) (node (lf 58829979639883) (lf 134702523645972) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194349) (lf 8191264172823892541452) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140957193) (lf 136349643374616) (lf 1140957193) (lf 1140957193)) (node (lf 12349374600) (lf 131956831289446) (lf 12349374600) (lf 12349374600)) (node (lf 14295916739) (lf 1130494776941264932) (lf 14295916739) (lf 14295916739)) (node (lf 7986864191) (lf 101165807747104) (lf 7986864191) (lf 7986864191))) (node (node (lf 1252017190694215686) (lf 9150422815860589019164) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 3557187619) (lf 8412724216084984234060) (lf 3557187619) (lf 3557187619)) (node (lf 121510733373595) (lf 134703329247300) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162411) (lf 111063023042630) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 8486457131592242069548) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015844126878) (lf 1117024657037197418) (lf 105015844126878) (lf 105015844126878)) (node (lf 55531914428452) (lf 675614717875765256) (lf 55531914428452) (lf 55531914428452)) (lf 98965107064884))) (node (node (node (lf 10268778629) (lf 1117015860944044043) (lf 10268778629) (lf 10268778629)) (node (lf 12013838499) (lf 112162668904506) (lf 12013838499) (lf 12013838499)) (node (lf 5167988804) (lf 1130494776001740822) (lf 5167988804) (lf 5167988804)) (node (lf 2023651) (lf 747678908983590932) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 8855419023669752184856) (lf 10134659219) (lf 10134659219)) (node (lf 102266125508770) (lf 954865382698156090) (lf 102266125508770) (lf 102266125508770)) (node (lf 9003002018649834406036) (lf 137999849750566) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195139) (lf 90166933192740) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233353) (lf 1008892085552283676) (lf 48930482233353) (lf 48930482233353)) (node (lf 101716973740197) (lf 9150566961834990714964) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832804045) (lf 1130522266477199422) (lf 14832804045) (lf 14832804045)) (node (lf 3260743) (lf 972888576092618822) (lf 3260743) (lf 3260743))) (node (node (lf 990879889489084564) (lf 1035922479409578028) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033746499) (lf 134702523547656) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941351) (lf 5534689831825006821388) (lf 135805726941351) (lf 135805726941351)) (lf 15301640199)))) (node (node (node (node (lf 1106053) (lf 981890277923356683) (lf 1106053) (lf 1106053)) (node (lf 12819095707) (lf 8855274923874838855732) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289283) (lf 1103472078054785036) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177933) (lf 7453178237092054122508) (lf 16175177933) (lf 16175177933))) (node (node (lf 112711552835717) (lf 7822122132363240767512) (lf 112711552835717) (lf 112711552835717)) (node (lf 125906229436579) (lf 125358016593996) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731143) (lf 138001058578458) (lf 7449731143) (lf 7449731143)) (node (lf 2023655) (lf 747680006213517334) (lf 2023655) (lf 2023655))) (node (node (lf 46732801122309) (lf 8412490002516081475612) (lf 46732801122309) (lf 46732801122309)) (node (lf 3288719399) (lf 8043735284817523802176) (lf 3288719399) (lf 3288719399)) (node (lf 1549304248486494232) (lf 1130511270018580522) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 3162383) (lf 93465468076074) (lf 3162383) (lf 3162383))) (node (node (lf 7969822190145161560200) (lf 810742498040643628) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638576115739) (lf 8486529214475047567450) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510329944) (lf 138004682096710) (lf 6510329944) (lf 6510329944)) (lf 810731504870522904))) (node (node (node (lf 1409392645) (lf 1080976068271767563) (lf 1409392645) (lf 1409392645)) (node (lf 87046201075363972919820304) (lf 8265096207105371308084) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1468229558850871302) (lf 137998105378828) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 132507192058031) (lf 76972793659404) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187975) (lf 8486313005409049673752) (lf 1187975) (lf 1187975)) (node (lf 11745419427) (lf 131956025983066) (lf 11745419427) (lf 11745419427)) (node (lf 16175079629) (lf 134702523744288) (lf 16175079629) (lf 16175079629)) (node (lf 2056379) (lf 1071939182069088278) (lf 2056379) (lf 2056379))) (node (node (lf 117108525670533) (lf 123155772080156) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737416622125) (lf 8855464081656258527296) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101272217) (lf 16442245168) (lf 15101272217) (lf 15101272217)) (node (lf 3293467) (lf 130854232637488) (lf 3293467) (lf 3293467))) (node (node (lf 120407194820755) (lf 837764095804915756) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356244527) (lf 9150621011627589025888) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181475939) (lf 6272523563778688778248) (lf 7181475939) (lf 7181475939)) (lf 954848891969896476))) (node (node (node (lf 188423) (lf 1026940568519524363) (lf 188423) (lf 188423)) (node (lf 8265006124671624773784) (lf 9150593965840568942644) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 99740291233317385855918090) (lf 1103489670777962516) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 828744804740546580) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 8855301930079440338968) (lf 3288473609) (lf 3288473609)) (node (lf 58826892337187) (lf 136355548954736) (lf 58826892337187) (lf 58826892337187)) (node (lf 1728659) (lf 137999715532836) (lf 1728659) (lf 1728659)) (node (lf 7919747134) (lf 7969849211738563002400) (lf 7919747134) (lf 7919747134))) (node (node (lf 10671546515) (lf 8412634117704157593628) (lf 10671546515) (lf 10671546515)) (node (lf 12550840499) (lf 8486529206778466173004) (lf 12550840499) (lf 12550840499)) (node (lf 9224371956933029675210) (lf 138002266783818) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178801) (lf 1071967774337515594) (lf 3178801) (lf 3178801))) (node (node (lf 17594132365324) (lf 8265123224305089069100) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362584096) (lf 1130484879457419272) (lf 4362584096) (lf 4362584096)) (node (lf 1099008066820260004) (lf 6272631650169745866760) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1116991671687872523))) (node (node (node (lf 106507) (lf 1080989263955099748) (lf 106507) (lf 106507)) (node (lf 15235080355) (lf 125356808634426) (lf 15235080355) (lf 15235080355)) (node (lf 13758980293) (lf 1130507970141470742) (lf 13758980293) (lf 13758980293)) (node (lf 2056403) (lf 855785094202769428) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 8855446045267516456984) (lf 10403111059) (lf 10403111059)) (node (lf 26941055131661) (lf 981886980462428218) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564352151) (lf 1130511269750145062) (lf 14564352151) (lf 14564352151)) (node (lf 3260675) (lf 1071957877390688292) (lf 3260675) (lf 3260675))) (node (node (lf 119307280507029) (lf 1026906484061798428) (lf 119307280507029) (lf 119307280507029)) (node (lf 1098979476296319124) (lf 8855446078252865290324) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1826911) (lf 138001460822078) (lf 1826911) (lf 1826911)) (node (lf 3195211) (lf 1071975465952673862) (lf 3195211) (lf 3195211))) (node (node (lf 1302559) (lf 1116987273641803820) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 1103489669972656136) (lf 14161584323) (lf 14161584323)) (node (lf 135255434215590) (lf 6124985642184786214924) (lf 135255434215590) (lf 135255434215590)) (lf 15436144742))))) (node (node (node (node (node (lf 155653) (lf 16643981319) (lf 155653) (lf 155653)) (node (lf 2080595991) (lf 116560312827956) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 1103503963624030216) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 7231790286609372577804) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42333143932933) (lf 1080990361923141643) (lf 42333143932933) (lf 42333143932933)) (node (lf 29140078338083) (lf 112163071557696) (lf 29140078338083) (lf 29140078338083)) (node (lf 15906480325) (lf 134700241584150) (lf 15906480325) (lf 15906480325)) (node (lf 9224480056518695862450) (lf 7969849205141493235732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7748434236364146507923) (lf 9150611964845915668504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26391299260428) (lf 1026922976736215098) (lf 26391299260428) (lf 26391299260428)) (node (lf 122060287918230) (lf 1130522264866586662) (lf 122060287918230) (lf 122060287918230)) (node (lf 3178761) (lf 972867685371658276) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007063) (lf 9150620974244193681436) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288703129) (lf 9150611997831264501844) (lf 106115288703129) (lf 106115288703129)) (node (lf 12913153249393756454942) (lf 1130525565414785092) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277151))) (node (node (node (lf 1335431) (lf 1080969471201902599) (lf 1335431) (lf 1335431)) (node (lf 8191210140627843104918) (lf 864790091615698996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758931077) (lf 134699570036748) (lf 13758931077) (lf 13758931077)) (node (lf 1080994217999302828) (lf 7453205258689818394636) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 918828892453732493) (lf 7822194189957278826520) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15369412773) (lf 119860995244116) (lf 15369412773) (lf 15369412773)) (node (lf 14966972619) (lf 1130514567479771162) (lf 14966972619) (lf 14966972619)) (node (lf 8121139288) (lf 101165136658454) (lf 8121139288) (lf 8121139288))) (node (node (lf 117108257235091) (lf 7084360458003596869660) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 8855392024062220468288) (lf 7449468971) (lf 7449468971)) (node (lf 1843417) (lf 1130525563669954602) (lf 1843417) (lf 1843417)) (node (lf 3326223) (lf 1071957877793341482) (lf 3326223) (lf 3326223))) (node (node (lf 50031738707987) (lf 112161729380396) (lf 50031738707987) (lf 50031738707987)) (node (lf 34088820228122) (lf 8855473103149164445786) (lf 34088820228122) (lf 34088820228122)) (node (lf 15101321433) (lf 1130534361910591562) (lf 15101321433) (lf 15101321433)) (lf 1008889888475185176))) (node (node (node (lf 9463472261) (lf 1008922873824018516) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454623) (lf 9150539922645040398388) (lf 123708011454623) (lf 123708011454623)) (node (lf 1777801) (lf 1103472078591655956) (lf 1777801) (lf 1777801)) (node (lf 1080995317645164718) (lf 101164465848332) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433735) (lf 116558433779736) (lf 1433735) (lf 1433735)) (node (lf 11208532105) (lf 131956428636256) (lf 11208532105) (lf 11208532105)) (node (lf 1974417) (lf 137999447277600) (lf 1974417) (lf 1974417)) (node (lf 2105581) (lf 909811792090808346) (lf 2105581) (lf 2105581))) (node (node (lf 7822230220957885309074) (lf 136349911810076) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11215908654132681342992) (lf 1116998268758081600) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51683154083914) (lf 138003608223792) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227941) (lf 882809992917844030) (lf 3227941) (lf 3227941))) (node (node (lf 981886983952629915) (lf 8855301941074556616748) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115691405487) (lf 8855473108646722584676) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007363) (lf 828743704423596040) (lf 15504007363) (lf 15504007363)) (lf 1116987274648551468))) (node (node (node (lf 1368199) (lf 1026943869403299936) (lf 1368199) (lf 1368199)) (node (lf 2617548835) (lf 1035926877456089140) (lf 2617548835) (lf 2617548835)) (node (lf 120410416439491) (lf 134700107366420) (lf 120410416439491) (lf 120410416439491)) (node (lf 64877763379250) (lf 7010483405318030360596) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10805715081) (lf 8486457120597125791768) (lf 10805715081) (lf 10805715081)) (node (lf 90068884532267569981440010) (lf 864793390150582330) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48384216547396) (lf 1130522264732368932) (lf 48384216547396) (lf 48384216547396)) (node (lf 17249018049) (lf 972865487422292000) (lf 17249018049) (lf 17249018049))) (node (node (lf 48929945346069) (lf 954848890023739420) (lf 48929945346069) (lf 48929945346069)) (node (lf 837768498751226002) (lf 9150621000632472748108) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15101305051) (lf 134706147819630) (lf 15101305051) (lf 15101305051)) (node (lf 3244351) (lf 909831583300108350) (lf 3244351) (lf 3244351))) (node (node (lf 121506572230805) (lf 8412724198492798189612) (lf 121506572230805) (lf 121506572230805)) (node (lf 140750441922744) (lf 1103472077786349576) (lf 140750441922744) (lf 140750441922744)) (node (lf 61029942616135) (lf 855785093397463048) (lf 61029942616135) (lf 61029942616135)) (lf 13690830859)))) (node (node (node (node (lf 155659) (lf 981886979388424203) (lf 155659) (lf 155659)) (node (lf 6375596055) (lf 126455917625396) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 1103463281961631756) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 8191020978444014092300) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 136348502524010) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10773132750418740527108) (lf 125357211287616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 121509793800333) (lf 1130491477735243802) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007221) (lf 81370840350740) (lf 2007221) (lf 2007221))) (node (node (lf 46732801122323) (lf 1116976278525526040) (lf 46732801122323) (lf 46732801122323)) (node (lf 95119165653132) (lf 8855473085556978401338) (lf 95119165653132) (lf 95119165653132)) (node (lf 135254830104726) (lf 1103512761730449446) (lf 135254830104726) (lf 135254830104726)) (node (lf 3293449) (lf 101166210678822) (lf 3293449) (lf 3293449))) (node (node (lf 119309428007061) (lf 98967589650476) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526425) (lf 1080980466318524500) (lf 12953526425) (lf 12953526425)) (node (lf 15101321423) (lf 134703730999366) (lf 15101321423) (lf 15101321423)) (lf 3309929))) (node (node (node (lf 1597603) (lf 1116998268757737483) (lf 1597603) (lf 1597603)) (node (lf 53328528777241) (lf 8265060178308352278580) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377247941) (lf 1130507969470382092) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584211047) (lf 7453250294686092181516) (lf 7584211047) (lf 7584211047))) (node (node (lf 253969) (lf 8855211858086892765208) (lf 253969) (lf 253969)) (node (lf 125905692565637) (lf 14227947604) (lf 125905692565637) (lf 125905692565637)) (node (lf 15101190349) (lf 137999044902938) (lf 15101190349) (lf 15101190349)) (node (lf 141303956054201) (lf 909809593067552790) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 86321931657349) (lf 810733701947621404) (lf 86321931657349) (lf 86321931657349)) (node (lf 11745452199) (lf 981890278997311552) (lf 11745452199) (lf 11745452199)) (node (lf 1777817) (lf 1130534359763107882) (lf 1777817) (lf 1777817)) (node (lf 3227927) (lf 972870983906541610) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 125355869110316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 9150666044325327929434) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345490593) (lf 134705073422430) (lf 141302345490593) (lf 141302345490593)) (lf 1116976279532273688))) (node (node (node (lf 10000375941) (lf 116557293109332) (lf 10000375941) (lf 10000375941)) (node (lf 106113677893777) (lf 981883681927544884) (lf 106113677893777) (lf 106113677893777)) (node (lf 58829040083011) (lf 1130496974890811412) (lf 58829040083011) (lf 58829040083011)) (node (lf 7584202856) (lf 909804095509413900) (lf 7584202856) (lf 7584202856))) (node (node (lf 1695919) (lf 126454038577176) (lf 1695919) (lf 1695919)) (node (lf 12349391012) (lf 131956697071716) (lf 12349391012) (lf 12349391012)) (node (lf 6107603027) (lf 134700912672800) (lf 6107603027) (lf 6107603027)) (node (lf 1941725) (lf 7969741125347505913888) (lf 1941725) (lf 1941725))) (node (node (lf 1237015) (lf 8264979100320919928860) (lf 1237015) (lf 1237015)) (node (lf 11216124835161333661712) (lf 8855392030659290234956) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 122610379350219) (lf 138004682096688) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260711) (lf 999903583229689918) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236565) (lf 8043735273822407524396) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935583390) (lf 1080990361923174502) (lf 105565935583390) (lf 105565935583390)) (node (lf 57731139018789) (lf 828744803935240200) (lf 57731139018789) (lf 57731139018789)) (lf 1008905281637974068))) (node (node (node (lf 1188959098322862084) (lf 123152416636939) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 6644129827) (lf 1116991671688314932) (lf 6644129827) (lf 6644129827)) (node (lf 119860459299010) (lf 1130488178931875862) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007251) (lf 738671705970737172) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 8265123213309972791320) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 8265096210403906191418) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 117112149942421) (lf 1103512761596231716) (lf 117112149942421) (lf 117112149942421)) (node (lf 1157561459784024256) (lf 7969759141945038684196) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 18143619751945) (lf 8486484144393913319452) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557179412) (lf 8412697198885266473044) (lf 3557179412) (lf 3557179412)) (node (lf 15101305045) (lf 134702925660222) (lf 15101305045) (lf 15101305045)) (node (lf 3162439) (lf 8781623061066245931070) (lf 3162439) (lf 3162439))) (node (node (lf 121506840682637) (lf 8486529189186280128556) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 1130496974085505032) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 7969849198544423469064) (lf 61029808136231) (lf 61029808136231)) (lf 15033171975)))) (node (node (node (node (lf 548883) (lf 1116994970222805003) (lf 548883) (lf 548883)) (node (lf 12819112095) (lf 8264979113515059462196) (lf 12819112095) (lf 12819112095)) (node (lf 13758931139) (lf 1130488178260787212) (lf 13758931139) (lf 13758931139)) (node (lf 60480320782378) (lf 6272586616372495335436) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 112710479126669) (lf 6346382606463792283672) (lf 112710479126669) (lf 112710479126669)) (node (lf 15369281699) (lf 136352327729216) (lf 15369281699) (lf 15369281699)) (node (lf 6375989323) (lf 134700509560858) (lf 6375989323) (lf 6375989323)) (node (lf 974951) (lf 7969714098252183502870) (lf 974951) (lf 974951))) (node (node (lf 46732801155093) (lf 6862963500321660567580) (lf 46732801155093) (lf 46732801155093)) (node (lf 129753983254668) (lf 8043699256020504772672) (lf 129753983254668) (lf 129753983254668)) (node (lf 66526426865689) (lf 134702523826218) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244301) (lf 909818391173873702) (lf 3244301) (lf 3244301))) (node (node (lf 7969822190145161576596) (lf 8264952087519248678956) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1116998273120764056) (lf 1008926170412744794) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1008928926708908190) (lf 16442523718) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 1008918473160097803) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293657) (lf 8855355988668131672116) (lf 53330676293657) (lf 53330676293657)) (node (lf 1468216364241534982) (lf 1130514566540247052) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 7449960527) (lf 8781415867995595816972) (lf 7449960527) (lf 7449960527))) (node (node (lf 647199) (lf 8043591147639215128600) (lf 647199) (lf 647199)) (node (lf 10847144907794593103878) (lf 125358956118106) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1843405) (lf 1130496975696117792) (lf 1843405) (lf 1843405)) (node (lf 1121531563521802424) (lf 1071939182068809750) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 117108257235077) (lf 105563585773596) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040452263) (lf 1008911876761583680) (lf 16040452263) (lf 16040452263)) (node (lf 16711885013) (lf 138001460478000) (lf 16711885013) (lf 16711885013)) (node (lf 3195163) (lf 12348604464) (lf 3195163) (lf 3195163))) (node (node (lf 120407060603027) (lf 136350985551916) (lf 120407060603027) (lf 120407060603027)) (node (lf 1126004372998013082) (lf 9150612004428334268512) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9445746397716005191840) (lf 5460866824533992112136) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 864776894657298439))) (node (node (node (lf 13221666949) (lf 1117009263874179083) (lf 13221666949) (lf 13221666949)) (node (lf 123708011454617) (lf 8486511179185817124916) (lf 123708011454617) (lf 123708011454617)) (node (lf 58829979607107) (lf 138001058529300) (lf 58829979607107) (lf 58829979607107)) (node (lf 17248952559) (lf 909804097522712588) (lf 17248952559) (lf 17248952559))) (node (node (lf 2214731789) (lf 9150422813661565763608) (lf 2214731789) (lf 2214731789)) (node (lf 1400875) (lf 136354877866086) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 1103475378200330276) (lf 14295916691) (lf 14295916691)) (node (lf 7986733119) (lf 909828290536620064) (lf 7986733119) (lf 7986733119))) (node (node (lf 1252017190627065862) (lf 8043645193033766928412) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 3557187603) (lf 1008918473831350348) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066907) (lf 16443179078) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195179) (lf 12348883014) (lf 3195179) (lf 3195179))) (node (node (lf 17594132414484) (lf 954857686116761644) (lf 17594132414484) (lf 17594132414484)) (node (lf 1581121) (lf 1103458883646619656) (lf 1581121) (lf 1581121)) (node (lf 57181383196708) (lf 828750301493461000) (lf 57181383196708) (lf 57181383196708)) (lf 98963160465419))) (node (node (node (lf 1122437) (lf 1035953267681312868) (lf 1122437) (lf 1122437)) (node (lf 15235063971) (lf 116560715481146) (lf 15235063971) (lf 15235063971)) (node (lf 5167988748) (lf 1130496975025029142) (lf 5167988748) (lf 5167988748)) (node (lf 2023635) (lf 765693303735009300) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 8412724187497681911832) (lf 10403094675) (lf 10403094675)) (node (lf 102266259726498) (lf 9150539925943575281722) (lf 102266259726498) (lf 102266259726498)) (node (lf 9002984002601856041108) (lf 138001058676774) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3219847) (lf 101166076182564) (lf 3219847) (lf 3219847))) (node (node (lf 88520954929301) (lf 8855446047466539712540) (lf 88520954929301) (lf 88520954929301)) (node (lf 99517816152213) (lf 8412724220483030745172) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832803997) (lf 1103503967247908926) (lf 14832803997) (lf 14832803997)) (node (lf 3293511) (lf 999910174259494982) (lf 3293511) (lf 3293511))) (node (node (lf 990879889489084556) (lf 8855473077860397006892) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5570650179) (lf 138001058430984) (lf 5570650179) (lf 5570650179)) (node (lf 135255904018658) (lf 5682263784414951669772) (lf 135255904018658) (lf 135255904018658)) (lf 15301927012)))) (node (node (node (node (lf 1204357) (lf 1008911876090232843) (lf 1204357) (lf 1204357)) (node (lf 14966579355) (lf 9150422829054728552500) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311491) (lf 1130493675819008012) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177901) (lf 8191048000041778364428) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552966797) (lf 9150287705672744402968) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148121765) (lf 126457528238156) (lf 12148121765) (lf 12148121765)) (node (lf 7449862223) (lf 1130507970409906202) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 7969741119849947774998) (lf 2039929) (lf 2039929))) (node (node (lf 83417800140907063963435012) (lf 774704904928591900) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 8265096213702441074752) (lf 4228259887) (lf 4228259887)) (node (lf 15101272277) (lf 134701583482922) (lf 15101272277) (lf 15101272277)) (node (lf 3211535) (lf 855785095679164458) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 8855247897879028072492) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 1026940568922259546) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332622901280) (lf 1130522267282505802) (lf 53332622901280) (lf 53332622901280)) (lf 10201653272))) (node (node (node (lf 2483134469) (lf 1117004866834595916) (lf 2483134469) (lf 2483134469)) (node (lf 87046201075363972919787536) (lf 8412670159695316156468) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027736546106338197510) (lf 1130534357749841932) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131957436235982) (lf 855785093665898508) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1302673) (lf 9150395792063801491480) (lf 1302673) (lf 1302673)) (node (lf 15503515811) (lf 136354072559706) (lf 15503515811) (lf 15503515811)) (node (lf 15101173905) (lf 138001058627616) (lf 15101173905) (lf 15101173905)) (node (lf 2105595) (lf 828750302701420570) (lf 2105595) (lf 2105595))) (node (node (lf 117110136348821) (lf 125354795368476) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416605713) (lf 9150611986836148224064) (lf 35737416605713) (lf 35737416605713)) (node (lf 1794139) (lf 16844898352) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 111055641034800) (lf 3178785) (lf 3178785))) (node (node (lf 120409073901723) (lf 9150422824656682041388) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362592315) (lf 1080987063388291168) (lf 4362592315) (lf 4362592315)) (node (lf 7181492323) (lf 630578717843881992) (lf 7181492323) (lf 7181492323)) (lf 85770967531548))) (node (node (node (lf 319495) (lf 119855827992666) (lf 319495) (lf 319495)) (node (lf 8265006124671624773776) (lf 8486529193584326639668) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 99740291233317385788735498) (lf 134700107087892) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 7969669061156398088212) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 9150449835259330035736) (lf 3288604689) (lf 3288604689)) (node (lf 58827831877675) (lf 7527136375461634375738) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569923) (lf 138001058660388) (lf 14698569923) (lf 14698569923)) (node (lf 7919616062) (lf 909815090625691680) (lf 7919616062) (lf 7919616062))) (node (node (lf 711652314142883974) (lf 8486421093999130017820) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148170915) (lf 1026932872340865100) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956933029675162) (lf 134704671424600) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211569) (lf 1071975470918910040) (lf 3211569) (lf 3211569))) (node (node (lf 88521223397525) (lf 8412697176895033917484) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362469408) (lf 1130485978969063432) (lf 4362469408) (lf 4362469408)) (node (lf 1099004218327990436) (lf 738665108900970504) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 12483354682))) (node (node (node (lf 221195) (lf 1080989262411497483) (lf 221195) (lf 221195)) (node (lf 12013887651) (lf 126456320278586) (lf 12013887651) (lf 12013887651)) (node (lf 13758980237) (lf 1103489670912180246) (lf 13758980237) (lf 13758980237)) (node (lf 2056371) (lf 101165002440724) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 9150593950447406153752) (lf 12013723795) (lf 12013723795)) (node (lf 24741897609229) (lf 9150566947541339553850) (lf 24741897609229) (lf 24741897609229)) (node (lf 16577716441) (lf 134701315047462) (lf 16577716441) (lf 16577716441)) (node (lf 3285391) (lf 7231979450987862016036) (lf 3285391) (lf 3285391))) (node (node (lf 88520954929289) (lf 8855464061865049227292) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002839869819446395028) (lf 9150593983432754987092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510338139) (lf 1130534361105285182) (lf 6510338139) (lf 6510338139)) (node (lf 3260747) (lf 1071978764487606342) (lf 3260747) (lf 3260747))) (node (node (lf 2214846491) (lf 9150666019036560490540) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 134699301781512) (lf 15235326147) (lf 15235326147)) (node (lf 135255904018598) (lf 6272559594774731063308) (lf 135255904018598) (lf 135255904018598)) (lf 15435874315))))) (node (node (node (node (node (lf 286725) (lf 16644104312) (lf 286725) (lf 286725)) (node (lf 4228112411) (lf 119858847760436) (lf 4228112411) (lf 4228112411)) (node (lf 46734412128323) (lf 1130525561388253192) (lf 46734412128323) (lf 46734412128323)) (node (lf 66528037642341) (lf 666609715362562060) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217805837) (lf 1117019160485757030) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528894275619) (lf 116561118134336) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758931085) (lf 137998776467478) (lf 13758931085) (lf 13758931085)) (node (lf 2040053) (lf 882786897804951572) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 8855473066865280729112) (lf 1220629) (lf 1220629)) (node (lf 95119232770189) (lf 8855464078357723643962) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108007568621060246) (lf 1130525563401519142) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3211529) (lf 8191327236412815376420) (lf 3211529) (lf 3211529))) (node (node (lf 101715631349909) (lf 1080949679992946716) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622745) (lf 1035944469642133588) (lf 12416622745) (lf 12416622745)) (node (lf 15101321435) (lf 134703328591940) (lf 15101321435) (lf 15101321435)) (lf 3318163))) (node (node (node (lf 1597575) (lf 1080969472745799744) (lf 1597575) (lf 1597575)) (node (lf 1318945) (lf 8855301945472603127860) (lf 1318945) (lf 1318945)) (node (lf 15369674949) (lf 137998104920076) (lf 15369674949) (lf 15369674949)) (node (lf 1957999) (lf 7969732107153134878732) (lf 1957999) (lf 1957999))) (node (node (lf 918828892453707908) (lf 8043555118842196099096) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15369281669) (lf 123159530176596) (lf 15369281669) (lf 15369281669)) (node (lf 16040714443) (lf 1130522264061280282) (lf 16040714443) (lf 16040714443)) (node (lf 8121024600) (lf 972878684648833046) (lf 8121024600) (lf 8121024600))) (node (node (lf 99516339626131) (lf 7527082315773431414812) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 9150539929242110165056) (lf 4228243495) (lf 4228243495)) (node (lf 16711950553) (lf 134701583761450) (lf 16711950553) (lf 16711950553)) (node (lf 3178773) (lf 7231979454286396899370) (lf 3178773) (lf 3178773))) (node (node (lf 85231410240267290920763402) (lf 116559775957036) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 32438948806682) (lf 9150621008329054142554) (lf 32438948806682) (lf 32438948806682)) (node (lf 123710025179297) (lf 134704670769240) (lf 123710025179297) (lf 123710025179297)) (lf 1026904286984699928))) (node (node (node (lf 10000343173) (lf 1026937272333533268) (lf 10000343173) (lf 10000343173)) (node (lf 88521223381137) (lf 8265123228703135580212) (lf 88521223381137) (lf 88521223381137)) (node (lf 14497120392) (lf 1130493676355878932) (lf 14497120392) (lf 14497120392)) (node (lf 131407076245678) (lf 7231979437793722482700) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695879) (lf 119856968712216) (lf 1695879) (lf 1695879)) (node (lf 12416508041) (lf 136354475212896) (lf 12416508041) (lf 12416508041)) (node (lf 16175079569) (lf 1130514567882424352) (lf 16175079569) (lf 16175079569)) (node (lf 2105565) (lf 1071941381092065306) (lf 2105565) (lf 2105565))) (node (node (lf 7822230218758660702340) (lf 7084387479601361141788) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11216124826914795126800) (lf 8265096220299510841420) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 51683154083866) (lf 16442523696) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162407) (lf 104465953243198) (lf 3162407) (lf 3162407))) (node (node (lf 981886983818403986) (lf 9150449846254446313516) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115691405471) (lf 9150621013826612281444) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007331) (lf 7969660047360073564168) (lf 15504007331) (lf 15504007331)) (lf 1116987273641295883))) (node (node (node (lf 1122313) (lf 1026943867054456843) (lf 1122313) (lf 1122313)) (node (lf 2885984291) (lf 8855473082258443518004) (lf 2885984291) (lf 2885984291)) (node (lf 981897982156300482) (lf 137998642249748) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023669) (lf 7969714097152671875092) (lf 2023669) (lf 2023669))) (node (node (lf 1187977) (lf 954846691000483864) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 8855301948771138011194) (lf 102816082665643) (lf 102816082665643)) (node (lf 48384216547348) (lf 1130525563267301412) (lf 48384216547348) (lf 48384216547348)) (node (lf 17248952545) (lf 8781650066171335786528) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143619768329) (lf 8855392004271011168284) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482805) (lf 1117004865827848268) (lf 1482805) (lf 1482805)) (node (lf 14832853205) (lf 138004682702958) (lf 14832853205) (lf 14832853205)) (node (lf 3309887) (lf 972881979022819390) (lf 3309887) (lf 3309887))) (node (node (lf 121506572230797) (lf 1008900881645305900) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231119008) (lf 1130493675550572552) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 61029942616103) (lf 101164197134344) (lf 61029942616103) (lf 61029942616103)) (lf 14227767303)))) (node (node (node (node (lf 286731) (lf 102261695397899) (lf 286731) (lf 286731)) (node (lf 6375858207) (lf 12080463924) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150469) (lf 1130484879725854732) (lf 55530505150469) (lf 55530505150469)) (node (lf 58830516477995) (lf 666609717644263436) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000834017453136196747268) (lf 136347495776267) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10773348923200854310916) (lf 126456722931776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8707854107422429315212) (lf 1130493676758532122) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 1071938082557460500) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 9150666008041444212760) (lf 29139004497941) (lf 29139004497941)) (node (lf 129753983303844) (lf 1080966172667363386) (lf 129753983303844) (lf 129753983303844)) (node (lf 1777753) (lf 1130534359494672422) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 1071957877524906022) (lf 3326217) (lf 3326217))) (node (node (lf 101715631349897) (lf 7527082324569524437036) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711688377) (lf 1117009263874359380) (lf 16711688377) (lf 16711688377)) (node (lf 15101321375) (lf 138002265882694) (lf 15101321375) (lf 15101321375)) (lf 3342697))) (node (node (node (lf 873787397950718084) (lf 954875280248963148) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 35736342732817) (lf 8412634130898297126964) (lf 35736342732817) (lf 35736342732817)) (node (lf 125907840311429) (lf 1130511268005314572) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856897103) (lf 7969759128750899150860) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 385041) (lf 9150359763266782461976) (lf 385041) (lf 385041)) (node (lf 125906229436549) (lf 131955623329876) (lf 125906229436549) (lf 125906229436549)) (node (lf 1843407) (lf 1130534358689366042) (lf 1843407) (lf 1843407)) (node (lf 1153058410315284696) (lf 972859988790263830) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 99516339658901) (lf 8855247889082935050268) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 8855419045659984740416) (lf 12819226795) (lf 12819226795)) (node (lf 16711884953) (lf 16443179056) (lf 16711884953) (lf 16711884953)) (node (lf 3277079) (lf 1071950177185087530) (lf 3277079) (lf 3277079))) (node (node (lf 102815008792731) (lf 126455380754476) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816351084699) (lf 8486529217773582450784) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304993) (lf 138003608305758) (lf 15101304993) (lf 15101304993)) (lf 1116976278524854283))) (node (node (node (lf 11074117765) (lf 1080980467862077524) (lf 11074117765) (lf 11074117765)) (node (lf 123705863938193) (lf 8855419039062914973748) (lf 123705863938193) (lf 123705863938193)) (node (lf 58829979623499) (lf 134700106907668) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129789796400) (lf 972854491232124940) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 927837191354318982) (lf 10201415704) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11141415048) (lf 136354743648356) (lf 11141415048) (lf 11141415048)) (node (lf 1745107) (lf 137999447556128) (lf 1745107) (lf 1745107)) (node (lf 1153058959936815324) (lf 747685506053357600) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 10256524826167014998022) (lf 8412553052910864777244) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1466419) (lf 9150539935839179931724) (lf 1466419) (lf 1466419)) (node (lf 122610379350171) (lf 134702926594110) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309863) (lf 104465953521726) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236557) (lf 8265096202707324796972) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299262110) (lf 1117019159479009382) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57181383442500) (lf 7010438362724686807048) (lf 57181383442500) (lf 57181383442500)) (lf 1026919680147488820))) (node (node (node (lf 1188963496369373188) (lf 1080987063388209163) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11208532131) (lf 9150666023434607001652) (lf 11208532131) (lf 11208532131)) (node (lf 119860593516738) (lf 1130491477466808342) (lf 119860593516738) (lf 119860593516738)) (node (lf 2007219) (lf 828752501322055700) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 8412697165899917639704) (lf 1812111379) (lf 1812111379)) (node (lf 95669055742114) (lf 8412670162993851039802) (lf 95669055742114) (lf 95669055742114)) (node (lf 121510330671253) (lf 1130534359360454692) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 765702103586127908) (lf 3162371) (lf 3162371))) (node (node (lf 48930482233365) (lf 981870487788011548) (lf 48930482233365) (lf 48930482233365)) (node (lf 29140413874196) (lf 981901274113589332) (lf 29140413874196) (lf 29140413874196)) (node (lf 15101305037) (lf 138001460543550) (lf 15101305037) (lf 15101305037)) (node (lf 3211591) (lf 1071961172301643838) (lf 3211591) (lf 3211591))) (node (node (lf 121506572181645) (lf 1026915280154820652) (lf 121506572181645) (lf 121506572181645)) (node (lf 4765294659) (lf 134699301601288) (lf 4765294659) (lf 4765294659)) (node (lf 4353927054535982596166) (lf 972852292208869384) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 15033491552)))) (node (node (node (node (lf 548899) (lf 954868683179196480) (lf 548899) (lf 548899)) (node (lf 14966595743) (lf 8412553066105004310580) (lf 14966595743) (lf 14966595743)) (node (lf 14295802051) (lf 1103469879031496716) (lf 14295802051) (lf 14295802051)) (node (lf 58830449360938) (lf 828747003226963980) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 95118293049477) (lf 85772107743256) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517413499043) (lf 116561923440716) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449731147) (lf 137999044444186) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 738672806958759958) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004465157) (lf 7527046286976412385308) (lf 29139004465157) (lf 29139004465157)) (node (lf 1433647) (lf 8412634137495366893632) (lf 1433647) (lf 1433647)) (node (lf 66526963769369) (lf 138001058709546) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260685) (lf 8781559997477323096102) (lf 3260685) (lf 3260685))) (node (node (lf 7969822186296669536392) (lf 8412526040109193527340) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1531963) (lf 8855446081551400173658) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 16845176902) (lf 1843297) (lf 1843297)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 1026932871938015243) (lf 2483101701) (lf 2483101701)) (node (lf 87045020344130017658339344) (lf 9150503893848021368884) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027736546106338197510) (lf 1130525561656688652) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960495) (lf 909804095509233676) (lf 7449960495) (lf 7449960495))) (node (node (lf 647215) (lf 8264952076524132401176) (lf 647215) (lf 647215)) (node (lf 1324114368157466630) (lf 126458467762266) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1974477) (lf 134700912214048) (lf 1974477) (lf 1974477)) (node (lf 1153058410180837560) (lf 8191264178321450680342) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 117110136316053) (lf 112160655638556) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 9150593972437638709312) (lf 16040583343) (lf 16040583343)) (node (lf 14564368537) (lf 134703328297008) (lf 14564368537) (lf 14564368537)) (node (lf 3244315) (lf 118759604551728) (lf 3244315) (lf 3244315))) (node (node (lf 120409073885339) (lf 7084387488397454164012) (lf 120409073885339) (lf 120409073885339)) (node (lf 1126002723126591642) (lf 1035951066711900256) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1859683) (lf 6051162634893771505672) (lf 1859683) (lf 1859683)) (lf 864776899422322716))) (node (node (node (lf 13221798021) (lf 1008926172358901850) (lf 13221798021) (lf 13221798021)) (node (lf 7084274890716363292816) (lf 1008905279691817012) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 99739700883462732043010058) (lf 1103486372243030036) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140753663541484) (lf 8781559983183671934988) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3288473613) (lf 8043645190834743672856) (lf 3288473613) (lf 3288473613)) (node (lf 32438747504683) (lf 16107044970) (lf 32438747504683) (lf 32438747504683)) (node (lf 1794259) (lf 1130496975964553252) (lf 1794259) (lf 1794259)) (node (lf 7449862207) (lf 972878685319921696) (lf 7449862207) (lf 7449862207))) (node (node (lf 10268893331) (lf 864776897476165660) (lf 10268893331) (lf 10268893331)) (node (lf 3959840803) (lf 8855446073854818779212) (lf 3959840803) (lf 3959840803)) (node (lf 122610245001371) (lf 16845832262) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244331) (lf 130854232637510) (lf 3244331) (lf 3244331))) (node (node (lf 17594132414476) (lf 8855392013067104190508) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356162593) (lf 1130480481410842632) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307497435301) (lf 7010483398720960593928) (lf 130307497435301) (lf 130307497435301)) (lf 1080962874132037643))) (node (node (node (lf 1187977) (lf 125353386131556) (lf 1187977) (lf 1187977)) (node (lf 11476983971) (lf 119859250413626) (lf 11476983971) (lf 11476983971)) (node (lf 42336164282380) (lf 137998776008726) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023603) (lf 828755799856988180) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 8486511163792654336024) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 8412697184591615311930) (lf 1417261) (lf 1417261)) (node (lf 9003002017000365523092) (lf 1103486373450989606) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227907) (lf 972878685588357156) (lf 3227907) (lf 3227907))) (node (node (lf 84122774184073) (lf 9150593952646429409308) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973625493) (lf 8486511196778003169364) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832738461) (lf 1130525565012131902) (lf 14832738461) (lf 14832738461)) (node (lf 3342663) (lf 111057654333510) (lf 3342663) (lf 3342663))) (node (node (lf 990878240020267148) (lf 9150620983040286703660) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644392003) (lf 1103486371437723656) (lf 6644392003) (lf 6644392003)) (node (lf 1108016365720846502) (lf 5903624713299868942348) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 15301640203)))) (node (node (node (node (lf 1335429) (lf 1035933476472012864) (lf 1335429) (lf 1335429)) (node (lf 12819095703) (lf 7527136372163099492404) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 1130494775330652172) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676941) (lf 8781343810401557757964) (lf 15906676941) (lf 15906676941))) (node (node (lf 774704907479523460) (lf 6641602569237720039448) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11611185285) (lf 13691076684) (lf 11611185285) (lf 11611185285)) (node (lf 1695947) (lf 1130511268944838682) (lf 1695947) (lf 1695947)) (node (lf 66528440295513) (lf 765694404723032086) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 83418980732527781374738436) (lf 8855211860285916020764) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 8412670166292385923136) (lf 7449485359) (lf 7449485359)) (node (lf 1777877) (lf 138000118366250) (lf 1777877) (lf 1777877)) (node (lf 3244303) (lf 101166478835754) (lf 3244303) (lf 3244303))) (node (node (lf 32437539397651) (lf 9150395803058917769260) (lf 32437539397651) (lf 32437539397651)) (node (lf 32439015923739) (lf 8855464095949909688410) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510329888) (lf 1130525565817438282) (lf 6510329888) (lf 6510329888)) (lf 864774700399067160))) (node (node (node (lf 2483200005) (lf 1117004865827602443) (lf 2483200005) (lf 2483200005)) (node (lf 88521357631641) (lf 8486457135990288580660) (lf 88521357631641) (lf 88521357631641)) (node (lf 1777861) (lf 1130485979774369812) (lf 1777861) (lf 1777861)) (node (lf 131957436235950) (lf 101164465569804) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1433745) (lf 102264782405656) (lf 1433745) (lf 1433745)) (node (lf 15503581351) (lf 125359358771296) (lf 15503581351) (lf 15503581351)) (node (lf 16174915729) (lf 1130507970812559392) (lf 16174915729) (lf 16174915729)) (node (lf 2056429) (lf 7010483408616565243930) (lf 2056429) (lf 2056429))) (node (node (lf 117110136283269) (lf 126454307012636) (lf 117110136283269) (lf 117110136283269)) (node (lf 62126769446957) (lf 1035933474525855808) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232909905995) (lf 138002265882672) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211553) (lf 118753161953328) (lf 3211553) (lf 3211553))) (node (node (lf 120409073868947) (lf 7527136367765052981292) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362592303) (lf 1117015860944126048) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 828739306377019400) (lf 15504023779) (lf 15504023779)) (lf 1116978477548142603))) (node (node (node (lf 581639) (lf 1080983764853276683) (lf 581639) (lf 581639)) (node (lf 8265006124671624741008) (lf 1026919678201331764) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 113813212455107) (lf 137998641971220) (lf 113813212455107) (lf 113813212455107)) (node (lf 811091) (lf 828747003763834900) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 8265060162915189489688) (lf 9731940489) (lf 9731940489)) (node (lf 58827831894059) (lf 8043645209526441345082) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569875) (lf 1130507971080994852) (lf 14698569875) (lf 14698569875)) (node (lf 7382745150) (lf 972865486348402720) (lf 7382745150) (lf 7382745150))) (node (node (lf 1253401) (lf 918820093004709916) (lf 1253401) (lf 1253401)) (node (lf 12148170899) (lf 8855464088253328293964) (lf 12148170899) (lf 12148170899)) (node (lf 9224371956933029609626) (lf 134705074077790) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244337) (lf 130854232637544) (lf 3244337) (lf 3244337))) (node (node (lf 88521223397517) (lf 8486484153190006341676) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389089) (lf 1130488177992351752) (lf 106115691389089) (lf 106115691389089)) (node (lf 9003074083391570215076) (lf 828753600028393480) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 12482723851))) (node (node (node (lf 352267) (lf 1117018060974129252) (lf 352267) (lf 352267)) (node (lf 15235113123) (lf 12483117114) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 137998776188950) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 972878684514615316) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 8486529178191163850776) (lf 14161207443) (lf 14161207443)) (node (lf 26941055082509) (lf 8412724206189379584058) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967054487) (lf 137999849930790) (lf 14967054487) (lf 14967054487)) (node (lf 3293443) (lf 855774093852000292) (lf 3293443) (lf 3293443))) (node (node (lf 101715631349911) (lf 9150611967044938924060) (lf 101715631349911) (lf 101715631349911)) (node (lf 1098977826827436180) (lf 8486529211176512684116) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510338127) (lf 134703328313412) (lf 6510338127) (lf 6510338127)) (node (lf 3293515) (lf 1071967769371410506) (lf 3293515) (lf 3293515))) (node (node (lf 2214846487) (lf 102266661453876) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 137997836664840) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 666609713886167052) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1106026))))))
set_option maxRecDepth 524288 in
private def p36416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e0149063005a007c35f83330f820c3c0cf86bd0d761ae415e83cb20360f4c1ea80a3013e032c0fd8223043e085423881cb08de0fac163865700160b6463b8c7118da320464182f90c1a15044f042d980b641ec30682d913f218b44f942d98c1a125c35c82d905f2323c6738ceb0a82192c5d442d99972325c5f88d4502ce036416c400b801631d283dc32500fe34fc6718cc71b3e0be406e849d2059002e65a8d131926349469080dd063e01f4078849d0a82002a3e0c6bb2101067e35f86bb0f82067c83d8333061e420613b82f4a0ff178c21e507b833e1f0435f86bb20f607ec187907d865e0f4a83dcd4d033e343c3e082f70d7e1aec187832f05ea00a48318caf00fa41ec83a80dd19a241ac6b3507b8d760cbc17a80252036124480f80cf044636c283ac31b00ba1aec83c902c833f067c0fd90750f820c1c696807f1a9a0c641118db1203e087c644805b042a334406e80b90e361bc43ad82f7068a1aec83cc3d50795067e35d819f20730ccc1e9419fa0ea1f046a690791816036c1838d2d1a1e09a402e9039039640c4657804f2036028418c807f05ee1aec1e583d5068a1d6c378848708fa1bbc3a98d8b1b4a0b8401c83f1033e006281ec6b9205a407c81e505b83be40c281cd03920b641e4605505ba0aa0ccc68780c51a9a1aec1e583d520b541e61648d66a0ef1e543a35075a0e21f02839c7970e6941c635f86bb06220c54197906ca0df0c54836c27105e9419e3ca876c8efb1cd437ec7970e39002e0d487350e721bd437e871d0efa02e400584568f831f046b342d981e2016c03f86bb0d72419c05c82d705b2069c57d87330afa1bc439e8238a0cf03c402d9066a0c302e4813873ca0631aec35c81c48f8340fc69687c100c20314605906b19a240c46a647c1a0c241ac3e08d4ca0d71aec10a83df079d1f0681f8d2d0f820be4677906119a20b24605903180b20374818831900fe4154111821f043636c46448caf203e059c07890698172419e38f90658df21cb40a8506384364032830c7c1207e34b435d80bf01920ccc6878d4d05f20bec6778c3d009e027c0e583cb07aa0f7c668905b0592302a82dd05b02be05b40b38c6b1912417e079815ca0b70374818805d046e1d0437c870900e1416615990578e5e1e443a65049829e01a481dc72b0f2a1c12812c7970e511f0635d904907961aec1e983d5207e34b435c86bb20ae26e44f082df0f8240ec03f80bf019a35348128cd107be359a82bd03f1a5a410c1ea904920761ae403f90571b62415405f80cd062e0ccc6878d4d00ba416282bc07f20860f5482b904920761aec1e9901f0d72033418b83332082343c6a68caf00ba40b42a080d720b6369282ec47d08d5416e235847d1879415e821904f1b62322402d904920761ae41ea9057017e033418b832f1a9a34b403f9059a04a3e946685057a092415635d83d2a0a71cc413482b320a31c043a7504f8af6413633d86710a19412e2dd8610a09319ec33890478446087c28650458e9e02e43808722a0871aec1e550418d761ae4817503f8d760cbc178503d9f4a36c281dd031207333446b390378d7640d61ef83caa06307ec35d86b903fa07fc818503384d20aca818cc89195e40be07d81c8a05b0d14815c0b920531d6c813c7950e35409635d86b901ba0d143ad87610de21bf438d87430172407c6d885950b2e08ec0e59023038a32ba811c1cb039a073c6358c3d2043013404f501f8932366a80ec6bb018603141e9501b8d76406605e9017817e0f4a80ac6910db5404e34a86daa0231b0433d8669084e13c2807c2a51fa5403635d86b903910f3634886a287970f3406483caa0171a2c210857309e1402634585210d6509ee13c827b0d093f8e2bb8fe2a00f1a1c29a86aea00b094c1f550038cc6151a800c6910db93ffe26280ce9ffb1a1c37086b09ff71a1c37086ae9ff309d40174ff38d0e133c2908ff29fef13342a3438b825e0e2a7fac23507b53fce09e84f287171a1c1ad838b06f53fc634584cf0a4615d409884f29fdf08cc1ed4fed81d20faa7f5c6870d5d3fa635d83b3076a0d841774fe7805200ac2e440958aee025412781f49fcb09fc19882ee9fc7093404a81f49fc30cb41774fdf8d12176436684f09fbb09cc13883b69fb70ecc1db82711fb30cbc1774fd78d8e15b412d8259042a0f927eac37501ee05027e9c68d07060de27e8c1751f9f03cc0a04b5f96be3f367e686010c0e2d927e6cb690c062d8a5afcb6116be18145ad4001800e000418d82b51f970d1c7e4c7471f8f1e543ad43b78d760eda7e2c0bd018216527e1c0c1019609623b9c7731f831e443974fbf86b60de27dec2170b293eee063802e84eb09cc13a86849f731a643574fb78952033a35bc6e50d6d3ed62be859e82fb0394109817d04b13ece29e8fa51f513ec6079814284c302ec061825c84b7098405e825a9f5f14e435b4fad8d0e1ada7d5c0c904b9142e28586750a0916ce2d985af0d9d16a62d485a30d9d3ea66008541180d3e9e34682a50bc13e861fc8fa09f4b085c2d58fa3894216527d0c47b093e119a7cfc2af053600ba7cec5170d493e6e2bb86ce9f33113c2a24f9784ee0bb27cac44f0c293e4e2b786ce9f23113c2a54f8f895e130c0674f8d8206070a7c5c4d309aa00ba7c4c6a50cba0daa7c3c277065a0b027c2c33f0601) (ReplayFast.packedGroup 6 0x9a44fc82e30e921e5c3aa5099a1321d2a871c25107d5438602e89f8a18b1aec8628bcc9f97340460089f901b63f2a86fc62b0e7143760fe81cf0172022c86dc71b0f2a1c4286cc0e3090e42de02880a29a47011404f4d058d7618ac5854ce58d761ae45d28b0d0342260a4fac6c1008a011c0fb40ab8016433c33886790bfe067c054831f19ca41c481f80ab184633c468f80d709361c045f680790d821afc35e867b0ce219a422084450cae34a43578d2309e2192c5c489070a2a2f42380c03320fa01b415a8705002e1bc43b684368157087c8208ce520e240fc844800b0ce219e42ff819f01520c7c35c80ab1a0a1c0424f846b096e42dc17d89f393e618ac4fa50b7a19e307c6198bd713f2126c83e4d0580f23412672c00b0ce219e42ff821f208202a40cf8ce5216e422486c870120bb127c82e4701863e1ae485d870101ba036c5f18bdf18023ecc3068ba2a177125c24d8d8e8e03433c35d86b90e0233fc6508d8f13f218343a58b0b17461be40d190d08e03436c4fc874f20fa1c0460087752175436e35d86b91922340430683f316162e8c21b81a30e071ddc05c87030e4941f63a3874f0de21c04382877520f9436600590b7219e067c054831f19e2347c5f6849b01b63604066905d1a420fcc21b876d0eea1bc438087050e9e01b400382b4a1af1be4868c71f017142de10f90c8a11f02e438d871f0de21be4382877120fb423c0364ce5801619c433c85ff033e02a403c90b71a0a33926d4c7930ee136261978d169b03087c82a4ce580f2087c054819f0d7e1af435d8441088a195c672864b20fa34a2672c6710d7a19a435786c10cf613c435f86790bb21aec4838bc517122f4428a8d231b52360419782f10b9a0c1c6724d05a19e19c433c85ff063e1b0435f86bd0cf619a422084450cae13c43578d890c96241c8688b8917a21d6c28a86f11a0a1d1c4fc4d89a19e365c6c48d0b09360fbc86ac9f9086e434e3a787870ee9434635d8bcd161a0b741a350cf80ba017c67f50b781be002c33886790bfe067c05480dd210e42dc35f86bd0d7212847d2865720ba333c663864b0c1a2f3285bc21f00c61ae42508fa5019e0cbc65a50b3856a42c613182f4a10f19ec33884450a05116e66590371ac102ae06e80ab063e116c4fc8cb3206e33d24fcc2690569116e06e80b101561d3c38087750876331481b8d568153002c0cf8cf32162421c05480d12166087c8648d1313f20114134821f2082325c19490b70e921d3c37a870108b61dd46a290cd894241ec02e905d1a7e432e69e90bd8bda42ea85bc32900ba42da4fccbf101b232e481b82d088b741ec3aa877b13f2417469f860d0a820b8c22d82f708e2028a82ec6b920b942ce84390bd17e203648598cb8a17f07a412b50bd8016067c85890bd2192421c0688d31008a33cc68986bf0cf219c433482c90bee352466d85db061e179c85f80a2a18b0b7458650bf890e11f469c8d3f0b9a18345e150bd98ee421c06880a92162067c83d800b19e60ca406480cb0436085464b8cb901e203645f8909f059235242f390bca13f1af435d909ea17b011402e86bf0d76336c13282b50e921d3c37a87010de61dd485e802d07da0bd400c830f0086028c2438d38a17b1ae42378d3f1a7a42ee1f9843ca10f067c83d800b19e60ca402e86bb210e03240fd821b192e01f405c871f0df21d2c6a485e7056a098c13482f51a25421e858800b19e6067c86290c91a2642ec84390bea17709a4194805d216e410464b907b0652017435c874b0df21c7c05c90bb041242f465c50c98d7641f2863c5ed086d431635d807d00fe325c689900d065e430e01482f4a17f41ec194805d0d7602e438f86f90e960f4c1978d1304d242da85cc32f05e942ce35d90b30795421e85d9087216b416c65c50b1833e41ec0058cf30652017435d86b920e2309c81f807b1a260f2c85a90b9216202e41e980cd217632e485f8c77210e08348188d45218309442ca50bf8d72410464b8209217b3e946a250bb83fa07fc64b904118ed42e6134832900ba1c7c37c874b216f0ad42f38d48a16b1aec1e58c2701aa32e4859c3df1a6142c603d81fb042a02e406a8cb8a0f7126c69e49f9893a127c69f8d3d0c1a0fcc2a0845c80171aec199800b03f60f4a39cc9f50c6627e2005c19f0e72002c19986bb20f642b610a83d2a0f71af435d909f064a01fc19986bb05860b1c1e583d307aa088c10f90ad216242bc60c8c11183a41ec5eb50b19972336c5f8907b18ed42be03f82fb01ae4232856c49d2157126c6c94739801641c481f8333033e1aec39c83d2a15303ac07890631925429e03490a5800a053a84ad0950171428e04483450e2642863cb875ca12f127c067400b80160b0c35e86bb212e085484fc3eb079542763c9872c96832d0c3198b40a1371cb484cc7930e3d425e1999054a12b1c8c1a490938e021d8a848d091195208346365091840a0824641508f801210da846c31f205a016c845c05f18fd422603e807f1925421e64b820518ed4216649820518e9420e66e82f91a2d42063ca872aa0f7016c01b80d902ce409e03480b913c3409c382400b8666002c03286790ce217d41604739842a086c10f822303f6344c6498c751a4a32d418f807d00b6127406e80b90e361bc43ad831f0d760f2c1ea834b0c9634a216cc7910e71)) (q (ReplayFast.packedGroup 6 0x360685683ea869b40fc35d80a9066e41ac6c09055019607ec10d82230c8e190c8448649218a0b1c5b183cb07aa0d343af87930e1243a463a8bdd18de320c18c805921aa40aa874cb6300b643a465a8ccb198a0c6424c902aa1d3016c8768319205643548748c06a1db016c5f690e982ce01c286ac499092a2ffc7e58d8ea18b19e433885faa183126467f50bf81be348a857c0f520c5408605e9020a13f427c8578c0f039a3052857c1d3039e310284fcc43191a074460c4c47988e058463850918cf219c482a80cb211b17ec323508580c6087c0ae507981721bf43aa50758f2a1d4a5e6cbcd21fa308a81bc5a50a113f2e67a8c7f0066059c0344d1b8d7211ac67a84710066022a685c7930e95341663a8c4d17da33ae0b1814e99af036c06b8bd6979b0bfc17d8cd6961b1d044f9c7930e11221602e90fa8e03183468046f982ce08da37ac49b19fd1bc602d9084815703ac0788bcc81531aec1e586f100161bd4680819f015202ac380907519e201fc67f849b0ce219e42ff90f518e61be435f86bd0d760f541ef8cb303fe423432b8d0b05ba192c2f28b0c8e0333fc24d8c730d76427c1e5821521ee0f54066832f21da33c485790f28de302ac0cf80a9063e1aec35c805d0de2427c1e590f7019a0cbc380846f00560fb4831888518fe31d424d85ed21a922161ea8d171aae326c24d8205215e417461547018de21bd46ad46f180ba1be437a80ab033e02a418f800b0d7e1af433c8671206e1bc416486570bee1c046408c011b46192c2f3890702ce331c835832f1a4243147e54701859243bc38089f320ba41c239cc35106d51c0687790751b120c7c380864b1a0a0b746944701a06e01744428907218a18d45f68d1f18ea44240b18cb5189a1c0410a906b07be308c05f90be8de31be437a80a90016067c35f86bd0cf219c432b85f70de2338c67590750c96179c1878cd7218a27ca378c6790cd21afc2ed82cf0de241d418787390c9618a469482f913e51ce639c82f905fe347c6118d290bda037c0228bc50146173423f8d1aa0eb1aec35c90748de3099402e831f0d7e43c46d19079056a27cc3258747061e1bc4197875b21ee0d1c06e8cc6a0f30bdc17c903f1a4116c607485b104bd362606d80d720ba2f5a5e6d06319211be635d83cb0dea02ac35d86b90df22f34640907518e92f3637c86f5015602a4005819f0d761ae45e68d8919e241d619782f5005a11bc6cbc0cb07a5362683a8d891b2d41d635c805b063e0f7c6cb80cd065e11bc68f8cb500560fb424d85ed01ba07fc831843d0ee2422486b4d978d7619ec3388ce587a6088c2864bcd8d763484680832f05e20bd487b82f70052331c83180dd03fe32941e9807d044641d424e8d9e8df31bd437c8d5b01561be484f90f7019a0f540cf80a90d7211bc01590630d7241747d29091179a33d46c9849d215d2f3624d90af18551be603f80ab0152002c0cf86bf0d7a19e433883df0cae17dc5e69101218233940ff80dd0df2126c6cb4cf58d7211ac23e8c32979b342c3258cff0bca2f325b1c0dd01b62f8a37ac0a90016067c67a86f516c6183483c80dd20860f7c6725079833e2d8c30691070dea33d424b808101520c7c00586f903f607fc102907905f633941ef86bf0d7a19e433886570bee2d0419f8bcd0bce30ec82d8cac96832cfc3168b40a0f309a435d82e30ea61bc43ad9079068940de35d838d0795339635f86bd0cf219c432b85f72182333a37cc05d063e1aec05c871b0e3e1bc437c875b0e9643a44fc4b63a20e1bd467a805d033e125c04080a9063e2d8c81f8ce5206e32d40ff80b90e3e1be43a5910917da0b246948cd70bce099415a510980ba07fc05c871f0df21d2c38d86f10e0a059c03480071a52179c15a5037a06e1bd2842c0b90e3e1be4396815499cb40fc06880dd01b6035c65a8bed184608541ef818f008a028c25a825e96c7441c37a8cf500ba067c24b8081015602a418f86bf05ee41c45b1830f059234a45f6864b01b640ac0fd81ff210a416c65a4b63a0e20bdc8838cf5033e125c04080a900161afc35e86bb0d7219e4338832f05ea43dc0149063221241d406e8c8d0cae17dc667864b0bce2e946728bcd089e02745b1510983fe0814646510799ea067c24b8081015602a400586bb220e31d419782f105ea43dc17b802918de418c06e8c6d03fa41d2883c60d220144163aa9103a1420d1a880c6bf0d7a19e433886570bee321c860c64b0bce2f3237ac0ab18f2427c87b80cd042a1aec1e586f5040a083435c8c9b2182358237ac0ab213e43dc19786bb0ce20f2c1ea8215203633d40cf8497010202a418f86b90cf6345c8578c2b20b6326c0788fa51ac2150437a80db17ea43fe22285068deb017483a80b905ee0be438e8cdd0dea013c39a809f039606a287ec2f9183940d656b862d15a133d6005903519e943ee01a8068a1db1ae4102820d1922341c860d0c1206140d600586bb21da40d465950ed833e002c05480ab18e6016c24b8081063e1aec06e81ff01721c6c378875b1a16192c87650f78d7642b2878cd010bda363a055c0ab21e243da87cc7970e2540ae8158346a1ef002c0cf8cff0bca342a87ac0d721e7417460f50f18156067c877c5ed0bce365a876d079069543ae64885e7195943a61e583d50c5a0d2a873c0e3009e027a872c07f00ba) (q (ReplayFast.packedGroup 6 0x359e67782c31acd41fe01683ed20fe0b02858c0c90d7640cc15990b118e9454606486bb20660acc853d0b11969412602c90a70f0e1d3c1598013000e4122853c0590e1a1cc4853514f893a407a84cd0990571453635c86bb077a29da88fd041042231bc10d8c7b07ae0874641914b03f6032405c871b0f2a1d6c1a58649223d452e24c8c7ea293427439b46fd803202e437e86f28eb31e1c3ac51478d76336c8368d12a28b32bc1ce8d2ca28711bc69f514184e20c4289fc0f321091dde3b48776a1b7436c05c477d873a02e43be81a6a27b344c1ce8d34a27710647cf5139961a08da89bc9f30e2944d6078814ea2670e741704b9b9736113c5ad513180fe0b82872d0e5017144be1de83d8a25b1aec891512b80b203640ff9129846e053c84e8740a24f143c2da51258eb21e1c38c512384ee0cb417a51218f0e1bfa88fd041019608743218c830dae32224f0c9e100d5446e00e804503f2071a830d061047543963c88720a06b189c2ff4c15899a145427347ff8e4602e23e0cc9d208231ea3a9c35106d9047635c86bb023a30543ff9041206a34d463d805b0ea632fc06e81ff21ca0324065821d1aee446c68c82f50f8200b467c846f063635c40408495205619243219119a23235f288dc0dd00fe0c6488d8d7d0c861924815911d893235ba88dc49d22354396820903518f61d4c65f81ff00b634d436086b90d7607240e28029004600ac07a81f9223e3464872911d1afa446c248849708de35c288dc31900fe037488d511d8ce219ec88184a90a19440e07180cea1cb34d468c831900fe037435c80cd08de35c488e833519f2439413485e305c618f43aa86492205447669a8d19063201fc06e911d1af9447e8208c7b03fe037402d86b90d760b5c17a809d019a0c5c198846b1afa35c4040911d892e446e81591198c9635ea3a9d035208231ec02d8d350d721aec10881c9038a416c014802b01ea072c6168c5900f6035c01d80890e261c443cb87950e3a1d4c88c82f5019a0c5c198846f1afa35c424b80b91f4a08346bb5119985a01ec69a8d1906320b8c134826719f2337c88bc2c31aa1444e69a86b90d7a1aec1ea83e9042207240e2905b005203d40e58c2d18b201ec06b803b01121c4c3cb875d068a0c5c18c911185ea346281ac6b90cf219c435e86bf0d763f1c4d8909107ca0fa41c782110392071482d802904a20c4418a82f505860a8406683310bee165432b86b915722b645618acb15a240d42be86031f053f1e1ea86bb1f8d1ffe60a86bb193a1ffc1ea8fc78efe29fa3ffc11d182a32744d88c97063a1af435f909107ca1ffc649908922260c3c64882c904d22f7c17180db0ea63f1c1a247ff8d7a305464e909107d21ffc1989110a22b0d441d350918d764242888ccaf0d721b5c7d28ca8a21f1aec4dd83bd13851ffe60a811d0d7a4454648910f0ffe44441f451158f82444e35f89b1061e0b0c64d47ff982a1af488783d50ffe0fa2888c6b9042e09146548ab90afa2b0a3ffcc97182a327418e811d0d721ffc88487470f2a1d6c1a280d1019e128c7d28caf0dae32a2887c6bb14fe30543bf8c9ca213017435d9033056642c464950918efe2b9260ac11d21fa325c60a80a9220e424281fc0cb21d130561a691070d7e1f0481f82c3061d1dfe1de8a90823b047435d8a7e8e5309441f447278f261d2c81944599aa20b0c66f82f91a690f9e67a8d7086b335c424b8d7c85af1aec16b435784360f4a16bc2f305e200a4064900c823b04741dc82d7074e0d5c1a88359077a0f9c8848a9087cf19a435c867d0d7a1aec5488a0f07ce0dec10880f503910d6617b86b90d76324c17982f1003e00b41388277017e033418b833108de323c6488c97195e329417f805d0566020424b8c150e9e028c3c384710efe11641f88487193d0b5e17b82d706b20ef43948c9b0e4e0b0c5ef8c91192e016406d903305f61d3c60a8787009e1c3407180a3090e327c7e5c03900d91ca66478c9b0cd219e435f85db15222b2c145910886b30e641dc83bd06b20a0c3948a9106d64422394c2830cd21ae433e86710d7a1aec54883e704221ac40e481c515b203d4124825106f6233c5618a0f0a2e3e221acc67d06b23f4c54843598cd219e435f8a0f06d60a2c2ed8aca823b0e8c1d2835906a20b5c394811d21fa2f7c64d87278592325c17c8c8e823b0bdc64e8bf9208231ec8878c2d01be348c88581df18b232fc0b0904118f6037c69181df197e07fc8858c5900b6053c395872f0f2a1e44393874d023a40cc01f8cf9058a337a394c6b90d763f2c64e904118f6444465f82110392416c07a8c2d18b2034c0b18728a223410463d80d902ce1ca2820c21920811ca6886805905ee01a438387970e520474616910f85f634d208ec6b90d76442c62c811d039607140e380bd003a027a885c6b90d76442a886c6b90d7600cc01a8c2d18b2442e07a81e3038d3f2e02c807f0d76441c87e910b079e032c0fd821f044608546368ca9191a03640b3814f0e561cbc3ca87910e0a1c8405c8499092a3f2c652510b993644261c18a0ea20f0cdc0545101866e415287ec21b21f71aec054833707a543d61a883a2a1e7324c3068ca49f533ea45ef50ef8d723e921a6c34d207d43a633c86712119435625180cea15b0c6418d8cf0a0d712a42ca503f81520cdc35e86bb2086) (ReplayFast.packedGroup 6 0x34941ce90ab168234941349159195201f40fd80cb00b21ae405c871d0e3e1e5c3c987550ee20b943068d9f08de364c1f690c696834564654807d03f6032c06480590d721aec17a802d04e211bc6738d9f006e125c67d418d8eca02ac10f8b4118da0634822821f0dae4442822c49d03f6016403e80b90e361e543ad821f207a1b5c06486bb1a3234d417882f70c5a0d1a810c5411a7d31b6055821f22b21b5c64e4b418d7a02ac10f821307d212748ac81fb00fe31b46488c9d191a325c13483d71681346e3b8843699f702e438d87950e0a01b2647c6d71a3131b624e876503f6016403e80b90e3e1e4c3a587710e3a1e5c3bd871b0f2a1c440558213043e032c35c8c6d08d611bc23883ed07f241746478cfb204230cc0e78d1a99f701f467d8c1f0072073c045502180b23f262f689f8991f016465990c7198931b603e849d0d721aec36b8d710a82183457d845d073e1b4464747658156084c3a0c0d901b632e2055c3bb015645640fd805918da31cc641807d0e82452c7e48c8906521d948104fc98156456463683bb1906032c0648c7322961d0403e81fb00b2191c2f18fc9207a0c6c63b503da08a0ad2810c2b50e9e1e1c39180b91f93036c63b4c8f87ea0fdc33243bb815608841118c7b042e31bc1dd83d718ed1d962f68c7e8e83032435d826304d20bd463a43bb80b202ac110822318f645646368c73042e31bc06c832703f6032435d90b10e8e1d2c3ca87930eb61d941e1839d18ea0bc417b834518ed02ae05583bb214a429c3a08c8e8e6307ec3984c8f991e03c419381fb00b240846a2913504ca45e269cc49b19891d0605583bb214a429c647832700b2036c7e48741204234e46d85021a042323a69cc07d064e1aec69c8d25073a413c53f4d3983f6032c06486b90d760bd4178802d05ee11bc81684971b3d1d0602c832701b63f24647807d22b207ec0648d390e821b5c35d903d228a442617b82f09f93032c06486470c86178c3248fc90571323e19391590196032464791090e8e1e543ad86d7195e190c3248c9701b60d2a89ac0c90e820e748a347418d721aec3a08a76a14f45648538c9d226a0eea8c3c0cb019243a25a0c32900b2036c05c871b0e3e1e543c9875b0e960d2c15a86490c52178c5a050f78636032c06486470c86178c32482b51f933f241a550a7819202ac85283bb21ee429c18d8cb8a14f032c06480590d7632e406d917d19a2191c32185e30c920d2c3af87930e960ad44fc90a6a30b0bd465a517d8c4e02a2852c0ab22b20324852917d193a43dc6465183842e088c65f517da14a0f541dd9043226b444407881fb00b244d48bcc731056544d618d8d348e631d3c3c3873102a942961dd80ab22b201641938fc71882323c03e90211a8a036c827c1fb0196032482782b90e9e1e1c39180b90c6a43a46d8504f819603242f186330c8e36c2810c327042e34e607881fb00b2055439787910e9a4542647cca9042e3232620c14d209d1d062bd814d0ce21aec33d857d14f21494283462f8d722a221ddc0ab1966085c0a6904c831b1b5c67c40aba0420eec0c680ab22f106360b380d900b206343a087930e121cb4034816703f60164852418d82ce03640fd8059046e072c0c6872b0e5e1e543c887050eb61c843a680690062000c0038033007231040fd80cb017a032418d8345069602e415a82f70c9218bc04f86431879310605e8c2722fa34e20c6c1fb01b2059c11b81cb047a460c35e86bb0796089c1f5822322b2016489a8c8f19521664653815101d603b4620805306ee06340a051838d76059c06c9159019201648bd87050e121e543c9872b0ebe44d464b831b068a0bdc17c82f1192544d60fd9134a2f701648bd502183f640848ba8d3503f640840b380d920cb0c9c8245021a2b20eec0b380d903f601646488cf901e244d4832912b0e5a307c0e581cd0f26312c3b29021230633c4191839d0785460e17b8059060e33cc669831d006e0d14034918193e61d7a832d159192201f41dd816701b207ec06480590d76073c11b90650e860e743c88cf10e2e0bc417b803301114196078807d20c944a60e59128a2ff1c143ca872b02a1444606486bb04c609a4888517d890e02828bcc16703f601640a8872b0f2a1c140b380d922ef01640385065834e419439b5161896a02821ddc16701b245640fd805907764584648807d226a1cac39787950f221c143909177017245e4669917b806e01a28bcc0d9017a016403480310066307c04f8cf3060e42b28bbc0cb019219e433886f5211a343a8bac16701b20c6c82451738bc6191a8b8c6471a990eee1dd916180b2059c0fd9161226a1cac3ca870502ce03640fd80c900b24124034831b064200dc8a3516182ce03648ac81fb20920c6c64b43bb8d82089c8ac81f50396059c06c81fb0196016435c8c9100fa03c489a872b0e5e1cb43ca87910f261c143908737034e06a41dd8d0108d611fc8b08cfa877701f40fd85411a0e088c67c8fc70776114c05c516f9b1e45b625b846aa2d70164813516986460c6469a49e180b227828b3cc192216310a8b2c4931b25458e0198035183e442c6255161807201aa8afc32b1a59457689686491a3e34f46628d6f0646036c8adc3d70695456610e9157a08241328aac3ed086d41fe06580c901861ae46b8846f20fe35ba8a9c3ed0869)))) (q (q (ReplayFast.packedGroup 6 0x1c240554d67a0ba30da6a4cd77185a15048524c7b9a4a308c2a0905d1a411d066138d4520ba4082055c741015531e66448d7d01e20e740d647258e4a02e2597c39d04d71834135491f8f261bda3b9c05919f51c26109821720991c0e238846a8da3058c035445980b2059c0a843f7823a43cc65743f58c1a11721f3c6d71b4909b6191915e834b016421d418d88de3482055c0ab22b207ec06580c900b2063464b81a51a6a085410f8223001632e463b8d450c8e059c07885e31a7a12640a88773087506960c680cb01921ae40d2907b1a9a190c69e849322da34fa0d2c18d034a34f2135c2e50da6150c136826b0cc90d36191839d002a005c0d6845505c906968ac80ab225a42240c68d13064607ec02c80b90e3e1e4c3b880cb0d7235240d2843707da0fcc8a141a5819603242f185e522e106368ac80ab225a42240fd80cb0192069432386430bc619241a6831d031a084c10b83e7073e4564055912d21120c740fd805901721c743cb8735019632846c98d1f18fe0e7407881ad2056150417d8cf51b1d0f9e06586b907ce364c24a916e87cf032c35c8499092645b46cf418d869a0c7406580c9034a190c05586470bc606348ac912d211207ec35c8cc5073e124c8b68cc6873f0164847434d834a02ac06580c90c8e178c0c69159225a42240fd805923060e7c65a8cc519960c641a6439f831a460c0d280ab0196032432385e322b244b484481fb00b208548228d6f1aee0d3624c8703087506960c69159015644b484481fb00b2002c82281a5069a02ac896800b208a06348ac908903f6016435e86bb07ee0e7c05c83e70e3e323465a83e90f260e7457287710c1a0fd21f3c217031a02ac005912d208a0d341fb9159211207ec02c80b90e361e543ad86d71a4a358416183e719cd0fde8ac80ab225a42240fd805919a234b410b8db1203e02e438d87950eb6359c1f3c2f906890d36055912d001641140c69159211207ec06580590d720d341f38caf19a245141098217191236c4078901f01721c7438f87970f261cd43b881ad0a82369423791531b350f9e02c915901560634005912d208a0d3484481fb1f8e0f9c306839f01721c7c3c9877107eb0e7c06580590d721b5c31983f5042e331c237915519890fd606580590d72367c23791551b250e7e69c849d073d0f9e65a82170dae34921cfc49b042e364a1a6d12d211207ec0d2d183197e32746be8d191aee084c88e8c7b017203c438e87970e6a1dec0d2860d0a8211741fa81ad07ee1b441cf8664834b07ec88e80b90e3e1e4c3b8907e831b02ac06580c9031a190c00581a5069a0f5c88c434d831a02ac06580c90c86002c35e822707d206941a6912d208a456484481fb00b21ae435f86bb08b20f9c6578d2d228a413c56f8ae5062240b4229905d1b490f9e8ac80ab225a42240fd805907cd11668ac80ab225a42240fd80591afa0f9e318902c869b032c064864322320cfc84880cb0192190c055912d0c5634b417c8d66834b1af411380ab019603240c6864300160fa489691590d721aec1a683e7165e2b9c5a182dd1a5a324c68c86d7034a0684692822118ea059c89543e7a25a0f5c22c8d18869b02ac89680cb01920634321800b208a1af411383e922b207ec02c86c10d7e0f9c1eb834d193a020c0e781f50622247a1f3d0890d7642545738b430c6a45146be434d81960f5c6be834d092e126c1f3434da2b202ac896908903f601648154349a176366c2498da4831b06348ac80ab225a42240fd805906920d3418c82f905f631e43848223186e45dc82e87051b3e1e548b290a78e3602e263cc0ab18f2088467382c31ac11c268bb8349069a0bec18c80ab0c92089c8ac912d211207ec02c87050e121e543c9871b0ebe02e48ae915b092630b4852d05d1ae131e60b38c71058631e21a6c0ab031a192489680671a4a088c11090451a3231d48ad918121d90d2635f80ab031a19248ac912d211207ec02c834d062241741a48d251a3e34841118493208a40aa1a4c6bf015644b41a6831120ba06343249159211207ec02c8319214e088c852834907ae328465284932129429e0559159225a42240fd80591b26367c249902a86930c64055912d031a19248ac908900b242941eb839d06921d7c3ae87930f2e1c243aa82e1000e01b21a6c0ab031a1924113912d0d7a0d341f49045214a0f5c4d150a580b235dc1108c7b068e059c3b180710f0e1c32827c3d7073a26da0c6c0cb0d72063424a849922dd06363249159015644b484481fb00b2063482280b920861c6c3ca875b22b6445a822d169063a3462821c0b920561c6c3ca875b22b6346417c8cde831b02ac8ac912d211207ec02c904307aa411418c818d01714116055821f225a07ec02c806718ea42a40b3917f21d940a68448c9304d240f2636c0c90d76098c13491848157032c06490e901551d9605c83d7031b40a41a540ab8156087c0c683bb87760ca41958cf88777343c1938d7c831b1d940558213043e0eec8ac81fb0192016435d818d1a1e32bc6688d7d1b62407c03e80b90e361e543828c6d1a5a0bd41388cef204700dc0364c6da2b232bc03e81fb00b2407c05c871d0f2e1d5439a80cb017a1ae41ce826905c20bdc81181a7035600142a08da508d611c486e8b41a0ba30f20c6c7650156087c1dd9159031a341c6bb8ca91682) (ReplayFast.packedGroup 6 0x44b469090211a3d1d8e85990c921e60634103807d19fe0cac02c80b90e3e1e4c3a5871b0f2a1d6c19580590d7634f43b1832b0d720d141eb8fa5198943ce195807d040e016405c871f0f261d2c3b890f31a0243c415a8017087943ce03e805908b702e438f87930ee2116a811c71b0f2a1c1402c86bb05ea09c48118cd2a1af098c81e50c9865601f4103805901721c7c3c987711a4233c468f8059217942ce0c68b2f1b4a0d24696912d07720eec103807d00b202e438f87930ee2366c810c3f31acf016421a4b2f840e01f402c8d67225a347c8528b2f0ee21e4c38f90210171359e8268d67214b0b9480f8d1e85cb124c172504d863a0c9c6794d678952081c03e805901721c7c3c987710e962cbc68f8d67066245ca6bec3312149359e02c86bb19fe347c19890b2965f0164172845b87e610d2172d01f1a41069607886f0831b06340d282e51b262cbc6b38b411aee35f40fe845a9afb36c46be8325093601f402c82690bda40f25a0cd6700fa081c5a04d6781a6359a5a0cdb1064a1ae46c9849b00b202e438d87950e22351482e849f0e0630da597c18d034a36c46c9849b00fa34948968d07065217b45a08b2f1aee081c8264b41834a2d02826c39f1b250b960d282e51683036c6a242e5834a367c1728b411aed35f60058d06968306340544b2f81564322172c18d034a36c424b807d00b2081c19580b90e3a1e5c3aa82e5225a2cbc69242e5831a06946d8849700fa081c02c832b01721c743cb87551a0e2d04692860d073a09a41724b41834a341c0c68db1092e01f410380591a8a2d043258dae9a93182c3324cfb8f261dc485e4b41865602e438f87930e961aec815876385ee0bcc13182b2834b06343b181a519f62d046be80d3001635226bec1a5031a1d8c67d8b41033e0c948a7820900fa016435c80b90e361e54388800b1a6a35f46a4470385f61c0a5a0c20900fa413436b8b40a0ab12e40674b41a29e0c8c02c80b90e361e543888d4d0d722d046bec2fb093e1c0e38190d699f71d8c82681a5031a33ec6be914f00fa08240cf832500b202e438f87930e963f240548cf89afb02a46b74cfb831a1d8c0d2820900fa0e7436b8cfb01a62d0267dcd0f04d20c8c35c914f00b202e438d871d0f2a1e5c382875505c235346c582fb07f230f423f846c834b02ac35d81a519f644b481c8d1899f706340d2819f229e082403e8cfb1afa0c5c1978d6f19f234d42f68fcb81b60e7a6beccfb0ec61ae435d90f2833f067c6be4cfb831a34b4678832919f506963b181a5019a0c5c7e5904da0ba44427e5c18d0d721d8c23783f9229e082403e805901721c6c3ca87050dae362e02c8fcb1b1506963b1818d20aa41348968d1f225a453c03e820900b209b405c871f0f261dc469681a50bca34a282ac0ab0d7603440698c7b05ea009484b504d831a0ee41dd86b90ec6453c104807d00b21aec05c871b0f2a1c44826905521e70bd401690dd893e11ba86bc033011941560c6914f00fa08241dc83bb00b202e438f87930ee2347c67885ed0349413603e86b90d7634b417882f505ee00b4138846d19de11c423e8037011a30f23b1c541209a1d8c2a0818d07cd41360c6854101561aec1f3904c9b0b17946d14763a20e35c20c6c07d0156016435c818d0ec64154253908f08de34941fc8d850072417461b80d321520c5c19a8d451a0e0bec13482e100da27cc3ab50a9894e1ae423780272152190a82ac76300fa01646cf9055062e0cd419b83311a8a341c6bb8d2501b609a41038d93092640f42f58daea0ab128c3b18d9f00fa02ac35d8d45214a349482a83190c8e178c6c990b181b6124c1cf5055840e42c221bc059086d346e05590548ec71d8c1988335062e03342a0820900fa1ae4879846b20ba11bc1f68cfb222212dc02c863d0bc6346c86e8cfe9a37016424c90d71a35444606d80d3184d346e02c8d1a99f7082403e805918f6347c0698033093233ea879c335062e34fc6808da31b1e43b606d84990bd60e7a86ec2690c7a178c2c0903c8ec71504104807d0156016435d90ed0946190c32490a521ba35c46908d3f079e036c18c83d506961d8c3c38723017212646c750dd8d724372876c54101561ae42518643218e437623780272151431e05584a3214a431c067806521d1429635d82f5004a4292863cd3f1a420ee435e86bf0d7603a40718cc707d242ee61a831121570bec82750a98d7242ac23550a58d7e1aec17882f5019e09c485241a3802a10d20c6c18d0346031419b90a91aed068e05586bb034642c61e98d7683471aec1ce90a91a4a009417a418d8342068c03e8059031a42c418b83370662352468c911d1a6a034c01982fb21b60222858c4a301561ae432190b108d611bc25f8027019d42c60c6854101561aec826c3d31ae106362a086b90d760e748268025004e031406382f5031942a605586bf0d760e74692833105e20bd413884a3215142ae25f80cea09b15041ce904d1a3e423c6c750a9819e42960718314a11f1aec19882f5005a1ae4253846ea0ff178c81e504d873a15040d081a300fa02ac02c86b90932413407484a3203e348463d846b01a600cc067847101160c5c86d504d8932150403e80590d72128c80f8d21196a31ec23580d9006611c486e9021863a344a80fc4a30cf219c4896833121191c2619882f48157)) (q (ReplayFast.packedGroup 6 0x411405c871d0f2e1dec38d87950e22002c35c8015033e0fd46b8905d093e1c0c61640158e020cac8a5807d00b2068c0c6912d208a02e438f87930ee21c743cb87550e6a002c35c86bb073a2bec0d681ab002a004c07781cb05c20bdc17d82f90e4e18cc21e472798d630f46778053013d1c060c6912d1a3e06348968d19065634b48a5807d00b2068c82280b90e3a1e5c3bd800b0d721af48a6862f07d23e9436b8b408657452c03e805903460634896904501721c743cb87550e6a0cd419587010946191c2f1839f1add1c0619a8065001601f4055839d035a004c17082fb094642a432380cf218e178c07190b118650cae19a912d0946191c2f1839f1a3d06368a581a300fa016439383bb01721c6c38e871f0f2a1e5c3c987050eb61cd43aa874b031a0cac6b7800b22020eec8a5807d0d721aec1ce8afb035a004c17082fb19ea202c3808d0e9017452c03e800b073a06b400280eb0d761ae440580ab00b227e40348cd302be057463c432b831a35bc0c68cff031a452c03e80590e4e0eec05c871b0f2a1d6c0d1800b15f20cac6cd8cd38d721aec319862d22de2bea57cc18d1a3d0cae05c871b0f2a1d6c35d903d04c6453417982f7068906368a5807d00b21c9c1dd80b90e3e1e4c3a5871d0f2e1d5439a871b0f2a1c140d1818d06560e7467c8fc9033d0cae33886790bfe002c03e86b90d762bec0d681ab15f2004c07781cb0c660b846358d8b05ee0bec02a8c3d013f038c04f418d8ce21c9c33c85ff0776452c0d1800b00fa016435c86bb031a33e468c819f0bda2e8c81e82630c560bcc17b902a831b1c9c8a5807d00b20eec05c871f0f261dc40c68d0f19e20cac6b34c8f8dae341a195c0cd204506360058727229601f402c83bb01721c6c3ca875b03460cac8b286710cf217fc00586b9031a17b48af9144831b01f402c80b90e3e1e4c3b8818c86571c9c8a5807d00b20eec05c871d0f2e1dec0d186bb019a1284647832b05e1323e6968c8f16811c9e8a590e7211a45a46b7807d00b202e438e87970eaa1cd40d1800b073a06b40d5801303960b8417b82fb05f2334c02c80b90e4e1c7a8a5c20703fa455487850e7a11a45a40d1800b00fa016405c871d0f2e1cd43aa914b19f20e740d681ab0026072c17082f705f60be4669cc1f21ce334a8a5c71f0f261d2c38d87950eb6128c02c89f90bc617ac31e8649069645346bd508d8946407c8468d19040e452a195c2f722d9068e0d180a90ec6068e69e8d35040e01f402c91731a9a0cac05c871f0f261dc48bc912d034545e66a6915d0942359a8b9cd3d1a6a081c80f81a38346344a8b8c39d14ed45be1de834aa2db01f402c800b229a40b28b2c649229a0d2a8afc62b1745457669a91599a9a1b5c6a241a380fa01648b480b90e3e1e4c3b8871d0f2e1cd416a800b227a068a8a5c07d00b202e438f87930e961c6c3ca870519e201b400382b2a28b1ae45d48633174944ae03687050f2a1db421a5101894244046b786d71b2544062518d9a9683002c03e8db11a4a2d046cf83f587e60fd2878c207041235da84cd0990171368e1909032965f1ae424880ab0b2a2cbc1a4418d80b206346cd4d738ede1e5c3bd41a3834606b268dc05901721c6c3ca870500da001c81e426b80a202820c6c43508760fb41f9913521e23692005c18d1b4609ac8be800a84d709ac005819f0ec70cdc68d400b84d635bc0c686b901561d8c2ca826b00fa01648959101033e002c24d8d351ae6455418f81fd02e6450e05c871b0e3e1e543c987050ee201ac0048434a2030634055826b00fa0cd432391430bc643bc8549145220234d48b490b11ae144ae3b1826b031a01f402c914b033e126c6b3912b0ee21e4c38f80b903fa02a48aac6b9228d452e3b1908d2296124c0c686b90156165413590e9066e2cbc6b8508d8cf219c418b908c9ae716946b9514b8ec601f402c914b223302e438d871f0f2a1e4c3828771223210d28a5c26b031a1ae40fe90e9066e451e7d28cbea28b1aec0fe83d3197d450e89686bb07a634626b3c49b00b2359c1f683f3226a43c421d51358d7211ba80ed01d019d359e24d8d66a2570c7c1948cf2a167183453f426b831a09ac6d1c0d901b6367635c8fa519711d8e250818c84d71d8c1354d85866a42a23b1c6b921660632135c18d04d608f46c7818d0ec609ac1ce8b0d88a60ee435c86bd0d763f1c5728fa507d110de1eb8ae4847b1ae405584910b2a165c103805909263e942d28cc71b3a05cc69f83d700e22c3411e426b8ec60c8c103807d00b202e438e87970eaa10dc6c2826b1b1d361621b8763064601f4103805901721c6c3ca875b077206346c28d9b1b460cd432190ef22b9368e3b1832300fa081c02c80b90e3e1e4c3a5903319fd0696103807d034936162548d9a886f1d8c191807d040e016405c871d0f2e1d546d1826b00fa081c02c80b90e3e1e4c3b8871b0f2a1c148958d85086d44ae02c9119801201b2135c39d064601f413551178da61992879c04f014d368e6d190f31b4a0cd48634da38ec60c8c03e820700b202e438f87930e9643cc68089f90bd6368a879c763064601f4103805901721c7c3c987710e3a1e5c3aa8735069a359a3b1c18d0ec6432635c90b3894a02ac810c595165f12d42354763831a2cbc1a490b30656081c03e805901721c7c3c987710ec6) (q (ReplayFast.packedGroup 6 0x5462498d6e80e3002c00a87c100e208340ff91551aed01c600a800b0f82327435c86bb0156072407a8c5902c632a444287050f2a1cac075805902a1005600580ab0d7201c40c6912d1b1636141368201002a12942ca8d7d208216ac646426d8d72002c05586710d7619ec1368349194109b635c80ab0ce21aec33d83ed04da002c02c83ba87db002c02c90410777325c8448caf01b6126c05c871f0f261dc424f915322690636038800b00b2063405680b5002a129489a8d7d07da0fe48208c9f194200e4895418da09a1ae400580ab0d76063469e8ca119fe036c82081c901ea317a0c6c0710d7202ac33886bb0cf606341a4d04104db0724015846f094a14320c6d04d031a002c02c8caf192e3244875849b01b6346c83e800f0569063600580ab00b2129c847913500560fe48068c9f192e32846488c930072036c03687050f2a1d1c3b189f880e3002c08e8071077644b463c904115f201c41dd912d18f21ae435d80ab039203d4654904100160474136818d00b20d246cd8c8118c2348401a816300fe278431a80b8869301c41dd912d18f21ae435d80ab039203d4654904104da016404083f5069202e21fac00b023a44b43b680590e361e5438283f50c1a1c0462643f58e361e5438280590e0231aa1ddc18d00161ae466990410776082c10080151f4a31ba1ddc071031a0eec66986b90d7602ac0e480f5195241046ce807107760634669800b023a1cbc36882e5092a125c22983f48da30b5c04086b90d7602ac0e480f501d632a4820805901721c6c38f87950f261c143968b4110162cbc8b18c730da2312a597c08100b202e438f87930e961c6c3ca875b05ee002c08e83470c520ae2405c05918ee33ac628472f8d721aec05581c901ea03ac8208cf51a090636038800b023a06348968c79208232a457c826d18f21ae435d80ab039203d407590410692002c08e80590e5e020405c871f0f261cb43b6880b0c1a2cba405c05919d631323b6c80b19111cbe02c8d211902318403f816320d11c9e69f8d130c1a35320c6c07100160eec3939041031a00542508d7c831b01c41dd87270d721aec05581c901ea03ac0148671208232a433d818d0e5e320c2ca472f80e20eec8ab8726831b1aec06682f503191c9e1a4800b0d7232bc6528c910eda17b4040800b1f96325a038c00b01561ae435d84a300e21c9c0328335194240c40e480cf01ea329a393c0710946334c8208d7d094601c46699041015640c465486b90d76072401180f518fe0cc4075904d00b23f246c78cf118e6312c680807f02c6054439787910e4202e4005811d0d721af422987269f93128c0388cd3208202ac8188ca90d721aec0e4802301ea31fc198904d00b2363c678916318e6312c683807f02c643048134d8f80e2334c82080ab19521ae435d81c901ea413462f4c7f8156329c0674c5f98fe363c62f4ca78d823f2229fc53f0cc901c625180ab0d821ae435d80712062072401180f5194e0cd40678fc981d2038c0fc4ca7894601c48208d7d19521ae435d80ab039203d482690e90662329c6cecd01190231846c7c163209135f600580ab0d7219c433d820b040200546378595195b169c2844ca98156036406d90b52221329e2498081209a1ae435d80ab039203d4075904100b202e438d871f0f2a1e4c382872d0e96329c6548c7319d6312a654c0592065329e35c86bb0156072407a9041189a31d46be8cf080e3128c00586b9192e329418e808100e20cd432385e321621db610080151f4a3232038c3f30926002c64b80db01561ae4654859500e2149465340718d72002c02c84350eda1e543828fa500e205cc6464ca980163244040831d002a32a48768cac9b1745a48228d129afb058c4424d67a1ba35c2682c059191234b4687820b20a62d0267ac6b90d7602ac0e480f501d64104005811d00b2020424b860d189a31d40b1814f0e5e1e4439080b901b2034c65a905b1845334e0058ca0990714942844c7980160fda616c07f0de10636248800b023a01640c6807f01721c7c3c9872d168218346408ceb18c12d0602c8c89165f33ac635418d8922033402c8067031a020405c909b1a092be61058c891902202e3068c748ef70c9c67847638bd632b2380c0350da108f68338704831b002c05586b90d76329469090c303910056105820f19064104654400b81560054068800b01520cdc251901c8017005406d80d9001636748ae400b8946005406d80ab0d761ae4005818d22e234d200ac01501521d8c00a41ab87ae2b7a00ac0151ade06ac1ce86bb00161ae453b40158e0206ac00a849101561ae42498499047a35dc8108d70847b005424c849300160e743bd90c904791dee16a86b90d7e1aec6cf905d062230dc17d89b88e031c0469e47279f4a1c0e1f4862fa29a18ba380c0150926126469f90c91a8906ae00a800b0356453c17283f509362cbc6c943f58d721af40cf8db11f4a0fa4668832b87ae18ba172d07b1a9906ae00a80ab0346347c24c82e5219234920d1c4911af906366be8d12802b00540548763002b068c005807d00b2452c0c6912d208a02e438e87970e6a1d541958701002a06ac6b740a581c602920d5d101208a452c03e86b90d760e7457d81ad0356004c07781cb05c20bdc17d82f919ea1c9c3068d8e802b1c04195914b00fa01640d1818d225a) (ReplayFast.packedGroup 6 0x1c444240158d7a0fa40c6904d040e01f400586b9002a30046808d3f1b4a331c02e83d701ba02ac1f38d9f05ca0ce42ca823b0e861e443908761017218c48ad433989221dc2172cd3f198e037403e86c10d7230d40fa8701039e03344ab85950c6a165c83040ab9a7e331c1eb800b1802018435e83e9067234840d4839d01be0fb417040158d7a0fa40c6904d0d720054172807101561bd46598cd1069232f425085950e060d0c0058be319a232cc33486790ce21afc2ff8cc50bda110416484c10bb2330c6678cb10b9a2f121cdc60b073629c21a4ccd119661ae433c86710d7617fc66285ed16562b8c1a48b3e8e07017469c820700fa1c0a37ad04d040e01f400586b907ae03743988d0f17d61bd4250859504761d0c3c88721219e02e2398c0dd07ae081c03e86b900ba1cc424b80b90e361e5439e87350ee208ec2ca477180ba1aec06682f105ee40b239ac20700fa037402e849701721c7c3c98771001642f45ff473180ba03741eb820700fa002c35c8c0b0942165411d87430f221c8405c84931b3508ee2cb80df008a08ec0e5916081574134103807d0d821ae40fa8701019a16542cb80ab1966334469c8c1900ba035c381c0b90e3e1e4c3b890bd198902ae103807d07ae03743818c1f039e1ed40554703840e01f402e80ab039e30f424b80b90e3e33ec61940ab8d72247a038c6bd07d20634381807101551c0e66886d7199501c635e83e90e06081c03e80dd00ba413424b80b90e3e1e4c3b886bd07d201c424b805d217a364a381cdb10a820caa172c6bd07d241346798cb905ca35340388d450e061cc469e85ed219a434c39747318d76098c13282f3060e336a397c05d05691c0e02e820700fa309c06a80b90e3e1e4c3b890ca8e031afc35d906f05e1005635e83e9031a0ce43938015086e018438080df07d91c060c686bd07d21c9c36086bf0d760c440fa872f0e06005435e83e9209a1ae425085950b2e1c02397c6b90d7634b465a8c2307ae073c4aa89470692255a21bc00b0d76302c5f68be30c1a0e7421b47278d761c9c89e8a7e831b1afc35d818d06620bc417a802504e20c5439780e121aa063419886bb05ea1cbc131904d0ce219ec0658213042e191c2f190ff0426002c5f58bdd00ba0ad407887308e5f0634198903f0d7e0cc435d82f105ea09c418a802505ee068c826820700fa1cd4397800b17d62f8c5b1805d07ae40b239ac00b17e21cbe06f90d4831b461c0c64703996642ac60f4015802a341c2a08702831b1ae40c6872f1f4a002c8438c008e5f34841ce8d3f0d721af41f48cc707ae0b84254834d0b291b5634a86d8869b19e433884c10e5d0b8635c86bb15be1b0435e8d9f0afa2b8429285b48353348469f86bf0d7642ea0c6c2e10352063422286b91f4a19c433d8502831b1ae47d2818c835303a435c8fa509464134103800b0cf219c435f8bed1a2633c4692805d092a150436a81a9008a0b2418785fb014612dc31e41a980162fb40c786b91f4a3494074807d1846035c05c871b0e3a1c843ca87970f221c4439a8785035209642cb85848353035c03e81cb03520b240028bcd01110b8625186b90d7a1aec1f482e119e233cc659839d07ae2b9456f844f0a822b7468384b50b290b8635e83e909464134103807d0d72017400a85950efe0e7413489bb0c5e278448a834d10160cf417087570f261d2c159434d80ba081c03e80b90e3a1c7c3cb87930e6a1d543b8834d1989278602e84a30d760f5c06e8ae5089e114c56e84bb20fe18f24ddc015209a1af41f484a30d7216542cb870101c6002c35f8bf1008a34c416484b5061e028a405c6bb1015245635d845314fd0d361a684348eff1ae425185950b2e1af41f4904d0d76344c65a83d701ba18bc3bf880b95ca113c25a8adc8eff081c03e81a104761d0c3c887210172114c3bf470180ba081c03e86c10d7e1aec18881f513c20e7413487011016245460c82fb01ae26ec170845320f1245648a839d10161b0435f86bb07ae2b942278add14ef1104247491580161aec5f190ab17ad1c061ce800b0d762fc465c8c27039e245417e870119b52786103807d0d72344c6118cb5039e035c1eb891f8476255c4aa874308a643923bdc7210171005602e86bd07d24134103807d0d7606ac3b1877b073a2214381854119960f5c06e8ae508a602e438e87970e6a1d5400a82f919ce0b246b047038d7a1c0a442c0711a891dee04186bd07d2344c65a8c7b06551d8e36086bf0d760c440fa8763073a1dec4058541199642ac61b480b8d721aec56f89b907ae0bec60c477b8d721aec65c8c271a8a073c2a0894a8ec71ae46898c23196a34940e783d70a8225520d5c00b0d721aec5f68bf117c63ea41ce81aa8e5f17ec31e4701859234c236ac6bd07ca18ba368c6b90d7629fc53b844f14e514fe35c86bb14fa2adc0d0893e87eb0e74859439b8736445a1f6c4a1019d0eee00c891f0e290e6686d808c86930e6c2a186d31a9109b636a83990a7d063600586b90d762fe47d4917082a30544191832119f105463bd8d188157341c038c5410c5d0056170801304d206b468085411a0d002e00591070d7602ac1e9800b801602ac35c86bb002a32740e4802b1ace002c00a87c1193a1ae435d80ab039203d462c816319524434040807119f244b46c5815122d608340ff91471aed))))) (q (q (q (ReplayFast.packedGroup 6 0x29c41a282dd05ee0b5c690403f833a047482086690cfa1afc040826d058e0b24038819f0422416c072818f20620c540e581dd05ae0dfc0a8828f007e2f3404783d52226020435c820b056a40b422989a8856b19e433486bf0bb6035c61d8c1d088226b42e68c2e811f19a433886bd04be0e5429c86ae807f054435f831500e2020435c8cf318a2309c66d8d13007e0bf413282b313521d3c22787870e32023a147c07118e631dc6438c71182230fc5e6826501ae00ec04487150e261e4c3cb87450e961d7414782b50c020d1a0cfd04100e202040ce82370f8233e465f8d351af6337c0ff831b01ba09941a6900d0192032c10e8d77223a40f42f185e70c8e067a1a6c265063602040ce811d01d603d462c803f069a40f415a84510a7d0d362f58d6e846f1af41f4904100e209b4040819d023a4134317845308aa113c172820b086e032405e8237197232cc6588c6d22a21d3c3c387230dfe02e406b916701da0d3211bc20b209a4104038839922160fdc06e83d7017240b438d82f70f2a0b5c691873d039608da1ccc3f50e020e641eb8bcd20590e666138cdb1a260bf401e8398886f4104038904d05ca1ae435d81c901d603d421b8cb31962310c132803f056614fe00c91210e9d10de35c86bb039203d481881cb04164134820807107ee03741eb80b9205a1c6c17b879505ae1cf411bc23702c2311c17c8c4c87ef01c46798c5119b6099482c839a85cb41046378c7718e2080406e83d7205a0bdc17c82d718e909b6040819d023a410400586bd17f22fc45ee83e7063a016c10583e916c62f8c13683d705ae0bdc172902c87cf0204108903103ba072c82d904100161ae45f88bdd19ae2f5c5ed831d00b6082c01d83e701121c4c3cb871d017212547d28c0687cf002c17b82fb05ae2fb2136c0812082002c5f88b6317ba2f8c02d820b07ae09b45ed80ed02c20f9c10e8c07092a41a21f3c00b20822f7402d9129206109b60058bed17e21ae435f86bb221603d45eb8311201a0bec88789c1043a26dc307826d180d0e6e0768161029d0d660158432869b00fc00c432b9f4a43fa170c00b17e902ae055862e84771b04334867b0882051c22284f0831b011c36086b90d76446a055c44f04762a12038c05b00ba31ca00ac00b002a01c45ef82c7193501c600a800b031a02ac00a912d0d7e0b8403882c7058a0c3c6ad90ef073a1ae435d8d311ac215044dc82f919b901c6170839d01560054896800b065601c41618bf480e3002c5f886b90d7e1aec5f3830f00e10cae0058fb285c30054896800b17da0b1c68b41ab8426033a0d4c02d086502ae0558015001606365fc82c71aa102ae35e83e9002a44b400586bf0d7602ac6008d3f198e34840d483d7073a2b94170818d1b4a18ac32b8ae6831b011489686bf066a12a432183e7058a0c3a055c6bd07d2005489686bf0d7606ac055832b058a0c3c393818d19a233bc17c904e8657081c35e83e9225a362c84486bf1a2634b465a849701ba0f5c16286571a52192c41290428157005435e83e90356081c8968d8b21121afc19a84a30c861924055832b073a0d3416382c50c5e0c3c1cd8b0d07ce0d641fa8cb901ae30621fac0dd01aa309a1f3c0e7096e028a1cdc05f1aad0d6605c871b0f2a1c441ac8cb919b6309c0e7803d05fa02221accbcd20550d3636086b90d7e1aec023804513ea012c84f848f12962544227894886930564284432b9a2632d48528d1f01ba017c3b240ab866a128c32186bd07d244b435d8763010618bc2a08c7b0e82332c1ce83d701562b920d5d12d00161ae435d8bed17e22f8c0d5839d086e0f5c19a84a915ca2b7c32180ab889e12dc56e40158d7202ac7d280150016421c5ef40ab802a324402e8ca5010232748268c97023a1af435d83e9191a08041eb80dd01560fdc657849701721c6c3ca875b205a456c17b862921ae0bca055cc9d1922047405582e588a60caa055c0dd04020204172864901550b9606e820100ba1d92055c05d0946190c31e83310bc640a200ac6b9002a35c40558fa505ca089c8aa8d770a8235440058bf90cd219e435f82c9088235ac2ef901f19be34d435c86bf1a320c3c17c89dd0b9a35ea055c0151ae232fc0558359033e34d406e81fd19f20c6c02e807d1af6179c84c42e59aee15040cf8d350cf219c435e86bf0cae17dc6bd864b228902ae6a88cf900162fe417280aa86730cc432342e589521ae4338867b069a11142ca82210a1102ae65f81fd00fa35dc24a901f00162fe42518d3501ba017418d80b90e3e1e4c3a58d1901560b2482140ab86360174324863d0bc627e200ac6b9002a3e94055423b877a1b420c6c6bb07e902ae0c680ab191e02ac8ac86790ce21af435f86570bee1b5c6d7864b0bce2b4a055c00b210e302a038c2f9137100560c6904d040e01f435e86bb07d2005406480711a0234fc6d28cc700ba0f5c06e909114e20e7431a862b1a42442484a4071802a032435e83e9031a1afc35d80710af6088405582f10e020b94668823b1f8e0ef432b862b15010b9617b862f209a081c03e82e507ae037484884530476343c02e902c85cb18bc2a186bb1a9a08ec7e38f99077a29cc04e8633218a14fa11dc62f0a861aec1cd909081571af41f4904d0d761c9c0558cb507ea3342055c62f07ae03748488453034a1db2038c6bd07d2) (ReplayFast.packedGroup 6 0x19842e94cb381c6028a658cfeb0ce6176a654c57d0b39329e2b384d109e5327e2068476993b134427b43a5877a0e92155c2ab06fd326e0db81f6992f1ba432b4c8f884e323626784f4991314443524c878d223072641c5150d49320637386ce98ff15ec36c4c7b899e13ca63cc62b0c2931de2b58c6e98e714446284c718b821762637c1b70ab931b62138fde98d7170c0174c6180fa020462fc57d0a91316603e808117b5314634886a4989b1ba41f543cf865e0f3a625c6e90d9d311e2738c438cb61a9261fc2350b411d3e2e1874e987b13442ad4c3b836e30de26b855c9867020403f8614985f199c3674c27844e449a60fc24f0486033a60ec50f0d49306609e837e982304640ec4c0b854a0de2603c38d07d530061988bff84e20bba5fcc08100f611d25fac3830b4d2fc6040807f17bd2fb611383e897d701f403d8be78466075a5f1c4a1098f131c0674bdf8b76185a5eec13d09e52f6e266854a86af0cbc1d6835697af01743ba8da920a24344007872e979b15a42b0491f81d2247a5e2c3f3168310f459fc23d00d92cbe10b80e907d92c3601c8af981b601b21e1c31d07ae02ae3ff80ab07852b9e2b881f895c700e421e8ae1847a01aa56fc04501412b762c884d70ab52a1610c80fb038129de2aa8f8c8e7f030405f86428473022439f823894e308640bc815c93f3135c2b285870ab513fe0ae84ff033527d607a821103ba0702171c2f904ce0b8a4f0c21504bd1df62ba86ce864701fc191877c8d6f03b435b9057029d26ee26784f08f2b087c1e842b78f2a0ada4dcc063043e033a4dbc5ab04bd255e02980f306ee25560bc8140929708840ae494982fe095a0d5c0630355251e2dc85d2923f16ac12e4915873a081c0d34885878e033a412c2230f2d202e0a1814b01ee0de23e0c51f099e402a3dac3ef08690d3610f806306991cfe87c873e8f1312a43c44797866e3eda3cad0d308751e4e1a883a089130c2c36741ef81c607bc24480a08f231d443bb84388f1f049c149802e8f1b138c08f4789866e191238cc2230e311e1e38291768f0b0e5c1e9478384ea0ac23bfc03700d91de6346868707291dc606d91768edb03cc0ae42e3863244141714769805203f41bd82b08ecf0ee41ed4765872e0f541e4406983fa073401a80688ec71c1484084588ebb03a412c43fb87fa0fec3424719866e0f42146c28d0e321d5a3aac0d7007a0bfc3a1474f8b8200ba3a5c74d1f8205523a3c2b90e8b434c21e474380f6428a3a0c05d20791cf602e90f68e6b017484c423b808e08ea399c08121611cc618d90ec8e5b017c83e472b80fe44ca393c31d22b5069619381a48e4715d47eb47218d763f6a22cc1ff08b11c7e0ff91748e3b002c7d4471b8d0e3eba036c05900d901be02c806e80d7016403541a780fa069a159c05d0565023603d808c85c701fc17141ad80fa06b221cc05f0871022603d8088886b017c21a443d80be10f221dc05f08750ade02e82b68573017415c415580b605520a9c05b02a5053e02d814e88af020422b408b80f6022a22ec08108b908de34382368de71e4c37947198f261d1238ac795214d1b463ca86d08e271e543bc47038ed21e3a380c7690f111bfe3c3878c8df71e443c146f78f221d0a377c7970ddd006637f80188deb1bec00c46f38dee0062377c6f300311b46377801880d3036402c80688d6f01746d1428f83fa0a3a35ac5751fe51ace34c90088d63014c7ea46af8d0e1ada2edc6890bb50df6346837c86ff1a341bf42c180ca0b021d9c6bb076513ce34584f28abb1ae42ae455f8d72157a2b0c6b90ac1156e35c855a82bb018c0ae45d98d1217622f0c6890bc1177634485dc8bbf1a242ef44f98d1613e227ac68b09e913c634584f089ef1a2c27b437b8d1a0dea1c0c68d07010de634683788cd31a1c35846318d0e1ad2317c6870d650ed635d83b487631aec1d845638d72158a307c179227d182e34b8ffa8b4f1a347df454380ca3e1a29fc00b180d114e0058c0088a3002c5f8443780162faa1fbc00b17cd0fd60058be287cf002c5ee439b80162f7a1ccc00b17f10d3619b90d4865705cc11c42e580c6084c0bf815c80d344e403442b58426018c0ba905e851f01f407781cd034d09b6311830e846f14ac7dc419f863a03741eb8344831b42843aa41518f2a1cac22c411d842e169c12c40b98b2a135c2b040ab8f0e1d9a047c6c707c900fe3ca8732802b00fc6ad8015007e354200ac0150ce2410404783e70d7219ec195408f807e354400a803f05c202040ce811d0d7a0f943178453011e44b41628d8b0156362c6988cbd0416016c06e83d7210640b2055c0812082422c172408f802a0674820803f023a1af41f2862f08a60b8404086bb00e241340558237011e03240fd81511a62063465e906d0d7603741eb902d017229c438f82dd0f263134396839a831b005436086bf221629da0a8d04118de31dc06e911e811f067408e80ab031a1b0433486b90cfa19e435f86bb2062072401480f503f20dec04e82b10846176201fc0152082002c01f8c011ae234fc64082c70592413402d8d0119c60994159874f0f0e1c64047821120b640c461a81cb00f6035c17f803d0111023e00a803f001630041638d010592338c1328d71209a4104640805b05661d1c3ca875b1a7e067408e86bd0d760fa466380dd07ae)) (q (ReplayFast.packedGroup 6 0x147c27847d1a2be1f5c30c87d517e21f428afc08100fe31e43ea504d8d2e41328a1c52d0a1534e68a18003002234e28aec6810bf541960b39064a2b7036c003515986b60eca8abc3ef0871455617c819e8e5b129c1988640800f001c3965153895245461118594a29f10346ab514d881a33d25b2c56d09e515565c5840d16c9040e08185548f2f018406f879695bf037c56f514b808e03cc0bb8142a293245c48d840d123127964f2840d139d451e268855c829708740a551458d0a0fec89ec5c7005d44e628886a0a26f0edc1e94fe184ee3f82899c1030ab20722895c4a50aae1652894c0fb210943ae2b886e721d5449e34d85f48c7f09bc160463d8c7a033431f5125a29206b23d2c7a50a22428c3d643298bda0ca2890c57703f1447e0ef80a0a23b1d24397511b820e3eba88bc5570385444e33686670a19361689887591b094446031850b018e030c65385949aa3354428440ed81da053a887c20d029d443619f83dc8ddf01fc13486ee823f00ec0e8811ea2170194884c69b0bf5023617f808c9a7f0f7c69f47018c3241122c2c7250e0216122f7c62d0bdd441603191018cfe19cc28650ff8d0619dc28650f78af63582877c0db06361c546838705000a01aa876c2690e814386145837086430c8487050eb8c3a1b3a874c65d06d91d8e3b1917aa1cf16fc2ed50e58cfe19cc28450db8d1a3e6a2fec6e920d917e62fe86730bf1435e2b98c7aa18f030c05d90c6a19f004421e50cd9e3e0bec79a50cb8d36421a864c6910db1431e0c8825ea18b031c0138b40a1870fcc22b50c1899a139285ec6830a1942ee3e287d9051621fa846c0c30176057c12f908c9683186c2344007802e001c5a050b58c321762859c5691b6142360318061211942c631086cea1571a6482650a9822a13aa571c3ef15c537c634c90a49bdf01846f885ed1bdd429e8c08346a147428c34c852b2137031c061806321361652852c063099e1422851c063214314ac285509f8d2a18b436c509b89ae142284ccde902d23732846d08b211a37140318061212305846e6508d80c6422c0308dd4a117422c0b3816d1cb5422e73181631d211d2e3a5872e9d4b006c012861f0c460ac23d8c56b036e07ca3ccc7b10f31379e03180611d4a379c0b38ed2a11318842f0508780ca420e2df85faa0ff10d4004806a8e5b1cb43974d238ad607e239dc26506530ca4397472b828e05042ba84f08e2f0fe423345558aaa0722044c39d05f602240d380050026348a044c73b05b21d6438b872b000e022283ec5410359348e18c8d22a0f7136420086848f97078c0a54155841605523ddc22707b51e6e253840108d11e663cc87a302321e6a3d8c7cb0f6204543dd47cb8222043c3e55079919a180c465506f810e076a836c6bb0d9d41a634986a0a0c3181c1e6505f8dd61b3a82ec5352015416e32d84e68ba3181c2e886590d4541663628728a0af085468d50538a8a197c308504f8d221a82826c38f2039412636681f503e6013405150458b7e1762821c5b90b9d40fe315904aa07b0d7c095837e8a8b15f42a250338c4602741885031883210ac0174359803a0d62815c533194d40a6083836ea04701e416950218dca3eb62958faca03b1b94334500984aa0faa7f9c40d09c93f6e30c86ce9faf01e429684469fab14b42834e5f9cc6397c0e78e009f9704541b64fc982320db27e3c1071f193efe29884f09f731b341884fb7820e07da7d9c69b0a113ebe2b6851d18f53ea62dd85d09f1b14446234f878a26353275fc44f0c2d3ace2668513022a139a74dc6cd03e9398616e83a69c470e447d64d9d80662f162498bc49b37366c6ce4e0b899a15f47cc4d9b9b3639940e88e229b3b367475f4db18d1a1b3a6d7c57d0a8d369626b85609b47092c0fa4d9f8c0e1a82317c6990a5e1b943174d9d9cc2074c70c4d9b839a073c7014d938c66404a6c7c2dd074109f613e827f0d09362e342827f076d361603f83190ffd117624983f3087a35cc22e4d7d892e0fcc2f6843c887717b421d4d7b88d211bc2b48c3682670e1409983809aef086c1d681c09ae3085c0674d6f9c8a00ec7404d6b8d261a8a6b3c6070ba9351630286a29a7f34fc1ca8d45042a095c12f85ab0a4a08541e58d67019a0f426b3cd61042a346c1db81b305ca142a6b0c0630a15356e2b8851d17bb133c5ee4d578b76174a6a8c67f0bf5353626684e69a930cfc1ec4d4586b60f2a69fc2151a7b097c293c6990a4d34e657084349a6b382c0b58df29a633acc75a85e71d3534b617c91309a470bec6914d2980a6051a691c089224a44c267fc0bf04bd149e2938cfe9a3f13347cc478da26e0222020c0410f19346e19780ce81e303b40788df48917122c051861d0991346608081c89a2f1bbc3834d13842a033a687c3df042a02fc1e84d0780b641a2682c057005d340613382fd226133fe3718fea831b0c641a2818d226133ee24d85e5087933e610d83ad079d33d6043847899e7184c678c3b905aa0ec2677c6590db133ae2c086350db1339e2bb809d03f1338e2dc85d08d5f0e3c3574cdf825e0dea66ec29d06f1336e1c3837a99af1b943674cd38ada1b3a668c56d09e1052e07a81c0828b052c00e8144999f18ac36d4ccb88461762663c32f07a1331626884f09987038c2644cbf8dc21b3a65ec07b00fe32e61458302996b) (q (ReplayFast.packedGroup 6 0x11bc8cfc401233d470613f82710bb5466e0d08bdaa3270bd4016846e9a9b28e48e28a40930f0b9c25b91c11a9a0b5422489872326466c63c91cb23b62e1a8eac57d23b6427c5c3519b98f22e3a8c9d19b05aa11245c6887d23be2e22834c4db005d2e8e2948502930f469c17384b7074e47046a6919b05aa11248ec898718f212d48ef8ba3099a41a4273811912e626042be9192a0d314445614ba3972a2e8c2889068a3971a4c6a250698c0a41a24c3c6890892261c25a91db23aa21f48d68bb8930f1aec8e58bbd0ade417c4c351d985aa11248ec8c7915b1477e2df9126a3bb19fc3398502a3b311245e991c990fa476c5e851a7896e0b5422491a708920b5425b83a723b212d48e451db884641128e4cc79239229628ecc449096a471a8e1c21901f6070a8cfc3f90bb135368e084b7074e0b5422484b51a99261e5358b8d1752261c5e98c15121614a4285815902ae1e540e183b30d0619dc281519b894e190a6a6d1d91a9a22246cfd19f18f22f7c8e14d4d9a9a2e345c79061170135368cd91cb1a9a26246cf897a9a9b04648ed85111a9a457c5ce51dba35a2eaa8eccaed14da297c5358a571482367e3488d9ea3af2f7c30b897f0cb232228e0c49f2381475643e8ba4a3a7108c42351d18232473e11981daa39b16e430085cea39746b45d451c9a35a293a8e3ca57148246b452651c59486414c51d51c3a35a2e7a8e0c3a708de0ffc8dfc6990a56140a8dec2330b3d46ee2a182cca3731a5c2fa4987930e04645c651b787fe00ac34c91b582ba14328c3c62b230d46ce01783632363136c34251af977e15f45d551ad899a15128c6c50f0a0532fe3438cbe9b5f13346d743a7a31a0e9a8d5c51109d546362318569013a30ec8d581f70aba137c18a827100a646328d5cc3b08c606d404e831504e20a7c8c64cd78d0e335a8d4c0c904bd0e9e2b483a7186d463e31590c895db2f7c576518d85ea0314017511797be31e45e54b3b8232139a576c6150c56298250ac42f055a177a1d3c4b5074d253608c861710ef19841b64865931604645c846a98c5a404a25fc211019d0e9e0ce82d5089211f435484bf074e21dc4a691150c2e445c57643a788920b5450a8a570c2e19841d344bf88c612fc3f78b3a897f118416a8449231e21948c684bf233e2de44b98119062a468e1418370a33f2f7c63c8bb2a3372ec45df9195a0c22ef28c7c2d50892463a8c5cbdf0c2e2dd44b891178cc23f22432c86b17be2192542c6270cad21de88a8b028d5311f42ac911708f61aa4542918b10ed464e31690c8a3171434587c6730bb1285e08c837090ef1aa4224887692a308cc4a7c3bd07b521de0ce82d5096e462c0ce82d5142e25440ce82d517be253c08c8877222a2c242888ae5a346139a43bc2d5033a1b948cd887692a306744a8811915ca467c2889193222a457c5875193a22a2c12572c19d12a21b948cd8ae4942f285c5074b3b85d206fc01782ad06291aa6354847b108f0a842f046a985d206fc23182d508921aa4423919291132f7c63c8b8290ef2f7c63c8b3a8d5312dc17483af08f6156423084630d720b5422484b9231a018403286a922224654347887717be31e443d487790ee22344448d9f8a22367a8cac0650d861a142fc85c88d531b0c8ca85c90d0a1aa422351a7948631e4520518ba312462c5ef911515dd469615085daa347197c30b51a185420c524a7d115129d467e88a8b10908f21345ef8846a33b04648cdc23303a91f3e3e78bdf0fa5465637091110bf1445e88b9194a3330cc432b51958ab215a435c8c2f2329465e03c8192a32b2a142864ae5a22a2b9288bc47d0ab215a423186b9037e0ba43679117232700bc8c8c29f0629445e3339116929b44544a6518f94a62f7c52b518d85ce06f4067518ba22a2bca8c4ca3d17be29028c3c63314cd45c6273912b8cc60db24a8d11512a1445e031850ca2230cc43214a178c2e19842dd83a7142d423e11985a081130c74044423981aa08e227fc22109fd1e3e151878e8647081c191476981e61da23a1c0d70e8535ee2538d7a8d6f180c6b545ef8d2a17ba195c0d90655047e10586b6811b03bc08f403d807a0232377c05d0ddd414e3159052a0fb082483e448b81c6122a21dc49b087501a60b680688e4f037439350398ada3efa711c56b22e120ee2b3883a99c708748954caf843a445a652cfaf2221328610f9038992718046714c3b8ad630ea648c52f1c4529c607d8a70923f085c48f47d180fa02046528ca100fe324c8968c91211e32bc33c86710fa1461635d80c50186009c35c80c708de0f4c00a4df186b60ec2081c21d02051c6e2908df08c5f1b8c38d4391872218ba53bc21d14ed07be02681ee9f2f0cb47cb5183a2c245f4051517f88d611a426883f909ed31be2358469005a0ffc63782f2a2fb007c010917985de033423451758bda001a8b9c65f0a9545c60db855ea2df00848b6c49f08d145ae0db91698aba459e34183b6a2cb147c4dd516380fa01fc88a5161817e0304177802d08d132f62548331019d21f62de86168fa317b42ff87fc8f871f0c3e84879820e0dc241dc1b7228d1f0e5fc808100fe1f0c30c861f106f20e463c883a8f871f0c41b861b10fa21e45f8c08100fe31e23e1ccbd0f86188c8b047c397e21f0a8b0cbf11071457e30386a68faf16d415a85048fab) (ReplayFast.packedGroup 6 0x16dc3738c2f0bfd2dbe014802b22f128ce8fb8b6f1337266c52f8a33081a465604384769b3f45f48cf846923823eea5b7d1f71b3d1ef602780a0831306245b787bd061e0c4414f918d81c602824b9ca2f14622136319904a9097182c28791708f7b25cc1748189232a06241748973234a1ef416a86c7231a47b4425884d23d5212e224887d109647aa8d2c6e123291ef68d28ad9031225cc3de82e9232b47c48ca51f782323e323dec18912e646943de91f6a3d740c42ec85e108020ab40174b0f85060daa3dec2e90d8e1ba434491eb231a2dbc61b819d0ab21ef434886a50a1e40c45878502a3ef29b4348868923d6322452b51f585a647ce56f8314a3e347b4015916ca3df067461b51ed8b7e176c2ec82ad07f23eec23451eb8dce159483651a592e60b5422486170b6e46928c6c4df037e15724b9d18d12e62ab416a91e988922f7a8c6c97305aa06242248bdf222e2a7a4b9c97315952a1634c918c92e725cc16a8a84a3cf143c8f34a858dd2112454251e789ae2c0a8e4c0830629465632b849f0671445e2068472950b2a1430a4b8794be21f452e497385aa112426b8973222e2f7c5c391bf171d2e1e34886a50d46143c30185030d362e1a88bcb8110fa2dfc30b86150d3616dc32c86270a0646e428786a5170925ce26b911705ce0b540c48b6f089246545ef91c90a1e140c28586770cce1a643ca83b30aa641b43738b55081a47844c4851112e5478608c91d5a25613a25aacb670a222d528e4d1bf2339471e20684eaa33b2f7c8ce840d09d604646288988a33b2d9c8c9895ea32b135c88b82e705aa06245b78449232a143c281850b0cee199c34c869b0f2a0ecc2a9906d0dce46745e485111761467689c887d02322f1c7c68baea32b46fc8ca8bc9232625ea8cac6170cbe139c08c84c12271464e08c8c46a273475c4b8511788920b545078d9f8c2a185c5ef86270b6e16f48938a5c98971a0c1d94ba994c62f7c5364b6f8d7615ac0db855d22d219b426f83ff05d2312c83684690dce03040658fbb012e07dc0fa812d04bd2db6150830e96170ec410d81c283130624585482187a20ec23dec7bd104246744354b0b88fa0c42582c07d00f63042576c2b50a1529367c584f109e60fe4094802e930f08b42d0496f8afa40023e7c0cb07a10e9e07a81408343032c0ae4189874e06842bb809d0f9e23cc48081c903ee07d44b581750312142a4b5cd2906292406014802b05ea033423748f38192032c8c94889820e1d4a42ec02b0042051a3e7c1a1074e0b5422484b710ba1f3c63c888910fa476c5c447cf930e240442e87cf05ce293416a844912d62bb48f388f318f221f45b691db120d23ce63c8af311e525ae04e8a4d089225bc63c844917be25ac5b691391205261e42e82e7013a0b54224898723420b5463c82d517be2e0a4c3c09d149a2c144c384491b3d25ae8d68bb29203217416a844912022c2c4b58c7923912c2e42e87cf013a15dc16a844912de185c3309173033a2c2a480c85d013a0b548d086bb0aee335c224911690bb2ab43e791c710ba0b9c35d809d149a240434491e115d92bce3488c8292031f3c8e382e7013a15dc526844916de46b45d4919516da24041258af292034184480519596da479c4854ba9a32a2ec25b7d1c7173a41845d4485d85d20b9c04e8a4d160a21745c68b6f16f21a448ea8b810c0e47a447385170d4147a604e85770492339c0fa812d024206bc017845f20a9217604e91a110b9261e04e91a090bb02745268b05089221748d68b6d130d479e04e9139849644e28f0c5b3227315dc5794aed85d20274576496b8aee1aec174809d149a47944b54a4d804e29324c3c09d0aee112447c8249130e07d242ec09d10ba2e745d48b050d22181c89c8b94a38f478455686bb0aee11248d691c715b2479634386e30d9d471e266809d0aee11245df8bdb033a07dc083869909ce143c8e38502a3c7136401751e1975646fc8e3c4d921b947165d7850f234f1a6c8cdc5030cfe449a5b6c11518292c2e0fb8b07820e0db24c3c19d17b525ae4b58986960b15dc1288af3897a07d40d790968fa708fc06747cf85d20b9c16a84490f9e2bcc3e991db18f221f453347d38aee1aec344809d08921f4c8e384ad097a16cc0678af7835e07d2579c5770d761a24367809d18961b9c576c987083a25ac526c0c708dd261e24f85d9080211ba4b5c577083a10bc237802f0182032c0d981f703ea048412f47cf85aa11248c4896b0f9e2f7c57684bb235a294a3e7c44905aa25ac3e782e7013a15dc5ed91ad033a295c0fa849f183d25ae5268bdf149106861d3898705aa11248d3896b03422bcc8e28af696071a6c2814afb8d3617fa57bcbdf18f22e0c4be919b160d2bce16a8449238a25be5ef8c79173d06864c391a712de250416a844903422bcc8d684b5160525be1d3898712de469a4b5c2d50892471457d8bdf12d62bdc57781a112c52bde8e28afb08920b545ef896b2396448c57b887d0bf225e257bc44905aa2f7c8cd8449235a12ec57f496b96da25ac8ec8af695f70b544b78afb15e625940d0c1a122292bee8e2896f2396448c57d8b0512f626241e686030bf22602582c44923362c4458283cd0c0617e45854afb8dc2472c32b496f95f625bc5b791d982321d4a8e5c4a70662464a8b9d1730c2d47168e082f5019a)))) (q (q (ReplayFast.packedGroup 6 0x127c23545518cee1a042fa40ab8afa3b9a042c0850156186c30e8449187615445a5896515f627522a8cc3b010a24e404280ab0c36175422485508bab187486286190c361b342ea84492096274c3138b1e8bab11242a889d0810b02ac30d86190c3a112461d80850c1625ec496891d0baa257a305c61b0c321874366860b1336046487089b08c172d7452f861513dd02162248973010a11dc0558619187624f4042887d12e5156637f8774810b25cc04280ab1876156430c861b12b60a2c1b8895b0892045444c884b124e182c4b0484b909a25722acc08512e602ac30d8619122e046422483250ab2212a4c7c66306dd25ce4b9898f0892445a4c7c0ab0c3a186c4d249738156187430c89ac810b02ac30d8c3b0c3211240428973131d2c7e2fc8fe1163e06f48b44973889225cc86286cd0892412c5ef862705aa45a42fc81bd163f0afc24f8ffe931f28bc495808708ea28ba4b9c97308ee263a4b9c61b0c3225ca4c7c619064a2972042cc3b0156187422483970c32186c4888997010a263a572c51114a92a162f085db085e31aa4e9c9d1109a274a519c23307b9287e340872093db0a0c2ed49818d323fea305c52f0c15251e06482569237143c7f549178516285a055c4b701550a361b8836d0cc6197427485cd0d4506261458946815702ac2a9828d031224e243ec087089211d20c4c28d031211244d3855195f62a5a146c0ab0aa60624146887d122e257c48e85d50aa225ea2eac28b081a17544c485d30cbe16e427289810a1e182a2eac5d50c06174c4c0865f23ce139248bc551031202ac2a9828d10fa112448d8917089227b423b893c93db11244b0895b093e412c19284690c4e257420091b8922f112448b914908e5246e2a9891b124e11dc1928c5123ce25e2493c95b0516438462884e31aad246e2a98917222e246a43ec9110aa211244968927125611de2068bdf08ee0bf48a745538ad645aa146c55103120a342a9844910f92536370823690fb04644d8887d010e11dc2068aca90fb43845ae4553889215444cd428d8aa20a340c4855290972d844258b5a8aa70464224855321c22bec54d4615810e47bc6084559898204648fb837105162d4a2a9c9ad222e2692146c28d0aa3467c8b643258b7a18cc308428d815611241468553076e19dc3408a0b222e1852146c28d0d761124192904b0c4e445c51b86e10cad0c9665f8a62851b02ac1cb8449051a154c1da83b7077219dc34083250c2a02160428bde864b1a446c98a5d064a1b6a146c189072e11242ac828d0dd241b42a8866b0cce021430ac97320960c9631385f4851b11242ac83970c2a21f4042c40d20960c9423b914f010e0214133828d1a0121f630a8449143e412c31386570dce28b4288908e8c2b11242a8455997be15465178afb132d02ae0c48b6f1b3e02ac2ac8551187625922a8c2d508921854374855117be258a30ac2d508922f7c8c18963163e15ac63781b703ea033411383db07723fa22acc0ab03122dbc6cf82d510fa18547f082d50892156243ec44903120b545b78d9f0156462230ac9d5169630bc5c0455997be21f430a8b7f01ab189c2fc40ab83122dbc6cf82d50892156437480ab0aa203544a086e90aa225345ef86170c2a21f42db8627237225e24a6cbdf12fd03562ac86e90aa202ac0c48b6f1b3e3f8422480d512be445c4bd45518ad606dc836866d0ab9035616a844901aa15942b58bdf18e625c206ad06d0cda199c335855d036e2f7c43e8615206a25e2055c55903122dbc6cf917d05aa072c0a480ab01aa253408c86bb08922b945d48cd70aa22a7c2068a8509d5253616a844912990356224899b0892185430b8bdf0c4e16dc5c391b914c502ae3748fe105aa11244f68a330232460c7f08449175202ac2b280d5081a46ac56140d58d3a2d5462340ab87aa0e5c836866d18ba31246318c0d0aba017c24c807b033a0eb40ea8c570406035419380aa975327bc5ae8afb810e11d2519c11905aa2f7c30b86150cbe16f431384e70a2213048e249ed9336185430b8bdf0c4e16dc57d8b868ab306245b78d9f23063f8416a8449184e27b42ac8a3313122d9c5e4856b036e07dc206855d020e132c2744a3397be185c30a897f0b6e16f4313856b036e28cc5e3455993da06246138b6f1b3e3f8416a8449175230ec2ac897b233a1adc8f389808ab3112416a8bdf184e44e48eb8c510aca15625d4c449175230ec4964ba98c2a185c5ef86270b6e24ac5c3856b036e28ce2ff86750ab927b60c48c2716de367c16a8449146627b45a28bdf167927b60c48a33184e2dbc6cf82d508922ea44f68ae4984f1b8424f8469005a46641774ae593f62d9c6178bc893db072c16a844913da2b942b2918a95cb046416a86bb089232fc5ef8bb520de1b9c6138ae493db112416a8bdf023208cc837917910fa2b94287860b03b6021c4f6517997be2a6a837c9f120de2d825d4cba913362f7c30a8617170e189c2db91b8985f0a2c5dbc087060528ce224818905aa2dbc6cf8a330d3a45f40e58149230630bc08c8c470a1e15642b285510aa6462c4f38b550a062ec414580870cee1c846fc45598a1e0b5435d8449186e15648bc85030cce1a6c36786e717621adc5db5179a3161b9c36786670a0530be22482d514663f8435d899b17be294c2b28bdf0c2a185c5298b870c4e) (q (ReplayFast.packedGroup 6 0xf4490d4809a14610be30f8a1f085e421a30ac80523fa06dc30a86e522d22b0c404819d15661b9434c8c9112362c7230ac1b7033a20148fe86151586202455984cd23d52c762668f9109ce045446f480996d62d1c32f894d16f5185640286bb0c3e15dc65f88090c2a2b143158a8b1dce26aa4f3cb552089185635d85770c3e32fc0db819d172a279c59a8bbd099a0cfc2a386150ca1202640286bb0aee187c65f91fd139e2de458e917d16f520161e18a13100a47f408681b71996382c1e1856b187615ec4048fc720dd466636283eaa0df2024288859c973345e48cc48099482463c52148059996043470583c314b22e6452b43c3999604347058c3b0af641bc563839715b22b6c5518805136a2024315859f0dbe1b6432882010cb20d041e1844b0c213f1e1138fc703e52e665cc8c3aa333412405f884aa2fb0cfc31586509c1706dc2b58e0aa2731294234506f821a332c61d857b20dd431605f80cd099141be0db856b20020ee41da83b30d060d3c2b0917d06da041c9174e0ba43a186485a922908561064341836106c63eec2348560988715ec7114b998af6463a595c3b5134b0b54309410d821a281c08689a514da332c51b844f0a8a296a535c57b0b352696665810d23fa282450789a50a222cac340857d2182101485a918f14d52cae8fe8ccb021a48c44d2d1db1455257652b87cd145a480c32f819d14b220be30c8413a452287c1b0836320610436665810d08262af23f2c2bd0bf5104e20987e515b2143c26689a523fa2d645cc844f1f3206744ae857b22cd1f9620990c1080a1f9441789a59c162a8a417cb59089e197c4ae870117811f965df87e38afa166a209d1fd24662df2086c10d1566104c2888c4309ca139c2028115118e1a943478693156e16fc29685dd0bf61dae16284468a9733cc5954413a3fa2a9208dc5150ee90436665882f0a96144426690c1080a139c083810d0236104c3b5819d243a48541a791988ed714442668f910d4a3e2483790c48827101428885cb134a104c0ce921d22723e22209c7e30fca14445ed83f108261dac36882851f11459e90e869b0bf6140c7f091668a972b0c54c84cd18a2143c7c8819d1f3215ec22783250a962b0430c869b24521a0c28152378c32439a91ac57b2191484630c85e0905f20bc91a91fd23b62ab25a5c38d033520be91a91fd105d2d2611a83dc905f20bc5a586910afa1b6443e862b16922d3438086190856106490890e6a46b47f45535233971e476c5a75231899a36bc86084e7033a10140839215a43a1c845c085df003e1b349174b9996b248545cc8f91177d48be0f981f701c2028a916c4cd1f2148ae352865b09c948a690e87210bb5489e2278472a44b0a9c2f05207a40e17628fcc5c30b8247e2903d20724392d5620e8b54a10f487430f85d90bb610747ee91f896ab421c5aa91f8a4471a4c5554ccb8c3e488c90e8ccaa447187c0db9221240e332a910c5770c3e008404c842f21b9487e86485170afa2382903c1b3035e06dc2e185c11f76481c8fc521d8d02170c5c0521b87660ed41b09204a43303141e85217828e480290acb99099a2df28e0d1c12409484e8f783b085d7009414082eb019d481690291f8a4230a548fc520f8f9a47e2906c08308f1482e2de86290c2548262fd85f5057e190a903c595220929ae51a8a4f23b629aa902c0c505dd480e5238a2d1f22295a900d1ed076647fe10a81f2a3fb109c3ea51fba3de0eca8fcd1ef005e47c60d98b80a3df0d841b1802e834311ac0d0850ca3db07cc0fb80e104bd437686e848ea3d72acc7c88a98a3cf0fe423451db889e15128ebc6890d760d842e186848fab133c2ba87d4a38b113c82951b9889e2a8a8dbd12b0a8d33ce2de863319e6404a8d5c65b0772184c2a386ff85aa1bfa8d2c575026214dc27c51a3889e0c928cfc34f06d5197e315844f1f2a452430882d50772197c1da919d833a3e428cccb0f0bb9287e2ec8a1f0bc1462e2278c7905aa0ec41dc91488a6b133c29a5189820e468a8bcc0c904463fa28b5c61f23b545a6344861f113115162be8c5f0a8a067432f865b0c2e1b74496c2d51259152e5628ab30c5631e48a4861105aa0ee432f83b5033a152a8a4c62b0c22196436d4fb786de0c0c0418fb6a28b041c11381f28f2b0ecc1db832f0f2928ce19f8a32a2730a0c2ee50c58d262b42837c283206b16fc2ee4fd98c5a3b9e19f86509b3f1aec01783612289335e17f8370996b0fe42364c6f8afa427a635c61f0bb114d629a84f098c708b40ea4c578c3632fa623c61d20d930be34d9144984f134482e4ba98516355a4afc28b12e50216042895f0ba9293628f8a4c970f08d42ce4b81876e3f641d94b6f8d16186c2b985fc96bb0ed416a861696a7041c5a9497386de25cc2e94b5b8b862d5614a85da96a743a43524b1f8d26307214cc5c30532176a52fc4f7080a355a4e9c08717cd265e34d8684810b12dc04284d10ace147c4cb499b8d1e1a924cbc4f112f70fe48b64973880a041c27b4965945e021c4cb495f8f8202124aec3251775256e29b84f2925b0ee41da491d87fe2472493c40d218124768db852f0a05245e65a836a91331aec7cd487d8c661b521b4c4e306d2355a426c28b1f11212e1e88fe88eeb045462346ff833a0ed230ac6d707b1182e333866b0be9021604284b70bab) (ReplayFast.packedGroup 6 0x1aec62b8871157615f435a8869121608d42ce85130f822e32434c0990aee1aec62b887115760e2c35a857d2146235c4348a1f115921a627085bb0a8a2ef43068daf033a21a41a7896f1421235e35d857718ae235c3e089d691af15f434c86bb0aee315c343887d11ae133c290853518f604a409d84050836355c6cf828b14cd235e47482350b3d1ad646d8a27168627141458d57080a14d47598b2487171aec2bb8c570d6a0e2c1ad809910e22aec5578daf033a48040838f8711a121c643889b1198e2e92438cba516ae235c2bb833f198e239c7f88aad1b5e0674507828b1f0a0c1416a808310e1239e2bb87c111ce36bc0ce895d020e3e1c46748e79692239a663c57d0b7618ac36f91ab0db12e9604c8ba5135131c6289811522e12e965ab88d701322ae4315904b168e0a2c50348d78d322cd44d18b570132235c5d28c71144a3acc46c4c7181322d5c46b8ba50b7618ac5de4bcd8a5618c25dec57d0dbe36bc30986ff87721bfa5d2c7c1150d235e46b8a2105161f0458d8b95822a0dc25abc6990a560e243184b4d8a5e1a6458e4b479f0a18347734871876e07dc1a790288e371a642bb8687099e14d438d813b10e223e259ac52f163b0e4c3184a41880a174a515c62b10d5275634786dc92df0a2c7db495d83e647b406482151fd1223687486dc81331a1c0db856b01321a6461d84d70b2616442b088f908d20d6c1b1802107f2212c9178535017e051c051852f03ea05d428440998ad606dc34386991876135c2c98bcd2146118c47c91ef0132212c4468cff03e923e635d8d8b17012236096809903ed21c620d91ee90d716ec3094869977a2e0242bc01f0052051a41ec4ab20a920ce227904a905f0a2c1b548099fe22752402c28b229d19a60f981f507c301340a343c3887e42d2086c10d036e0f0c40288090786043440281b70ad647f461d917907c23244341867706c615842528469004248bc0a3852f0a1205e431843e1a3fa30ec40281b7243a15ac34486bb0d320e4426b85910d0a15841b1866887870f84086835b036e1c848ac83b7065e169c34483c3187645e41e843e1821a06dc1ad8b81004a28aa1e1c56b036e1aec1e383e107be41b482480c122c202e4711429b867e2d22086cb3507860a6c34e810d107a20bc419885710d6113c19290cb10d120f61e18ab3078647f414d869d021a0d6c348883d16f21a94420c5150c2a23e241ec3c305361a74086835b23fa20f45a3918b16f520f61e1829b0d3a04341ad883d0c2a1a441ad86a50a2a462c46f483d899a1a445ab8f990d4a15ec9168b950a1e06748b343c3878612dc1e1916905361a74086835b201e1bb21e1c29b23fa0f0c6398aac878747f414d869d021a0d6c15783c3105e009401392051be20ee44b78c7310810f0e8fe829b0d3a04341e1883d06b618ac63989cd1dce403c58d483d98e62dc21e1d1fd07860a6a30ac38719bd0f0e639857d231e18545a6429b85362b0c14d83c3021a2234417829b07862234086835b055e47e45d5857d23fa2e3c41e8b45070a2434289859a907b2f4c4fd8ee70c4e18b48938bce87872c741e18a0e85370a6c41e810d13c62184438882f175921c61ad862b1dce403c598483d87862c7441e894d149d20f631590ab13263b9c510429b878620f4438922105362904086429b8c3e45a421186e50bb2170c2e0829b241d21c641e895d021a2d64438882f06b6462c5e0495da3fa0f0c58e8a3b099a25721c2c38519bd20f641e8b358846488430f9206943f144c5c3483da3fa287c086883d169e214c2279053105e2e4241eca1f021a15f42668ba5166a20bc7cc883c974b287c5ccd1b920a52cd62668f9916d1287e1e191fd163a2cd44a68a1e966b13342be8f9914052c761ad8b34905f0d6c15791f90c3220bc85a8b1d0bb52d56252846a966b0e246054b1d836644ea542c2a50bb929064388a2b86b6187c91481b3055e47e42ec85db083a3e7a50fca2b147229042278d4c93cf15f40ce8ff68537187c8e0835b1be20edc10d81b30536279c542429b8536246a4f3c025123700bc90280c507a237c2157c139055e0dfa334c4690042104e0a3922e87870d9c1e190ab082518568ed8b708a9748bc217c05103ed104e40291fd0a9615ac0db8c3b243a45e4851842f19221a0c33b83630ac2129420984690d8a2e6401083f90cd23fac0c88a1f245d152e30a880523fa2d5458e854b0b7e1a5c4f3891b157618ac54489df9dce26a248dccc70a8a06742278b35152d152e58e8b550c2a201448d89df0a961a0c55b887d0af646fa4efc5450afa113c43e8a9c8a97152c6798ba522fa277a48dc61f2442246c0d7842318e217648e0868123f248641d84ccb858617ea663c5451b5e113c54b4b558c2a20148fe8b550d2e16fc5568cc7155a36bc55c4cc7833a2ae459ac4cd0afa2cd436286cd1fd6143c27391450b39279e40286970b7e187c91089e696ab25345aa491b8c3e246a648c3b7198e0eca637c33f0c9d2ef600f8029242d2d5655c8ad718de2b42595c42b0bb9287e69485dc8c2b287c30a8ac316aa2ef461d857b158a18ac36c86df0cb20ee45954bbd977a2a6432f8ab2977b2d545624b97867a0cec3bd4b95972e2d5c8d18bb896ab487430c8b35a452176c1a78b0e963b25344024a1f900a1854404491b943e10bc20e80c3018a))) (q (ReplayFast.packedGroup 6 0x22dc1248457051e2962389c1b7076511de06a8385132a28ec14d896f148e11dc22b8a2d096e29621c2c29b01aa104c35d85d10e260e141c187a506f120264e7851511511c4e2e8829b01aa104c35d871306f2337c3d2c2831f521a3430188450a2a1e9440488f6908b1a344228b771013276c32f47138c2a0a6c34880d50ba22024451837f0d46181c301853d08261c4c28a88a911f612dc46f48a38a1e0f3409781070a7a180c4518c151191228e5bb869b11ae06bc53890e50a1641ac2fa48098ba20a6c06a880902be04bc1bf8721036e2712404c96f16d614544764713908a2ddc34d865f058618d22e8cc510535151635b8a548537035404c8a5b01aa026401f8bbf027a0dfc14185750e2503564ee829b01aa274428b85110ba215f42a28809115517464ee89d10a22145c06a829b0afa15142e88ff1134d174645287c123b6228a2a2c69105161b741dc83b306d6067480144578c56270a06ac457141e27744e885170a1e0a6c22b80d50aea3fc426784f10f82101491388b281ab27744e885110536115c348857d0a8a3f8443e86d901aa28fa14dc9dd116a0a6c2e885751fe2133c47089d10a1e145c27888a711e210145d448e188ae270445a45d1916a0a6c4ee84571382274428b851111c22734124828b051e17445b849d198a227724e0c29b140d264e37483e4916b277422b88b512de264c2ba89a9099e27424c9c99318e627324c9c9c10a222a9245ac9dd08ae25bc4c989e714723fc445a49e78a2227024b7c1b712de30ea4f2c57513a122d64c988b50a2e27024e8c28b13a1277e53691db0f8228da4eec03f099e15d404c84571426274414589b493af15ec2ce49d186e20dac0838661148213da4b7c5931921115e4b7803f18e6115a48dc9d105260a8c48d49d189a63074279496f827a23be2ba87108e27133c52f47118a3e31ea32fc293054600ba31ac5c50bf5115e01f8c510a2e197a208c3d108170cdc19985f8807f00fc175c099021a2b3a01fc099158e00fc04c89b4853706dc1db872117023f840db83b704fe00b41d983c70ad630ec26b85910ac20bac7f18468807f0a6c01f834f105e275a147c38d189900fe4e8829b013225bc56c809903960e5c4eb88ef007e0b542a28abc807f0a2c6ab8411081616ec5ef861319720c0431a80d701161c4401f871308ae15f46d7859f051e0dc24ebc099142525be56c81b7076e0b541d983b90ad6284c4b78bdf0cba112462186dc91df476c46cd14f0516294214dc09905362b1a430c1b7192245e461d429b813226d404c8ad913a223641ad829b17ea279c390429b8132274446c88ef06b6275c1ad8bf505061a3435d914f16a20a6c5d688610d1a18ac32786010f1e2e9c4edc4d90b8a265a4ebc38306f523be1ad89d691b302644e888d915b22af42dd8bbd0c4e18cc6d78ad5033a1a6c47748d986b606dc2b59159076e32441dc82d522f2157c2248bdf11b10a6e374829a93af06dc3908fd293a3026455849c99fc20b3a46fc9c508ee185446f49c58c2a23b24e1c6070c9d27064268a06937f01e4223490b965e066a1ddc40d077523be1ad868d11f20edc33f8fe10bed239e313886a8c9f3ea432782f910d5236e16185f891b32d141ed82350c2a243246bc35b0d1a23e41db867f1fc217ea456c2690632361232fc61511890e466ab84e306e10a6e30d88988133026414d810d157d026604c829b158502665ab839101320a6c08688ad0cbe276c4e4844f2096151c31586e113d1197e2ba8535080a151c3708d570516291c516865f14b122b634c88ad13b627244f289cf0cbe43044f4850f1ff522b65538a99229e11dc1458a46872342ac14d89ab053615dc1c886bb18ae2b121c8cb5705362a2c1c8862b168e412a209c02923e10e461458a0881331a1c35d81b70ad61a6461d84d711f216442c980b906b60d8c85180990dca0e44209429ba1560a6a438c57b0db920060ce81f28e37148463d441382ba104c7f180cf078a0e3c1f244138d3211a428480210a42104a1c5c57718ad0a6e086809905360e2c38d88011536476c565486999de184a400c9dd173a45f44a68b9e8e372ce458b91db16510e2e14d838b0e3620048ed894d15ad20064a68aa08e3702641c586b5929a2aea2a3c699200d11de2278476877713ac8a7810705060dfa1c5c29b01322d5c1c583bb198e26c4507828b1f0a0b548cf85458afa0ec41db83b9033a1b7422ac65b0a8d0eee04c829b16ae0e2c55c862b13bd0e2e1dd838b0afa1a646638a250516167c2cd850f08aa2c7446c445582de0dc21ddcb15165a28844e0828b1aae453c11b840516361b1c29a438b937e47144e1429b821a1aec2bb8c5707162b341c5810d01320a6c7f88ab5159618ac1dd8aa885370e2c0868099151a0a6c22a89ef067e239a22ac10d01320e2c546829b0c5611541dd87c113a111560868577053618ac34c833f07761154267852118f604a438d81af02ba142222acb4911c50eee2be8cef17790a6e4ee829b11dd0e2e35d857718ae1a64238809910e22aec1c586b50a5e3fc44348ad71fe22abc4d985bb039615145de808108aa18346d7819d14222004145896f1aae0c04181835506a6104419e83bb011521a635d8c57144e2d0c4e28b25051616ec5de85450c1a11247f583031aae1b140418405091d1ad61c580990aee) (q (ReplayFast.packedGroup 6 0x2e761af837a971b03a486a4b7985ce0ed25b9c53316c92dc608884e696df39fc6f481631d4d2dae06480cb0c852d5e19a865696a719d433b810481bf037c051441f8b82107c2ec408981ae02225a1c56b16852d4629490e4969317cc3424ae784a22b9a5a3c3bd117d2d0e430856115ba087406749c3a3de270a59cc3cf042a086c0fa49c38aea3e2c4e1802e965b448c2fb8b298c760bd2592c0bf23512c7610881c8963707e40fa80f51a512c5e02a8146962b27340174b07805e06cc8fd4a9189b2100a538c157020929b610a8c9094bf0b741d24a57a11637548488dc491c31aec4704a558d3646c2526cf211e6e0bec7214a4784460eca520ca411e3238e417e8ef09483290417c82ff1c5d290671382fb1dd90e8e1de83a2947704bc12f4841836a210251cc35b06f528b610c80fb02b9289e10d81c8944b0b7488a4a2187f200ba0b6c16d1cce371c0b38e5c82db27bc6e8816d1d2927be0b081631bb126ee4dd899e93d300b401486b90392418c06589e7a26a00524f2c3ff08cd20be3418681105d22de45b86dc93c7426c6b049df8d0219cc8728cdf06f6140c110812702b9277619b8646939b15ac4e649db89b604124e6c4df036a27344e8d1390ac127362b588610aba11a40da8fba938b06c42ae49c391da04a40d9810503e6060490048a7914e2a524e0cf371dee0be479049bb943a0b7453649b18bb61a042e085c306fe2656093802e92e70d741af802e92df140427d868492bf135c430495d80ba43ba4a5c3350581228e45191ec924f0ef436e491ba07a0dfc1ae802e91e32a443198a8e91db15d47c5802f025213ca470c5711901237e36f9013174e15f45dd48d9825e0e0246bc51114e922de34a8ad4916b3d2c79b83d71dad22ce6f28e7b02da3b42455c05f1a71229e1de8a8287430ef41d047d381ee03e434240c18182032c12f4247848e1f4a451c21703e5221636381f290c315ac2ad484b877a1aa2422c09303e9210626f855c9013088c1e84535878a2212242c57120bd0eee1c7862e870b00fc2b886bb070a1a2c29a86eb0d9e12141dd8624890b00fc1c285350a3a1aec01f85710d161bac367848513751f36284894b0a0514d601f84c10a6a0e1442087cd007e15c45a98c7a8fcb180c3038a668f9b14d43f287cc8f4b06dc2b0453587761f9429a8841070a1a2c01f857115b21f047d784cf1fe21e9409d812909e20e54422867706c206841588f591dee20242278abc908b101456c86bb108a2af46ab90bb10120a2c617844f21be412a422ca6f14a2462c51b4535807e15c435d91e50c4a0e14242853490830e1428e803e907702fc05e83d0905f100c8f7480993960a2c51b44c78966131a3f2c3851ab600fa3ecc38318991f368af8a108a8b1494223438598a20e1229cc65f06f111de26c907b08050e161c283bb898200fa1c2c385077619bc01f85710d76193c31286cf08ee2ac455e90c1081a2a8a23bc03f0dd61a0c2b881b718ee15842c585890b5a11a40fa884b004202fc05143bb807e1b8c33b8476870b00fc32785450f4a1f341dd8bab099a0e121ddc03f0c9e15143d287cd07761bac12885710d76149426085b50c4a15ec6d88539033a3fdc4f188d916a10eee01f87a509820eec49389cb163245f45b443bb93c62d448a7828b077629423e6c64f0a8a00fc5c78b4f0f4a2dcc8c584c117211e962c38c3a8ccb27f41458a6e8c9f12d401f45458a4e00fa29cc03f04a215c45c081f5003e32ca25ec1af22f112b614185d288ef14e47f54385971e3fcc5b343698c0218a4327410d897a12b406740d58aea13ca01fc03f021a035455f42eb8b7a184a06ac0d5007e04341758ff118a2145c46542eb81aa00fc0868c5105371444554428d8a2e238a06ac2eb007f00fc561828d06d215d406a834f05350da61468385007e26ac1b48aa6851b00fc06a835b141100fe06a803f051a0d3c1b5828b13610a3601f80d506b6283a0d0cb55034100fe01f80d5051a0d8c1b086770d0631442ba850f214a13cc278813b082e00ba146c03f051a314428889a6851b0a3406a834f105d0a3606a835b007e31442888a0481330924147403f851a00fc06a834f0d0602644da85750cc90a3606a835b01320a345288477007e16ec2a28a37089e0c9453486110c4e15422a2cb6f198e29ba146c03f0aea03541ad8361069e1a0c04c883b036e15842c8828d027615142ba86650f8a2932332c5bb12bd15162ba87d9149911de01f8ff10aea03541a78683013211dc2a2828b138e22bc11a836d020e31ec2e8c50f0b4115162ba85bb12e511de06a803f08ee0d6c04c89df14a111de7f8857506c60d84341883b036e15842c9895d109604ec06280bf005e097c23180a303e90a362ba84f703ee11fc8bf40d581aa0a344d5429b8a3e2c1c63d428d851a133c4f2829a88af1a6c34283918b8a44f2146c0d515860e14146803f05360354553836910120924147906113d10da61458390851b035414d803f10c20e1434885bb08ae2acc266866506d20a3222bc0d5154d104e2e387e4870b314401f429b81aa115c3e683850aea1a2c14d84130d76174428784cf18f613c409d8c2f0a89115e1c2813d06f60e0c14d8385027a1a441bf8721035e15d4209891a870b03541c28a5716f20a6c4208c50870b0a6c06a83851476265423b85d10a2a) (ReplayFast.packedGroup 6 0x19b410b82130a0d25c659384b1019d0a36344828d0a2a25c42608a5911fe240e302890292e3145428888f70c0623d2146c6890d1625c4260915f0c060a345ba515f96ee145c4725103a206298c3008a6e91ef144428a88f6a2b725a408a893094b325c4303860314b123ee288851511f5451e5c28b910c022e2a881c6890d0e451408a890f0c02241252cc515120d261659386890cd6199c345866d0bea17ec2848503066a0884254815d003a00ac0678077088e20f4219451b8cd6199c28d8985057e17ea4c2c9850d121a1c3458aab15aa2b2428886071582130456949858a3601e436186870d161b244c28a590c022b6c55884b70cae2a8c19a82cf15b20a0c8a74f3784922d2a52cc6890d0e2b3a4c2c0790d12180c30289850a2229642608acc94b31a2455f49858d1219bc361868b0d921a344b88a3d0cae0cc419b833507620b3c577896385061ce228dc50f1216258c28d49718d121a2c4b889758c0a181c5bf49718d121a2c4b3cb830c062e224b1c50f12162c9c08386670d1619b4284815922063cdc7c789630c0e25c44ba851112cd25c634689710a22046452c49718d162aba4b1c6890d16258c55486890d1a144408c8a5292c71a2434589630a2225c2485c6670cda1284281451b80f2143c59381070d121a1c345868d0a362e14531811912fe091c0c981592205146e287851b164e041c33586670d0e19b4284850302b2128488191271e6e261228dc50f164e146c4854b278cce19b403185089217143c48549858df61a1c345868d130a18045c8811914dd2616343868b0d1a2e2c08c8a689217199c3368503094219b43338f370c891bee4c286011315146e03c850f020e19ac33386870d1a19b488585090a06128c0ac857b22061bec28d89311f1e46f452d46fb820e1a1c34686fb164e04644858a28a207091c8814b2792b2242e1c6890a8df71b0c343868b164e2cbc603451b8a1e19b4333850902b201e4251866b2216057c08386870d162e34881914712d2146c08b86fb019e3e3c38580d116fa01ac1198be0a28f041c335910b09462e34881868702322512881c6cb220607e28a2c6870d1a242408a8a68a27b18ec32b513b8706264a3bec68b0ef9447617483b6814f013405350ef854243a631085daa1bf039412c50d3859a0b3c03c8394948f087452350cb89ae2792532c35306d928664cc8a1905ba2992864c3d7063a1d52822d04522f542ee3038978a1671a2c35c85670d9d38e62ba8e3881bf011406f5099899e31ec278805512a9424602a84f09e8f18ac3094ba58c422e9275ec4a920a9385e7a38ebd1c2d422e30f85e0a10f03d407c855ca0df15d427b506386622e327a3c1d31c2d3c267a385eb1e113dfe19382b89eef434c8ab4f1581ba126400847478bd60c9c3a34f138d36104c31a802e9c43126c8ba4c8b81a601b222ac57d08aa1b6260bcc171e2a3ddc2f68f7e982f305c78985e51e2d305e2f585e71ef1304e60b8c8b03a6304a60bc1d1039a305a70bce21039a385a3a2c26909361d1275ec1d11d7941861bb83eaa0ab0cdc3214ea7a13205cc0b38ea6a09b00a40a0504987a60ccc16742ed84fa0bb2822d181068925560798954a07b0fcc249843ca01f01fc03e8e14831b099c17c818ca00f00b4015836507f5400e0b08e009fff08847d14fe9a3da084c0f94fcf808e3f3a7f1c047028d2f5e5d78b7f0a222f1a39dc5e70e761d44381860880232f5c21e80110e83005c3a04fc78c32325a377c6ef22393ede362830e9f3f18741874f87871a264a7c2c589093e156a7aac0db214e01b20d4c05703520ac279bc5030a1208847ff4f2180ae0ac25e6c69917993c664b9802f02460dea77bc1570a113bb609b853709e93a5633f855d0ac2100489c4e5d8d7215ac65f49cf8d0619dc28348a9939e22a428888a49c8727644f58513115d273e28b8515139d38e67c584f09c5f0b543c94e27888a0b4a711c6e9246e195c2f084a30c8e0cd4705c441059d37a626d85089bb341341c791ba9ba31ba41f44dc78d7242ca661c47d198517f630e85fc9b1717b42f38f549b0b0c6c8ad4d5b85ce00fa6a6c2110381345e0f686ce8deb0fc402186f4998f124c1f9843486571664101832a995f03ec6574c1d842605fc12c499b8ace451a130c699183a345c13087ef1336201c28b85110a1e031c061802300361a6c6b08595198e050465287a2998f018c03080230036064c0a48bbd198e1fea69ccff10f3d345e3f7899b100e145c28887e91fe21e724cdc99b2146201a67fc06322861e72677c3bd0fb9335e24d82650e89256e2ba813112b5331621390b4983b331434d87fb183a031c061851f1ac216545de8cc7884e1adc3fa4c1d983a1fbc6628cc70d1e018c0308cff19ae06646774cff8d1e018c0308023003633bc124814919ae065a677cc890f45335e3478c89071a1e8a663c7ef198a1a3c7ce4cc58d32201a60ec699100e1a3c60e4c3ba21644142bd8c3a9903345c0364c578c3a325a621c0a1062930ee03285f90c4e4322617c619084e411260ac2230e3217f41e947a58ad61e9250ac62314292fd631088468f2f088c3cb403d81ae00f2420c56b10810a663108298977b159c66249e98d7627a25d6cb3f08691d162f6874506512386470803e9757335c1ee4ba9853a0b4a5d2c2a121cd2e7e2ec8b5b2061)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x440e01b8e0709321dca7bbcf771bfd411606e80db1bee1cec6da4f778192380416382c31b6a37e4898870d212645a470190451be6084c6fb9155033e37f417b8f76a08b38041639169220638348ae9081208a37dc10880f1221d45a68ae9081029f07ec10f821b1be603c40a7515d8e0a44c445c4bad863e2eb2898c7711bfd440e1118217208a37da45cc8b91b6941160648dff204b36d470183d7063a03641018df9208a0bdc17c8dfd1eef09dc1774bad8c960d2a057c0b7015e0c5c1f98f770bc618fc6fc803717593dde0578bc5006e41fa2acce0507de156239dc73b11730b1c700473b8e7637ec70780e500c2110470284a31c0e0fbc45c8dfd20ae0cc47018b2f1c1a12643a348b99bf6383c70385eb088238147bb83208e7711047078dfb1c2222e421d873a9173383c3258dfe8e7737e445c873a8e97082c02d874b21a21bc468590248e970034007874aa1db039c6da476586320be48228765226143360748df6a0ff38041618df8a0bb10ec6fc502580261cba80ac201063a1c5272fc31b1bfd34161fd8d0499f717ac707434785f20d1a2acc5e5117233ec2ac86089cb31794306845c9c8701fc8764d3f9bfa33e46fa4ae1802e0ca24bdce050e8b11ec4bd443b85923802172c1831c01080e1618e008307060c6fb82e502fe03ec6fa82071c060f7c41d8d3e830707ec0fe8203040237d47068e03145a057c0c18db51c0e10ec6d489f320fd10ee1ab8dfd145a1d5c3af843b1bf60ccc161838d1bf237fc1e4826705f20e5c898443b86ae37f47038a2d030636d40af806308763844412871907aa37fc1a586490e7d10ee3a2843b00122b8270bc5ed07de126c21e4cad995a14326eac05302852dd628a851716e90a1e30e82869abb385c72f4a7d914e264435b8a7b951a0ef453d4991951e0ef453e49198c7e0b4a488ced71baa05ac74848df914e235e46f83bd11ae36f246fca870a222a2a454d01511bd22960b5817102e6396237cc0d90df101be629806f1ab9227e4548e42912b225444f8919022a244244fc10f0222264244ac8a5112a046444f49c58ad627127d6c3ef19f53e6e2aa8bc69a1336cc6ca85ed1a11015e02b8432885f0144344868b085d343602a8148885f0fe42174cfd99fa179c2f58d9899fb34342f28cfc9cdb01045ec4de3948e02126eec3b704360ec20e2c21d0a9e07125a3cb471181376e50489ab05162afa6dec3bd14f136ee08081c09b6f08d44a7437d8cbe0df26b5c4cf132d32fe33081070ba610146464caf8aee07d2655c0870232076a64cc2a5246d304e31091a096ef145c6284b658a622d92593c42722c9296e17e82fb1cd926163118f9a92e31b847d6490b85060c32472ced102ce3a8a0b1c1631cf523668668e3e8dab1b5446c8db705f236f246cc2fb05fa377245dc67722b922e66fc85cd1c091b566dd8ddb05fe378a368c4d70ac518c634c86308bdf0a7446c451b8c3a32fa23fc12502ae148c0cb4421a0ba108426990dc86ab0d54174921286ab00bc0df91fa850f0a74187410b86aa042c1b641099162231408c8896811b1f9452e860514c10106084851b0082138c0468115079a1a1c2878689120a26148218908811b143c34486870d1a02345318985208629a2046c68d0a1e1a2428a808d1171042628d86870d161a3408483cd14890426020851b0a1e1a1c345810908fe23aa084c1090a2e2c9a084c50f02121a2c020868716fa26145bb86890d6e2dd2084c0410d1623142878041130a130436a8108822709442da41098226042428d86890d0e1a2c42a8b85172214645c588510f0217bc3688287192517be2dc85cf0b720fbc2f746d58a360f3223fc9851ad62392046c68d0d0e22f44c286b7117501be28d8d628083023402080790a1e01bc0e5832a885f11fc219432b888e03b6071848704d501be0af851b00f2302401a806f0e161bdc38290670a1e041c076890b1b2a111c0718cc7090e3684217826a808301e40af851b181200d403780410e0a419c6d08cc71b2903b66d6832b19990106224808d020e1b2c0fc80790a1e064c333866d008232bc281404182be00d40378707204a43e4046851b182632ac07780411872034c239808a811b01e4076815f0a1e041c333866d0daa25c4284817f14b635545f9803500de1c143839067204a331c6ac91691852023464c9103195d45a62528cc294b701e428d8a5b006a302252dc50f0cda199c284817f00f2296c5f951038d96440a52dc50f0a3603b436a84e302be01bc382906714b5451616082ca885f1b2c344868b07f21c5c2198557085d440e67181f694b7361c4858d9501d21324663847b1b4125c6287851b0cce19b4283817f1ac51b562d59166823f25dc08c8b7c81db146c262815f00f2302401a806f0e0a420436a811f01da143c4b840ed83f6084c0768c84823f057c36186c90cae0cc419a83371a4e34241688d79023e05fc64246d582be146c03c8c09006a01bc38690930a1e12c42628649020e1b0c3648193199a018c36a80cf1a8e195c39383371af11b56287810702b2064a28dc50f0d121a1c346851b130a0a3436a8a5b2206451252dc6890d0e1a2c8a346d58a1e261414686c30d92130432b862722ce15ec36a8b270d0e1a34289811514b51b5634386d51211459e28791618cce19b42814b278d0e1a2c5584a598cce) (ReplayFast.packedGroup 6 0x2b46f9818301d6155c704808104d20b9470883371c06082c37842e584d205446fa81a51c1a155c704853d00b637ec70380ad1be6060c2f6874b08ba380c306832f1bf9016e118832d1bfa01fc0c18dff208a02b46f9805b0666380c10590d1213a03ac1728df71a0e116480182c71b690b9639d8db5046237fc82280ad1be60ccc701820b065a37f403f80bf034a38340a88df5030603ac683815f1a6a04740da8fa4846306947068231015a37cc011814f165e12846fb80cf03fe039c6da81671c0e060c45542318046053c06883ec834b06946fd80ad1be6083470381831bfe380482282c7058636d46fc803700da1c3c11887730eee178c86741a5834a37fa008c5ed0021069682280ad1be608347038183031b33ec008415182a2380c6ff818d0046053c056819d005600741e991ef13b505466ff818d208a05446fd80ad1be606940568df30046053c24880cf01ce03a46da871f1bed063682282e51c2205446fd80ad033a2d4c6f982051c0e060c075814f066e0cc47018dfd073a063419481ad093214f4706906b09b640da172cdff208a381c24d80ad1be608140c1807d02a237ec2f6873482a30544134d0451bfd05460a88269015a37cc102807d1c0e060c1728e111c020b1c7078db50bca0e7a172c1510052252a134ce070052126c4a58e1082a306740568269033a0b94199845b015a37cc10280eb0046053c2518b8d019e37dc19380e70e0a05446da445b815a2d241344329815a37cc03e820501d6060c37842e5833a02b46f98023029e09a419a82e50922033c07480e71bee37fc6da832382ce4092172c0ad033a09a419a8b490bc602b46f9820500fa381c0c18e01058e0e7c6da426996a615442fa867f020908c60c185431bfa01fc3b94209961a38120c6c7371a1609a415940ad9c0e08c40c68e11066a37ec1988dfd04d2060c0568cfb0e5d02b6118818d1c220cd46fd805d01f637d419b8e03066237f41ce8dff208a02b4066807d030603ac01587491a1641cc81d90d0831b37fc70382091bf606346da805901f637d411883331c060cb46fe9045015a02fc03e818301d6053c24d87ff0646424c0e582e507aa0f5c6fb89491c010b968228bad1c1d063607d8df5046208246fd83331c060cb46fe839d1c061cec6fb83d7208a06341628df884131e4482280ad00ba03ec6fa807d03061d02056c231017e03ec6fa8183004602b410481fd040e38346fb8e03104a1cec1998e111b6a37ec7108e068463008c0a78231019e43341948e110f2203ec6fa81fd0b6237ec02e80fb1bea01f40c18023029e08c406780d10ef60b641728e090e8e380c075802b07a60e5c0d683f38a7a11ba172ce07065238442d88dfb0bda0b92194c2310e8e380c07f80fb005630344ee86430bc6381c1728e09181e11bc5a0854d18290b96011814f0462033c06885b11bf603ec6fa8183092600440fe8df70e76001c6da42319c0e16c46fd823105ca37f4248805d01f637d403e81830652384425484a71c1a3824104845a865309a424880fb1bea060c19485ed0ea2390c3bb82090ec238341f984a51c1108c62d880fb01fe2d24250849f0ac608c46da80db1bfd08c66fa849f1c12128470685411c221cec0f885f90e7637dc6fd8e070bda25b411884af17250b96248818305ca12442d88dfb00ba03ec6fa807d03061dec3ff90d105b241446d485f11c22381c2f68ae10ec3124421e45f181d600a425484a71c1a17c4704474781f637d407e80eb00520ee445c876105b21d1c25484a71cb238323a3c76105b222e45a480fb1bea0ee42d88dfb01fa00a47bb85e31c0e1d1c103818301d600ac1ce8e43207706b4249853d08de38227bbc64711713966704907d073a1d1a607c46f08d215a42ae476181fa22e407d8df5040e01f40c185b11bf601745a4877b0046053c24880cf0ec21d341dc802901d237dc6ff83d70696192432285e306421d1a5a4c023029e034486a48b98046053c7088b4901a2033c25088b88e8f1d1c6fe4b499c2203ec6fa82070b6237ec02e807d03061e443a0d0d11b52381c2f68741087922e636b8e0c8f23126c703474787660bd22d8ce07181a303c07f80fd00520b0415c8e110bc603ec6fa85b1093603ac014849f094238247068e0f07e6150421e8e590ede37f483985f1a0fa0e5c17a45b18046053c06790ed0046053c06780d101fe03f401482c101f637d40c18c0d181e0ae4708849b0bc601f4172839e864f03a40738df71b6a059c8bb41838306384418f8dfe83070c5c014818305ea37f418c8dfe83070c5c0118183005600740148c0f181a47bc26d82c1057317c45a441839cbe37ea059c0b3030506060c085b0829f37fc707814f1b6a1cec6fb88b91bf607ec18d80dd0882381c70285eb07de00443c882b8829f383c45c8dfb1eee053c06c8df7042a380c70382b78bd61d1c00b82b6829f3ddc45c8dfb03f6381c2f58011064e380c881814f207645da881c215043e37dc0b38df2a0cb09f417a4f77816241947bb8e0ca0cb22e46fd81fb0442088c10b8df320ca380a15cc0b7117237ec2f582b8a0cb41946fb48b983f622e46fb873b0422085c10a8db51bea3834701807d1c020b0c6ff8df901b60c748814f778932381a45cc8b91eee07ec0b380d91be6380410f821904420b0c7018df51c1a37e46ff831d00fa)) (q (ReplayFast.packedGroup 6 0x171c17a474183de36c239dc4a3132631340748010834b18b40d247358ae613c2399c50901e61f32398cecb1d32059c6ef472f86660b0238fc21b07a11c56097819a85734004628859907b509ee2f982b904f60d92385c4a90c851bde37b81f504460cdc385906b036e0f4a385c3370952130432146f98952277237bc56b0ae2454a378c2630b923f9c00f8140838f108c84541c18382071c10e855a8be3007c01481428b6302fc4a345a58272049c1c8455986ee34a22abc1f5009a07ca2a7cb3f198d153616e920a8a9303e48f1437d870e15b409b84f30d06134c26a837c88bb0ce44ee83b088b71874859445981ea070a21dc04d2319084607a8211038510e607083ed809a02821cfc68d12e6279c342436f8a5a14221a3c61b0dce3e4a194c6e719a50c9e30e919086472e7c5ad874f20624892190c5dd0d020dfa172c5bf16550b8e2e285f48567188c18a42ab8a4a142a131c02b00420502105c8f722bd08162528d708013002471d8e2905f238ca101c6c507c905c65b782031cb605c46e6420382d605946e241d1889e15220d2c6010c990636753891083070d441458a2505ba32e40e8836e82ab148c63d414f86be049c15540d1884e13d433f90b4816f18842ef40b5870e2ea2059c6730cea31b2057c57509e610fc83740ad855204fc1bf405b8c4600fa009c26113c5004619b8d12801f074c864400980123c6c17e8ef280130bfc17d8eee800f11f48b78cb2800b01445104003801e37ec0048df304c636d40038df702ce000c05b800501a237fc18c8dfd1c0e150c05785e31c122b8c4bd400f9cbe000a003c0e90009000e0018e07001237cc0028263093612640748e11015a3832001c003001237cc00282631b6a001c0b38e011a1e37da006c35b06fd001e0048df3001e001c002800f00261c1483a80091be608146fa8003001a37ec6ff80d1017e098c6da805b029e02cc6fe801120fd02ce6bb824d19f100461338764801f000c0068dfb001e37fc00280d104c636d402c9027006200e401b80111c09003e03f807d1bfa37d41d69122801b00246f9800504c636d400681672199003600180091be6001406882631b6a016400683d500261c14385800f0dee37dc0ff86f90e2a005e03e81d8801f0f7c700400d800600246f98005001a003c0ff90cc80270014068826322ee36d2007cdff001237cc131895d1b69003603f807d1a7d000e6ff800501a2098c6da8059001237cc701820b00064344685909d001a37ec159801302a900360048df31c06082c1318db500b2001406880030e2a1c140068e05001e00c401b80119bf209bc00280bf0176098c6da805b0582178c5108e090e66381a007c0091be6380c10582631b6a016400280d100061c543828010801b098c6da80390021000e001800f001a37e4008870520ee0acc1018dfa801b001486682631b6a00340048df3000a03440b387628023098c6da8183000900267038dff001237ec18d80110e0a419c83b8cfb0e5e005c21c401184c636d400280d100b6053c0ae815f22ed002602d814f02ba381c0af800501a2098c6da878702be37fc00280d104c636d48338e010586331c6fc8e0922f606942f1915712f5001e0ff8df6800b381c00380b50009001e1318db51bfe41140598dfb06360b8a002c00500c6002424980071c1100266ff80b31bf60c6c822818c800f053c84b8dff016637ec18d82631b6a41147108e111c1e0cc42f58dfd06421d4483b87770e0a10e40048af8800b37fc0598dfb0636098c6da90451be6380417285e30022384400384991c1a02b42d580051c0620941ef90c7063f439488540059efe1d3483b8fc10e0a05540028af8802337fc0598dfb0636411400842e59bfe02cc6fd831b208a0b94708801189360042172cdf31bfe02cc6fd831b04c636d4822814f1c1e17ac3fe8d850e661cc47048e0d015a0b946fe832120ee1c148bb8b0d1a6a10fc70242e5a0c61cb401384b722710b8e67d800684d3153c0e1420980b24462059c0b3065a37f419a8e111bfe41141318db51c1e192c1018df905c609a4306875f1c1227cc3a28208816701940a790971c12381c032814f01660fb470640b380ca383c2498dff208a098c6da814f019e128c70885e5063e1ccc0598e0084d30c641a340b3816608346f942639bfe039c39d8df700c2053c703826304d2384425180cf066a0cc419b8dfb1bfa380c1908d0b0ebe455482e42699c0e383c325843b08821562131c0e71c1e01840a785eb0bca37ec708833521a908c61ab83e2834b1c1483a81a51c060b0c6fc870d2126150c6fe80e922aa37da0d2c0bf058637e4068814f0582150c13187651bf9060e068806c82a309e416040f1830a0572056cdf71b6a03c46ff8065015903c66fb8db51bfe1c7c6fd80f11b6a054419140f19bee36d438f8dfb02a208c40788ce3030503c60a7815101e237d43c281a484630534248814f0b4a04345f187890be6381c2498e09219614220d2c0b522a614f48928458830738242498e0682a30cd4056c71f1bf5016e0158e0702a237d402d84910932124c7068e090aae119c25a8ce280b708c402d8dfb1c0e02b46f98183034a09a41728e110bda1d2c701832f1bfa0c843a887771afa385c7048fa11c090b960568df3030603ac19b83311c0637f41058c2c834b069470681511bea) (q (ReplayFast.packedGroup 6 0x1cc41e4881f1a6205cc6e985eb1b951cc60b8879c879305a40b383c8895b1eac398887f0b72018403282cf10fe0184223840509591eae398879f018e02ec0318061088e108c3d584c90fba205c87290ef1fb21f1240fc06500c63a7475785eb1d71205e3d58061088e108c05d80c70a4e13223eec52711211eae0308447084e1cc403584c10f46030c0b880bb04be1fbc3cf80650f5a214c11a85130f551e8e7fd838904c11cc634986b70f46351439847a7a1ee427a3d1c6b70d2605c403086a5088e205c26087ef0a2e1e9c21387a28f573b3476f85eb1dc91cc60b880610f5621ec22384271906213a389c11523a90f2603280611bde378215bc8831ace21d2159c4051779095e35b887a84230274159417182be05c42bd8cfe82e305c429d806321ca442c3fd909f0982200a0b8c1710fde018c030852d0326428c083880704223e343f44211826e2f8a0b8c7ef00d6018c863818721ca32943f490a3100e3224349910b0ff501ae0b8879d0422095c03587e884af030c05d806300c214dc6dd819902620972108c06100c614ec0cc824b00c6247c8a1406b979a201c0b8871300d61fbc031852521ca442c1e68c51056e1ea2035c7130fde138429d8dbb04ae04bc0308063033201ac8a1879f0772161c108915919dd01ae0b8806300c20f247518de5065638f448f806b1e990f2634680c501860f242d3918500c2009c00d8447096a16cc2eb84328e271c4c398851100c6275c8a1473182e21e72389c171044e1e7403180610a5a066215bc605102e1eaa12bc06300c2207c0cc417180c60184011801b02be0adc12b84e1028e05c4292908c84af018c03087e9130e030c05d815f04ae018c030825f0a6205c40ee82270f3e253c3ee8c910d0619dc65642b7973e1fa4636806100c60adc3cf818d0a4a287c3f746a786b61c4a15bc06118da018c0c6850f1a72379c24c80650e62031406183d102a60adc3534d39979a201a636c0c30176057c12f8525136e35825cfc15f018602ec0318061173e097c12b8531027a05c25cfc06300c2261e28f818c905704f483788278d060dea40fc24b18d9205e28884c10fdd1ede30c8fa68c5318a4326479f8f3e1edc287852b18a220aa3dbc0631ac243942bd910b213e207a3cfc82709821e7c41387ef129a20ac34887b71912205a3dbc6910d4a145c69c479f904e1edc4a6882b0d2213043f789871ac22e7c35285110a2e205c3cf81371949261e287852d130e1e7a422c24d1089371634283af05d937061c690049b77018403181968bef0cbc2fb4db58d121aec8eb91b29b631a2c3e984ed129136a6891830c9b171b2436186569b0b448c1874d7d80f6020470d4d7b8a6215b427c4d77881a11e26b9cbb517962f248298ba09ae335c475684951d6135c624c84931d6d35ae5b784f489bf1ae4342823989be08e269fc36f09b241a211cc4dd005d00ee01d82388bdb3ba477085ed1d9d1236246826a9a6b0c1c869416382c63792571c06d15c600d40014d23894e11a2689c21b075636ea000c31b01b600047aa4d0f81b6429c5864253811e0fac1298010837706ec2c98c369a173d7c6c58f0c93ef27f435489f694b7296c0014d07879647bc6484cfb93ee27f430089f099a707c4691821896872d0c6b98cc6855b1884156829920610716081814b038a13ca3c2c21d094a4034015913484c71e144f3853708d2098c8bf4cc389aa0502485c0831215323e150921101da0c52645c1691b810ab615685d8829300ac010814898db006c011806118d90ab63a782ad0bc127964f28508982b30544994c6d8292065a61ec07d0a8212542c24c2d85220a7c0174c15877a24d2475c4cf19a122f645e915b0222043c52248bd91d6227408c88bc93ff0ef44ff4c0f8a2a043c8958b70981b0d447e54bc18ea62a02591cbc10a262e42590cb210c662c8a5dfcbbb10fa2efa5f1c26121492eb6135830c839b07344a74ba9854248425cfc26121352e4e1de90f48bef19dc337867d0d06419213ec6810cee19f4341827d22461c242fb4b6f824a04d401747858ace1e123b1c0e90ec50dbe34d836e96db10046bd4b498d1635aa4dbc217136d271630c8e228b9715947c2438580522712103c5cb0709022610380889687124c86148ab8a6e22aa089c6eb02252d0631191d288b71ba422d4b3f8c46371a171c69b05c5060610981808bdf0e1c2f74b2b82ee3f3a571c033191518d634d863495c3127c6614a21894e44424f7c51f191d279e2b38c3c887307a421c421183ba08424f1c07b201d086610c902e93b719c433c85fb0c79273626b8b42916f400445b49c5803a27324bdc0db17891da600e876892db05944f7491992320b424aec0e104d5252e070911e9293014c7fc42698282051402a8bbc83cb087407a81e504d1251e09d81290721244630e877c913300fc311889891ef09341f5473b8e76315a472c6891fb522e61388708915704d421484f49003105c27847ff820e20023c8c69b099e140a089c57102251e1e316864c8f0b2ef43a28c3c8ef7188c83647658d1242c23b1c4a300211d8619a82d08ebf1a6c90484a3224d0ca634583288ea318845b6474d8e5e150c1d841d5823207523a5c20d17a218cc5e9420d8c5618b45e7415391ca3792035c0d3006601ac3829081041a054a3a4c59313891d1e04383048b8f) (ReplayFast.packedGroup 6 0x250440289129ba7285c8c985111b9b13046ed4dcb8d36420a682d19d076d323e30e8c8e97732f0c1874b89971234145dc4dc7a32624fa6e0c0e1062136ee2c789cc82ab207c0aa4db59b8214d26d8ca8d127a3fbc55f4d9f935a24f467a8a9a9ad72dac1e94ca59f120a0c6524d67828a000a59dc9b31286359c550498f8232263c59d4ca5994a40d26b3c0870232000a6b0cdf10e42086c2084ca5880a48aa56ec0990d360e341e286e907d6370429a8639194a0b8c64b882f0cfe1a04335861b22da132c28688f915ba470a69fc251007d34f68f982ce8ed71dac8414a4b8fa6050a518ca0f149e1814518844f149534e6105860511d10a5621382949a630a941904d1b8a3e27bc8c485dc852b14c481c85dd09a6135414a4d078c42417a5bdcb890236241a50dc1151f1923ee34085b70c260b746798a1a91d323ec5bd851711d1293e51a8a0f089e293a682d1f713050a561538295005d2f7618984f68b9727e42e584688f4b03e458b45e189ae1e922eec5dd0bc219fc5ee43218bba0c842e085c3027d2e6e7f684c889ef207c5b94431803a10c45cd841f0d12176433f86790ce613da67fc12920dd33be28f85089123109c8d24853884e14dc42941ab898a110421f819b032e22440d54bc38f7a0c42429c41f0bb219fc2e18852973717842ed84310e9d25967f387d29257259449544eb820e13aa5c1cb9b178523d629b8ca717062ef2471c8f50a22238a3ccc4170f3112fe37484a3098a12fc1f44cd78dd21d8c1f5474989ae1d2265ec6e90406195a657c6e9195b09041f44ca58c7217d264ec6e9227a033a644c6391859320e7f285f880a301440fc4c778d161a1436084f280e714dc0398429088d201e33f8807015d31b625884c5019d2f8e174830e827f04fc5f14c3ba12213ca417c6cd0d8e195a27bc82f09ed30b631d80ce983f088c0674c19882e00ba12bc6a50cb6095c7c44be3825600ba5c1c417103d2c564be8b8323ee2982091c38314720d6c7e9829305462c5434686bb0a92265c22b85a50256048c5c649978a92265a5eec6cd09e12e7e26c8456971b0d6c7e9838305462e1e3908a3916df03d40a14b2f871a0f2258fc5350fb92c761c68994962b0d6c1c18cdc960f44ec3ec89d7842a405c12c451d8a3a23aa4e6c56d099e3ebc28e87d6938715d45ee49b1813a32ba394c6eb0e5126563759008832b15c412581f3043206524c3cf6d1ec23c44780801b1ecd26067558ded02ce3b6a4b9c38d0e75252607083e8928f244401f4533880a041c646437d8a660df248dc38d07c90c7e18984f285531b3418a4269a10e09a214bc4f7063e135426982a9052e00ba476c3ed0619224605f8faa80c7018c0fb4887817a42da441ca2d1fd121fe10d91fe90f717c41bf4013802636c243ac013197912fe00984be89bf004c26f4853802635aa427c0131a7d094e0098252907b004c6da482f80262522412c0131859207e0098b6e855b004c15648178026341a403c013128d1d8e00987628e77004c39d437d80260df2102c0130409152600985488723004c1c844578026115a2d2c0130b490e7e009839e800b004c002480380263412008c01300210d5600983548e9f004c3a747fb802646ca3fac0131c711fbe0098f128fd3004c83147dd8026484a3e2c01317191eb60098f188647004c19147ab80262c523d4c013160d091e00982468f4f004c41747a3802627323cfc01313611e7600989c28a6b004c29a4799802623b23c7c01312e50436009810c898f004c26347358026246a398c0131079197e009865e8c8b004c8f745d7802647ea2d1c0131b3d15e600990308a73004c82b45238026346a272c013183d132e0098b2e895b004c3c7441b80262092067c013019d0f0e0098f8e805f004c017431380263e2a15bc449209509860ce82d52229095e2e684e48473188c04e831283d310348e640c78a46329a05dc12300d7004c29c40658026154c63b82e90471018e58e81f880c3106c39a4027887207a4012c141028a03e48054023802604e44ca401380d6004c1c78013204201aa00dc3ef19ad004e009806b00ca01841c682d08027201c0308065059e12b40098525087e147c28780c701761fbc130802709921fa4752801b0046051c03180250b3616842bd8227220a14342ec84cb0562339c3cc84e6804f09843f7850f00ca166c2bd9105078617ec3fa86b70ff5004e0098061088e01941678027003612d412b84330d12175c15b85a31ac10ade03586eb230a1b3a12bc4c100d61bac0308447080a01941678283230a008c00d80250d16109c2b68f210af21224322806b00ca094408990590dee17e415b87a704ad19160a08ca48af301ac8c2905f002512b6035806500c20e0c16843c98dd6438a18fc31f06fd05c62bc86ce8187159c64e406b80d6030c3fd406b82e22c7c035417180d614ac1e4806b02e21e7c3d6823509590f2603583c9095b14943f743c98ba201aa18fc68309ed031614e8c18818730ec035850f02e21e7c295910b0a4a1eb488287ef0af62e1a035c06b018601942fc80c7018a190a061c0c30ff501ae03583c909821fbc0618063063e05c43d48b77110d0f2626087a2818712b44c087ab0fea0f2425680c50bc6031c322873102e2030c05d80651a7a17b2398c60110050f2606285e3018e1914032806300c2)))) (q (q (ReplayFast.packedGroup 6 0xd8c26d815b037204120acc52d04521a0c0ac8a472285048609082470a5a055c8cb4409850a144457741838d4a196c349922303062a72117c22f0d490cf62888af0845f1a4c911822f127e47dc506428595fe180c58041839fe62b22068c0d1050a060c157c6190aea331421384310cfe33fc3a7418389820a14068861903060cf415783dd854a1e7a0c1c183096e0a1434480d10c32238434e8c51113e13141918b5b003a00ac1c282f301460f741e5839511ae38f478e82fb1e650f767e3862714fe0f064648515154d0cf6340835d06be0ae62bc90b483070a1434480d10c3223840c18691067a314446b86db128218cc47882b915850cf60c18a72850b1304068833d030631447f88284867b13045724117a0f2045c28a860315510c0e62882db8416180c47142898e8a111a0d6ca7b032f180c4c840d18982034208bcaab0a2a41e2068c183035a1a44628850f022e1864662832316b60344429868101ea2e0454c87d90c6e166208bcc51030613140d68289022e0a141c38196822f0a240d687c10306045c3018acb127a26b455f8a9b1b621fdc3f98a0b151a0c9443e89510466274c1e0810b092a41f41ee82d9172d045e3fe8ac9141a2a3c54e8ad1135e2b043fc893f0572042c043828b0e8e08cc1e083bf0606076c6ab833d0b3e0b6c08b84090afe1bf2144c18318a229cc142d0790a2e08be5608603157d06b646f8ae50c320c8c5ad81ad06c62b720d6c183153e314425b8ae51282237c30c832306c603ac38181ad19e62ab20d6c511035a1fc45618a0912761fb44d5887d064a285c6c98289050a32ac1078495089a0efc11786fc95cb31440c1829b9282180c14d8abe95bb0a945c080f5001928fe5728a3e92832b042888aaa91bf314434e8a9f03061a4446f86db15ba18cc38189411fde2b0a56ec69d0d22237c36d8add0b323fbc5604add966614445904a9f83063144539820b0c06238c54cc4c51f8e128c4d1c9dd0c8e03244d14a7f8a22487a471cb7511c529ce03c838d14bf0b4c168863f066a0ccc65e49a38dd20d2612c83e883070d240c189a18aea3fc44894937827a20ac1bd89338852105c3c749138d36147c267887b8e661c423f5c4b1098a1d24616871e8f171fac15182930f1521363a484d7108246d21a4c4c106911c5603c83870e2920f6015880589b21f3234fc68306be1f321a4c18318a20d2434f471f8d360b8c8cd85f50bf211a487282bf0f463ffa34fc69f0a1e00fc34e88df0e3e40023f5c379070204e43c7478b80461e3c1bd4349830600fc1a48c510ddf1ba428786ef1912103e20785f88c73327431c8c968ddf09041f486098446087c285447f8dd2264c1f582150c120f4a1a4c0bf017a09341e98dd084531a6c1a4418383063264260878b08fe08a40c1869118a2143c3778599982a0f6c36e859912751e2e23f822912691bbe1ad86ef070e1e2a114c4c108fe060c114835b0dde0e1c628850f0f171a6c2098b81145a3ecc53b850a845308a43f5847f030631443c586378c6e0f6c7f7822b119118de5a385171b7908a63f5847f100a314434f88d707b63fbc6d880dd045229e456189ab0fda1b7436d8a5f0c6e0b7461e8bde900b314446b83d88fd711fc0c187030f161f665458b7711811e2e1c3833a8e3f1b6c2bd8627234d1c0e5458c73150d1bbe29986098c760afc2fc419780f204dc29b819b032e084c12e453386b6169c299871f0e4114ce1ad85a717fe0ec223fc1830fb20e0c89d821508fe1304262825888ff01e4168840f857e31b21b7c35d10f5094e34d8d50835b31cc54c4183830645ac3808405035a280c4918cf5131906b60c18619064648dc1418701083210ac0d685bf0e7224cc34d84db107906b60c192370e0210148b58c2f0506285c4d38cf5152d060e0c18923096e103c0c1825303590cee03c869b099e11fc4558fd7082630620d6ca03131a280404384c118a2143c3488a0904663e740ed88b1020e06b2129c1831246060c20784b709821a2c501898d1412021c5bb8253116106b6267879106de329c7ff41838306103c49e894112260a2c426850f1aae14cc1b84183830612dc2f186490dde182454d89ad15961fdc3f98a8d0f161c0c348810b010e41cc3f583dd129e0f6c0eb833b067a0f040d68ceb0e491fae11984c1157d1bbe0c1840f0dde268c40287eb18a2143c2cf857b0f21201611987eb898226aa377c40f05163e241b8836b0a1e32fa0c1c40f09821a2c25b8183157e2a6c4d6808716ee232c129c0a5071a408c34d84cf185622ac3c1418383061a4435282530e720dc44d0810f0daa3e1c45042538506094c6e988a084a7145c6e641838516060c54f8bb705aa1ce41b58a7f069e1b541d8418385161ba40c18d57080a0dc47c48107021e143c65386ef09f2021c5db882f0fd618e4825844f118e0e3412947eb8c1a11d2377c8c314e61b547c3440f900a103c50246d5878e0f14636440f900a24e44028aa9100a12dc2f189370216269c54b8a87155a1fac3f3828b010e32e4182833b067a355c1b882d505b6103c204810f014a320437788c500f236e46df82c30da924de40284b7126e269c54b8aad176e0b5416e8a7506e20dac087834f118a2b741d849378516269a402c805126e248a6e9c38d204524de25b88051406282c8a6898c900b374c25b8937127a) (ReplayFast.packedGroup 6 0x344171882484533f5c2098415084a00bc0ab884e844b2afc5548a0b23ee24f20a5c0b50a222b1208bd1f7128500ee01d8117096a1f045a0822e822f045c0a5842717e9052e08b803b0a3e052c11488eb051210144fc82248297045c039814b0a3e01dc22084c9191a128414dcb2b0a15052e03990c5022e133c28f82890536159c4f38ca7177a369461d85930296105c1e88354853700ec08b851f044a0a5e2028446844b01cc34e8b5f08e601cc1578b830c0e2b4a08bc03b0d3a045c15086210449045e348869d00e62d7c352850f022e01e414482af05360a5c4fc8940853702d42068ac8852f01cc34e8b5f052e11cc14d82af8c061814566429b80e628c405a8b830232181c4c141178d22045c352429780e61a745af84731462475405a419b962a2eca0ccc19b01e6066201dc07300760a1628f84cf0d361e442848413094248242e282851ffe15b427b8912850b159c47a891284fb19d433f920884c719d42098312845301e403a84412072330c6bd40ad8ace279c24f8262807701cc17b869d015a165c257869b0a4a482433c86810cd617148ee90e5123e16a42c7858723860f0c2088c91057e434c185882502ae03cc1ca8d5d182a3b0c7a58e3d1cf63b440fe816f007502b65d280730d3a1bb405684ab0c461a6c90486790cd61b3c2418fd718a223a430388e2815b2e9403990c50d36104c068860b224e154433f85b70cf231442878b030942132405680e301ce0b54223830d06b2200a068c4a30c8502b603980ad016b2aa43038aae815b01cc28880ad0c0e2b12056cbb11e8e2eca039c0d1016a02b40398575027a0a5c2148417053a1cd2039c0d100e602b425b8702835b147c6464159884e4842057c41722c902b606884c100e602d430e84b7098a12c4056845b18ae1ba42ea80af0efa277400a40af92e608a2056c0d100e602d430e82f70c921a7405682af064e08941488313015e256c0948395104a105c3fa844505a2150c31f872f06220c5c0f183b5035a3ccc7a28d0f1bc902b6068861d00e612dc05684c5018b12c419c8bb8815b034425b8073098a02d430e869d105e08942cc8bb9053e0c4c2a180ad072a0b44220916480e702d43e08072815b14dc06284f280e7034405a861d098a02b413e807318ae1cec4b986e90c7205642ba88070efa32bc338887f025208ec0fdcccb0df9056630e844d0b322ca2039c0b5134201ca062c5371002207a056c4b1098a034405a861d0d7602b4374877d0afe1132056c0d1098a02d430e8159053a0d6c0568315018a02820acc0d10d7612c426284c1016a01cc1938807128e103c32a815905d20a4415e8361050105663ce8313082e100c2a88de280e702d4068861d098a1664039829f17720c4c628850f053501ce30e869d23ea0c541ca8073014102d625b84b1098a13040fd815901a202d430e829d0bde0c9c14383dd0a860b6c16682cf0706111422082850a860ce41e581ad130d0a1622282850c12148a181c0290fdd0a168ac8df1035e356c06741fb82b203440fd827d8c3a0a7418a82870d1a448c13e85f906fe407c32a874083f7034405a8159053a0a1c193868d0d760d6c00682e9035716944cb415981a2060c2628158830718745d282a1108e1d442a18e0a82b30344260815912e60c0c068861d02b218e405a82411ba2088c10f84b10a6a07ec39d86ef0bc60c9c0c181ab05861a6c3f784db0a1906ae30e8f9f0dfa448c2228eeb1de23b247828f0706363c520c1c0d102b212c4141857f1f3d056606884c10c3a1a740ac82250506060c31b81ab0812180c39c833d0509102639c8408835713040ac81830a1e0b6c03c8289016a17840d54637947e180c5298511147906ae06884c10306143c0ac82db00f20a2434e861d016a089414884b1064e18dc067859505ce1c7c39789dd03561a745eb8c1715362b2c2278ab4830705640c147478d262b2238fc7a90762136433b8681080610fc281463781a21a7430e80b5044a0a4419380c9035e191c41786370e3e087c10a887f03ea15243a38ddd0cee0d8c7ea86688e3f088c31bc1af0d3a06e41da874703ee07d411f8d28844b434c0b8c543061d056625880d1016a0c9c260861d0d3a3144287869b0e3e1fac209840f0caa11ac304801502b21e7c31b82251ffe213c28484db02e108963048b030cda08920acc69b035e05643d342258d9e345c0f3822502b600bc1b28b9e8f4f0ecc0dc86830f4e10fc3e6440f819e18ec2074327812e0c9a05ac4c501691d1e2a18d34816b12c40688c8f01691c0e30e8747050d02d605a84b70e051e7e6c290d28e07130438183028e8f150c14e8d3c8e07034430e8c510a1e1a6c2cc8bb9053619b433d867f09b22cb43fd807506560c9a14dc69b160614241108875081d05c64028824816b03442608079016a05c4117c29b045d06ae301894082e303440b881aa8dfb361416746378c3a0c541888291165106ae2968079016a130430e84b71fae0cac1ac8d0d064e0c540d582c30fdd05c6260861d18ae1cec4b986e9096e0e0c11486390c7611342cc87090d7614d46e884bf042e0ecc04286830cde158c0b84599803e0a44621457f98ae18ec30e86390d36104c38485351ba212fc10b8213217a0eca226c61d17863e7a0dcc02b003a1f742eb82e70372033a218c0850abd08a64d18c56820b)) (q (ReplayFast.packedGroup 6 0x45c01d812101a1045e06882a700a10346052860500a2045c14a80d102962aac506811b1199052e02880730449034608b80a500a2181414a80d115562bcc4664117814a181405a811702962aac5608a0d143623320a5c1170076014405a916b029608bc12a859b0af61a6c42682291572233c5568eb3141d095654b8a031436230a114c05123be189c34d80b5022e052c01d822f0b3615ec42686a50cb218442278a07194a2a920a5c22f119228243ba8aa6822f02d411780a50c0a01440688ac1119a0a941858fd3187e2a3a068c11700a102d602880b523fa00ea05ac2b300a30294302860700e62b2411480b502960144068414b829608a205ac0a50c0e08a43028ac900e62afc12b8255016a034403c852d1fae0a242cd84050af643044af8ab484ab095c05286070c0a0954564425784520294303851102962aa2114c0a50c0e1814564822918a10956267851f14d62c0a114c8cb0a2a145c55482e5157d052e7f884cf007622ac7768137082e1e3c66d405180f2092c2b8869b04521514257835924120e4402a8050824345ac6e591df218a128c15e81211fad045e18582a521ce0dfc35f82550b7e1a246e582bd132d0296039829b04c6045c052803b14223fc45668aaf0296095a052c073022e2b340528ad704c60a6c14886150bde19dc34083c111ce17d2148c073022e0a6c1c380a504c60cec148411784c601cc14d82a70076224408b8891155e0a9c50886a5194a0cf2090c1210af10a7e3d6802900d5098e14d80730a762b5c1be80a500f2098c557822908122a842578abb04fa13347cc857b1605098e039829f053600ec1be80a5026235ec5b9842904c50df614d807315ae08945698079096a102455091a315750a7e14d807307ba02941be829e881314ec14489f887bb0a6c153c2a506160e1c1bc429b80e60a9c14d83dd054e47f414d43dd934202921e0cad7007e26cc16e8a8086831714548433d8d262b4a185c68106ba0d7c2bc8a84854f0a9c01d829b0567109c69842a7854e0a6c03982b30ada244c05242e58ada244a159c29b00e62b1446880a5045a145c2ce857b055f147c3c842a780e6250a14dc07318a22abc28a88d081a300ec14d803b01a201cc14fc38700f214ec2a2869b04520d64257920907222d448ee80550b5613fa05dc387017628e2068c03b01a20a6e2df838704aa2a1460584190f1d03461488607127a00ec148860700e608a47eb835901a20a6c05a8511157d034611490c502660e44068912685372afc8478a8c852301cc4a18073007608a47eb90c5052204cc21980d105c50a46039814b052104ce151813285232b148478a9281db03b430290ba84ab0a9c172422f8782144428b88c4822f2b142888aae81db260c301897c8187041c06140ad880a3f5a052cacd0c062b4a01dc0a50f8202b4052842318d617042db81c7050601cc25a916b097212ac01d82a701da181408b8a0f1332461c7a38ee705aa286458f8a22822f24fc5558941131d03b614180ed133a283c533918711f503b64a18ac5155e14444c740a5815a029408b80ed0c0a109c039851f044a23ac55b8ac115a2471454e40ed80e602b40528117007603b44ce8a35125e293c57d41178ace2c9a076c4271a350296052860500e602b40768225141903b603980ad044a03b40528605007624fc08b8ad0844b477c6e58149866a034208bc6910b2e1814315918f199e1944619820f063a045c4d387e7152e0d0404384750896113c2c24117942e3f248f082830cc210147a3903505f226ba076c073218a03440528605015a03b48ef8a0c81db01cc86280d1014a181405691df155625046e340a580e600ec07680a513662844557894315422b5c59d8087029211d48b6844f13f22aea076ca11158a045c55740ad81da1f04076803b015a181c112853111d610146cf422581da00ec05686070a3e367c1598abf15362b2c8e28ab481db02b407684b5044903b601d80ad0c0e03b41178a0f145e24ac23a8449089e27e4524422f81da00ec0568607014a14944d68d9f15522a6c565893d080a463c04381190a8a15ec14d8002833709545a540ed844a02b605687c101d902b607680730d2200ec0cd899d141e28d4530892f19ea021c2e68475176e293c3068c7f0159066e039803b01da1a444d98acd12862a8456b828b010e2edc23a860d089e1b6455d857b015903b6039803b01da12d40cd8c5081db2b344d980b512864534550403b81da08bc292803b0dd60a443028607053e133c2b689cd0b560fac84c8fb315910a7e039822f0522181c302803b163a0abc47f8b7f14ba303c4bc4291845e1494257803b0dd6130c14884cf0ada27342d583eb07d2426429a8fb3053d0a46039822f00762c741578291159a180c5bd42af8a4a12bc37584c30d3609f458185090b560fa429a9055194217e214fcb65020e01cc5e082918fca2982117c22f01db2fd40768c12845f08bc14f86070c0a00ec3e08073218a034456484cf0a3e0a4214fc22f007601cc3e090c5099e147c0688acd0c062b4c148c7911f660a447ff8567122508be34e822f18a2066c302860711c608a45eb419b80e6066c474860304522e243f242298d3608a2148c2e3224e43940ab88251ba508be11782258c0e0892117c073218a00ec62888e9071a01e416982d1053e0a4431f884f02ae) (q (ReplayFast.packedGroup 6 0x8541e99107053a0a9434684b50c4a15fa08bc33305a101ae2b6811700d63efa0ddc05107061a347e986830cfa19dc340835d05220f2452580750a0502be292844a80a30e0c33a829d054602bc1bd8a390f1e0d7c0288c4d13262c1c12084d502ba11fc52f84410c0901461c180af06f60d7c33a829d05461e3c33b868314720a94149844b00a206ec26a81e9049a057427f8604849b19dc341904683770e0c33a8293053a0a9415180af06f628e43c7835f0896014433b901d0a1e1a041a78683050606ec12680c9019a05741f1808f0c0a143411382570a9615ec0ce845f00762b6c31b8c9315b227c47308b08849b06ec160824c88bf18f42f7424d87c613fc120824d1522117c06741bb8bf601cc89340518cee40743408683037601441dc81e9117600ec3a5901315a9014680e853700a200ec893869d15b506ee33b901d0a1e1a0434181bb0772275c68981e91176413c3a583eb09fe1b1c54884490c72157412cc57b0dbd07a6650833319c906ee80e850f0a6e014489382c1209e1d2c1f1808f09fe089c6a68a91089218e42ae857b0b3a2efa09ec51f082e111a057c383015e264c1dc8c4d042a0ad433a829d05460a4c2a4875d024e00fc23f8a5f088a1f34285857b13a902be33a829d015e00fc33a82a305261524057812704b207a43a4815d037604f435787cd0a161a3c2bd820d8e961b6209ec56b0e921ae4151829d0526152409e802306ea0a941c1868d0a562b6c2888da510c2078c4fa84fd07c60fac1fd83b90d8a27dc247820d0bee0da456a45118d7241ec23184fd186e27d41f190c507a5083632c8b6683d319d415182930a9202bc09e812704b20e0c0f486af0f9a1a3c0dd851107c62bb42bd844d0416083436c4511a27e13548a8850a837702bc09e8675054a09640dd8c5083d319d415182930a9202bc011813d04b20a941c18c8703d21cbc89f84d50a62454428686730a2114c629584ad889212b20f4c52b0a1e152414183e3044e0ad4298867309fa2b6c2e48a91082a07a22e4c74b0c7a0f8c113850f089235cc2e486010d4117267c18fa9235d07a62d08b7d16b22ed40f48bba8a633e942864511952213fe22182d0895b2ac455e91ad158d096633a80af095a049c14982a3023b15243f7869b00e60b8a057c675053a04740578b8c845324245c585131775082e591890e8377238c35b820a828710345c840af8cea0a4c1c1812b0452105c28f80af177a1b1c8308fc31f7a2bb208ec67505460a4c1ba82a5053a0e0c34684ff0d7a1b1c057814309a600ac08e84c30a6206ec843857b0a2201dc12c83e3077217244ea87d28a63050c01584ff0d8e1b14298851100ee42fc264844121b904761c184ff0dca19d414986c7015e0dd426982a302861524346811d0dde421c2bd86f50a2201dc12c83e3077222da37ac38309fe19d414986c7015e0a8c0a1868d06ea134c37780f50a921584298811d005611a422282d1057e1cc2377c5490a6213fc08e86bd0b2a1114288863fa202179a08ec0c9017a1bbc31f869b0a1a047411183e28ddf111416840af870604ac05782288b1f1d242c787a28d432e9c5dd857d0c6d059e6f58ed902ce3aa234ecacf0d271804303c60715a919d61c183790a061114225465f857e154232ccb8f179e07a45e4463995b2412c6b946378b3a2eea22fc45f08ca06822a8c0510aa1185656288e9155e144c487460580421a0433b86831522143467185950ad6118c91745f79b262f1a2f7d04f0e963d7a0bdc17b0a19140e1c182d282f705ec28145319f8613541f143e7856a2e740ae41ff8d761ca429880a883fb07f40ff839b20820f9a0d0c1a1005611b22f3ca55173e00ba2f0c3eb0ec60f922d4ccb5002a41c480d87bc8b4b1b146c082028a230b4428889190e5e1bac29b458f88ca033a29bc53707c513d641384f48b1b19d420145858b0a179c2f58f568b0b3c2c2f28f0e8aff16cc3ae457390160e0229bc0bf01920962298c3371ad51446168872f07c913fe1f589d707c913de340840289db0b744ec44d5819a365a269c37906f6014c7d844c38d361a7c284837906f6136c6ea444d8e96113225cc4d108ea0fe42b044afa0b61a820e6cb93039a1d4a098c131103e12ae1b082e9076e377422c4483805a209430e8be288eb13444e8899a88e70ba43ee444d8c7a3d72225c6770d3d053e0a782ac87bb309c1ee40bb86b602ea212c4ed0f49108e2b58c9a884303a44db438580560e12207c07d1af910261d485f687bb15cc21043c18cfe277a1cfc0390a9d0df606e901486b3020437a433d8d32247219dc935045a2a2a194c6e7188d0c2e30e83288567377441042a780aa10ca14fc69b099e147c3e6429b870e11fa148c1172071098e5438dbd1b6e29d212bc415084a0e7a12ac2a300aa0e02114c13f0cbe0e02112c5c50ebd052e01d83cc82430e1c3c7829e8237117c904406b87061a0c26a84d300d5045e2148417027e0c4c5b240d18d36133c3998c8c816b00ec35140a58a4a044c2c684c30a6a1ca2044c5750a3e1c448b28c3b0252105c3228825005e0ba41db81e3061901ce15f805196d61c2c8da403b814a181402880d1016a01cc0a58aab15a20a9c03c84b500762a740e584090d222adc3158ccf099a113c7c88f950ca2022423a4073814a181403980b512823142039c07300a2) (ReplayFast.packedGroup 6 0xe1c2258061070e0dfc09582bd058e1a6c399844700aa1522095c37f00c20e1c167820d02560a7a106d14b0241058e0e1816283e3052c56741c380a20d6c097800d0377049c09c87ee82c701441ad812f00c20e1c00681950a3e058a0cac5f1031b2e040b9cb6f00ea0b3a0b5c16b02e605a46e7416b9bae05ac749416380c20e1c1ad800d00d60482097c2bf1fc20aca090cfb30a16439489384a904f902ee26b8b6b017502be22f889c80e703e47d9406180e61304090806100e618bc057835b1472337c035878b09b21494284850b0d1e15ec0a5820c824301cc31780af0c7a01440a583cb038502be030868d015e1aec1ad85a714721e2c1518127173d02be03080af06f2337c1bd82930546049c08e878a815f1a6c03980610d0604bc09080af00e504be2c38ba3109904860978529032901ce039835b00c2337401f411b819a1f3a039c0610f16046c039829d050e448c1664073823604845e68072824310643db407380a20f2c039811b005a0bcc0c682e3029613145678121080a0fe420a90b702c62b542dc85cf0ba617947b28f291c92183417e89fa82c70f2c7b78f6915aa17a436d412180c20144039811b029624dc0c6802d05e60b8c2628021096e0f2c56780a302c6048456a85b91546103479385d31c8e0a0c0dd41639ec6404c2aa4121971e18cc5c5411b80a201cc08d818d0242052c1e58bcd02c50636028814b179a229a0b1c74b1ed211c40b18f6b168614f4454416388c622a2099cb8f09da2bd2090c07305c5046e08d8bcd00a2063208dc11b07fa01cc893411b80c2046c090837900e6058c49b82a5179a04ca0b1c5c50b1a17d2099c05102961d2c45383cb1ec63e6c3548ada82431a0c27b411b979a0144039818d0802449a073c0e7099101ce02883cb00c201cc08d80150242186c32a90da8243046c31e812100c201cc20a878a824301841a0878a823701cc030811b02420e2c3388ffc82430184039878b02960fe441584630959046e03080510f16118c01584a70c8618f439f8b6b066a04840998697023504ce02886ed13b6436a090c1c90aee120474d8a3b00c501ce5e6806100e6048403c8715047e1d843e241218a5a01ce090844100c201cc0f883c115221e2a090c05100c201cc1e581f1002a270c346844704aa0b441698335054a246421985f30d3e0fea039c1f100c21e2c0398cdd053a1a0c340840308860b4a039c50f00a207c43138061126e1364039844308061a041bd814b020e229c36d865b0cba139c099407380e6048425887610c8d0486010802b0a1e01441e581f1002a018434685c50296229c49b84d91522115c2028443069e0484099825706ea058c751822502ba221c669425789d60e02039c63d005618d426c869b00e507c603081f10f160fe44df852d03e307c4030878b005a1c24143829119b907c6346879b094e01843c581f104c6014412b868f0c4e052c45386da84c7008401684df08d5095e1ff83f904ae1a6435c81a083e319dc34f80610f160084028826319c61114659842105a60dd40f84291894e1e6c31e86772411098e33b80610f160ffc0108cb30a1a089466983751c4d095e34c8476845318ac5c841bb8296229c1e58efd05fa26d20cbc14b16122f2c59e884b178d06360a5874b114e404c0b3413f92ce2e42030c13f00c218c208dc5c50235018609f852f00c104fe030813f05060a9403c814b159e2b646ab852d052d059e0a58ad482a73ffc581413fa0460182099c25713b10186030813306b6169c51c8cdd0546054a099c13f0c5e04fc260806102660a9402883cb027e149427e84c314fa052c31e81ba826701440b38b4700c20de42b98075070204fc29281330986273c2bd88b682cf018409f857300ea0dbc1c080510a4a04cc261818d0b62451209fcbcd032e0a8c14e8061027e0d6c5c3415396de1c8209fc1230522065c02883cb054a018412d813f02a63d3c0b3826305b608a434a88710a15054e0a9844509f9054e0a984d306ea22ca148c12300c20a440b3c445032e0a7402883cb02ce018412d83e714ae28b425b814b21e6229c6cd894482cf065c151829d00c201440b3835d019214ca14dc22d04562cda105c601121d059e091819700a20f2c152806104b6059c14d8445027e3d3c1318d3904521aa41054263916a0cec76d413f914e098c28a8c15114e04fc1318111095d0a6e0308445052313f4261416780a20f2c0cb82a5053a096c27a82910536059c09f815289fb112c26944f5832e014412d80610d360f9c1bd847f8d060d7c32f88ba87cf0f2c1ba84d303d2054a0cbc0610ae601d4169413f94f6065c45340618a3e0f9c151829308fe0dec09f8313082e2ef403087330ce61754201447f86ea24cc27a445f91fa08cc46e43e786f2147c225438382962b621aec35b14722dbc648429b8ed20572148c0c91231095e5c78d8f15e9089610983e683d3052c45341c3914e06ee3a58f508267134c1ba82d28247052c469412182962d1c45788d51b1e243205dc1c3192101ae516913f076501460288383132a01440358123017600b41ad874d00a20e0c03c82d080d7014403581330242089403c83831fae1054862891880d701e41c1829b14bd014602884c10706014403580af06f501ae1c18051079201440dd829300d60a745c680510dd60e0c0dd83e507d6))))) (q (q (q (ReplayFast.packedGroup 6 0x4432283c7531161140e069878d15c513fe457899f022a27621ccc399136913f64858be6892f125c24a849d1ef1125e7ba84971ef90e0673e8381117913de2008a12832f065c58844f58b82177a190ca3706422942276c3c707d113ae2c28d0a89cf14d41d8439987322b3a26fc41b0cad026e18a8fb701360ba401744d98d360a7c28f8de889a71a6c286911321fe19ec33f85e68987003450844b9917a359a088c111021e2812257c6891a0d12b617383c507690c868d18a0e83c7013407a81e3028108c61248577013a07d41c68231206509862bb809d04c208e2046c08d0641129e04b8310893f085486f448b95aa229c7848f4e8903229c7684477875a42e21bec72706fa1d6a0bbc0f3008e05dc23b420b8416240c482420b8c06082a23fc03b15a90a8e0a2814101f213c20f5c00d0d9a1b1c0f5857f04b63f0c0a282150546264c5cd4477801a051a23acc6718ca1b3a130c26103ed119e10888b920650f9e1de83e687eb219453741fd83fa0fd222fc6bb11e6403222cd1c9239d115e174864e8897113c8a4443b8e720a0c3c982d51f3d10ae44487bb19cd0a4e4a7822705251086173831088330ee43a586da882b21dc3094403829622f2200c94502322ac21ffc4a1183d0cee15d827905650c861908a6280a30cec02843fd803e41321fdc7970ded0fb60a58ada8713088c29143019a9233c4180422f871208bc5588513158d07e60fc81f501ea3f8a1f3c62b22921b7c2a08b92878319e4877439985160e621bcc6eb06f10eae4f6830086f31a241bc4399801a284a1c5c69b0e650e2611788d286cb0eac1b24387806a2f120b7c3ab1a3105b60b688a5070e25b40b78dc8870f22946458dc282d705ac4c0437f94da0eca1bdd07b08cd0de630f8f9286eb0a8410843738d8e0faa1b7c3cf06210da60ca8d7286bf12942ca435d9b822ee21a0c82506190cee0018a5b05fe39d209dc51f057204ec214906e864329bc3008a6885e71014141812685c7014c15842db8b1e1eaa16bc0c90196191a15cc7990fe90a96187912305950a8e8058cc321ad06ce0d983b6853b09d4017429b945a141a14bc0f30cd107961c681e485271d4c3ff90f48523183c89481f2850f149408941ab83560c5213ec567097109ee2b384748113133c0444269899e33ba131c00d04f5096600690d284af00343c1425585ae3712013c04d004d08962b38269194d08360fc80f5144d079612483ea8387087406741bb85fe38fa0d5c30f07da02fc17a419795d6113c57e419395be252c0c9419596c22e842278bc8831b2c645a2844f166105ce3a782b881cf111c24f80e682870b9c398412f884e1772095c14316d1049e2e98d570b722f3a035cb850a262ed2030c02f0a9203cc283405194b639aa006c00d098201aa006c0610712052c563812b00a201841c4800d0296229c7fa806107120e1c09141218536048411a8976801b00341ad80610712052c56a8cf315b1048646e829b12b100361ad86bb00d61a34090812f053a0c9c09381ab001904be090806b0d1a23843298172824301ac090829d0c3a003418a84c5096e0fb2090c06b06b61aec030838700a204bc0b9863b05662ffc7f28b49024105ce028835b025e17e2090c00d06b60dbc0c6406b80c20e240a58adb00a201841c4812102e601ac02880610712052c09088a7174a04e46a489b482e7052c45381728243052c030838900d60a9409081c7032a1d2c0a58ad520260ee456c8aa30d4e468c55e419580d60a940a781c282c70b54905412180d60a94090842706410486090806b054a00341ad8061070e0e241b781950e9a10ac0b1412785d2049a0cacb6f07660ee40b9c6a902cd058e030838700d60a94006835b0d1a2a147d3867f0ce618840b988f8825701440a5806107122a52090c05100c201ac5d2835b025e0a9481a800d070e109c0ca406b80a201841c4806b02961d2c09088a70256404c5e8412b80d601440a5806107121d2c09083cb114e18f40cb81670c023dba090c05100c20e240358121024e0b540a5874b159e052c4358ad8824f0a74006835b00a20acc1db80bf04da0c340f183ec8243052c56d81f102961d2c0a58ad50c02048463789b482432d141b489c6823b28b43ca40bb948e0794648406b824e0a7434d841301760dfc08e806a81771a6c030838708fd01ae093829d00d604ac29280bb224636a4136843a817701841c480510dda1a6c209829d070e17ec2fc867f16d61cfc384876d0a1a41ac59f88ec80d71a6c2098127053a01440a5806107120e1c346835b001a041c035811d0242143c28f85250dda07c405d9101148e324422c8ab1167e471c55140bb8d761a6c8938a5501761a1209cc14b1529049e0dd805100c20e240a58139114e049c16483cb07320b0c1518377070e1fbc2fc84db0c4e2dac39f81630a4a1bb412f84a30992436c24591208377018409c812705860a8c028814b00c20e2445383870fde17e426d862702c6143c28f812315621b6c32d822482c70964581413980c2049c1b982c305460a4c02886bb0d1a179c6418d60824f058c0dd82bd057e01841c3869b023a0dfc341835f0aa1047603083870272049c08e80228377058c45d81bb06fd058e02880610712058c1c3812b0a3e143c0a588a715b6048c558820d044b2dc44a2420d8cb6333c56c412b80c2) (ReplayFast.packedGroup 6 0x2b5207bc3fd0d2a32d4375863d0b560fa43978c17016a0652068c0750dd636ec7d780bb082e0f0c09488250276110415d82ce80eb039403a830b018e00bc1ca80bb0a3e1f042708597029611343a5863d0a321e0483380d1196a3d6c6638f5681a31d144fc407581760034068861d018e00bc1ca8429082e147c3e084cf0296041407b80d5027604a40838cb500ea191417480f90566078c210407595aa0f2c453807506423d241a8819681ef031c0a58105017600bc1ca8429082e147c12d804b1dae03dc2778e630242012c12d8645072a0474748816511a503de0178395001a052c05d8429082e1f04388814101ee03d408880cb0e2e3b5409085d70ece0632090c3cb090104160a580bb001a00bc1ca8429082e147c2b38ca7020a089412d814100960e9c2c980f70223205c6488480820b147c6538107029602ec006802f072a1f04094874902ba09f40db89f50796229c7688ea31e9605a428383cc81a3052c06880c70176101456a91cd15b50346063802f0176109c56780d10e8e2ecc6a28bae81a31d1c352851704161a8a063c02f0a3e133c34c82370d8e21ea05dc00d035a133c017851f018e014c39580f30faa04148b286c7046e1ac406881ef1f72150c1ca850b01760f2c0a5848a820b06b4017851f018e014c28e916501ca1a2c08281eb06e504161648446818f459436681ad03de0c52047cbc1043500be7eb80c7082e133c455808f08e63fc428f802f00f20cac2c6408f882e055401780c7082e3fc436684ef061e023c08286cd062a0bd405f848c820b055c26788ab1fe21f0428f85d703260c52017c0c7082e133c4558ff10a3e00bc2eb87dd06aa470c138813102222f740828fa30a0900be0728417099e22ac28f868b024209d477b802e82433fc428f812102ae04945a981c52285048620b882481f300bc322911c818f3fc428f87c10c12031c09084d501f1048620b851f0c12031c09081370a3e105c26788ab1fe21f0440f864505d212ac18786c502a63f44603883b1759054e872850b050216446da833a8243133c45587110d9a0c3c1ab8409065e0f4c1748a71005d0446139802e818f105c08880c72286055c41240c7818e3ebc28f86091f45044620b8125104903e680c826b0a460c32072c7c10d761ae43609165196a00541e580e51fe214dc6e940e58a3e1aec3e086b90d82459465a801509aa19c4267867d0cf231dc1c589dd015102be3748910811f06b4214802e80eb2b541b6832080a3110c6f4404b824202ba012c5c11521002616380090dd20fac07283e50666085439d80cf09663f0c69f84d4801300241638025057e0af402586eb07d60914398404b80960f8c03a807700a2032c3984051819e26e411184d28097012c088817d00ea134a025c2410e61009600482c7057e0af402882c50012054c0a582c7001a009415f82bd01f2037c357822f011e012c20184b91cf239fc73782ff113d023e047849f06e508be00482bd004a0b1c00686af0dd60fac2d782030096100a101cc5318aa1b3a0a9c2c5058e00340128009057e0af407c8625088240d207cc0f900a21abc8fa8adf0d9a080c8cc830d0096039429c84031cf2128c741864b07d903e63578e8100a247d420186cd009501461e4805100e71a6c41e40518d3601d403b82db005e136c0a98de88013009416382c50a8601cc00f827905760024187826d061a1b34101919915be252c43f91368013052c07c8543004a0b1c00682c50d5e002425b90d700a23a0473c8e771cde0be467d405181da13fc77c8f3905f23c8a004c0f90a860094163800d058a1abc1ea80df00a20024076822f132500260048e451e723c8c6b788af133e0c640878742845f01cc15d82c7189a0854636405180a226d207cc07305760094163800d058a1abc5ad814b0406466456a821501ca033c09780f9117a0e042518e810bca3a0a07cc2151a7e0f4a039c543004a0b1c00682c50e5e0b041f2808f13260cd402586eb1f6e1abc0a58ad501f213fc03940f9938218543168efb1e4a0be479d404b89f2012c18f4073913e39fa012c2c701f20f8c89f9199008e0034162822f062a0c3c01282770a860ae40398fe2845f052c163800d01f20dcc1f1913f008e08bc0a282a307fa10947d9872e845f03e4163800d07d61bac08386af14260db41a8803f150503e6023800d045e03e42678146845f0b1c0068027056a011c16286af09e2202c1e48fb30a8608bc18686af148215ca278c2c701ca1c8c22084f084e709cc1388b0b1fb90e9e53b8c3b074e13ca2d3c5350765044610b90de821304240888939022a248a2c7c68119e516361869123059d1616006821a827f1d4c53c40ed841600340468115027e043c083858511de03b22c2c8ef0df625fa09fc13f12ea451a105c20b120e181c47f457f899e1cca2b9c14b1369099e35d851b010a15ac5aa404d8632099c696402595be01340124395801a0e521e6c8d500760f3446a42a3854613e22aac739050638bc18745518afa1b7a2a3c71b0d8e1aca22fc5710ec90d9635c845e820304041b245418b7e43a2241c0290905086e0a58a6e82df086c0b745378d7216a2299c4d70b9501ae5ba806a81a3147c06845318ed640d2297c10f18c5145638d86c70a8d14461418458860b1d441508dd88277133c09d41d385160cfc182837103a6)) (q (ReplayFast.packedGroup 6 0x1243d0800d0f9201ec011810f002d0126006808100fe008c024807d00f60e4c0ec81070a8d020604087f117d6008a040c5270091008e01187b280ff008c044807d00f61ee43e48c111031012603f8089105a008c3df807d00f607640eb8beb020e08ac43987af2056012203fc0230f7e0224416807d00f6218c5f5887303b2041c62c8faf10a9012642a8c11015d008e011888f004602ec01180af004601243e3802300fa020403f888f17be22041ba917310c60e141564049804601f403f8049011d008e04485270045019608a8aa68047008c01f87df020a1f8202dc47d1965008e011805b00ca030c2078219011a4282061c08d00b6008c03280c3018e119c03f807b13c6308c07a40c780b60f2c032808d01a9030e02d80232396030c1e780c7011a019403e807b1c3a387c36b8e188187016c01188f2811b008c0328699011a032c10e82170442103c4d8852b13c90236011805b00ca0d7c34c8687010201ec61a840f1a32040c342859500f6020403f8e2d019a12a42e38e571c9a1ff42f28e5480b7008c032808d01a2030c2bb805b00fa01ec03f80bd019606bc70a89b103ee14e411f846f22b20f7442e40d1811a03446ad903281a31cc404640c3810201ec03f8e2d081e0b9c0d78730811b0194046840f035e008c7d1808d010201ec0328e5300fe38b4174840f08ee392c06880c281ab01ec03f8e351c621b5c71540d1810201ec36b84a31cad030e032807b0102103c03f8e2d075a392c0d786bb004616540618e530a36078471b8e2507ae206c2be881c818701ec040807f1c5a44442ca8e570dae394a046c02308d6032c25280e480470194046802f036e103c03e807f00f6385417482e70046003421181b7081e15ac0fa807d00fe01ec70a82e905ce0e1406887c310ba44e406140d1848e04b42328fba804715ac0db81f50846016c2308463048e008c01784cb0187108c420896a811b003404680650c461ae42b5851b01a206c41b7808100f6119c07b80d51c96030c72b40d5811a019423180d481ef01f403f880f222a283a06ac6b90ad6146c06881b5104a0842068c56b00fa01ec03f840f1c2a288459c8e1f1c321b5c36980d1018718ac061882881a3203c493882281870ef4408408d8d7215ac28d80d080cb02343e8809d00fa020403286e10c3a244472e80c30222035441a8c5f1061035607b80d482231b8430e809d00fa020403f814f04ce3b041838cb1087e422207bc07d010203dc42c8bdb154d03de040807b18c2327c42140d580fa219c42d8daf1091030e032861d1cba03dc088406580ca030c04e808100fe04740408bf91062414c41c40c380fa02044378c5f10bd0196061882900fa01fc06a808d013a15ac0618097010201941c28e95111603e419284dd0ffa158434b84a52411030e04e808100fe2fe4061411d98f221b2088c81d00fa01fc1d28a78820b01f403f83a481ef01f403f8c6110360e94406408d811a1b8404e80d081eb0864343869921fe14341bd80cb2265039619e846c81a32fe406840d5874a2042068c08100fe20da061cc79107102360f386870186023436740c791e624040e440c3810201ec03f86bb0d721f440638c23018630d2063c7d113d21ae435d809d018e11dc17a8015019a11aa063c7d12082020403f8c751a4231043c28d24818724041b2408981120eec06140c58d760de2061c88f011202ee2608bf11125022605d80892156318443140bb811221cc42c86af0a4231645534089a1560222046c00d0f85022600687db011a223c00680890f7e15ac03e8081007e06dc256884517e2224c2fe84310cde328c52384a5019d022604480af801a1f6a044c07d00f602bc3e38c1110aa076404480c2815f2c1442a808100fe116c4498c79111d023e88a8814811b458c40a4089880a020403d807f197222048ca842d107d012617b803e8013002436a899280130224046873b08821c0400482cd00920c0c1584009811a057c004408d81120b4415f85a5192e335c4c9408994be057c04482cd00131114004408992e2059c16284b109d627744c94075827e2822025c961163208cc5ac402f80ea00bc48986c7046e0a7c26c80fd017610a40ad8a2d0a3e133c1c58ca7055e0b944d084170b2a3f0c04483950296012c088408981761f0403a89a1055e00bc172851f099e0e2c6538fc504d60a7c26c815b0b2a3f0c83589130d8e1b3418a88db07d501d60478711001a00bc05d84290112050407a80c700ea03140a58ad50d2a105c21384050f821a2c04685fd0832175a046c3fd020e2b5409382830356187482191cd011a1d4c589408f811e1b3404487c1061e150c69e408f8176031c062814b05e502260728075015e02ec00680c7018a052c56a84cf0a3e0354083840520861804044808e818b01d407287c101a21874374877d098a031464b40d18176109c063851f0f82034407b8ca7023a0da207bc0f701a2031c05d84270f8204140908368820b04a403a800d017610a420b802f0f8209f43d581e303ba041436283e906ae0d02090c0bb084e04763a380b4820b450418a40f78176031c21380d10f8200342148417005e039434581410de203d43e9827b0d1e02d41b440d18f8202ec2138075018e00342148417005e039428f84cf0d163ebc2b685330dd61f5c06881410de21f4c07b868f016a) (q (ReplayFast.packedGroup 6 0x1b24018803718062ff402f8499098a12c421f865718122fec3da834d0eee2fdc18e820f00d203745f0818104261f1464e8335007604145f4403797de003c343868b0d921a340208bd901e60f846948bd5062a2f9417f84c1113d00c65f9818502f239b4601400f806e0524007401d803a309460d82f91841003e01b80310cd6199c36485f502e200c400780370cce19ac2fa86890d0e00ec7f08cfb0206352c67682f91a5500de01882ce801f00c40078037087e03ec6c38c091a8e365457c870520ce455c3da85e30932126c6d687891b6500de6d38c0900621b2c36186c91a8e33a42238d9501b600dc020854f08ea368402a8056807b1a1c2cd8ac6801f3024007803d0bc619ac333808b087e17ec6ca860b1b0e351c19a83ef01b61dfc382870d20ce424c21e84991b5a132c0688ccc811700c4674400f806233a46048d95006e00f42f1866b0cce111c6a38d790bf6182c06d831d001e0cd4036808b01d21c146d69067040a40f46d0408b841e022a013c187004d04461148b8e8117126404540e38082313a01ec03d0c7a00c46048d4719d235e46d68db301b600dc18e820f093a022a069c0db01a6309201ec4a10062044407d8d871812351c67480db01c603a42d584c908e201b438390f9007a30e45708da1073e3652071cd47181200c467480db022203ec666806d0e1a424c16780d19a8e35e41eb831d0cde45540cf80d11a4e0bdc61c832d1f2e038c04683b281f703ec5fd804317c904460188c091a8e33a46bc8d9501b600dc00784cb0b5643140368471090e1c1c61c90f90079003e60480371a8e0c7436586890d861a2c3648ccd040204442498da1085e0fe423d8c39054e003c23a41119812351c06d808a806300c416186870cce19ac2fd814b15aa18f467e8d08820b17ac56a40fd98ba17ac62440578d121a2c1fc847b086500c60188bf305a2358c6aa80570bc617946b284a3066a190202bcd531aaa34bc06d86cb0d121b0c34586c90d1a03f402b83f91ab20e1c81e82030eee2174387815f0ee103f669780db1aa611ec07e8d9d1ab1040e343874a806300c46978bf31aca358c586870520ce3eb46aa40ff82962e42018c2d109460cd4018810301fe1902081c4050a8a2b82018c33504de101436586890d861a2c364868d020604141588c0105c600c46978bf31852345410182fb0a06072c7eb8894821f1b0c2f041058d9228841884103858203fe2f18d2f17e635546ac803912f503f66a98487185103ee01c803719c103de33786871a9e357c52381e881eb17ac23f40f1877a1552075c51106e103961a8836d144a1ce4083819d0506153456a90e7206a1b3430f854a81af2e943a8816315a9035637583c108bd034606b82ff0689031e504879314f1030e10681f48177168450440b59772166438440b18a4e2a9a009c41f103e170c2ec80130bb502be2b783c1095d027e34d8fd708263c8200bc01706f9023e00b82088117005c3b94069802e1c92033c01721a1006600b801880b7005c379404f802e4252016c017205900ae39c8a78804b021c8e8401d803a0bf417f8d10803b335417d8cd8800f019c05a802b000e0342005c6c307d21de2003c501093215ec24a801d05ee00940168007009e0614005805b066a02bc5b684fb12de03f40a88263210a0ed202dc00b0932125400e802505ee00b4003804f00b617ec4b780fd05ae03c202dc4990af6125400e80c70049013e6188d1d05f634ea016cfe506620bbc7f0802d1a4612dc884872c804b0bdc79a80251802001c0dd8ef4804b3cd417b8f1f11b20be402d8ef4803b3d4c79e8025003a03ac07e80ff01f63b142808d8d00160bdc3428fe51e560bec72680e321b2027c1a68f7103963d9448a873713e62c32012cf3d004a147c0058f3d1b1a0bdc27d850100d23cac17d82f91c9a3c0c027829c80d3140427d8185210a002c6c68fe5066200cc176825522b23b1476e852b072a0fa403486c71d1619a40a2402580160bdc27d8501004a3cac7f2843f152100960108d8d05ee0bec17c8e4d1e06436401282568067084c3f4402b816a00ac17b857b093a126424b80071ca23cbc17d8f408057127424c8d990af6127424c849705ee3d5c7bd8033005a00ac17780c901e100ce24e8499000e394401980b100da1c1c87c800b1eae0614047849108d211c425a808b0396307477181cf145a3b1a05ac499093a3ad42bd8d71093202d4750406780ce030c24c849d1ef60f5424c849d01763d5a061c0670932127475a4067893215ec0338ea11ae202d617b80b51d3e30040038e9705fe384a05ac2f705f60be4709805b1d2d019e03384950932030c06a8f3505ee02d46008fe1059502d646c83d50302038c1a680b51da5035617b8f5901aa29344e0805b809e016a061c0c301a3126424a80d081ab30044e440d185ee3dcc79f80d11c9e0bfc17d8f0518023cb2068c2f7000d031e0578b6c816b0f5c05a8f6481870f5405dc1850a560e5205ac3d705ee02d40038e48816b0bdc17f82fb1dfe300479440af830a28b2047c0bf05de0bc41b0827f12dd023625081c28113262c315898881030274573407f8cba0d3c330807d9e8e33c4667407b820e0982024ca371262021c4cf402386ee255c0298023028a0ff41898fdf0ce609a2011c377084e051200bc017016a1a4400bc0810112) (ReplayFast.packedGroup 6 0x52c59b414382962d3a0a0c14b154504fe0a589ca8277052c51b413182962c62096c14b16d104ae0a58b588253052c4b0412782962482092c14b145104860a58a1c823b052c509411382962912087c14b156104160a589d88207052c4fe40fd829627aa07dc14b138d03de0a58ac681eb052c57540ef829626f2076c14b1625038e0a58a8281bb052c57a40db8296204a06cc14b12b103560a5895281a7052c4cf40d182962512061c14b12d102960a58850811f2de4067408d82962b643158ada8117187c20e84f481032104001407189a2000a031c0790a5a3cda02ec0790a76066a027c6d1000500ee0d78143206500b62ad80028053266c001401b95b62e6456c4011802e1aec35f86bd0d721b04001801104220c3c00d824907d20fac26a835722a211ac0f9818b0e39006e00886bf061e44b4108801b059a1ae4338867b07be068400a401b80221afc00d800d061e1b0435e86bb07d242e487d8029047621fa00dc0110d7e0c3c8968315012e084435e82f707aa114417083f7086e017418d8265003607f41f48b63015200b439e81a280371ae41ea83df129600541cd846b16aa3624878801a80231af40f286bd00760b241f583e511ee02a4251801080770b8401d80150d72175436086b90d761f0404e903312021564031403b8d821ae435d82f707aa0f7c06182c3052207f4049809d060e114403890ad01522d8c20d853f007619242ea804f092a114a01dc07107aa415400dc4910059005e06a802f165e09443758571001a130400b81ff00761ca414380a50446412200bc017088a044a00bc3c9058e0b242608b2f0ae209443948291071e005c75e822304a2110400685250786102c00d885d1fc645b41c280030296234c5678ad50e96305c04085ed1d7605a47c040818d263f342278bd2803709440a588d3159e2b543a5801b0d2603b40958e888037006c2f681611d7501ee5d591ce80ef1ec400140418c4615bc020403b80762c6a037c7390ea60a0c03d400180022592036c0010c7d01ae00085e680d30004194406780021212030c00121d5017e000889880b300043bd405780020d1a02ac001200d011e00088e0808b00042d140418002417a01ec00120d900ee0008488807300042d9403780021b3a00dce871ce63a34738801b1d1d00d62b48002806744bc17c83a0803b00bc5534017800209443758081130a26c485783e88007000c29586af151200345038017118e007411a80330006443435a401d803a2aca019c01d156626a40178aa518e2231a018c3bd087500762938002802f2d34001400f8516245a005c24115ed001e1d883b5069e067427e836a8007052c55e40018cda1b2434586870d86199c36580010006002c28780790c161424020817718d2317423a828d000d002e00b8da7000636ac3438d910c16179423f40078bca2b52001c001001e0b2400084450062003c0008003058e001a001c0410062003c0008003058e005c003cd031b4e19ac33386871b2217ec0824003800e002c00180010d961a343458077001e3f8c014814503f2217402386c9062a143c333868700c2296420d8875003a1de4394889e80071b240058315000e00c400780010d961a2433586c30d0e1a2c23a8003113e0b1c260910919f5002e3438031000e234c00780010d1219ac34582c7006600d401b800b188a173403584c1221218f2005c001008a143c00786670d161a3442e8145004e3f8c014800b00c100de000850f001e1b2c361868b0d921a3423a802702ee33340b48c84806b0004287800f0d161a3462d802702ee33040b48c7c806711040004003988a313c17f8002806331448b386272469005e22280008017003c00083fb0015003e0008445000201e400086670d161a34336806f1fc603cc284400780f200060008007001e1b0c36484c509bd00063358667002e17ec34380011ada33dc07a8d78800300043358667002e17ec36586870cda00c42b084490512143c6288ad50d0e0c9456c40318d8619bc00083b3000e3e9401840018002001c00786c30d92195c2628331011900063358667002e17ec343800117fa2fa407a8c08800319bc007866b0cce005c2fd80070d9200cc37c83b1043a192436586890d861a2c3468037098a12dc046843f062e0b3c0d482f706221f2c01c8f55006a312423a80fd000100e60718d40806f111c00784c1000e143c2bd814b007900ce6c5800e80630fa40184017801e131400384a10cce1b0c364866d002e14241108b57019d005e00784c5000e12842bd86c30d9214b432b8335002e033c10b83e9001603da018c68703d1005e19b8c1e800f005c018800f0c921b0c36484c522c210fc32b80071a86360c06d8b0d0e1a424c8898d43069a35d418e8727069633241ea8180800f1b243618657087e143c25b84c1098a1924889814d069a001c69b8d3b1a6600e41f78499041e10d43b7877720e61c3c03680d901a632dc60e80330872072c0ef8d11189e32541ce80ef034d001e0038499006e35a43da823d161900de24c80db041e0c74047400781b601646bf8d6d161a083c18e89f31a1e001c03340178062003c8898d5f006e32ec2628d2f00b2192436186c90cae355424c834d002e353a01bc00f222600dc0c0821301d2130412f817500dd00de36186c9021e195a018d113180a2fbc00786c30d0e)))) (q (q (ReplayFast.packedGroup 6 0x76017801d07620b54173810303e21aec00580610036062c01c8383035e06747c8886b021a063201cc383099a28ac07f401d8036062c00e84cd021d00761ad811d00360ebc1a7818b033a0e0c1b58f91050608e40a0401b80161aec030810303e2006c00e83b505aa0e0c2dd8039011d007635d800b00c2005c00e82231d7a0ee464883d10cee1a0419985ff02ce053c809401d805e007201cc62300710076005801700be092c01e801d192219dc1b191b4811f184c75f818c80bf002c2b881f30aae00f400e8017192219dc1ad836302f6051a01ec00b043e0aaa00ec00b0ae21a0c1db82e9003a090c43f85570a910076341800b002e324200dc00b0ae206d40058571003a07d401e824f003500f62b883b507660b9c34184e5032e000a00ec00b0ae2025c049801d032e00f40ca808e807b002c2b88097003a024c00d401d8102000c0c380f88037002c00b81970712006a005c00b003a017c25b81610dd9007608181f1070616ec00581850316007403683b30d0606a42248b5c803b002c0c2818b0266002c0c2818b0dda00f400e83b522b20ecc17383090d060d8c0fa81f70352000c89c84a50042091c0178146803b002c0c2818b00360c241d4837f03e9006e1c1818503160edc34186770d0206a4001844902961c6419283330bfe059a005c00b0036040c0f88383003a01b4095844f028104ae2dd8b5c803b00741f6400b8036017c25b800a803b006c324801d00be002e00586ec803b040c0f883830c560074419812a803b0e0c8e28140803703dc00e803b003500760ce84b7003a04ac2be802f1fee050a00ec383089e317c916801c826712b4422817d0266000a005c577013a002c256873082c315dc04e800b031626c425688450996033c0d1808c82af47a40d4414b90120ed2099c1910326033a081c14b17ea060c2f1814f070616f414c8579134a03a2046c18b030a06aa01cc0391361021e0ab80d302660b7408a8a7900bb144c8b840418206438410d401580ba1bac1dd80c5002a06f4020808d07720fa4113808703b502360b083bb00ba0db432e84c1011a1b6a020c3bb001a04741dd80c500ba0102043c573010e050200ac015050d06f61dd80d0818b00341dd811d00ba02d4057c36d02da02a61f68661069e197403e8382802b0eec006811d0776005405a81bc802b130400683bb023a0eec05480150af603440a08573010e0174375888d07722fb40ed40a9802a0eec39483b907060fb40a0844b031d005625d83bb001a047402e801500830dc41b68165018a054200ac041015e02a400a81f10706023415b40a980823af405441bd80ba15ec1b6865d011a1b6205cc283001a4754202903503e2103405c416d82a20db20b0c3bb01bf003408e40d3820a034c60680ee80bb003406f911b020e0eec02e840281bf094437583e90dd6079408382510ae207cc00b8ae721fa28b41dd812302c2037c292816c82c30eec37581e50246003400b911b02c20de432781f1023a0a2c08a81bb8e7203720c6c62b025901160c68044836f0e0c2dd85d3244e02e2016c17d005906d60be8002836714f42ca41b18a7a11aa0d6c53d08d9000e2ae80028357157c00141a98ac2000a0d3c5630005068e2308002834306f4001419f88ca000a0cdc4630005065e2c48002832b162c00141938b22000a0c8c5930005063e2c38002831b06fc001418b836e000a0c3c4dd000506162b580028303159c001417f8aca000a0bec4d70005035e18280d682f325340874009801a00220bbcda50b29015602a882480f70cfc30985b70755012e09d812b025204c4025807a82df003409d4127824e08cc07d415186a2038a05cc13b051604fa036c02f00da187418783b90172045e0b38d93070502e605a83b9098212dc1418383030602e403681170aa6088c208411780da02d41dc84c1096e0a0c1c18183017203a430e815102de129c08b415180da05441db40e986c606ca05cc1f10172453c0744151816a093420841178d760e44241806a81d32a9c5438fef018502e602583db026101b600684b70706060c0f885bb075a0cbc16a84c1016a01b41c183b90c26185c313882f098a0ffc218800302a2113c02583da80db0ea417483ad065e130405c832700da0c1c0fa856b105e31b48a980cb043e134c22e406d864e0ea417486bb016a03a410f822304b201b43a640e9865e31b205cc17d016a045c07481770d76085430e8395031e05fc0c883d102360cbc21081ed03be0edc14480b9139d03a60bb8215016a03a412e411782f2085405a80e904be01e408b8215016a0f420bec0b5079505de35d817682f31b9c30e87630cad05de30e8038816b12dc62b80b50dd2187425889dd1ba205dc19c835c82ef004401b8cad03da1fa47dc40b58dd2187439d8c57098a12c431d80cf016a32b41e3834d08361a6c285850d088a19fc0fd40b58dd218742628c570c7612c406784b709821cec05a853509da12fc60e84cb21fe169a0bac623104a026a0b8c23300f5052e5d28166823f052c08f401b8296006a088c14b022103960a580e481af052c06b4049829601220b4c14b09ed02260a580888097052c025416582960e620b0c14b09fd05760a5840082b7052c1fa4157829626ea0aac14b0cc9054e0a5886482a3052c0c64133829604ca0a7c14b0e9505360a58ae88293) (q (ReplayFast.packedGroup 6 0x5441b5402180620184260802100820112010c00d00d2047402084b700420464012804a804303540108351006501b625b813a80d30034504811f0ea6010453c4061806200340618113039a010406e403180ae003408e861d00c200c403d80eb01a900c600680310239018602b800d023a187407884c114f100e635d8039003e1b144724053844606ca022c0ef01f603f4093894e80470a0c010c73900f60dc200dc86b0c9a194416f85cd0eaa11e2002c0570016008c05e80cb078e06842d38683000a1b1c01a808507d2008410b8469034d001602b8023034202f406585a70d060f1c1da838305aa0d8434081b9019206a4224801b07d21b1418a8005016e2f7c0f84023804602fc02b82e704da002c18680a100420f146f880cd09ce0054029402380ae0114006802300c2014e02b80690c8a0d84341800b011a1b14366805300da0404045408d8d060c3c18a8409075e024403686c70117246c1a4406d835244e400140618042008c3418057001602140368053019e02840cf80610619014e02b80b50e7e0e0c34086770d06002c02981f101163edc18680e107d2344c0d48449064a17d40b3408b8d060b541d78156810b1b34363803505520c3c0508409129101b601186830c4600d4034819b03520ebc1874069806a01643118363013501861d781a880a71a04029808b142a1912029c681016e0d841b1868300161d446098409075e257400283e90d8e06a2011c00d00a6002c02b80b50026056c0114053823a0e0c034854103e20184005801314560b54136830d0252014c90640618c56002c43582d507620edc1dc819d01ee004c297815d021e018409140698706059c03481f10c42058c187406982ce1a4c3144057801a015c0be804700ae01a400980f70016034409c811d046646f42bd8085034e06740ea810e80d305fc0344057801a01b40ce8383008e002c35d811d002605a4046805701ee15f48db408da2563e440a0406d8026011c005806d22b204741d9834f02d20db2030c6db0cb602b42744053818610340944047801a011c009810e808f002c08e80d1023202a41b64045818a01060208045002a00fa022c041007e01843668053008a011c00f80610706187c049816f099a3e440ce808c8127007c03086190b090236227844b125a31e2023c0450026003408940458026043c020801f00c21864023803f0d9a014c1c1861f0d8a01140918529049616d42bd8d1f025a0634773813080a705f40c780498316000a022c1150706007c1b6871306e20d3c202828319e640d40b340418082130402080df00260114068810f01ee012425b8140809315cc6558227045a0a3c09140458026037c1b3816901a203dc09c81710ae501061f6804500820e0a022c0df00260572020c07f06da037a017c57b0355008e057811c8027147c009802313de33140ac80b30b86014c13480f302e5008e009851f099e008c7d982af044200bc7d78c7b030212c40d9402f801a008c15784cf0a3e3ecc11080130d36268404681f10f8200bc1c580f3165622ac260813d088e12c43a2840509de06dc0bb80450381008e046816700260234006811d098203dc01181810afa21f41c14023811a00bc0f89165080a06242b94013805e0234009851d052a10140f8828502ce003404a40138a3e004c34d8023084e14c2011c0930a3e133c009838b026e26847d98b2b026a2554017809f05a5004e049851f005e1f04046800d0082109c8fe8b27202204bc05386cd030202cc141838301ce026409d80490026113c0118e40813321e40494041801a023401781f10126041c020816703e21a4c3c34093811a00bc28f89ef191a07c4202800d0126059c04ac5b90ba647340aa40938a3e31ec0c084cf1f5e3ecc1578221094206ca046c08d0a29023e10b81b2811b1a6459a86990a4215fa01ec03d02cd01ee06a811901b901c60c2807b011a01c468f838280e302342ba807b0d9a01840c280dd150e0ef4038408d8aee003409d86cd00c203d4098873906a21b341d0912f01e20be409f40718dba196c038407b801a15c40c2857d0d9a018453c8149077a282406383d90aaa1ce417c80fc80e33e641c14067835a44e40c2800280c31aec005803f00ce04e400f80390706011c1f6862b00f60b540748322807b0e0c0a782ea806f0264091401f803a00f400f4029867e0c0200fc57103e2002c103850f00c2062c01b80290c4a007c341835b000606a489c8021245e32cc6d1885c803f062c2b883b3076e2e04197801f196607d412184c680c301840b78047001607c410380610ae20a2c2878371122e041c2718c7b028501860f88383008e113c030828b17be0dac16a8663069e3412030c383089e07c4260903f0b09017e0068124808f002c2b9402980e200a40d48cd1032e479a01ec00b0c9d00e60058046806f062c00e8037031e023201bc01d00721aec0338185006e002c01e8003097a16b40fa855700be0edc0a58645017e066c051405fa30602540cd85230bad00f600e803900161a0c0c383b71702115c2344039830a065c0da401d801600fa00dc0cf040a0854625800280170e0c00d800b002e007467c818b035e067435d806102360f4482a8333206606c401c802f05ee0e5c0a0862b089e07445ed8f431e623c5c2c18581150e02941a188ac8073002c35d806107d9) (ReplayFast.packedGroup 6 0xd8c1f040178fc62822000c033001a282400082350069000600b8001005641540af8025007a00cc0068a09141e012c00f802100a618ac0554021805a00f200fc01302be28245218513195200b200bc01302be00040128033001a28240a280210a260104004c04f1ccd0006027800d00b600cc02a804b002600340af80190d8a1af400b8001145a01a2000c013008e00340af816b00ca3f8c004800100a22fd200bc013001a215c00b801f03ba0ad402e82f50621017601683b300da273a02dc033001a282402d804f1d09016e009851300c6016a02ac0131412057c0a280391cca010611a822d00810136027838b00c23eca025c00d009600cc00d8a09009a08d4886898c809b00cc01a404b898600ce00d80130096010c02e80330097012c0268013046a057c5578513143e32a42bd8002809b012c00d8ac48097006c023805500ce143c026836706da012c330834f0cba01f456140678026006c02a9171154d015611a894f000f004c11a8c3f0a26001c53a402d80260064363817d0006062c0c88055035200b442e836302ea019a001c17d009e0064363800280df062c0c281f48007011c14d8002805f004c0174029a33e00a2013c001162d007e013801e80cb0b1c00f40498092007a02dc3db008500c600f805b00620062025c04b00e9016e022804d0096007402b8065009600e4363805a80db015c04740698d8e0a5c4424065808e1424285808f02f9016e15a8060804b016c0124063846a144c0214017802e2c92030c0171105017e00b8b4680b7005c41d4057802e030202ac017114500164a68004809f14ac002404d9fd60012025c6e3000901263558004808f1a6400240458d2e0012021c017150d010600b8924807b005c1e54039802e096a01bc017118100d600b8a008067005c54540318d5a001200cc2370009001e00c8007127100667da80190b3d00be003889a805b005c648402b802e046a012c01713c1008e00b89ff140100860038928803f2f340024007800e2aa400b8005001a2a1c4a68b4d0a4e2a9c0848aaf1466269c150862108b100765a680048037149c0024007800a02c4006801b002e2a1c1198aaf140a074c0e683db134e29d41dc800705aa28ac556401b802e001454382330d3217447fd401982fa15ec2be81850091005e8558004802b0194504401191420a2c465400b83160eca004c0050a56094a002c01301be006400a8011000a03bc00480dd0706035c0f8800b14560a0c16a830d04da020c6bb80f4800b008c07b8017008200241c1807f161e001200bc57d07060024315855108aa1bfc434401585ee010400a400b802203740058a1701a900560718011821e002c8ec80d08017006400a80170016006c53c80dd00220a8400e87e30b3615ec04082ac803b144c0104011802a002c00d80dd0032005c53c800900220d9c0f8801d01ea06940b3801f02460e3412483730d36009428780791ba63f5c0cc8054804b166c2bd91170afa1124016401f83e20054005801b01ba007407a840d0032005c53c85132151007600a800b0036037400c8211050608c45ca8122803700540378963002a0064005801d0396006c1c6824900f24664152401b870607c4004864900320f540918c0d0e72044400d8142803b006400480d70705005600c8015003a0d9c0048649003e009414181c7070600ac09180d3010e039401e80dd022a02e2015c0250506374c00c4025803a0064012802e803f007c0b2802b005f048c5ca81ba8057007c00c802582a240a4031400980320fb405a80230012007406f8025020a037439c8283051627140f8402581be00ac1f680090032045401b4009801a006400480250057003408e83ed003202d4020816c804b0e342014023802a0062004c02b004a002401180de80570fb400c80b50081002600c83ed001200da012c3ed00320024010cdd30245006601080190b0a00ac01280210032054c3a9804701d900ae0108025003216140a98753008203b200cc1390042009401580310066037c1c1802f0c5604641b88035077a0efc06d8fc923c2042c53284150cc2010c30883f106b2006416c87591a021974608907d0db100d636d865d1f9100be1c180d5011204a41de8b9307ce452436f819d006a11240174031804200c2015c021005600c601880dd001a2a1c01280c3039a044a015c383004a18ac015803301b6035400681211f9201ec50b91e102160d4c20a8043080e016c3288757009900ce0108031808e0102015c025005603648ec805e80570e0c31583bd199e452422586df0cba11242bd83a3033a013a012c02500160102012c13903d2038c06f807105250086006811d00421ce4010839703d2009409c879307b20be42b94021804201c401c80e280430094020802100560372012c057004a038a015d1e101a9009602b861d03d21552010c021004a03ec54384b7006604c2012c021001a0494202802500e200e40a680310e7100960068021024a0bdc54380d923b201040a6402182f200840388039001a10140128121077a00ac20681f10e02045a015c00d00d9009601080710072009430e84b7005600ce202840d175207c2015c0f101e90096010802500e200e401984c1005500ce0108025080a0a0c90881f1081a0a2c09f84bb01f900962b98597003a1014012803185060a2c90881f0804b))) (q (ReplayFast.packedGroup 3 0x44588003000e231446588c3081a003c0d288a1119a0114209804f00e6006436386bd0d8a013433f868309b601ac41280970629001e00088d0800700040068003002622c40a288cb005e04648f0801b0072285c2e68037119208cc7344003912e00060068013000e000c00081150086006c7fa8014800f004c0018001022a010c1de801b0026045402180070029000e00d80131412057c01a8a05046a144c2ce8a090af615f400140018036004c019800d1412000400b8513001601040af8039028a0022005c00d1412005c289800a802f004c502400b801a0ee401180bb002628240af822700c6005c03b806f0016) (q (ReplayFast.packedGroup 2 0x22c407888bf174a43bc2c788cc800f000401b4003800200dc00380090006000400688b1001622fc02f842a8017004c0038003001215dc0068623013a006c35d8059009200ec0fa81f70062015c42e8027005a0fcc2474007800e000400688b1001622fc45080110051002e45880110e71002600d8013001a) (ReplayFast.packedGroup 1 0x5003a006c00088d1000e000400188a111923524519805f007e225a001c003000e000400688cf0c42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36416 : (runProg 6 (evenMask 217) (s36416,get4 s36416 0) p36416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h63 h64 h69 h84 h88 h91 h94 h99 h100 h104 h107 h116 h117 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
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
  have good : Claims4 f s36416 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4357 u27 27) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z713 7),(R (R Z5314 u27 27) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z6008,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2667,(R Z6891 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4687,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z859,(R (R Z5428 u27 27) u91 91),Z859,Z859⟩,⟨Z1960,Z6212,Z1960,Z1960⟩,⟨(R u121 Z2962 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4890 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5567,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u107 Z2225 107),Z6428,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3326,Z7535,Z3326,Z3326⟩⟩,⟨⟨Z579,(R Z5047 u117 117),Z579,Z579⟩,⟨(R Z1340 u94 94),(R Z5775 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u63 Z2415 63),Z6616,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3725,(R Z7851 u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4454 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z749 71),Z5344,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1749 100),Z6054,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u126 Z2816 126),(R Z6936 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4769 u27 27) u91 91),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z903 84),(R (R Z5461 u27 27) u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6268 u99 99),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7241 u88 88) u99 99),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z467,Z4935,Z467,Z467⟩,⟨(R u7 Z1141 7),Z5612,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2271 107),Z6472,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3386,(R Z7648 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z609,(R (R Z5208 u27 27) u91 91),Z609,Z609⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5826,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z6666 u116 116),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z3999⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4558,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z787,(R Z5378 u117 117),Z787,Z787⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6108,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2874 u117 117),(R Z6995 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4800 u27 27) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z969 u91 91),(R (R Z5489 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6318,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u126 Z3198 126),Z7337,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z487,(R (R (R Z4962 u27 27) u91 91) u117 117),Z487,Z487⟩,⟨Z1198,Z5644,Z1198,Z1198⟩,⟨Z2310,(R Z6518 u88 88),Z2310,Z2310⟩,⟨Z3471,(R (R Z7717 u88 88) u99 99),Z3471,Z3471⟩⟩,⟨⟨(R Z646 u69 69),Z5239,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u63 Z1563 63),Z5850,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2541 121),Z6731,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4221⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4642,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z810,Z5405,Z810,Z810⟩,⟨Z1899,Z6148,Z1899,Z1899⟩,⟨(R u57 Z2946 57),Z7059,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4860,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1044,Z5514,Z1044,Z1044⟩,⟨Z2136,Z6370,Z2136,Z2136⟩,⟨(R u126 Z3301 126),(R (R Z7472 u99 99) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z547,Z5010,Z547,Z547⟩,⟨(R u121 Z1279 121),Z5741,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2346,(R Z6560 u28 28),Z2346,Z2346⟩,⟨Z3548,Z7772,Z3548,Z3548⟩⟩,⟨⟨Z682,(R Z5288 u117 117),Z682,Z682⟩,⟨Z1639,Z5970,Z1639,Z1639⟩,⟨(R Z2612 u116 116),Z6814,(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R (R Z4319 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4363 u27 27) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z720 7),(R (R Z5320 u27 27) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1718,(R Z6022 u116 116),Z1718,Z1718⟩,⟨(R (R Z2689 u20 20) u36 36),Z6895,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z268,(R Z4710 u117 117),Z268,Z268⟩,⟨Z881,(R (R Z5435 u27 27) u91 91),Z881,Z881⟩,⟨(R u104 Z1965 104),Z6232,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7151,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z443,Z4896,Z443,Z443⟩,⟨Z1112,Z5575,Z1112,Z1112⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z6442 u116 116),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3353,(R Z7588 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z585,(R Z5052 u117 117),Z585,Z585⟩,⟨(R u84 Z1435 84),Z5780,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2429,(R Z6624 u116 116),Z2429,Z2429⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4459,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z761,Z5350,Z761,Z761⟩,⟨(R u100 Z1753 100),(R Z6062 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2826,(R Z6957 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z302 7),Z4777,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z907,(R (R Z5467 u27 27) u91 91),Z907,Z907⟩,⟨(R u71 Z2023 71),Z6284,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3103,(R (R Z7255 u28 28) u116 116),Z3103,Z3103⟩⟩,⟨⟨Z473,Z4942,Z473,Z473⟩,⟨(R u7 Z1148 7),Z5626,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2275 107),(R Z6488 u116 116),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3413,(R Z7653 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z621,(R (R Z5214 u27 27) u91 91),Z621,Z621⟩,⟨Z1484,(R Z5832 u117 117),Z1484,Z1484⟩,⟨(R u104 Z2488 104),(R Z6696 u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4567,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z796,Z5391,Z796,Z796⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨Z2878,(R Z7002 u99 99),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4806 u27 27) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1010 84),(R (R Z5494 u27 27) u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z2080 104),Z6338,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u126 Z3204 126),Z7407,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z491,Z4968,Z491,Z491⟩,⟨Z1206,Z5712,Z1206,Z1206⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z6528 u88 88) u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3500,(R Z7735 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z651 u69 69),Z5261,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1600 u91 91),(R Z5858 u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2556 u117 117),Z6749,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4263⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4654,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u1 Z823 1),Z5410,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6166,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2950 121),(R Z7080 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4865,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1054,Z5519,Z1054,Z1054⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6394 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3305 126),(R Z7488 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z553,Z5019,Z553,Z553⟩,⟨Z1296,Z5750,Z1296,Z1296⟩,⟨(R u126 Z2382 126),Z6570,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3613,(R Z7781 u99 99),Z3613,Z3613⟩⟩,⟨⟨Z689,Z5295,Z689,Z689⟩,⟨(R (R Z1656 u88 88) u94 94),Z5978,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2621,(R Z6844 u28 28),Z2621,Z2621⟩,(R (R Z4330 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4411,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z733 71),(R (R Z5324 u27 27) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1732,Z6036,Z1732,Z1732⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6900,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z285,Z4722,Z285,Z285⟩,⟨(R u84 Z891 84),(R (R (R Z5439 u27 27) u91 91) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1977,Z6244,Z1977,Z1977⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7192 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z453,Z4921,Z453,Z453⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5582 u117 117),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2254,(R Z6450 u88 88),Z2254,Z2254⟩,⟨Z3372,Z7601,Z3372,Z3372⟩⟩,⟨⟨Z591,Z5198,Z591,Z591⟩,⟨Z1439,Z5786,Z1439,Z1439⟩,⟨(R u107 Z2438 107),(R Z6638 u99 99),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3823⟩⟩,⟨⟨⟨Z35,Z4523,Z35,Z35⟩,⟨Z773,Z5368,Z773,Z773⟩,⟨Z1758,(R Z6074 u99 99),Z1758,Z1758⟩,⟨(R u63 Z2833 63),Z6979,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4784 u27 27) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z915,(R (R Z5471 u27 27) u91 91),Z915,Z915⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6296,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z3119 u116 116),(R Z7275 u99 99),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z479,Z4950,Z479,Z479⟩,⟨(R u71 Z1171 71),Z5630,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2279 100),(R (R Z6496 u28 28) u88 88),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3428,Z7677,Z3428,Z3428⟩⟩,⟨⟨Z629,(R (R (R Z5218 u27 27) u91 91) u117 117),Z629,Z629⟩,⟨(R Z1495 u94 94),(R Z5839 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u104 Z2498 104),Z6708,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4581,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z800,Z5395,Z800,Z800⟩,⟨Z1883,(R Z6128 u88 88),Z1883,Z1883⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7021 u99 99),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z334,(R (R Z4810 u27 27) u91 91),Z334,Z334⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R Z5499 u27 27) u91 91) u117 117),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R u121 Z2115 121),Z6348,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 Z3228 63),(R Z7444 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4975 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u57 Z1242 57),Z5730,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2326,(R Z6536 u28 28),Z2326,Z2326⟩,⟨Z3506,(R Z7740 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z657,Z5271,Z657,Z657⟩,⟨(R (R Z1604 u91 91) u127 127),Z5866,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6760,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4291⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4666,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u65 Z843 65),(R (R Z5418 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,Z6180,Z1924,Z1924⟩,⟨(R u121 Z2954 121),(R Z7093 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4879 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5546,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2183,Z6404,Z2183,Z2183⟩,⟨Z3318,(R Z7518 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z561,Z5036,Z561,Z561⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5765,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 Z2390 126),Z6580,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3645,(R Z7797 u99 99),Z3645,Z3645⟩⟩,⟨⟨(R Z699 u94 94),Z5301,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1666 1),(R Z5988 u88 88),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,Z6880,Z2652,Z2652⟩,(R (R Z4343 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4431,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z742 71),Z5335,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1741 100),Z6044,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u126 Z2809 126),Z6923,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z291,Z4740,Z291,Z291⟩,⟨Z897,(R (R Z5457 u27 27) u91 91),Z897,Z897⟩,⟨(R u7 Z1995 7),(R Z6254 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7217 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z459,Z4927,Z459,Z459⟩,⟨(R u7 Z1132 7),Z5606,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2263 u36 36) u43 43),Z6460,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨Z3378,(R Z7639 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z597,Z5203,Z597,Z597⟩,⟨Z1458,Z5821,Z1458,Z1458⟩,⟨Z2461,(R Z6650 u99 99),Z2461,Z2461⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4539 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z780,Z5374,Z780,Z780⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z6094 u116 116),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2857,(R Z6988 u88 88),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z317 7),Z4793,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R (R Z5484 u27 27) u91 91) u117 117),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z6308 u88 88),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7288 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z483,(R (R Z4956 u27 27) u91 91),Z483,Z483⟩,⟨(R Z1177 u88 88),(R Z5639 u117 117),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u100 Z2285 100),(R Z6504 u88 88),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3446,(R (R (R Z7695 u28 28) u88 88) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z637,Z5227,Z637,Z637⟩,⟨Z1553,Z5844,Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z6718,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4623,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z806,Z5400,Z806,Z806⟩,⟨Z1894,Z6136,Z1894,Z1894⟩,⟨(R u57 Z2939 57),Z7038,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4834 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1027,(R (R (R Z5504 u27 27) u91 91) u117 117),Z1027,Z1027⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6358 u88 88),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z7451 u28 28) u116 116),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u107 Z526 107),Z4989,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u57 Z1254 57),Z5736,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2339,(R Z6546 u28 28),Z2339,Z2339⟩,⟨Z3524,(R Z7755 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5275,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5958,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2607 u116 116),Z6789,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4306⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4679 u117 117),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u65 Z851 65),(R (R Z5424 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6196 u28 28),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2958 121),(R (R Z7118 u28 28) u88 88),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4885 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1077,Z5561,Z1077,Z1077⟩,⟨Z2188,Z6416,Z2188,Z2188⟩,⟨Z3322,(R (R Z7529 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z575,Z5042,Z575,Z575⟩,⟨(R Z1336 u94 94),(R Z5770 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2396,(R Z6594 u116 116),Z2396,Z2396⟩,⟨Z3661,(R Z7822 u99 99),Z3661,Z3661⟩⟩,⟨⟨(R Z704 u94 94),(R Z5307 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1692 65),Z5996,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6887,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,(R (R Z4349 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4358 u27 27) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z714 7),(R (R Z5316 u27 27) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1706 u99 99),Z6014,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2668,Z6892,Z2668,Z2668⟩⟩,⟨⟨Z247,Z4698,Z247,Z247⟩,⟨Z864,(R (R Z5429 u27 27) u91 91),Z864,Z864⟩,⟨(R u104 Z1961 104),Z6224,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2963 121),(R Z7136 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4891,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5568 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6434,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3328,(R Z7546 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z580,Z5048,Z580,Z580⟩,⟨(R u84 Z1431 84),Z5776,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u63 Z2417 63),Z6618,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3729,(R Z7852 u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4455 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z751 71),Z5347,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1750 100),Z6056,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u126 Z2818 126),Z6937,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z296 u69 69),Z4773,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z904 84),(R (R Z5462 u27 27) u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6270,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7248 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z469,(R (R Z4937 u27 27) u91 91),Z469,Z469⟩,⟨(R u7 Z1143 7),(R Z5613 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2272 107),Z6480,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3388,(R (R Z7650 u28 28) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z615,(R (R Z5209 u27 27) u91 91),Z615,Z615⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5828 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u104 Z2482 104),(R Z6668 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4559,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z788,Z5379,Z788,Z788⟩,⟨(R u100 Z1859 100),Z6112,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6997 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4802 u27 27) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z998 84),(R (R (R Z5490 u27 27) u91 91) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6320,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u126 Z3200 126),(R Z7353 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z488,(R (R Z4963 u27 27) u91 91),Z488,Z488⟩,⟨Z1202,(R Z5647 u117 117),Z1202,Z1202⟩,⟨Z2313,(R Z6522 u88 88),Z2313,Z2313⟩,⟨Z3472,(R Z7722 u88 88),Z3472,Z3472⟩⟩,⟨⟨(R Z647 u69 69),(R Z5243 u117 117),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1574 u27 27),(R Z5853 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2542 121),Z6733,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4643,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z811,Z5406,Z811,Z811⟩,⟨Z1902,Z6158,Z1902,Z1902⟩,⟨(R u57 Z2947 57),(R Z7072 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4862,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1046,Z5516,Z1046,Z1046⟩,⟨Z2151,Z6380,Z2151,Z2151⟩,⟨(R u126 Z3302 126),(R Z7473 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z548,Z5015,Z548,Z548⟩,⟨(R u121 Z1280 121),Z5744,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2347,(R (R Z6562 u28 28) u116 116),Z2347,Z2347⟩,⟨Z3550,Z7775,Z3550,Z3550⟩⟩,⟨⟨Z683,Z5290,Z683,Z683⟩,⟨(R (R Z1653 u88 88) u94 94),Z5972,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2613,(R Z6818 u88 88),Z2613,Z2613⟩,(R (R Z4325 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4390,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z722 7),(R (R Z5321 u27 27) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1720,Z6028,Z1720,Z1720⟩,⟨Z2731,Z6897,Z2731,Z2731⟩⟩,⟨⟨Z269,(R Z4711 u117 117),Z269,Z269⟩,⟨Z882,(R (R Z5436 u27 27) u91 91),Z882,Z882⟩,⟨(R u104 Z1966 104),Z6234,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7152 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z446,(R Z4898 u117 117),Z446,Z446⟩,⟨Z1121,(R Z5577 u117 117),Z1121,Z1121⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z6444 u116 116),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3355,(R (R Z7590 u28 28) u99 99),Z3355,Z3355⟩⟩,⟨⟨Z586,Z5054,Z586,Z586⟩,⟨Z1436,Z5781,Z1436,Z1436⟩,⟨Z2431,Z6628,Z2431,Z2431⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4462,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z770,Z5363,Z770,Z770⟩,⟨(R u100 Z1754 100),(R Z6064 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u63 Z2827 63),Z6973,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4780 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z908,(R (R Z5468 u27 27) u91 91),Z908,Z908⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z6286 u116 116),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z3104,Z7261,Z3104,Z3104⟩⟩,⟨⟨Z476,Z4946,Z476,Z476⟩,⟨(R u7 Z1149 7),Z5627,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6490,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z3422,(R Z7667 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z623,(R (R Z5215 u27 27) u91 91),Z623,Z623⟩,⟨Z1485,(R Z5833 u117 117),Z1485,Z1485⟩,⟨(R u104 Z2489 104),Z6698,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4570,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z797,Z5392,Z797,Z797⟩,⟨Z1874,Z6120,Z1874,Z1874⟩,⟨Z2885,Z7003,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4807 u27 27) u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R (R Z5495 u27 27) u91 91) u117 117),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2083,Z6340,Z2083,Z2083⟩,⟨(R u126 Z3205 126),(R Z7413 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z492,Z4971,Z492,Z492⟩,⟨(R Z1207 u20 20),(R Z5713 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6530 u88 88),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3501,(R Z7737 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z652,Z5266,Z652,Z652⟩,⟨(R (R Z1601 u91 91) u127 127),Z5860,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2560,Z6751,Z2560,Z2560⟩,Z4274⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4658 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u1 Z828 1),(R Z5412 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6168,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2951 121),Z7083,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z387,Z4866,Z387,Z387⟩,⟨Z1060,Z5540,Z1060,Z1060⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6396 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3306 126),Z7497,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z555,Z5030,Z555,Z555⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5761,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 Z2384 126),Z6572,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3632,Z7786,Z3632,Z3632⟩⟩,⟨⟨Z691,Z5296,Z691,Z691⟩,⟨(R (R Z1658 u88 88) u94 94),Z5980,(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨Z2623,(R (R Z6846 u28 28) u116 116),Z2623,Z2623⟩,(R (R Z4331 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4413,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z736 71),(R (R Z5325 u27 27) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1735 u36 36),Z6038,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6910 u99 99),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z287,Z4723,Z287,Z287⟩,⟨(R u84 Z892 84),(R (R Z5440 u27 27) u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1990 7),Z6248,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z7193,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z454,(R (R Z4922 u27 27) u91 91),Z454,Z454⟩,⟨(R Z1127 u94 94),Z5584,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2255,(R Z6452 u88 88),Z2255,Z2255⟩,⟨Z3373,(R Z7612 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z594,Z5200,Z594,Z594⟩,⟨(R u84 Z1440 84),Z5818,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u107 Z2440 107),(R Z6644 u99 99),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4526,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z774,(R Z5369 u117 117),Z774,Z774⟩,⟨Z1763,(R Z6076 u99 99),Z1763,Z1763⟩,⟨(R u63 Z2836 63),(R Z6980 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4788,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5481 u27 27) u91 91),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u104 Z2064 104),Z6300,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3120,(R (R Z7276 u99 99) u116 116),Z3120,Z3120⟩⟩,⟨⟨Z480,(R (R Z4952 u27 27) u91 91),Z480,Z480⟩,⟨(R u71 Z1172 71),Z5633,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2281,(R Z6498 u88 88),Z2281,Z2281⟩,⟨Z3441,(R (R Z7688 u28 28) u88 88),Z3441,Z3441⟩⟩,⟨⟨Z631,(R (R Z5219 u27 27) u91 91),Z631,Z631⟩,⟨(R Z1496 u94 94),Z5840,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u104 Z2500 104),(R Z6710 u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4582,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z801,Z5397,Z801,Z801⟩,⟨Z1885,(R Z6130 u28 28),Z1885,Z1885⟩,⟨(R u104 Z2907 104),Z7024,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4811 u27 27) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R Z5500 u27 27) u91 91),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u121 Z2117 121),Z6352,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z3229 63),(R (R Z7446 u28 28) u99 99),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4977,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u57 Z1244 57),Z5732,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2330,(R Z6538 u28 28),Z2330,Z2330⟩,⟨Z3517,(R (R Z7748 u28 28) u99 99),Z3517,Z3517⟩⟩,⟨⟨Z663,Z5272,Z663,Z663⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5869 u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6762 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4298 u117 117)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4667,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u65 Z845 65),(R (R Z5420 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6184,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2955 121),(R Z7105 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4880,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5547 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2185,(R Z6408 u88 88),Z2185,Z2185⟩,⟨Z3319,(R (R Z7520 u88 88) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z564,(R Z5038 u117 117),Z564,Z564⟩,⟨Z1316,Z5766,Z1316,Z1316⟩,⟨(R u126 Z2391 126),Z6588,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3647,(R Z7819 u99 99),Z3647,Z3647⟩⟩,⟨⟨(R Z701 u94 94),(R Z5303 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1672 1),(R Z5990 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2657,Z6884,Z2657,Z2657⟩,(R (R Z4345 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4439,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z745 71),Z5337,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1743,Z6046,Z1743,Z1743⟩,⟨(R u126 Z2812 126),Z6926,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z292,Z4741,Z292,Z292⟩,⟨Z899,(R (R Z5458 u27 27) u91 91),Z899,Z899⟩,⟨(R u7 Z1996 7),(R Z6256 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7220 u99 99),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z460,Z4931,Z460,Z460⟩,⟨(R u7 Z1135 7),Z5609,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2266 u36 36) u43 43),Z6464,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨Z3382,(R (R Z7641 u88 88) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z598,(R Z5204 u117 117),Z598,Z598⟩,⟨Z1459,Z5823,Z1459,Z1459⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6652 u99 99),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z3986⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4543,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z782,Z5375,Z782,Z782⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z6096 u116 116),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2858,(R (R Z6990 u88 88) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z319 71),Z4794,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z944 84),(R (R Z5485 u27 27) u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u104 Z2070 104),(R Z6310 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7292 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z484,(R (R Z4959 u27 27) u91 91),Z484,Z484⟩,⟨Z1184,Z5640,Z1184,Z1184⟩,⟨(R u100 Z2286 100),(R (R Z6506 u88 88) u99 99),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3447,(R (R Z7696 u28 28) u88 88),Z3447,Z3447⟩⟩,⟨⟨Z638,(R Z5231 u117 117),Z638,Z638⟩,⟨Z1555,Z5845,Z1555,Z1555⟩,⟨(R u57 Z2512 57),Z6719,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4082⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4627,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z807,Z5401,Z807,Z807⟩,⟨Z1895,Z6138,Z1895,Z1895⟩,⟨(R u57 Z2940 57),(R Z7043 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4835,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1030,(R (R Z5506 u27 27) u91 91),Z1030,Z1030⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6360 u88 88),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7457,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u107 Z532 107),Z5006,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u121 Z1268 121),Z5738,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2342,(R Z6548 u28 28),Z2342,Z2342⟩,⟨Z3545,(R Z7758 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5285,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5960,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2608 u116 116),Z6794,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4307⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4682,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z853 65),(R (R Z5425 u27 27) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1951 104),Z6200,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2959 121),(R Z7128 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4886,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1079,(R Z5562 u117 117),Z1079,Z1079⟩,⟨(R u107 Z2219 107),Z6420,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3323,(R Z7530 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z576,(R Z5043 u117 117),Z576,Z576⟩,⟨(R Z1337 u94 94),Z5771,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2401,(R Z6596 u116 116),Z2401,Z2401⟩,⟨Z3663,(R Z7829 u99 99),Z3663,Z3663⟩⟩,⟨⟨Z705,(R Z5308 u117 117),Z705,Z705⟩,⟨(R u65 Z1694 65),Z5998,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6888,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,(R (R Z4350 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4361 u27 27) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z716 7),(R (R Z5317 u27 27) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z6018,Z1712,Z1712⟩,⟨Z2671,Z6893,Z2671,Z2671⟩⟩,⟨⟨Z265,Z4699,Z265,Z265⟩,⟨Z869,(R (R Z5432 u27 27) u91 91),Z869,Z869⟩,⟨(R u104 Z1962 104),(R Z6226 u116 116),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2964 121),Z7141,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z436,Z4892,Z436,Z436⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5573 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6436,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3351,(R Z7548 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z582,Z5049,Z582,Z582⟩,⟨Z1432,Z5777,Z1432,Z1432⟩,⟨(R Z2423 u43 43),Z6620,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4457,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z754,(R Z5348 u117 117),Z754,Z754⟩,⟨(R u100 Z1751 100),(R Z6058 u88 88),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2821 u117 117),Z6940,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R Z297 u69 69),Z4774,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z905 84),(R (R Z5465 u27 27) u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2018 71),Z6272,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7250 u28 28) u99 99),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z470,Z4939,Z470,Z470⟩,⟨(R u7 Z1145 7),Z5614,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6484,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨Z3390,(R Z7651 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z618,(R (R Z5211 u27 27) u91 91),Z618,Z618⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5829,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u104 Z2485 104),Z6672,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4562,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z794,Z5380,Z794,Z794⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6114,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R Z2876 u127 127),(R (R Z6999 u28 28) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4803 u27 27) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z999 84),(R (R Z5491 u27 27) u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6324 u99 99),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u126 Z3201 126),(R Z7377 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z489,(R (R Z4964 u27 27) u91 91),Z489,Z489⟩,⟨(R Z1203 u20 20),(R Z5648 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6524 u88 88),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3491,(R Z7733 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z649 u69 69),Z5244,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1581,Z5854,Z1581,Z1581⟩,⟨(R u121 Z2547 121),(R Z6738 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4246⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4650,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z814 1),(R Z5408 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1908,(R Z6162 u116 116),Z1908,Z1908⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7073,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z365 71),Z4863,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1049,(R Z5517 u117 117),Z1049,Z1049⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6388,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3303 126),(R Z7484 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z550,(R Z5017 u117 117),Z550,Z550⟩,⟨(R Z1282 u91 91),Z5745,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u126 Z2377 126),(R Z6566 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3609,(R Z7776 u99 99),Z3609,Z3609⟩⟩,⟨⟨Z685,Z5292,Z685,Z685⟩,⟨(R (R Z1654 u88 88) u94 94),Z5974,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2619,(R Z6839 u28 28),Z2619,Z2619⟩,(R (R Z4327 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4391,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z723 7),(R (R Z5322 u27 27) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z6030,Z1729,Z1729⟩,⟨Z2735,Z6898,Z2735,Z2735⟩⟩,⟨⟨Z270,(R Z4714 u117 117),Z270,Z270⟩,⟨(R Z885 u20 20),(R (R Z5437 u27 27) u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1968,Z6236,Z1968,Z1968⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7156 u99 99) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z450,(R Z4899 u117 117),Z450,Z450⟩,⟨(R (R Z1123 u88 88) u94 94),Z5578,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6446,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3357,(R (R Z7595 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z588,(R (R Z5193 u27 27) u91 91),Z588,Z588⟩,⟨(R u84 Z1437 84),(R Z5783 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u107 Z2432 107),(R Z6630 u99 99),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4463,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z771,Z5366,Z771,Z771⟩,⟨Z1755,Z6068,Z1755,Z1755⟩,⟨(R u63 Z2830 63),Z6976,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4781,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z909,(R (R (R Z5469 u27 27) u91 91) u117 117),Z909,Z909⟩,⟨(R u104 Z2058 104),(R Z6288 u116 116),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3116,(R Z7272 u99 99),Z3116,Z3116⟩⟩,⟨⟨Z477,(R Z4948 u117 117),Z477,Z477⟩,⟨(R u71 Z1167 71),(R Z5628 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 (R u100 Z2277 100) 107),Z6492,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨Z3425,(R Z7669 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z625,(R (R Z5216 u27 27) u91 91),Z625,Z625⟩,⟨Z1487,Z5835,Z1487,Z1487⟩,⟨Z2490,(R Z6702 u116 116),Z2490,Z2490⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4574 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z798,(R Z5393 u117 117),Z798,Z798⟩,⟨Z1877,Z6124,Z1877,Z1877⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7016 u99 99),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4808 u27 27) u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R Z5496 u27 27) u91 91),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u57 Z2089 57),(R Z6342 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3207 126),Z7419,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z493,Z4972,Z493,Z493⟩,⟨(R Z1208 u20 20),Z5714,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2323,(R Z6532 u88 88),Z2323,Z2323⟩,⟨Z3503,(R Z7738 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z653,Z5269,Z653,Z653⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5863 u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2576,(R Z6754 u28 28),Z2576,Z2576⟩,Z4286⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4659 u117 117),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u1 Z830 1),(R Z5413 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6172,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2952 121),(R Z7084 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4876,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1070 u69 69),Z5544,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2171,Z6398,Z2171,Z2171⟩,⟨(R Z3315 u127 127),Z7508,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z557,Z5031,Z557,Z557⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5762,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 Z2386 126),(R Z6574 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3642,Z7793,Z3642,Z3642⟩⟩,⟨⟨Z693,Z5298,Z693,Z693⟩,⟨Z1659,Z5984,Z1659,Z1659⟩,⟨Z2632,Z6852,Z2632,Z2632⟩,(R (R Z4341 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4415,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z739 71),Z5333,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1739 100),Z6040,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6920,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z288,Z4734,Z288,Z288⟩,⟨(R u84 Z894 84),(R (R Z5441 u27 27) u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1992 7),(R Z6250 u88 88),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7198,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z456,Z4923,Z456,Z456⟩,⟨(R (R Z1128 u88 88) u94 94),Z5600,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2258,(R Z6454 u28 28),Z2258,Z2258⟩,⟨Z3375,(R Z7621 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z595,Z5201,Z595,Z595⟩,⟨(R Z1443 u91 91),(R Z5819 u117 117),(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R Z2451 u127 127),(R (R Z6646 u99 99) u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4527,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z777,Z5370,Z777,Z777⟩,⟨(R (R Z1787 u36 36) u43 43),Z6080,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u63 Z2839 63),Z6981,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4791,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z940 u20 20),(R (R Z5482 u27 27) u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6304,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R Z3121 u116 116),(R Z7277 u99 99),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z481,(R (R Z4953 u27 27) u91 91),Z481,Z481⟩,⟨(R u71 Z1174 71),(R Z5634 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2282 100),(R Z6500 u88 88),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3443,(R (R (R Z7690 u28 28) u88 88) u99 99),Z3443,Z3443⟩⟩,⟨⟨Z632,(R (R Z5220 u27 27) u91 91),Z632,Z632⟩,⟨(R Z1497 u94 94),Z5841,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2503,Z6713,Z2503,Z2503⟩,Z4069⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4583,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z803,Z5398,Z803,Z803⟩,⟨Z1888,(R Z6132 u28 28),Z1888,Z1888⟩,⟨(R u104 Z2912 104),(R Z7025 u116 116),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u7 Z336 7),Z4824,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1023,(R (R Z5501 u27 27) u91 91),Z1023,Z1023⟩,⟨(R u121 Z2119 121),Z6354,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z3230 63),(R Z7447 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4983,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u57 Z1245 57),(R Z5734 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2334,(R (R Z6542 u28 28) u99 99),Z2334,Z2334⟩,⟨Z3519,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5273 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1606,Z5954,Z1606,Z1606⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6783 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4674,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u65 Z847 65),(R (R Z5421 u27 27) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6188,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2956 121),(R Z7107 u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4883,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5549,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2186,(R Z6412 u28 28),Z2186,Z2186⟩,⟨Z3320,(R (R Z7524 u28 28) u99 99),Z3320,Z3320⟩⟩,⟨⟨Z573,Z5039,Z573,Z573⟩,⟨Z1322,Z5768,Z1322,Z1322⟩,⟨(R u126 Z2393 126),Z6590,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3649,(R Z7820 u99 99),Z3649,Z3649⟩⟩,⟨⟨(R Z702 u94 94),Z5304,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1677 1),(R Z5992 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6885,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,(R (R Z4346 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4443,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z746 71),Z5338,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1744,Z6048,Z1744,Z1744⟩,⟨(R u126 Z2813 126),Z6929,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z293,Z4749,Z293,Z293⟩,⟨(R u84 Z901 84),(R (R Z5459 u27 27) u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1997 7),Z6260,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z7223,Z3071,Z3071⟩⟩,⟨⟨Z461,(R Z4933 u117 117),Z461,Z461⟩,⟨(R u7 Z1137 7),Z5610,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2269 107),(R Z6466 u99 99),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3384,(R Z7643 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z599,Z5205,Z599,Z599⟩,⟨Z1461,(R Z5824 u117 117),Z1461,Z1461⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6660,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R (R Z3990 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z783,Z5376,Z783,Z783⟩,⟨(R Z1791 u43 43),Z6100,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6992 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4797,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z947 84),(R (R Z5486 u27 27) u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z2071 104),(R Z6312 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3195 126),(R Z7297 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z485,(R (R Z4960 u27 27) u91 91),Z485,Z485⟩,⟨Z1196,Z5641,Z1196,Z1196⟩,⟨Z2295,(R (R Z6508 u88 88) u99 99),Z2295,Z2295⟩,⟨Z3469,(R (R Z7712 u88 88) u99 99),Z3469,Z3469⟩⟩,⟨⟨Z641,Z5233,Z641,Z641⟩,⟨(R u63 Z1557 63),(R Z5847 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2518 57),(R Z6720 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4106 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4634 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z808,Z5403,Z808,Z808⟩,⟨Z1897,(R Z6142 u99 99),Z1897,Z1897⟩,⟨(R u57 Z2941 57),Z7049,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4836,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1032,Z5510,Z1032,Z1032⟩,⟨(R u121 Z2126 121),(R Z6364 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7468 u99 99),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z540 u91 91),Z5007,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1270 121),(R Z5739 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2344,(R Z6554 u28 28),Z2344,Z2344⟩,⟨Z3546,(R Z7765 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z679,Z5286,Z679,Z679⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5964,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2610 u116 116),(R Z6795 u88 88),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R (R Z4314 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4683,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z5426 u27 27) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1954 104),Z6202,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2960 121),(R (R Z7130 u28 28) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4887,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1082,Z5564,Z1082,Z1082⟩,⟨(R u107 Z2221 107),(R Z6422 u99 99),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3324,Z7531,Z3324,Z3324⟩⟩,⟨⟨Z577,Z5044,Z577,Z577⟩,⟨Z1338,Z5772,Z1338,Z1338⟩,⟨(R u63 Z2404 63),Z6600,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3666,(R Z7831 u99 99),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z707 7),Z5310,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R Z6002 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6889,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,(R (R Z4351 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4362 u27 27) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z719 7),(R (R Z5319 u27 27) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1717,Z6020,Z1717,Z1717⟩,⟨Z2677,(R Z6894 u99 99),Z2677,Z2677⟩⟩,⟨⟨Z267,Z4702,Z267,Z267⟩,⟨Z873,(R (R Z5433 u27 27) u91 91),Z873,Z873⟩,⟨(R u104 Z1963 104),(R Z6228 u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7150 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,Z4895,Z440,Z440⟩,⟨Z1108,Z5574,Z1108,Z1108⟩,⟨(R u107 Z2238 107),Z6440,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3352,Z7561,Z3352,Z3352⟩⟩,⟨⟨Z584,(R Z5051 u117 117),Z584,Z584⟩,⟨(R u84 Z1434 84),(R Z5779 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u107 Z2428 107),(R Z6622 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4458,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z758,Z5349,Z758,Z758⟩,⟨(R u100 Z1752 100),(R Z6060 u88 88),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2825,Z6955,Z2825,Z2825⟩⟩,⟨⟨(R Z298 u69 69),Z4776,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z906 84),(R (R Z5466 u27 27) u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2019 71),Z6280,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7253 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z472,Z4941,Z472,Z472⟩,⟨(R u7 Z1146 7),Z5615,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2274 107),(R Z6486 u116 116),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3412,Z7652,Z3412,Z3412⟩⟩,⟨⟨Z620,(R (R Z5212 u27 27) u91 91),Z620,Z620⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5830,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2487,(R Z6694 u116 116),Z2487,Z2487⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4566,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z795,Z5390,Z795,Z795⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u116 116),Z6116,(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7001,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4805 u27 27) u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1004 84),(R (R Z5492 u27 27) u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2076 104),Z6328,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z3202 126),(R Z7382 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z490,Z4966,Z490,Z490⟩,⟨(R Z1205 u20 20),Z5710,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z6526 u88 88) u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3498,(R (R Z7734 u28 28) u99 99),Z3498,Z3498⟩⟩,⟨⟨(R Z650 u69 69),Z5245,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1582,Z5855,Z1582,Z1582⟩,⟨(R u121 Z2548 121),Z6744,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4247⟩⟩,⟨⟨⟨Z141,Z4651,Z141,Z141⟩,⟨(R u1 Z817 1),Z5409,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1919 u69 69),(R Z6164 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2949 121),Z7078,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4864 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1051,Z5518,Z1051,Z1051⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6392,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3304 126),Z7487,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z551,Z5018,Z551,Z551⟩,⟨Z1288,(R Z5748 u117 117),Z1288,Z1288⟩,⟨(R u126 Z2380 126),(R Z6568 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3611,(R Z7778 u99 99),Z3611,Z3611⟩⟩,⟨⟨Z687,(R Z5294 u117 117),Z687,Z687⟩,⟨(R Z1655 u94 94),Z5976,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2620,(R (R Z6841 u28 28) u99 99),Z2620,Z2620⟩,(R (R Z4329 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4407 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z725 7),(R (R (R Z5323 u27 27) u91 91) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1731,Z6032,Z1731,Z1731⟩,⟨Z2738,(R Z6899 u116 116),Z2738,Z2738⟩⟩,⟨⟨Z272,(R Z4715 u117 117),Z272,Z272⟩,⟨(R Z887 u20 20),(R (R Z5438 u27 27) u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1975,Z6240,Z1975,Z1975⟩,⟨Z3018,(R Z7172 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z452,Z4901,Z452,Z452⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5581 u117 117),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2242,Z6448,Z2242,Z2242⟩,⟨Z3359,(R Z7596 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z589,Z5197,Z589,Z589⟩,⟨(R u84 Z1438 84),(R Z5784 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2434 107),(R Z6632 u99 99),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3800⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4514,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z772,Z5367,Z772,Z772⟩,⟨Z1757,Z6072,Z1757,Z1757⟩,⟨Z2831,Z6978,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z305 7),Z4782,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z910,(R (R Z5470 u27 27) u91 91),Z910,Z910⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6292,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z3118 u116 116),(R Z7274 u99 99),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z478,Z4949,Z478,Z478⟩,⟨(R u71 Z1169 71),Z5629,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2278 107),(R (R Z6494 u28 28) u88 88),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3427,(R Z7672 u99 99),Z3427,Z3427⟩⟩,⟨⟨Z628,(R (R Z5217 u27 27) u91 91),Z628,Z628⟩,⟨Z1490,Z5838,Z1490,Z1490⟩,⟨(R u104 Z2495 104),(R Z6704 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z4043⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4578,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z799,Z5394,Z799,Z799⟩,⟨Z1879,(R Z6126 u88 88),Z1879,Z1879⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7018 u99 99),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z4809 u27 27) u91 91) u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R Z5497 u27 27) u91 91),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6344 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7421 u116 116),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R Z514 u27 27),Z4973,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1235,Z5715,Z1235,Z1235⟩,⟨Z2325,(R Z6534 u28 28),Z2325,Z2325⟩,⟨Z3505,(R (R Z7739 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z654,Z5270,Z654,Z654⟩,⟨(R Z1603 u127 127),(R Z5864 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6755,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4290⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4663,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u65 Z840 65),Z5415,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6176,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2953 121),(R Z7085 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4877,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5545,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2180,Z6400,Z2180,Z2180⟩,⟨Z3317,(R Z7510 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z559,(R Z5032 u117 117),Z559,Z559⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5764 u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u126 Z2388 126),(R Z6576 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3644,(R Z7796 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z696,(R Z5299 u117 117),Z696,Z696⟩,⟨(R u1 Z1663 1),(R Z5986 u88 88),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u179 179),(R Z6865 u99 99),(R Z2634 u179 179),(R Z2634 u179 179)⟩,(R (R Z4342 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4430,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z740 71),Z5334,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1740 100),Z6042,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6922 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z290,(R (R Z4736 u27 27) u91 91),Z290,Z290⟩,⟨Z895,(R (R Z5454 u27 27) u91 91),Z895,Z895⟩,⟨(R u7 Z1993 7),(R Z6252 u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),(R Z7208 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z457,Z4926,Z457,Z457⟩,⟨Z1129,Z5602,Z1129,Z1129⟩,⟨Z2261,(R Z6456 u28 28),Z2261,Z2261⟩,⟨Z3376,Z7622,Z3376,Z3376⟩⟩,⟨⟨Z596,Z5202,Z596,Z596⟩,⟨Z1447,Z5820,Z1447,Z1447⟩,⟨Z2454,(R (R Z6648 u99 99) u116 116),Z2454,Z2454⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4531,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z779,Z5371,Z779,Z779⟩,⟨(R Z1788 u36 36),Z6092,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2840 63),(R Z6986 u88 88),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4792,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R Z5483 u27 27) u91 91),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6306 u88 88),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R Z3123 u116 116),Z7280,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z482,(R (R Z4955 u27 27) u91 91),Z482,Z482⟩,⟨(R u71 Z1175 71),Z5636,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2283 100),(R Z6502 u88 88),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3445,(R (R Z7693 u28 28) u88 88),Z3445,Z3445⟩⟩,⟨⟨Z635,Z5222,Z635,Z635⟩,⟨(R Z1498 u94 94),(R Z5843 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2507,Z6717,Z2507,Z2507⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4622,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z805,(R Z5399 u117 117),Z805,Z805⟩,⟨Z1893,Z6134,Z1893,Z1893⟩,⟨(R (R Z2926 u88 88) u116 116),Z7026,(R (R Z2926 u88 88) u116 116),(R (R Z2926 u88 88) u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4830,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1025,(R (R (R Z5503 u27 27) u91 91) u117 117),Z1025,Z1025⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6356,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u63 Z3231 63),(R Z7449 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4987 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u57 Z1253 57),Z5735,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2336,(R (R Z6544 u28 28) u99 99),Z2336,Z2336⟩,⟨Z3521,(R (R Z7753 u28 28) u99 99),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5274,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1614,Z5956,Z1614,Z1614⟩,⟨Z2605,Z6784,Z2605,Z2605⟩,Z4303⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4678 u117 117),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u65 Z849 65),(R (R Z5423 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6192 u88 88),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2957 121),(R Z7108 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4884,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1076,Z5560,Z1076,Z1076⟩,⟨Z2187,Z6414,Z2187,Z2187⟩,⟨Z3321,(R Z7527 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z574,Z5040,Z574,Z574⟩,⟨Z1328,Z5769,Z1328,Z1328⟩,⟨(R u126 Z2394 126),Z6592,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3651,(R (R Z7821 u99 99) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R Z703 u94 94),Z5305,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1678 1),Z5994,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2661 u116 116),Z6886,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4347 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4450,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z748 71),Z5341,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,Z6052,Z1746,Z1746⟩,⟨(R u126 Z2815 126),Z6931,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z294 u69 69),Z4768,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z902 84),(R (R (R Z5460 u27 27) u91 91) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6264,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3079,(R Z7231 u99 99),Z3079,Z3079⟩⟩,⟨⟨Z462,Z4934,Z462,Z462⟩,⟨(R u7 Z1139 7),Z5611,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z6468 u99 99),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z3385,(R (R Z7645 u28 28) u99 99),Z3385,Z3385⟩⟩,⟨⟨Z605,Z5206,Z605,Z605⟩,⟨Z1464,Z5825,Z1464,Z1464⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6664,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4547,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z785,Z5377,Z785,Z785⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6104,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6994 u28 28) u99 99),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4799 u27 27) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z950 84),(R (R Z5488 u27 27) u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2072 104),Z6316,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 Z3197 126),Z7298,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z486,(R (R Z4961 u27 27) u91 91),Z486,Z486⟩,⟨Z1197,(R Z5643 u117 117),Z1197,Z1197⟩,⟨Z2306,(R Z6512 u88 88),Z2306,Z2306⟩,⟨Z3470,(R (R Z7714 u88 88) u99 99),Z3470,Z3470⟩⟩,⟨⟨Z644,Z5236,Z644,Z644⟩,⟨(R u63 Z1562 63),(R Z5848 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2535 121),(R Z6721 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4639,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z809,(R Z5404 u117 117),Z809,Z809⟩,⟨Z1898,(R Z6144 u99 99),Z1898,Z1898⟩,⟨(R u57 Z2945 57),(R Z7058 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4852,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1038,Z5513,Z1038,Z1038⟩,⟨(R u121 Z2128 121),Z6368,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7470 u99 99),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z546,(R Z5008 u117 117),Z546,Z546⟩,⟨(R u121 Z1271 121),Z5740,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2345,(R Z6558 u28 28),Z2345,Z2345⟩,⟨Z3547,(R (R Z7768 u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z680,Z5287,Z680,Z680⟩,⟨Z1638,Z5968,Z1638,Z1638⟩,⟨Z2611,(R Z6808 u28 28),Z2611,Z2611⟩,(R (R Z4315 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4686,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z856 65),(R (R (R Z5427 u27 27) u91 91) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R Z6208 u99 99),Z1957,Z1957⟩,⟨(R u121 Z2961 121),(R Z7133 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4889,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1088,Z5566,Z1088,Z1088⟩,⟨(R u107 Z2222 107),(R Z6424 u99 99),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3325,(R Z7532 u99 99),Z3325,Z3325⟩⟩,⟨⟨Z578,Z5045,Z578,Z578⟩,⟨(R Z1339 u94 94),Z5774,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u63 Z2409 63),(R Z6602 u99 99),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3668,(R Z7842 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5313 u27 27) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z6004 u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2665 u99 99),(R Z6890 u88 88),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R (R (R Z4354 u27 27) u91 91) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36416 ok36416)
