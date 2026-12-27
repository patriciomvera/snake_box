import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s25308 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105562176667712) (lf 90117) (lf 90117)) (node (lf 58826892337187) (lf 15033172020) (lf 58826892337187) (lf 58826892337187)) (node (lf 51132995624981) (lf 1103509464806129726) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105533) (lf 972878684514615316) (lf 2105533) (lf 2105533))) (node (node (lf 112711552868493) (lf 1026906483658653724) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416572945) (lf 8265096218100487585864) (lf 35737416572945) (lf 35737416572945)) (node (lf 6241820749) (lf 738675003700232200) (lf 6241820749) (lf 6241820749)) (node (lf 3391789) (lf 7453250302382673575962) (lf 3391789) (lf 3391789))) (node (node (lf 85771907383428) (lf 123151745187880) (lf 85771907383428) (lf 85771907383428)) (node (lf 9445602264933595545776) (lf 8456585302) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029808136231) (lf 4698177544) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408231) (lf 909828290805055524) (lf 3408231) (lf 3408231))) (node (node (lf 6509830175) (lf 94565114003500) (lf 6509830175) (lf 6509830175)) (node (lf 13758980291) (lf 1103478675661520916) (lf 13758980291) (lf 13758980291)) (node (lf 974947) (lf 747674508655378444) (lf 974947) (lf 974947)) (node (lf 109960223064104) (lf 118759604551750) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 1204363) (lf 112155958018059) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 105561572507706) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106488855) (lf 1044953869060997208) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 82467935748118) (lf 3195139) (lf 3195139))) (node (node (lf 1695889) (lf 7527136358968959959068) (lf 1695889) (lf 1695889)) (node (lf 1466531) (lf 8265096220299510841420) (lf 1466531) (lf 1466531)) (node (lf 53332690018385) (lf 747687700647411720) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 93463186325536) (lf 3391803) (lf 3391803))) (node (node (lf 2214764553) (lf 1026930672914726952) (lf 2214764553) (lf 2214764553)) (node (lf 55531042086981) (lf 15301689444) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755017) (lf 999913472794427400) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408249) (lf 8781415882289246978086) (lf 3408249) (lf 3408249))) (node (node (lf 11208532131) (lf 954857686116761644) (lf 11208532131) (lf 11208532131)) (node (lf 1062963875027697804) (lf 134701314785312) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023603) (lf 1044936278015803404) (lf 2023603) (lf 2023603)) (node (lf 954857684640038923) (lf 114354578571332) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 11074117765) (lf 1106006) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 15301640250) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973401673) (lf 909804095508938760) (lf 5973401673) (lf 5973401673)) (node (lf 3293453) (lf 8191102048734865047574) (lf 3293453) (lf 3293453))) (node (node (lf 2214731785) (lf 954848890023739420) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974287270038) (lf 13691076684) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 7181475939) (lf 936839987327189000) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 114354578554912) (lf 3227975) (lf 3227975))) (node (node (lf 15944730714125) (lf 704552) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 134700240912392) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030211084331) (lf 7010429357724455305228) (lf 61030211084331) (lf 61030211084331)) (node (lf 3383707) (lf 828759099868315690) (lf 3383707) (lf 3383707))) (node (node (lf 55528894341157) (lf 11543593004) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972619) (lf 1103509463061299236) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 675621312663830548) (lf 8121147479) (lf 8121147479)) (node (lf 116557292929076) (lf 8781695128555888640080) (lf 116557292929076) (lf 116557292929076)))) (node (node (node (lf 106507) (lf 1117019160754192486) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 123158187999296) (lf 4228243495) (lf 4228243495)) (node (lf 1117015867454554312) (lf 999880487445102600) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3490077) (lf 972859988790247446) (lf 3490077) (lf 3490077))) (node (node (lf 10403094675) (lf 1116978477951549468) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 126458065109076) (lf 1564735) (lf 1564735)) (node (lf 107598678058756990325784612) (lf 972874282441244680) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359063) (lf 8781397866791225835556) (lf 3359063) (lf 3359063))) (node (node (lf 2214846487) (lf 1032232) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874249) (lf 134705744510984) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906480301) (lf 6272586616372495335436) (lf 15906480301) (lf 15906480301)) (node (lf 954848891969896476) (lf 999900284157935664) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 15503515811) (lf 112155958018100) (lf 15503515811) (lf 15503515811)) (node (lf 941365585509941392) (lf 134701986119728) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136904835801273) (lf 999880487445200916) (lf 136904835801273) (lf 136904835801273)) (lf 112155286781963)))) (node (node (node (node (lf 548875) (lf 12885426187) (lf 548875) (lf 548875)) (node (lf 90068884478223274941366282) (lf 1117018059967332404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400632900) (lf 134704670638148) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140753864851644) (lf 972858889278619668) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 6346382602072256233604) (lf 774704901707366428) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681310224) (lf 13422477384) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1826911) (lf 84667093172232) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 747687700647411744) (lf 3178801) (lf 3178801))) (node (node (lf 1237015) (lf 8456142888) (lf 1237015) (lf 1237015)) (node (lf 1153027620096901296) (lf 8486529217773582450784) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 131407277777063) (lf 122052099473416) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391851) (lf 1044936279626416164) (lf 3391851) (lf 3391851))) (node (node (lf 35736342732817) (lf 8412580083304722071596) (lf 35736342732817) (lf 35736342732817)) (node (lf 44535388921925) (lf 1103509461987557396) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007699) (lf 7453250294686092181516) (lf 1007699) (lf 1007699)) (node (lf 126453166161960) (lf 972888582535184458) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 1597603) (lf 1117004867103031372) (lf 1597603) (lf 1597603)) (node (lf 11068532857727317475340) (lf 13690830906) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 103367511432038939215151126) (lf 1103512766159634536) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3350935) (lf 1044917583901622294) (lf 3350935) (lf 3350935))) (node (node (lf 1302663) (lf 109961632350236) (lf 1302663) (lf 1302663)) (node (lf 11363716796102272647188) (lf 9150539935839179931724) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12986944728738600452128) (lf 855774093314916360) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3350935) (lf 972874282441244704) (lf 3350935) (lf 3350935))) (node (node (lf 1261056276323024916) (lf 1026932871938015272) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 97926681115941660810297348) (lf 15435907174) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738601) (lf 1071975465952673800) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506553) (lf 8560081975002093977638) (lf 3506553) (lf 3506553))) (node (node (lf 11476983971) (lf 1026915279752052780) (lf 11476983971) (lf 11476983971)) (node (lf 5436465227) (lf 16442245152) (lf 5436465227) (lf 5436465227)) (node (lf 1108019663920054450) (lf 1071933684510654476) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 11543085063) (lf 1044949469739221060) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 73735) (lf 9060728918) (lf 73735) (lf 73735)) (node (lf 8707655931444491223180) (lf 8456585274) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510288981) (lf 1044912086343319560) (lf 6510288981) (lf 6510288981)) (node (lf 3244303) (lf 7969786155846221561878) (lf 3244303) (lf 3244303))) (node (node (lf 5436088337) (lf 10469687324) (lf 5436088337) (lf 5436088337)) (node (lf 16711688377) (lf 13691240524) (lf 16711688377) (lf 16711688377)) (node (lf 15369789635) (lf 1071947978161569800) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 114354578571296) (lf 3162443) (lf 3162443))) (node (node (lf 10478164982626875768844) (lf 15033172008) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 44535120453641) (lf 134701583253512) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609002) (lf 7674512144379207122956) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539327) (lf 101166478835754) (lf 3539327) (lf 3539327))) (node (node (lf 125905692565637) (lf 11543756844) (lf 125905692565637) (lf 125905692565637)) (node (lf 53331750395977) (lf 134701315031078) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 8559964871516177481748) (lf 16712130791) (lf 16712130791)) (lf 123154362794036))) (node (node (node (lf 1155211) (lf 16643981319) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 1026926276613275712) (lf 11879702695) (lf 11879702695)) (node (lf 136354476007624) (lf 738672804676943880) (lf 136354476007624) (lf 136354476007624)) (node (lf 3277089) (lf 972859988790263830) (lf 3277089) (lf 3277089))) (node (node (lf 12013723795) (lf 918828887084204072) (lf 12013723795) (lf 12013723795)) (node (lf 12953575583) (lf 136353669906516) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132901) (lf 12348588040) (lf 130307766132901) (lf 130307766132901)) (node (lf 3318163) (lf 8560054952304818077732) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 918828887084269612) (lf 4228112411) (lf 4228112411)) (node (lf 128107668971721) (lf 1103473177566429196) (lf 128107668971721) (lf 128107668971721)) (node (lf 69826438324303) (lf 792710503452639244) (lf 69826438324303) (lf 69826438324303)) (node (lf 1008892087766876188) (lf 999895880608301104) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 22542605918217) (lf 1117004865827602484) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 1103509463866605616) (lf 1728595) (lf 1728595)) (node (lf 9187586568371679461560) (lf 6493992585651732906004) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 125351036928011)))) (node (node (node (node (lf 1106053) (lf 918844280247222283) (lf 1106053) (lf 1106053)) (node (lf 95668988559498) (lf 136347495776308) (lf 95668988559498) (lf 95668988559498)) (node (lf 102762974726248130400518164) (lf 134704133701702) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14093884496544902398014) (lf 999880487445512212) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7527046286980775231620) (lf 918820090991247388) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995961004) (lf 8486529204579442917448) (lf 105564995961004) (lf 105564995961004)) (node (lf 69825364418639) (lf 96760244731912) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309873) (lf 972867685371379744) (lf 3309873) (lf 3309873))) (node (node (lf 10671546515) (lf 7114014760) (lf 10671546515) (lf 10671546515)) (node (lf 15235375299) (lf 9150621011627589025888) (lf 15235375299) (lf 15235375299)) (node (lf 1071984270166999206) (lf 118753161953288) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3285391) (lf 1044925280483311652) (lf 3285391) (lf 3285391))) (node (node (lf 6509830161) (lf 109962706092076) (lf 6509830161) (lf 6509830161)) (node (lf 44535388872717) (lf 1103478675795738646) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 828759097855049740) (lf 679987) (lf 679987)) (node (lf 136348502523944) (lf 999917876880851032) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 2483101701) (lf 1117009264881107028) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 116555346772026) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348821) (lf 76967961526280) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178761) (lf 7969732112650693017622) (lf 3178761) (lf 3178761))) (node (node (lf 1695903) (lf 8486421093999130017820) (lf 1695903) (lf 1695903)) (node (lf 12819308711) (lf 1117004865827684428) (lf 12819308711) (lf 12819308711)) (node (lf 141302345490649) (lf 1044925280483049480) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506497) (lf 12348604448) (lf 3506497) (lf 3506497))) (node (node (lf 10404098780955983101962) (lf 1008922871206674472) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 56630687883331) (lf 16643981418) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608659657) (lf 5534689831825006821388) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375485) (lf 972868784883269670) (lf 3375485) (lf 3375485))) (node (node (lf 15235113123) (lf 8412724198492798189612) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 1103478676735262756) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 8781650055176219508748) (lf 958549) (lf 958549)) (node (lf 94567060717612) (lf 1071967769371164742) (lf 94567060717612) (lf 94567060717612)))) (node (node (node (lf 1237127) (lf 15301927012) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 109964048269376) (lf 1433647) (lf 1433647)) (node (lf 66526963769417) (lf 738671705165299720) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227927) (lf 936849887629803542) (lf 3227927) (lf 3227927))) (node (node (lf 14027202705) (lf 125354795368476) (lf 14027202705) (lf 14027202705)) (node (lf 11585104751532957909034) (lf 14227783764) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1035953273856082082) (lf 93463186325512) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178833) (lf 999917870841004064) (lf 3178833) (lf 3178833))) (node (node (lf 103914386137229) (lf 15301640232) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933703852101) (lf 16442228744) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742821) (lf 8781316788803793485836) (lf 7315742821) (lf 7315742821)) (node (lf 85770967089180) (lf 1071950177185087530) (lf 85770967089180) (lf 85770967089180))) (node (node (lf 1026915284114751620) (lf 136347495383092) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912858317001) (lf 1103500667102363686) (lf 114912858317001) (lf 114912858317001)) (node (lf 13872496543863466164312) (lf 738671705165398036) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 425995))) (node (node (node (lf 1155085) (lf 1106046) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 136352327729216) (lf 12819226795) (lf 12819226795)) (node (lf 14966939803) (lf 82467935666184) (lf 14966939803) (lf 14966939803)) (node (lf 3227943) (lf 8560262110191096102934) (lf 3227943) (lf 3227943))) (node (node (lf 3556941843) (lf 11543085096) (lf 3556941843) (lf 3556941843)) (node (lf 175926223028272) (lf 1117015860944044118) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099008066820260004) (lf 118759604551688) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3514795) (lf 792723699068698660) (lf 3514795) (lf 3514795))) (node (node (lf 10671579287) (lf 94565113954348) (lf 10671579287) (lf 10671579287)) (node (lf 15571026121) (lf 134699570216972) (lf 15571026121) (lf 15571026121)) (node (lf 13503584176538181550126) (lf 972854491231813644) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 10469212171) (lf 12348604484) (lf 10469212171) (lf 10469212171))) (node (node (lf 57727112241161) (lf 1035944469373550644) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839151123) (lf 134703731900490) (lf 5839151123) (lf 5839151123)) (node (lf 1007675) (lf 7453250299084138692628) (lf 1007675) (lf 1007675)) (lf 9329000506)))) (node (node (node (node (lf 1597573) (lf 1026930675263766600) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 918839882200645690) (lf 24741897609229) (lf 24741897609229)) (node (lf 134154714497172) (lf 1103509465611436106) (lf 134154714497172) (lf 134154714497172)) (node (lf 17248821441) (lf 6272586621870053474326) (lf 17248821441) (lf 17248821441))) (node (node (lf 1187979) (lf 1116978477548339228) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 13422641224) (lf 1466419) (lf 1466419)) (node (lf 15101321423) (lf 114354578259976) (lf 15101321423) (lf 15101321423)) (node (lf 3473717) (lf 91264163037216) (lf 3473717) (lf 3473717))) (node (node (lf 5972877333) (lf 1026926274868150312) (lf 5972877333) (lf 5972877333)) (node (lf 55531042021443) (lf 15033417824) (lf 55531042021443) (lf 55531042021443)) (node (lf 1908841) (lf 936859778536783880) (lf 1908841) (lf 1908841)) (node (lf 3391859) (lf 8781623046772594769956) (lf 3391859) (lf 3391859))) (node (node (lf 2617548835) (lf 112161729380396) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082829) (lf 1103496267982045206) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 8781442889593360089100) (lf 2007251) (lf 2007251)) (node (lf 94561490010123) (lf 1071978769453793374) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 4630618117) (lf 123154362794070) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 704570) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348809) (lf 792710503452475400) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 828753600967917590) (lf 3326217) (lf 3326217))) (node (node (lf 1140957193) (lf 954848888681562140) (lf 1140957193) (lf 1140957193)) (node (lf 12819259559) (lf 125358016593996) (lf 12819259559) (lf 12819259559)) (node (lf 140752589668560) (lf 101166210138120) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227973) (lf 127555697704992) (lf 3227973) (lf 3227973))) (node (node (lf 711654513434574986) (lf 1117009263874179112) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217821735768159698950) (lf 16442679304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108541542600) (lf 6124985642184786214924) (lf 128108541542600) (lf 128108541542600)) (node (lf 3473789) (lf 999890383050162214) (lf 3473789) (lf 3473789))) (node (node (lf 55528894275619) (lf 125355869110316) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449862223) (lf 134701180829732) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 6124994653782087483412) (lf 2007253) (lf 2007253)) (node (lf 105557411659787) (lf 1044953867785797702) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 4899086345) (lf 125352782102539) (lf 4899086345) (lf 4899086345)) (node (lf 7449485359) (lf 116561118134336) (lf 7449485359) (lf 7449485359)) (node (lf 123709622493385) (lf 81368424022024) (lf 123709622493385) (lf 123709622493385)) (node (lf 3522841) (lf 1071957876451164182) (lf 3522841) (lf 3522841))) (node (node (lf 1812127763) (lf 1116978477548781596) (lf 1812127763) (lf 1812127763)) (node (lf 12953559213) (lf 9150593983432754987092) (lf 12953559213) (lf 12953559213)) (node (lf 57731139018789) (lf 1071950177184858120) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424597) (lf 828753601907441700) (lf 3424597) (lf 3424597))) (node (node (lf 846763051944411276) (lf 868392) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933166948361) (lf 134703730999304) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693613) (lf 675616914483101708) (lf 7315693613) (lf 7315693613)) (node (lf 864776899690758172) (lf 101166881472560) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 88859811084653856798556166) (lf 12885426228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724066449) (lf 1103478677137915946) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905775456473) (lf 81368424120340) (lf 136905775456473) (lf 136905775456473)) (lf 9060728884))) (node (node (node (lf 81000834017446539126980612) (lf 774704900767809564) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 8265060189303468556360) (lf 16040583343) (lf 16040583343)) (node (lf 14094516378) (lf 972859988789870600) (lf 14094516378) (lf 14094516378)) (node (lf 3457321) (lf 84667093221402) (lf 3457321) (lf 3457321))) (node (node (lf 5704687637) (lf 109955995041832) (lf 5704687637) (lf 5704687637)) (node (lf 141300197744825) (lf 125352782102614) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029942616103) (lf 104458168549384) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424613) (lf 8781442902787499622436) (lf 3424613) (lf 3424613))) (node (node (lf 14966579351) (lf 900814488306401324) (lf 14966579351) (lf 14966579351)) (node (lf 99740291179273090748661770) (lf 1103464382010146836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040706222) (lf 7453223273088327909388) (lf 16040706222) (lf 16040706222)) (node (lf 94567328481320) (lf 127555697705028) (lf 94567328481320) (lf 94567328481320))) (node (node (lf 57727649128457) (lf 125351037157428) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728707) (lf 134705745166440) (lf 1728707) (lf 1728707)) (node (lf 893021) (lf 8560081965106489327636) (lf 893021) (lf 893021)) (lf 136348502523962))))) (node (node (node (node (node (lf 286725) (lf 1026926277485690944) (lf 286725) (lf 286725)) (node (lf 58827831877675) (lf 1117015860944044084) (lf 58827831877675) (lf 58827831877675)) (node (lf 51133264076869) (lf 16442245188) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007277) (lf 8560145015501272629268) (lf 2007277) (lf 2007277))) (node (node (lf 112710479093893) (lf 85769020833820) (lf 112710479093893) (lf 112710479093893)) (node (lf 91880723694654925561987088) (lf 116561655005256) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6241820701) (lf 765696601867108360) (lf 6241820701) (lf 6241820701)) (node (lf 3440941) (lf 7674611231267590848538) (lf 3440941) (lf 3440941))) (node (node (lf 116558702747794) (lf 125351036878888) (lf 116558702747794) (lf 116558702747794)) (node (lf 1153027620231151800) (lf 16643981398) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108203214782563847118798918) (lf 111055641018376) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424615) (lf 936849888569327652) (lf 3424615) (lf 3424615))) (node (node (lf 53330676293663) (lf 11543199788) (lf 53330676293663) (lf 53330676293663)) (node (lf 13893198019) (lf 134702523645972) (lf 13893198019) (lf 13893198019)) (node (lf 974931) (lf 8191102043237306908684) (lf 974931) (lf 974931)) (node (lf 116553870016523) (lf 122058139484230) (lf 116553870016523) (lf 116553870016523)))) (node (node (node (lf 1335435) (lf 13691314252) (lf 1335435) (lf 1335435)) (node (lf 11068262641749675245580) (lf 109958276907066) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 47834326425623) (lf 1103512765085892696) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 82468069965846) (lf 3227907) (lf 3227907))) (node (node (lf 1302667) (lf 7822284264148849655836) (lf 1302667) (lf 1302667)) (node (lf 1466515) (lf 8486457149184428113996) (lf 1466515) (lf 1466515)) (node (lf 53332689952801) (lf 765702099425329160) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440955) (lf 909820588183601184) (lf 3440955) (lf 3440955))) (node (node (lf 5972959253) (lf 13422362664) (lf 5972959253) (lf 5972959253)) (node (lf 55531042021381) (lf 125352782151780) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500754985) (lf 1044949469739221000) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424633) (lf 828759099599880230) (lf 3424633) (lf 3424633))) (node (node (lf 11476967587) (lf 116559775957036) (lf 11476967587) (lf 11476967587)) (node (lf 129756131049612) (lf 134701985955872) (lf 129756131049612) (lf 129756131049612)) (node (lf 1859795) (lf 855760899712466956) (lf 1859795) (lf 1859795)) (node (lf 94567060389932) (lf 118753161953348) (lf 94567060389932) (lf 94567060389932)))) (node (node (node (lf 11074183301) (lf 704523) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 1117018059967332410) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120901719) (lf 936825693675814920) (lf 8120901719) (lf 8120901719)) (node (lf 3326221) (lf 8781415873493153955862) (lf 3326221) (lf 3326221))) (node (node (lf 3288473609) (lf 116558702215196) (lf 3288473609) (lf 3288473609)) (node (lf 1107986675349635222) (lf 1117004865827848268) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6778806339) (lf 972868784883023880) (lf 6778806339) (lf 6778806339)) (node (lf 3293511) (lf 118753161936928) (lf 3293511) (lf 3293511))) (node (node (lf 18143888187405) (lf 136347495612456) (lf 18143888187405) (lf 18143888187405)) (node (lf 40136939708425) (lf 16441933832) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076801067) (lf 666609715228344332) (lf 61030076801067) (lf 61030076801067)) (node (lf 3408255) (lf 7969786166841337839658) (lf 3408255) (lf 3408255))) (node (node (lf 55528894275589) (lf 1116987273641803820) (lf 55528894275589) (lf 55528894275589)) (node (lf 16040714443) (lf 1071946879120293924) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 7674521155976508391444) (lf 8523800679) (lf 8523800679)) (lf 116553870114827))) (node (node (node (lf 221195) (lf 126452897923174) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 9150593972437638709312) (lf 7449468967) (lf 7449468967)) (node (lf 123159866671304) (lf 1044916484389896200) (lf 123159866671304) (lf 123159866671304)) (node (lf 3522845) (lf 999881586957123606) (lf 3522845) (lf 3522845))) (node (node (lf 12013707411) (lf 94561490010152) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 14227947604) (lf 69823350956091) (lf 69823350956091)) (node (lf 107598678076771388835266596) (lf 999895880608120840) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490135) (lf 6494019616045590200356) (lf 3490135) (lf 3490135))) (node (node (lf 4228128799) (lf 136347898544168) (lf 4228128799) (lf 4228128799)) (node (lf 57730333745161) (lf 134706147213320) (lf 57730333745161) (lf 57730333745161)) (node (lf 130307430383788) (lf 693631313126834188) (lf 130307430383788) (lf 130307430383788)) (node (lf 954848888546885643) (lf 1044936280431722544) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 15503581351) (lf 1035940071326974004) (lf 15503581351) (lf 15503581351)) (node (lf 1008921229322190992) (lf 134701986136112) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445854497302812360920) (lf 1044916484389994516) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 116557292929082)))) (node (node (node (node (lf 286739) (lf 1116998268757737479) (lf 286739) (lf 286739)) (node (lf 783720904639398026) (lf 125352782102580) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 102762974726248130400632852) (lf 134705073340484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438225983) (lf 999880487445495828) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7526974222789667537028) (lf 7822194192156302082076) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 1117002666804428872) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825498701911) (lf 909811792090447880) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211569) (lf 792723697592205344) (lf 3211569) (lf 3211569))) (node (node (lf 5838659603) (lf 116553870164008) (lf 5838659603) (lf 5838659603)) (node (lf 1597507) (lf 125359358771296) (lf 1597507) (lf 1597507)) (node (lf 135805324288167) (lf 127550328700936) (lf 135805324288167) (lf 135805324288167)) (node (lf 3441003) (lf 1071957877390688292) (lf 3441003) (lf 3441003))) (node (node (lf 53328528777233) (lf 105564659515436) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535388921869) (lf 134700240994326) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007667) (lf 7969759128750899150860) (lf 1007667) (lf 1007667)) (node (lf 1105960) (lf 972891881070067792) (lf 1105960) (lf 1105960)))) (node (node (node (lf 7158066364012550996100) (lf 112159246762060) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786243596) (lf 1117004865827602490) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 103367511405016791359471638) (lf 666609712007053320) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3449251) (lf 6125057705276382412822) (lf 3449251) (lf 3449251))) (node (node (lf 1433735) (lf 7822338307344378200092) (lf 1433735) (lf 1433735)) (node (lf 1387172460461588500) (lf 954875279644983372) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12986944728738332016672) (lf 90164517175304) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375425) (lf 1044931877552914464) (lf 3375425) (lf 3375425))) (node (node (lf 1261056275651919880) (lf 13690830888) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 47833655337027) (lf 136354877866086) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731139051561) (lf 1044957166320730120) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539321) (lf 101166210400294) (lf 3539321) (lf 3539321))) (node (node (lf 12013854883) (lf 94565114232876) (lf 12013854883) (lf 12013854883)) (node (lf 5436465223) (lf 134704670638112) (lf 5436465223) (lf 5436465223)) (node (lf 2007157) (lf 972854491232124940) (lf 2007157) (lf 2007157)) (node (lf 11543830572) (lf 1044953867785797700) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 188423) (lf 1026943869403299936) (lf 188423) (lf 188423)) (node (lf 8707709976289488486540) (lf 16643981370) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426865737) (lf 675621309442588680) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 855785094336987158) (lf 3260687) (lf 3260687))) (node (node (lf 5436219409) (lf 1008892085552283676) (lf 5436219409) (lf 5436219409)) (node (lf 16644571321) (lf 1008922871206690900) (lf 16644571321) (lf 16644571321)) (node (lf 15369789603) (lf 792726996127137800) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 118753161953312) (lf 3244363) (lf 3244363))) (node (node (lf 86322065875085) (lf 1117015860944044072) (lf 86322065875085) (lf 86322065875085)) (node (lf 57730333745223) (lf 134701985955848) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288167125515646877738) (lf 7969660049559096819724) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 85771235426332) (lf 972878685991010346) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 94569074278532) (lf 1116987274044571692) (lf 94569074278532) (lf 94569074278532)) (node (lf 53331750395921) (lf 134701315047462) (lf 53331750395921) (lf 53331750395921)) (node (lf 2040055) (lf 6051225691885624573972) (lf 2040055) (lf 2040055)) (lf 126452897726516))) (node (node (node (lf 1269899) (lf 16644104312) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 126456722931776) (lf 12819243183) (lf 12819243183)) (node (lf 1117015867454554312) (lf 747680004065902600) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195173) (lf 999881586957139990) (lf 3195173) (lf 3195173))) (node (node (lf 14161207443) (lf 954857684640038952) (lf 14161207443) (lf 14161207443)) (node (lf 105565935485086) (lf 14228111444) (lf 105565935485086) (lf 105565935485086)) (node (lf 1099008067021611234) (lf 12348604424) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3408225) (lf 828759099465662500) (lf 3408225) (lf 3408225))) (node (node (lf 4228112407) (lf 954857684640104492) (lf 4228112407) (lf 4228112407)) (node (lf 127557846040777) (lf 1103478675124649996) (lf 127557846040777) (lf 127557846040777)) (node (lf 69826438324271) (lf 101164465258508) (lf 69826438324271) (lf 69826438324271)) (node (lf 1026906486007955484) (lf 8781695110963702595632) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 57727112241189) (lf 116554004594740) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839167571) (lf 1103512762401538096) (lf 5839167571) (lf 5839167571)) (node (lf 9445854496202495295672) (lf 828752501322055700) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 125353654517818)))) (node (node (node (node (lf 1138821) (lf 954873077803057163) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 8456585268) (lf 1417261) (lf 1417261)) (node (lf 119311307530389) (lf 134704670638150) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544365527102) (lf 1044916484390305812) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 647185) (lf 954848888547082268) (lf 647185) (lf 647185)) (node (lf 97318457409680) (lf 125357748158536) (lf 97318457409680) (lf 97318457409680)) (node (lf 69825364418591) (lf 12348293128) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375413) (lf 1044925280483049504) (lf 3375413) (lf 3375413))) (node (node (lf 86871553228934) (lf 475176) (lf 86871553228934) (lf 86871553228934)) (node (lf 124258908455107) (lf 15033253984) (lf 124258908455107) (lf 124258908455107)) (node (lf 1108013067185963174) (lf 122052099489800) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3309935) (lf 1071946878650187812) (lf 3309935) (lf 3309935))) (node (node (lf 6510092321) (lf 7822338316140471222316) (lf 6510092321) (lf 6510092321)) (node (lf 59928820162573) (lf 134702523662358) (lf 59928820162573) (lf 59928820162573)) (node (lf 111830139851395718072385586) (lf 7453277316283856453644) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 136348770959400) (lf 1044953873154637912) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 4630585349) (lf 1117009265149542484) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 14227767354) (lf 130303739125925) (lf 130303739125925)) (node (lf 48934106603593) (lf 738667307118723080) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211529) (lf 8560027923010472411158) (lf 3211529) (lf 3211529))) (node (node (lf 1695919) (lf 918820093004709916) (lf 1695919) (lf 1695919)) (node (lf 12819308695) (lf 1008918473831350348) (lf 12819308695) (lf 12819308695)) (node (lf 141302345490641) (lf 1071946878649925640) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522881) (lf 114361557975072) (lf 3522881) (lf 3522881))) (node (node (lf 10404224882845061103626) (lf 1026937269984591912) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 98530627489893313900199942) (lf 1032298) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 5682263784414951669772) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391869) (lf 909818389160575014) (lf 3391869) (lf 3391869))) (node (node (lf 8338730055520019054755) (lf 123156845821996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731147) (lf 134702523777060) (lf 7449731147) (lf 7449731147)) (node (lf 958517) (lf 8781695091172493295628) (lf 958517) (lf 958517)) (node (lf 9060171828) (lf 972891874627551302) (lf 9060171828) (lf 9060171828)))) (node (node (node (lf 1368199) (lf 15301640203) (lf 1368199) (lf 1368199)) (node (lf 3288719403) (lf 7822338327135587500096) (lf 3288719403) (lf 3288719403)) (node (lf 6510288969) (lf 747678904554258440) (lf 6510288969) (lf 6510288969)) (node (lf 3408153) (lf 972878684648833046) (lf 3408153) (lf 3408153))) (node (node (lf 114361021636748) (lf 9150611967044938924060) (lf 114361021636748) (lf 114361021636748)) (node (lf 11585104751532957909018) (lf 1117009263874195540) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876069) (lf 972870983906312200) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 1044953867785797664) (lf 3244369) (lf 3244369))) (node (node (lf 86321998758028) (lf 1117018059967332392) (lf 86321998758028) (lf 86321998758028)) (node (lf 57729796874309) (lf 7852310536) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742797) (lf 6124994649384040972300) (lf 7315742797) (lf 7315742797)) (node (lf 85771235524636) (lf 7969903260431649685546) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 125355869642884) (lf 8456192052) (lf 125355869642884) (lf 125355869642884)) (node (lf 123709085573325) (lf 1103503965637296166) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264583272) (lf 747678904554356756) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1138740))) (node (node (node (lf 42334217805837) (lf 1032203) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 12885934144) (lf 16040452267) (lf 16040452267)) (node (lf 14899888330) (lf 82468069883912) (lf 14899888330) (lf 14899888330)) (node (lf 3260711) (lf 8560289131788860375062) (lf 3260711) (lf 3260711))) (node (node (lf 29139004465171) (lf 1116987273641295912) (lf 29139004465171) (lf 29139004465171)) (node (lf 175926223028256) (lf 123153758814294) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099008067021611172) (lf 122058139484168) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3539297) (lf 7453277329477995986980) (lf 3539297) (lf 3539297))) (node (node (lf 12819095707) (lf 11543150636) (lf 12819095707) (lf 12819095707)) (node (lf 127557846040777) (lf 1103509461450686476) (lf 127557846040777) (lf 127557846040777)) (node (lf 16040902862) (lf 1044912086343483404) (lf 16040902862) (lf 16040902862)) (node (lf 10470121500) (lf 114361557975108) (lf 10470121500) (lf 10470121500))) (node (node (lf 26940786647049) (lf 14227767348) (lf 26940786647049) (lf 26940786647049)) (node (lf 1745107) (lf 134704134553680) (lf 1745107) (lf 1745107)) (node (lf 1007725) (lf 7969759133148945661972) (lf 1007725) (lf 1007725)) (lf 1105978)))) (node (node (node (node (lf 1204359) (lf 1026930672914726923) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 954868679756480570) (lf 26941055082509) (lf 26941055082509)) (node (lf 134154915848340) (lf 1103509466014089296) (lf 134154915848340) (lf 134154915848340)) (node (lf 141303889002688) (lf 693636810550755350) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1187975) (lf 954848888547131420) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 136352864600136) (lf 3959857203) (lf 3959857203)) (node (lf 15101321375) (lf 118753161641992) (lf 15101321375) (lf 15101321375)) (node (lf 3506485) (lf 972868784883023904) (lf 3506485) (lf 3506485))) (node (node (lf 2214780937) (lf 12885426216) (lf 2214780937) (lf 2214780937)) (node (lf 46734412161093) (lf 1117015861346893920) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 972888576092618760) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539315) (lf 8781650068370359042084) (lf 3539315) (lf 3539315))) (node (node (lf 2885984291) (lf 9150503889449974857772) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323533) (lf 1103500666028621846) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007219) (lf 101164465553420) (lf 2007219) (lf 2007219)) (node (lf 94561892663307) (lf 104458302816318) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 2483200005) (lf 125353386082390) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577765) (lf 8456421434) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526963769431) (lf 101164465094664) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 747680006079299606) (lf 3178765) (lf 3178765))) (node (node (lf 2214731789) (lf 8265096193911231774748) (lf 2214731789) (lf 2214731789)) (node (lf 12819161239) (lf 9150611993433217990732) (lf 12819161239) (lf 12819161239)) (node (lf 140752589619408) (lf 855775192826560520) (lf 140752589619408) (lf 140752589619408)) (node (lf 3342661) (lf 130854232637472) (lf 3342661) (lf 3342661))) (node (node (lf 1286173) (lf 116556688949288) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 134701181263908) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 6272559594774731063308) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506557) (lf 1071947978161831974) (lf 3506557) (lf 3506557))) (node (node (lf 29140078370853) (lf 9150611975841031946284) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027448523) (lf 1103492970386636836) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 6493929535256949604372) (lf 2023543) (lf 2023543)) (node (lf 105562444922932) (lf 1044957166320730182) (lf 105562444922932) (lf 105562444922932)))) (node (node (node (lf 4899282953) (lf 125353654730852) (lf 4899282953) (lf 4899282953)) (node (lf 3154468903) (lf 954868682575216704) (lf 3154468903) (lf 3154468903)) (node (lf 136904298930389) (lf 81368558239752) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195163) (lf 8560145016600784257046) (lf 3195163) (lf 3195163))) (node (node (lf 3422740499) (lf 85770363551772) (lf 3422740499) (lf 3422740499)) (node (lf 12953559197) (lf 8486529211176512684116) (lf 12953559197) (lf 12953559197)) (node (lf 59930162274341) (lf 101166881308680) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473749) (lf 7010510435711887654948) (lf 3473749) (lf 3473749))) (node (node (lf 103364630315148) (lf 136347495776296) (lf 103364630315148) (lf 103364630315148)) (node (lf 57729259970569) (lf 134704133701640) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 675616914617319436) (lf 7315497005) (lf 7315497005)) (node (lf 900805696709787676) (lf 101166881488944) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 10847144907794660253702) (lf 1116998268757737524) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 123709085556881) (lf 1103509463463952426) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956185305) (lf 81368558338068) (lf 141303956185305) (lf 141303956185305)) (lf 105562444922938))) (node (node (node (lf 86321394720901) (lf 85765396955164) (lf 86321394720901) (lf 86321394720901)) (node (lf 1450033) (lf 112163608428616) (lf 1450033) (lf 1450033)) (node (lf 6510321749) (lf 999881586956746760) (lf 6510321749) (lf 6510321749)) (node (lf 3195179) (lf 6493992588950267789338) (lf 3195179) (lf 3195179))) (node (node (lf 46732801187861) (lf 112155286732840) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115557171377) (lf 15435874390) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273252903) (lf 104458302767112) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457381) (lf 855785095276511268) (lf 3457381) (lf 3457381))) (node (node (lf 14966841503) (lf 918828887084318764) (lf 14966841503) (lf 14966841503)) (node (lf 12175328513094859710474) (lf 134700106776596) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 131407076245678) (lf 7969732107153134878732) (lf 131407076245678) (lf 131407076245678)) (node (lf 9328607272) (lf 130854232637508) (lf 9328607272) (lf 9328607272))) (node (node (lf 10920940888539839889416) (lf 704564) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1728659) (lf 134702925643838) (lf 1728659) (lf 1728659)) (node (lf 1711434936395595868) (lf 101165002424340) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 136348770959418))))) (node (node (node (node (node (lf 548869) (lf 1035933476740448320) (lf 548869) (lf 548869)) (node (lf 58827831894059) (lf 1035953265466703924) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933972254741) (lf 134703730999364) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007229) (lf 81368558632980) (lf 2007229) (lf 2007229))) (node (node (lf 112711552835717) (lf 10469310492) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215841098488869093392) (lf 9150539933640156676168) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6241755165) (lf 101165404733448) (lf 6241755165) (lf 6241755165)) (node (lf 3457325) (lf 7969759136447480545306) (lf 3457325) (lf 3457325))) (node (node (lf 116558232961156) (lf 426024) (lf 116558232961156) (lf 116558232961156)) (node (lf 1153027620231151792) (lf 1032278) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 108203214782563847118798886) (lf 114354578554888) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457383) (lf 972878685588357156) (lf 3457383) (lf 3457383))) (node (node (lf 4362346525) (lf 1116987273641410604) (lf 4362346525) (lf 4362346525)) (node (lf 927853687049044106) (lf 134700107071508) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974899) (lf 8560036924712169029644) (lf 974899) (lf 974899)) (node (lf 9060401192) (lf 127555697705030) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 1335443) (lf 13690830859) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786292772) (lf 13422362682) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232641372183) (lf 1103509466953613406) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 972859988789952534) (lf 3318163) (lf 3318163))) (node (node (lf 1433739) (lf 105563585773596) (lf 1433739) (lf 1433739)) (node (lf 1387172460461703204) (lf 954875278302806092) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12986944728738600517712) (lf 792723697592205320) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473723) (lf 1071950177184858144) (lf 3473723) (lf 3473723))) (node (node (lf 5972860937) (lf 954875276826345512) (lf 5972860937) (lf 5972860937)) (node (lf 97926090784102505085681668) (lf 136354743648356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273269289) (lf 999917870841004040) (lf 57731273269289) (lf 57731273269289)) (node (lf 3449251) (lf 792724798580326438) (lf 3449251) (lf 3449251))) (node (node (lf 12013838499) (lf 9150539918246993887276) (lf 12013838499) (lf 12013838499)) (node (lf 129756332400780) (lf 16443179040) (lf 129756332400780) (lf 129756332400780)) (node (lf 1859763) (lf 7453340366678639755276) (lf 1859763) (lf 1859763)) (node (lf 94563771711499) (lf 127550328717380) (lf 94563771711499) (lf 94563771711499)))) (node (node (node (lf 90169886736517) (lf 1138774) (lf 90169886736517) (lf 90169886736517)) (node (lf 6936768500368374268044) (lf 15435874362) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53332287332425) (lf 972854491231649800) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162383) (lf 828759098526138390) (lf 3162383) (lf 3162383))) (node (node (lf 5435957257) (lf 9150539909450900865052) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974287171734) (lf 112158642618444) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 7181492323) (lf 999890383049900040) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 122052099473440) (lf 3342663) (lf 3342663))) (node (node (lf 10478164982626875818004) (lf 1026943867054456872) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 48933703852103) (lf 134701180551176) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 666609715362562060) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441023) (lf 8560081977201117233194) (lf 3441023) (lf 3441023))) (node (node (lf 88253503491431971867082756) (lf 94566456573996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040845519) (lf 1103512761596231716) (lf 16040845519) (lf 16040845519)) (node (lf 8523800663) (lf 7969669061156398088212) (lf 8523800663) (lf 8523800663)) (lf 9060401204))) (node (node (node (lf 352267) (lf 126453166358630) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 8486529200181396406336) (lf 7449600047) (lf 7449600047)) (node (lf 136354476007636) (lf 693636807732150280) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178785) (lf 1044917583901917206) (lf 3178785) (lf 3178785))) (node (node (lf 14161191059) (lf 94561892663336) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705567) (lf 1117009263874359380) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304034852) (lf 1044931877552914440) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342685) (lf 828755800930730020) (lf 3342685) (lf 3342685))) (node (node (lf 6375612447) (lf 94561892728876) (lf 6375612447) (lf 6375612447)) (node (lf 99135754527527676485877828) (lf 1103463281961631756) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1957999) (lf 7453178237092054122508) (lf 1957999) (lf 1957999)) (node (lf 954848892238331932) (lf 1071957878195994672) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 1035923583015338118) (lf 112157300195380) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1008921229322158224) (lf 1103496269726875696) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9445854497302812360888) (lf 1071938082556870676) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 116553870163979)))) (node (node (node (node (lf 548899) (lf 1116998270033264704) (lf 548899) (lf 548899)) (node (lf 95669055742090) (lf 15435874356) (lf 95669055742090) (lf 95669055742090)) (node (lf 102762974708232082422267924) (lf 134705744511044) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 14093884496544902529118) (lf 936830091722801172) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7527046280383705464964) (lf 8412490002516081475612) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 123158724870216) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825498701903) (lf 90162369658888) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244337) (lf 101166075904032) (lf 3244337) (lf 3244337))) (node (node (lf 5838725143) (lf 123151745237032) (lf 5838725143) (lf 5838725143)) (node (lf 4765294659) (lf 9150612004428334268512) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365787996386) (lf 111055641034760) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3457387) (lf 90164651655204) (lf 3457387) (lf 3457387))) (node (node (lf 53330676293661) (lf 9150449846254446313516) (lf 53330676293661) (lf 53330676293661)) (node (lf 42336231399437) (lf 1103472078725873686) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 8191120057635816423436) (lf 811091) (lf 811091)) (node (lf 327691) (lf 999913478834339920) (lf 327691) (lf 327691)))) (node (node (node (lf 1089541) (lf 116557292945492) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 112158642372666) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215052822) (lf 675616911396012040) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3514795) (lf 6493992586751244533782) (lf 3514795) (lf 3514795))) (node (node (lf 1695879) (lf 918820091662532636) (lf 1695879) (lf 1695879)) (node (lf 12819308723) (lf 112157300277324) (lf 12819308723) (lf 12819308723)) (node (lf 12986944727638820388896) (lf 90164651393032) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3408193) (lf 104465953177632) (lf 3408193) (lf 3408193))) (node (node (lf 1261056276323008520) (lf 1117004865827602472) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 47834058006599) (lf 15436071014) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500509225) (lf 1071978764487606280) (lf 66527500509225) (lf 66527500509225)) (node (lf 3187075) (lf 972878685722574886) (lf 3187075) (lf 3187075))) (node (node (lf 15235080355) (lf 11543429164) (lf 15235080355) (lf 15235080355)) (node (lf 7449747535) (lf 134705744511008) (lf 7449747535) (lf 7449747535)) (node (lf 991349) (lf 999876089399001100) (lf 991349) (lf 991349)) (node (lf 11543085067) (lf 1044957166320730180) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 319495) (lf 15033491552) (lf 319495) (lf 319495)) (node (lf 8707709974640019669132) (lf 1032250) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973385289) (lf 693635708220506120) (lf 5973385289) (lf 5973385289)) (node (lf 3293455) (lf 101165136642070) (lf 3293455) (lf 3293455))) (node (node (lf 11879456909) (lf 123155772080156) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 1026937269984608340) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 101166478606344) (lf 15504007363) (lf 15504007363)) (node (lf 3260747) (lf 122052099489824) (lf 3260747) (lf 3260747))) (node (node (lf 103914386186389) (lf 123153758814248) (lf 103914386186389) (lf 103914386186389)) (node (lf 48933166964745) (lf 16443179016) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176132714901618730) (lf 8191020978444014092300) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 774704906874748956) (lf 972870983906525226) (lf 774704906874748956) (lf 774704906874748956))) (node (node (lf 125355869642914) (lf 125351036928052) (lf 125355869642914) (lf 125355869642914)) (node (lf 12396576851988690042896) (lf 1103492970520854566) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023655) (lf 6125012668180596998164) (lf 2023655) (lf 2023655)) (lf 425991))) (node (node (node (lf 1400971) (lf 16643981323) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 12885770304) (lf 16040468655) (lf 16040468655)) (node (lf 14967005387) (lf 792716001010696200) (lf 14967005387) (lf 14967005387)) (node (lf 3162407) (lf 1044917583901933590) (lf 3162407) (lf 3162407))) (node (node (lf 14161240211) (lf 1008900880973791272) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 1026943867054456918) (lf 1581121) (lf 1581121)) (node (lf 9003074085041039229092) (lf 111063023042568) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440993) (lf 7010555471708161441828) (lf 3440993) (lf 3440993))) (node (node (lf 6375596055) (lf 94563771777068) (lf 6375596055) (lf 6375596055)) (node (lf 14497218761) (lf 134702523580428) (lf 14497218761) (lf 14497218761)) (node (lf 69826438291535) (lf 76970511826956) (lf 69826438291535) (lf 69826438291535)) (node (lf 1035913685531148316) (lf 936853188446388286) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 26940786663433) (lf 1008922871206674484) (lf 26940786663433) (lf 26940786663433)) (node (lf 5704933395) (lf 16443179076) (lf 5704933395) (lf 5704933395)) (node (lf 1040507) (lf 7969732111551181389844) (lf 1040507) (lf 1040507)) (lf 126452897726522)))) (node (node (node (node (lf 1204357) (lf 109960223178824) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 16643981364) (lf 26941055131685) (lf 26941055131685)) (node (lf 134154915848402) (lf 134705744511046) (lf 134154915848402) (lf 134154915848402)) (node (lf 17249018081) (lf 8191327227616722354196) (lf 17249018081) (lf 17249018081))) (node (node (lf 647215) (lf 1026906483658752028) (lf 647215) (lf 647215)) (node (lf 105564995960976) (lf 9150611991234194735176) (lf 105564995960976) (lf 105564995960976)) (node (lf 12913153249393488019486) (lf 4563664904) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3391797) (lf 792724797103849504) (lf 3391797) (lf 3391797))) (node (node (lf 2214780949) (lf 136347495383080) (lf 2214780949) (lf 2214780949)) (node (lf 55530236715075) (lf 1117015860944126048) (lf 55530236715075) (lf 55530236715075)) (node (lf 1108016365787996326) (lf 127550328717320) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3482023) (lf 1071946878650204196) (lf 3482023) (lf 3482023))) (node (node (lf 87046201075363972919820304) (lf 8412634126500250615852) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 51132458639373) (lf 134700241289238) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023669) (lf 7969786150348663422988) (lf 2023669) (lf 2023669)) (node (lf 9060728872) (lf 1071975470918910040) (lf 9060728872) (lf 9060728872)))) (node (node (node (lf 1409392645) (lf 116556688949255) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 1117009263874179130) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526426882133) (lf 747674506507681800) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227913) (lf 8781388851895389683734) (lf 3227913) (lf 3227913))) (node (node (lf 7600842271574581133446) (lf 112160655638556) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16577454265) (lf 123158993305676) (lf 16577454265) (lf 16577454265)) (node (lf 141302345441489) (lf 765703198936973320) (lf 141302345441489) (lf 141302345441489)) (node (lf 3547567) (lf 118759604551712) (lf 3547567) (lf 3547567))) (node (node (lf 10671595675) (lf 116555346772008) (lf 10671595675) (lf 10671595675)) (node (lf 98531217785703672605851654) (lf 136347898544234) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 666609712812425228) (lf 136904835899593) (lf 136904835899593)) (node (lf 3416479) (lf 936839987327451174) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 9150593961442522431532) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 1103486373316771876) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 675621310113693716) (lf 2040053) (lf 2040053)) (node (lf 3892740107) (lf 999913472794427462) (lf 3892740107) (lf 3892740107)))) (node (node (node (lf 4899020805) (lf 1117018061242564708) (lf 4899020805) (lf 4899020805)) (node (lf 3288719399) (lf 112163071557696) (lf 3288719399) (lf 3288719399)) (node (lf 8120967257) (lf 792714901499052040) (lf 8120967257) (lf 8120967257)) (node (lf 3424537) (lf 999900282413105174) (lf 3424537) (lf 3424537))) (node (node (lf 1204243) (lf 126454307012636) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957843482) (lf 8412724220483030745172) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 57731139264549) (lf 999892582073188360) (lf 57731139264549) (lf 57731139264549)) (node (lf 3342673) (lf 1044957166320730144) (lf 3342673) (lf 3342673))) (node (node (lf 103364630364308) (lf 125352782102568) (lf 103364630364308) (lf 103364630364308)) (node (lf 44535120437257) (lf 16442245128) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 6272568601973985820684) (lf 7315742765) (lf 7315742765)) (node (lf 85765799510027) (lf 8781695107665167712298) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 56627600613411) (lf 918839882200645684) (lf 56627600613411) (lf 56627600613411)) (node (lf 123709085573321) (lf 1103509463195516966) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264583256) (lf 792714901499150356) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 136348502523956))) (node (node (node (lf 80999653353768227677749252) (lf 1138814) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 1116998269160849472) (lf 12819226791) (lf 12819226791)) (node (lf 14899888282) (lf 909809593067159560) (lf 14899888282) (lf 14899888282)) (node (lf 3309863) (lf 738675003700281370) (lf 3309863) (lf 3309863))) (node (node (lf 3557007381) (lf 94566456066088) (lf 3557007381) (lf 3557007381)) (node (lf 175926222913568) (lf 15301640278) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 127555697704968) (lf 1892455) (lf 1892455)) (node (lf 3375461) (lf 7969786163542802956324) (lf 3375461) (lf 3375461))) (node (node (lf 14966579355) (lf 1116987273641361452) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 1044912087619141644) (lf 1663051) (lf 1663051)) (node (lf 16040902830) (lf 6125057699778824273932) (lf 16040902830) (lf 16040902830)) (node (lf 1116978478555529244) (lf 118759604551748) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 57727649128485) (lf 1117009263874179124) (lf 57727649128485) (lf 57727649128485)) (node (lf 14295916739) (lf 134704671424600) (lf 14295916739) (lf 14295916739)) (node (lf 1007709) (lf 828759098391920660) (lf 1007709) (lf 1007709)) (lf 475147)))) (node (node (node (node (lf 1335431) (lf 13422878792) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 12885426234) (lf 59926672416805) (lf 59926672416805)) (node (lf 52232775721031) (lf 1103512764549021776) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 738672804677025814) (lf 3162371) (lf 3162371))) (node (node (lf 1302673) (lf 85769020981276) (lf 1302673) (lf 1302673)) (node (lf 3557187603) (lf 13422805064) (lf 3557187603) (lf 3557187603)) (node (lf 123160269275294) (lf 122052099178504) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522869) (lf 999890383049900064) (lf 3522869) (lf 3522869))) (node (node (lf 5972959255) (lf 918844280247222312) (lf 5972959255) (lf 5972959255)) (node (lf 55530505183301) (lf 126459138850916) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 999910174259494920) (lf 57731273498697) (lf 57731273498697)) (node (lf 3252619) (lf 8781695104366632828964) (lf 3252619) (lf 3252619))) (node (node (lf 3422855203) (lf 918828890439909420) (lf 3422855203) (lf 3422855203)) (node (lf 129756332400842) (lf 1103509462121775126) (lf 129756332400842) (lf 129756332400842)) (node (lf 2023651) (lf 101164465569804) (lf 2023651) (lf 2023651)) (node (lf 94567328596012) (lf 1044939574134472766) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 4630814725) (lf 125351037157387) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511117) (lf 15033172026) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510288983) (lf 76970377445384) (lf 6510288983) (lf 6510288983)) (node (lf 3195149) (lf 747680006213517334) (lf 3195149) (lf 3195149))) (node (node (lf 3288473613) (lf 8412670146501176623132) (lf 3288473613) (lf 3288473613)) (node (lf 855785096216887446) (lf 1026932873683042380) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1859683) (lf 91264028819464) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 1044939574134423584) (lf 3162439) (lf 3162439))) (node (node (lf 18143888236565) (lf 123151745466408) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120453701) (lf 134699569741832) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080093896) (lf 6493920523659648335884) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539325) (lf 8781559997477323096102) (lf 3539325) (lf 3539325))) (node (node (lf 55528357437477) (lf 1026915281496997932) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966989007) (lf 1103500666968145956) (lf 14966989007) (lf 14966989007)) (node (lf 8523817079) (lf 828744804740546580) (lf 8523817079) (lf 8523817079)) (node (lf 109960223064116) (lf 8781695125257353756746) (lf 109960223064116) (lf 109960223064116)))) (node (node (node (lf 79791760605864921497911300) (lf 15435874315) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243499) (lf 12885606464) (lf 4228243499) (lf 4228243499)) (node (lf 136903762026697) (lf 936830091722391560) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277083) (lf 82468070260758) (lf 3277083) (lf 3277083))) (node (node (lf 5570224147) (lf 136349911810076) (lf 5570224147) (lf 5570224147)) (node (lf 12684992669) (lf 125358553464916) (lf 12684992669) (lf 12684992669)) (node (lf 107598678076773038304280644) (lf 96761587040264) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490133) (lf 7969741127546529169444) (lf 3490133) (lf 3490133))) (node (node (lf 1302559) (lf 8456585256) (lf 1302559) (lf 1302559)) (node (lf 57730333810761) (lf 134704670638088) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676941) (lf 7969669056758351577100) (lf 15906676941) (lf 15906676941)) (node (lf 918820090991050763) (lf 936849889374634032) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 10847144907794593103878) (lf 13422362676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123709085524113) (lf 134702523875376) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956185273) (lf 936830091722489876) (lf 141303956185273) (lf 141303956185273)) (lf 109960223064122))) (node (node (node (lf 95118293082253) (lf 918820090991149084) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416622121) (lf 9150503904843137646664) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510321741) (lf 1044917583901540360) (lf 6510321741) (lf 6510321741)) (node (lf 3244331) (lf 765696603612069914) (lf 3244331) (lf 3244331))) (node (node (lf 117108525670547) (lf 116553870114856) (lf 117108525670547) (lf 117108525670547)) (node (lf 141300197695665) (lf 126452293746774) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808365639) (lf 972881979022753800) (lf 61029808365639) (lf 61029808365639)) (node (lf 3506533) (lf 101166076166180) (lf 3506533) (lf 3506533))) (node (node (lf 35736342749213) (lf 954857684640153644) (lf 35736342749213) (lf 35736342749213)) (node (lf 12175328513094792527882) (lf 1103472078591655956) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407076245678) (lf 8560027917512914272268) (lf 131407076245678) (lf 131407076245678)) (node (lf 105562176487464) (lf 111063023042630) (lf 105562176487464) (lf 105562176487464))) (node (node (lf 10920940892388331913224) (lf 136347495612468) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1744981) (lf 134702925660222) (lf 1744981) (lf 1744981)) (node (lf 2105589) (lf 101165002440724) (lf 2105589) (lf 2105589)) (lf 9060728890))))) (node (node (node (node (node (lf 286731) (lf 12886007872) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 15301640244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132995510293) (lf 134704133701700) (lf 51132995510293) (lf 51132995510293)) (node (lf 1941693) (lf 936830091722784788) (lf 1941693) (lf 1941693))) (node (node (lf 112711552966797) (lf 774704901304713244) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215908654132681342992) (lf 1008916274136924232) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12839366271999003951132) (lf 84666958954504) (lf 12839366271999003951132) (lf 12839366271999003951132)) (node (lf 3522861) (lf 8781415875692177211418) (lf 3522861) (lf 3522861))) (node (node (lf 116558702747780) (lf 136347495333928) (lf 116558702747780) (lf 116558702747780)) (node (lf 1153027620231119024) (lf 136347898544214) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108608643239) (lf 118753161936904) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359083) (lf 999900283352629284) (lf 3359083) (lf 3359083))) (node (node (lf 6509830173) (lf 7822284272944942678060) (lf 6509830173) (lf 6509830173)) (node (lf 1679437) (lf 1103500665894404116) (lf 1679437) (lf 1679437)) (node (lf 1007715) (lf 765688907164893196) (lf 1007715) (lf 1007715)) (node (lf 123154362794024) (lf 130854232637510) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 1597587) (lf 1117004866834595916) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786292748) (lf 112157300195386) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 103367511432038939215151174) (lf 1071984262515638376) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326211) (lf 999881586956828694) (lf 3326211) (lf 3326211))) (node (node (lf 1695883) (lf 864776898818342940) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703188) (lf 116561923440716) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12986944728738600517664) (lf 101166075904008) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522875) (lf 96761721258016) (lf 3522875) (lf 3522875))) (node (node (lf 5972959241) (lf 1008918473160097832) (lf 5972959241) (lf 5972959241)) (node (lf 97926681079912863791333380) (lf 15301853284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 1044953867785797640) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473785) (lf 7969786164642314584102) (lf 3473785) (lf 3473785))) (node (node (lf 15235063971) (lf 1008900880974135340) (lf 15235063971) (lf 15235063971)) (node (lf 1695823) (lf 12349038624) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 76970512121868) (lf 1728691) (lf 1728691)) (node (lf 1026915282100977708) (lf 972891874627551300) (lf 1026915282100977708) (lf 1026915282100977708)))) (node (node (node (lf 1105927) (lf 136348502523990) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486564) (lf 868410) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769429) (lf 999876089398525960) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 792716002353086486) (lf 3211535) (lf 3211535))) (node (node (lf 3288604689) (lf 954848891365916700) (lf 3288604689) (lf 3288604689)) (node (lf 1107989973884518550) (lf 136353133035596) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15504023779) (lf 1044926379994693640) (lf 15504023779) (lf 15504023779)) (node (lf 3408201) (lf 127550328700960) (lf 3408201) (lf 3408201))) (node (node (lf 10478164980977407000588) (lf 1035951066443415592) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729796874311) (lf 134701314785288) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261609034) (lf 7453151215494289850380) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506559) (lf 101166478819370) (lf 3506559) (lf 3506559))) (node (node (lf 125905692565667) (lf 136350985551916) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712209) (lf 1103478676869480486) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 8191029990041315360788) (lf 7986798679) (lf 7986798679)) (lf 5771788299))) (node (node (node (lf 614411) (lf 868363) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 125357211287616) (lf 11879702699) (lf 11879702699)) (node (lf 136354006204616) (lf 82465519747080) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211553) (lf 936831191234428950) (lf 3211553) (lf 3211553))) (node (node (lf 10403111059) (lf 864785690750451752) (lf 10403111059) (lf 10403111059)) (node (lf 12953575599) (lf 116556689129556) (lf 12953575599) (lf 12953575599)) (node (lf 128108474425509) (lf 104465953177608) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277151) (lf 7969759141945038684196) (lf 3277151) (lf 3277151))) (node (node (lf 2080595991) (lf 864785690750517292) (lf 2080595991) (lf 2080595991)) (node (lf 99135754527527676485861384) (lf 1103464381473275916) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826438324327) (lf 738667307118886924) (lf 69826438324327) (lf 69826438324327)) (node (lf 85771235803164) (lf 972874282441424944) (lf 85771235803164) (lf 85771235803164))) (node (node (lf 26940786663461) (lf 13690830900) (lf 26940786663461) (lf 26940786663461)) (node (lf 1008921229187940496) (lf 1103500667773452336) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9445854497302812229816) (lf 6125057704176870785044) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 5771837447)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562176995392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569476931722) (lf 868404) (lf 94569476931722) (lf 94569476931722)) (node (lf 102762974726246480931749908) (lf 134706147213380) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544902529086) (lf 972858889278636052) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7527046286980976582794) (lf 9150359765465805717532) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 864788446912544912) (lf 9150593976835685220424) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825498701855) (lf 91262015504392) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260721) (lf 90164651393056) (lf 3260721) (lf 3260721))) (node (node (lf 10256777031044682629126) (lf 125351036928040) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5033746499) (lf 126458870415456) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394278) (lf 114354578571272) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539307) (lf 972867685371641892) (lf 3539307) (lf 3539307))) (node (node (lf 4362346513) (lf 900814490588217388) (lf 4362346513) (lf 4362346513)) (node (lf 51132727140421) (lf 1103473178237517846) (lf 51132727140421) (lf 51132727140421)) (node (lf 811059) (lf 8560054939110678544396) (lf 811059) (lf 811059)) (node (lf 1138728) (lf 1044949475108126800) (lf 1138728) (lf 1138728)))) (node (node (node (lf 872488965) (lf 14227767307) (lf 872488965) (lf 872488965)) (node (lf 130304007577771) (lf 1035944469373550650) (lf 130304007577771) (lf 130304007577771)) (node (lf 1777753) (lf 693631310173929480) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 828752501456273430) (lf 3383707) (lf 3383707))) (node (node (lf 1433759) (lf 8265060165114212745244) (lf 1433759) (lf 1433759)) (node (lf 12416606375) (lf 13690912844) (lf 12416606375) (lf 12416606375)) (node (lf 123710025179345) (lf 972867685371379720) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440961) (lf 12348588064) (lf 3440961) (lf 3440961))) (node (node (lf 1269787) (lf 112158642372648) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 1117019159881777254) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835916005) (lf 1071984262045827080) (lf 136904835916005) (lf 136904835916005)) (node (lf 3219847) (lf 1044936279760633894) (lf 3219847) (lf 3219847))) (node (node (lf 12013887651) (lf 1116987273641639980) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 1103473179177041956) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 1071933684510670860) (lf 958565) (lf 958565)) (node (lf 1116987274916986924) (lf 1071984262045827140) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 581639) (lf 15033171979) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 136347898544186) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8120901717) (lf 81366008102920) (lf 8120901717) (lf 8120901717)) (node (lf 3326223) (lf 101165136658454) (lf 3326223) (lf 3326223))) (node (node (lf 14026940557) (lf 9150593952646429409308) (lf 14026940557) (lf 14026940557)) (node (lf 32439015923739) (lf 116555346788436) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007331) (lf 93463052107784) (lf 15504007331) (lf 15504007331)) (node (lf 3293515) (lf 127550328717344) (lf 3293515) (lf 3293515))) (node (node (lf 103914386186381) (lf 1035953265466703912) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259986953) (lf 134702925594632) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 8559955859918876213260) (lf 1941613) (lf 1941613)) (node (lf 774704900767711243) (lf 972870983906541610) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 125355399856260) (lf 475188) (lf 125355399856260) (lf 125355399856260)) (node (lf 12396644407632502259728) (lf 1103496269055787046) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 693635711173345300) (lf 2039929) (lf 2039929)) (lf 1105972))) (node (node (node (lf 1663115) (lf 16644137080) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 105561572851776) (lf 11745452199) (lf 11745452199)) (node (lf 14967005339) (lf 101165136265224) (lf 14967005339) (lf 14967005339)) (node (lf 3211559) (lf 8191327228716233981974) (lf 3211559) (lf 3211559))) (node (node (lf 1220629) (lf 1026915279751708712) (lf 1220629) (lf 1220629)) (node (lf 35738356162593) (lf 15033172054) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099005867797004452) (lf 114361557975048) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490145) (lf 792723698934480932) (lf 3490145) (lf 3490145))) (node (node (lf 6375858207) (lf 1008900880973856812) (lf 6375858207) (lf 6375858207)) (node (lf 15570960585) (lf 1103486371706159116) (lf 15570960585) (lf 15570960585)) (node (lf 13503516619794991923246) (lf 909804095509102604) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 10469212167) (lf 972881985465417790) (lf 10469212167) (lf 10469212167))) (node (node (lf 57727649128487) (lf 1026937269984591924) (lf 57727649128487) (lf 57727649128487)) (node (lf 5839151171) (lf 16443179078) (lf 5839151171) (lf 5839151171)) (node (lf 1007723) (lf 828753600833699860) (lf 1007723) (lf 1007723)) (lf 126453166161978)))) (node (node (node (node (lf 1335429) (lf 1008916276754251848) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 1032244) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098997070630109332) (lf 134706147213382) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17249018049) (lf 8560262109091584475156) (lf 17249018049) (lf 17249018049))) (node (node (lf 81605370723245044590002182) (lf 10469408796) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995944592) (lf 126457259802696) (lf 105564995944592) (lf 105564995944592)) (node (lf 12913288357932668928030) (lf 4697882632) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3424565) (lf 101166210138144) (lf 3424565) (lf 3424565))) (node (node (lf 1543675913) (lf 1008911876090232872) (lf 1543675913) (lf 1543675913)) (node (lf 55530505150531) (lf 136354475212896) (lf 55530505150531) (lf 55530505150531)) (node (lf 1108016365720846502) (lf 130849266253832) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359091) (lf 8781587017975575740452) (lf 3359091) (lf 3359091))) (node (node (lf 1335331) (lf 918828889097732140) (lf 1335331) (lf 1335331)) (node (lf 130306155323595) (lf 134700241305622) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007267) (lf 8560081960708442816524) (lf 2007267) (lf 2007267)) (node (lf 9329164328) (lf 1044957171689521246) (lf 9329164328) (lf 9329164328)))) (node (node (node (lf 2483134469) (lf 116557293273172) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511141) (lf 123151745466426) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973401685) (lf 765688905285599240) (lf 5973401685) (lf 5973401685)) (node (lf 3293449) (lf 6494001593950499291158) (lf 3293449) (lf 3293449))) (node (node (lf 1187857) (lf 918820094346887196) (lf 1187857) (lf 1187857)) (node (lf 12416508055) (lf 1026932872340865100) (lf 12416508055) (lf 12416508055)) (node (lf 140752589668568) (lf 792724797103849480) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178821) (lf 122058139484192) (lf 3178821) (lf 3178821))) (node (node (lf 10537361555) (lf 14227767336) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821732469624815622) (lf 16644030584) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355080093924) (lf 6051198665889813790732) (lf 136355080093924) (lf 136355080093924)) (node (lf 3441021) (lf 972868784883286054) (lf 3441021) (lf 3441021))) (node (node (lf 55528088969251) (lf 1026915280154820652) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449731143) (lf 134701180813348) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 6051207677487115059220) (lf 2007269) (lf 2007269)) (node (lf 9328607284) (lf 1044949469739221062) (lf 9328607284) (lf 9328607284)))) (node (node (node (lf 2751602697) (lf 125353386295396) (lf 2751602697) (lf 2751602697)) (node (lf 4228259887) (lf 9150503900445091135552) (lf 4228259887) (lf 4228259887)) (node (lf 8120901705) (lf 101165002031112) (lf 8120901705) (lf 8120901705)) (node (lf 3490073) (lf 1044936278686892054) (lf 3490073) (lf 3490073))) (node (node (lf 1812111379) (lf 10469851164) (lf 1812111379) (lf 1812111379)) (node (lf 11585104749883086422042) (lf 123159530176596) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 59930430971973) (lf 1044928579017981960) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391829) (lf 6494001601647080685604) (lf 3391829) (lf 3391829))) (node (node (lf 103364630364300) (lf 15435874344) (lf 103364630364300) (lf 103364630364300)) (node (lf 57730333745221) (lf 8254963720) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693645) (lf 828744804203675660) (lf 7315693645) (lf 7315693645)) (node (lf 85771235573788) (lf 855785096081817648) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 10846892702916925472774) (lf 1026926274868150324) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 123709085556937) (lf 1103512761730449446) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988130267224) (lf 101165002129428) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 136348770959412))) (node (node (node (lf 81000833945388945089052676) (lf 136348502573176) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 7822338331533634011208) (lf 16040452263) (lf 16040452263)) (node (lf 14899822746) (lf 936831191234035720) (lf 14899822746) (lf 14899822746)) (node (lf 3408169) (lf 792718200034033690) (lf 3408169) (lf 3408169))) (node (node (lf 5704491029) (lf 105557411659816) (lf 5704491029) (lf 5704491029)) (node (lf 106115691389105) (lf 1117018059967332438) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616135) (lf 130854232637448) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391845) (lf 8560081973902582349860) (lf 3391845) (lf 3391845))) (node (node (lf 12819095703) (lf 94566456131628) (lf 12819095703) (lf 12819095703)) (node (lf 12175202411205714526218) (lf 1103512759985618956) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407076245678) (lf 6493992581253686394892) (lf 131407076245678) (lf 131407076245678)) (node (lf 94567060045864) (lf 122058139484228) (lf 94567060045864) (lf 94567060045864))) (node (node (lf 57727112224777) (lf 116556688949300) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916691) (lf 118759604838488) (lf 14295916691) (lf 14295916691)) (node (lf 958557) (lf 7969786154746709934100) (lf 958557) (lf 958557)) (lf 1138746)))) (node (node (node (node (lf 1597575) (lf 109960223506504) (lf 1597575) (lf 1597575)) (node (lf 59926672416781) (lf 1116998268757737530) (lf 59926672416781) (lf 59926672416781)) (node (lf 52232775720983) (lf 1103509466550960216) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 101165136347158) (lf 3187075) (lf 3187075))) (node (node (lf 1433745) (lf 10469457948) (lf 1433745) (lf 1433745)) (node (lf 3959840787) (lf 954875276960628812) (lf 3959840787) (lf 3959840787)) (node (lf 1843297) (lf 127550328406024) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 1044926379994693664) (lf 3359035) (lf 3359035))) (node (node (lf 5972877321) (lf 954873077803057192) (lf 5972877321) (lf 5972877321)) (node (lf 55531042054213) (lf 1035953267077333092) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498665) (lf 972891874627551240) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375481) (lf 765703200816054310) (lf 3375481) (lf 3375481))) (node (node (lf 2886000675) (lf 8412670155297269645356) (lf 2886000675) (lf 2886000675)) (node (lf 114362968260748) (lf 134701180551200) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023635) (lf 936849886958714892) (lf 2023635) (lf 2023635)) (node (lf 900814492534374444) (lf 1044939574134489150) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 10000375941) (lf 7114244107) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 1117015860944044090) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426882121) (lf 76970511663112) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244301) (lf 7969741119849947774998) (lf 3244301) (lf 3244301))) (node (node (lf 5435957261) (lf 8486457122796149047324) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974287270054) (lf 126457528238156) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6913040483) (lf 91264163037192) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 4698177568) (lf 3211591) (lf 3211591))) (node (node (lf 18143888236557) (lf 125351037157416) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933166964805) (lf 134700106678280) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080077512) (lf 828743704692031500) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359103) (lf 8781695105466144456742) (lf 3359103) (lf 3359103))) (node (node (lf 55528894308389) (lf 126455380754476) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040730831) (lf 1103503965503078436) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 675621312529612820) (lf 8121147495) (lf 8121147495)) (node (lf 112159246352436) (lf 8560262142076933308496) (lf 112159246352436) (lf 112159246352436)))) (node (node (node (lf 1138699) (lf 15436177510) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 8412724209487914467392) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930377) (lf 972858889278226440) (lf 136904298930377) (lf 136904298930377)) (node (lf 3440925) (lf 936831191234412566) (lf 3440925) (lf 3440925))) (node (node (lf 10134659219) (lf 10470015004) (lf 10134659219) (lf 10134659219)) (node (lf 105565801250972) (lf 9150611997831264501844) (lf 105565801250972) (lf 105565801250972)) (node (lf 107598678076773038304280612) (lf 96761721257992) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3539285) (lf 8560036937906308562980) (lf 3539285) (lf 3539285))) (node (node (lf 2214846491) (lf 16643981352) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852041) (lf 134705073340424) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676909) (lf 8781325796003048243212) (lf 15906676909) (lf 15906676909)) (node (lf 954848888546885639) (lf 972878686393663536) (lf 954848888546885639) (lf 954848888546885639))) (node (node (lf 11745419427) (lf 954875276826345524) (lf 11745419427) (lf 11745419427)) (node (lf 1008921229322191048) (lf 1103486374122078256) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956054201) (lf 972858889278324756) (lf 141303956054201) (lf 141303956054201)) (lf 112159246352442))) (node (node (node (lf 112710479126669) (lf 954848888546983964) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416605737) (lf 954873077937373256) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510321693) (lf 84664543035400) (lf 6510321693) (lf 6510321693)) (node (lf 3309867) (lf 765696603746287642) (lf 3309867) (lf 3309867))) (node (node (lf 117108525670533) (lf 5771788328) (lf 117108525670533) (lf 117108525670533)) (node (lf 869299194305118384) (lf 868438) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029808365607) (lf 1044939574134423560) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539301) (lf 101166076182564) (lf 3539301) (lf 3539301))) (node (node (lf 4362346527) (lf 1026915279751823404) (lf 4362346527) (lf 4362346527)) (node (lf 13893214411) (lf 1103473178103300116) (lf 13893214411) (lf 13893214411)) (node (lf 1007735) (lf 8781388846397831544844) (lf 1007735) (lf 1007735)) (node (lf 105562444922920) (lf 114361557975110) (lf 105562444922920) (lf 105562444922920))) (node (node (lf 1400875) (lf 1026943867054456884) (lf 1400875) (lf 1400875)) (node (lf 48933972369477) (lf 1103496270666399806) (lf 48933972369477) (lf 48933972369477)) (node (lf 2105581) (lf 936849887495585812) (lf 2105581) (lf 2105581)) (lf 900825487650652224))))))
set_option maxRecDepth 524288 in
private def p25308 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b72330c6f10cc11c1e38a870c8e0b1c5438246fb8e2a1bea313c7410c4d1aa63a08706890f1aa424346bb8d521aea374c6e90e251b9e38886e68cd31c4433446218e5e1882335c72f0cd517ee39e85fa8e671cec2fd471b8e6617ea38bc7390bf51b9639b85fa8b271c6c2c946278e2e164a243c6e5090d003e313800e8c47188c00746218c42003a30ec61d001d42d602690b4a0c716cc83146118bda1842815c5c920553ff60368ffc8bd716d42f54fed8b6a3fb2048c06901210236034808c89db16dc276438580de0e120f2c05303c908460368210841701b4105420f80da083a2f1c5b50bc5022e034808a811301a4044408f80d2023a089c051022513ae2db84ea89e716dc27944ef8b6e13ba278c5b709e1106e2dc841a882f16e420b44198b7210622f2c5b50bc917a62da85e88bcf16d42f3413980d604e2840c06d2101431e2ae8608a18b132418950c38452430634c86858e2a1a12826c257018e0bbc141467ba09a19ea81bc56107390c1e2f0846885ff0c1c30082fe8c83095405e9037042e190285fc24d019a0a5285ec06b02ea42e285dc1bf1fb53f760d081ce8c9701b47ee457d84e615f204bc64b012d42e606883bd016918a631480788da302d401081128c8b025c3688644a16f1af431843a98092019c31283a88c9b025c32686e90e26182c2b8437d861e0df285ac25b206d42ce0368267016942c602480970c8a1cb4318805d0006074a857c0cd215542b64ab89590ace2582855c05304d202d2854c0a101660a4a106c2670419429e050829487530ea4024830f06920cd231ac635012d42961e185788c9309cc2bc46358c9218d402e464f8c9e025a851c09d015e0a4a1bec54506f91c66322809683a7074c0ec46758e6a1c642c9464180ea190433a50a1816202bc2bc509f89ea15f2144c2ef0511427613582bea083003c04b90410c4119fe374867ea137037c84cc051022605dc15f509785ee0b2a84ac0df2121424e05983e4a12301440bc81128d731c7435c508f8346092a362c305059508b635486c4841b01a4116820c8c5318a404b508d808208c4845c1a30395191e3238096a0e701b4839508985ee0b1a82ec04320b9421e13582eaa0fb02bc83e420780ca081a834c5ad20d1421613f82f4a1070b8c178508184ce084283fc7430d431cd4350507d813a0a52838c0cd20e141ee2f082ca8dab1b5435486428c831ba43205079819a08e4147505780d2033411c9056a0ef1c8c357507585620c12839c1a904de0842838c239052541be2e9906d8bf61c8439a8732a0d71a6433cc7150cf118b631686dc87cf0f9c25350698b7a174a391c7250e45419e32680968dc71b8c37887468daf1cd436b50658b66045415346ab8b660a6c153469f8d561a7a308c5c509161842831c29b054941861df85788e7f1d0439f9022a0bf0efc05a505d8342072a819c09d014640ca82dc5b30536416a338c209012e410433d46518e3a19c231ac71d0c69043e02580970ca2043a82dc2a5035a0b4a81ac7410d3d18f6397863c850b40d41424fdf8b2617ec7ef8716a0b318bc308505780820222828c66f0e5e19ea824c04d20a119b60af813f012e01dc314c6450e5a18ea312c6c5012e18a4327461f8cda19d430f86250c621b0c82450558c92025a824d04900b9414e04b83350c921b0638e86c0a0a3067c0ec504f80ea0a0c31e904d8e5e1a2a825c06f077602d2328c6510e3a1922348c6250d2141260028334a08f06fc4b9465d8e22197281ed03d0cd94116396866c8cb71cbc32d50438496093c03682710346084235ec72d0d7941063978646a07f197438886cca07b1cb4318503b8c4a19d281cc7430e131cd438441d38cea025c312864c839b073400b81d2a06f067c0eb5035812e1a243968644a06700fc044503180a609d40d081e4a05f3f342e8502d803200a40e5462f8e7e18bc398c7310bf53f3e2de8fcea01f02c417544158b7210520d6d00f0d3d06ae0d581ad0b51400616d9000a05716d422e85330bc518b63168728a05316e4304502788fe061c253502580fe0e92811c5bd20254026804869ea0431c8434ac7350d2918ae391862b0d5e0bc2368c61f0da20f3280fc17b05d64076059849ca037172c2da86170592179a80cc1a500551aae31786aaa02f064c17950158dae1cd437550138bda184234bc69705e618ac35750118e7e403e3a08692a01b0a9c7f7c5fb1fde1a5a2eac5ad0ba9402e32f86d98e4a1b6232bc62d0cad40263a0871e8dc31d043705007a00616a2802c7250d2d400e012802709a1400603f81569fff165c7f04ffd84de082a376c55d07390f9e39187250dd90f7e1ef80a107cd3fee2db84149ff316c421983eb081117ae30a85ea9fef040401281ce9feb0b643044ff3814e02b40154ff18bf61be47f7c7250e6d06960d281a70b513fb62e485e89fd70ef41f24fe984da15ea7f3c4b30c113f962fd82f10e661cd43564fe385ba18227f0c2db0c113f7e3a087309fbb09cc1064fdb8b5a174c26f8fd98e421bde39a86f69faf17ec34287150e713f562cc85610c1103b607280ed02a93f4e1ea83dd01693f462d685bd0bda144c28b85190aca3f3e2e9860f1f9b1c7c7e5c7410e7d3f262d685c1088617527e3cfc715ae10d45774fc78876111c5684fc587ea0fdc0154fc38aaa25622e8c5ad0ba1) (q (ReplayFast.packedGroup 6 0x127422e91f1015202b424e801b0022327408a810518c147c600d8011022e046c0828de0a3df0bc48f6c6b30e9147ae0f38ce483a3004400e855d0ac2074289fc2dd227d47a634a82a6a3cf205c0c987fe9b87046c0908dc2a3cb13ec62951e38156026c14a51e180a63a7464e81f11da91e9e0dd81bf0f4d1f8e3f180f90f65477e0298de31ba607c462751dd83da07a477551db8abe13ca8eccceb23af07b47ad4f8d9f1a4756056809b07c9474e07c9136a2ef18148bb461f8c3e07628e8c1710225473e186833f0665473613181d8812b0cd404a81d89d3f3aac0f68e9ea397096c0ee51c98296041a8dfc04309e11f0603f83db07491aa635486928ec31f043a880f90ec11f0607b80f50f811b4602886d0a24f155c8df4ff58c323fd236dc45d0829138e18f86db081a16342c884e3232a0a9a36dc6db0dbe1bec34e9126a38f163c15451c5863e470e26084dca383160c2c29182a37f0c7429384dca37b181c2ff8304a37709e42ba51b98b7a17428dbc15702aa00fc04651ab898e46aa8dac5ff074a12d420a51b385ba1584043824a9ef73dec67b83431f0d3fbe2d98feea36317248d7c6170bc940f681e805ca35b120c07b9186a35714c427551a9837a13928a5d14b094d469e1eb84baa34b120487651a384f6089a8d0c7210d2a1aaa8cfc2a7233b1a7439585d4a33701a4036824b048a157c8b7519988b210528cbc4df232b1bec34c519385b645f28c8d00520c534de6e8813f1a6d3fbe7f79062a31f1c8434a9062a31b130426f518b840615228c4c0690042004c035810502b145ee037806b22f5461e1f584370815461623e86e4a307102c8c0c2a722ff1a7436f517d80d201ac0ab517b87e611e28bcc0130046072a8bbd0df049945d638386a4a2e71c5c37d84dca2e3092c0528099052945be0098023039d45b687d8548a2d717c4378515f8be2457a8b4c29b201918b6316840aa2cf029404c8292a21f443c3725165a2461022137c26f035207928b1c26922b945864998925063a247a110c5b30d2a1bc411082aaa2bf15541018731036340d416841af835e06c42d4515d834207928add12505ba022a8acc0bd018e30c28abc173027145562e1860e859f17c41678674866303640b3804b0c8e415408786210ca20cc40ee51538a4e2a5a8a8c5210a362a4a39fc73f0e3d453e7ec85d2a29b13042714d5b8a02356a35ac04302090dee31d86b506f5452e3778732a2931ab41795147899a45162e685a88cf7094c141867b040d450e11f8297819a0232148c297013e0a428a0d0050d5d44fe043815aa27b28544828529140d44ee1708302a27312fc26f513787d610c420551358916184425386ef0e8d44ce30b8608820f038409c4103820e00540815131a22e1052897c3f3082944b622d841aa2570f142bd5129819e0f8a893c2a90b1e138a892c0cf0119448e36e8732a2431544877511f8dae1bdc26e858d081144761f98418a2370b8c16a51018b7a440288cc7170e0e152a88bc5a309d5445635190050d55444e2448474a22310d420586dd0e521752887c6d9081544362de85d4a21709c417551098b6e431a883c0ff0831441626584c90055440e1f98472a20310bc2ea50ff81f6051a87ec43521d943ee3838716a1f317ec2bf85d4a1ef1cc414d903505ad43d683685d0a1e70a6c16b50f18346082a877c06700ca43aa876d06d0ba943ae260854aa1d3013436186c12076415400381d8a1cf00540e550e58086073a871c63d0d7d438619a90b700b9437e2db81cea1bb15841d150db8142027c2bc50d984d60a4a86bc0bf00720e4403c50d58526434e05983e0a1a300c402e50cf877a127211ec23d0c1140f681e81d8a19b034414a50cb8e1a43260128100a0b70bec304505984da0a4a827c30d06653ffe0bb871c9fef0a6c1684fcfa0c606b41684741872201da39ec5e10a7d090e12182410c110be617c82ca8e7709e42bd4739803a072a39bc05d207a42d2124c30d06690916124860704891cd613c82ea8e5f00940e8472d8aba3ffc27547258e661bbc252471b817a00dc10d871a8e3b037c08942c5867611a215ec2bd0b420b1238dc061209d190603086408c53018431441d3809a074a38cc5ed20b119b605d866c87530ebc1d4461f809e187a144c25705110df6033837c8e2b17b47e7471380863fda388c5f120b51c3602181ca80bb012402e454d8bde15322a5c5ef0a9515262f785488a8f17bc2a344e18b5e1382271c5af09c5075e02681d680f3018403c420980ca0822098c063026104ce0318132866f013c19b4335809e0cd203ac06100e90de603383788667013c1994339809e0ce20eec04d03b9076602681d883b701340ed437780ce0dda1bdc06706f501de0308076855316cc15442a78b660a9a155c5b3055510362d8840c882316c4208440f8b62103a205c5b108150a962d982a48ba716b42e9460d8bda1832168c5f105a10b5e2f882d685ab17c416a42d38be20b4a2ebc5ad0bad10262d884088c1f17b430746138bda184a272c5af09c913762d784dc89bf16bc26f47038e4a1c0a32ac7250ca91be639286f88de31cd438d46818e6a1a02311c71d0c451b2639687188c3b1cb430e46b58e5a1b22359c6b50d651a9e35a86a68d3b1ad434e46878d6a1a1a331c6b50cc5196635a86588ddf1bc437746dd8de2) (ReplayFast.packedGroup 6 0x1a5435587de81b70d1c905400b9bba343c00583531a01002e6ee8ceb1a2a17846898c9701920144639816100a632fc5ab8b53008e1ecc2138847109216f483487210e3e3f2c809860d04c20eb408790550016036c06e86510cea13fc0ee44279bba0144639845319d6370c6898c97019234542f0833b09621144085842705960144639816100a632fc5aa801b00220bb43c887d5020204ec16d81950c12199c901865b19be46f409881e705c21c443fc44279bba10bc6758c971a2a17842e085d10e421c7c34a8fcb0dc2109c0298cbf19d61994130825519f6425c66f466580a231cc332901320ca1f62332c45308a221c468987b3019218341d686648f67019c0318d0d08e23222332c05118e6058402386c90cca0144639816100360044080813b032a0b8c15387b29bbb370c0288ddd06aa0d0c7088e6702363b22708c051095e39ac707c11b1d99382e056809b072e0f826eecddd1b8538268ce86aa9c0f0f84702c55d0a7d37760288ddd0692479c72e4ddd9bba397c08d8ec09bbb12bc731811b1d89370e228884c98c31614153445388a631847da8e0c98c3114c62d8e1118ba12bc70783591c09317619d91d488a7114c19d8c5d23aa0d0c1a48e0698bb114c1a1834d069201447058c5d1b86377262ec4af1c11114e630833b18ba0dcc229846918bd31760288c4b189e047462f84af1f6a3172228c49f08a1176630482db020111461b984510bb1482e1a08d048efb480430445d986e617643be833b015a026c1f284691a3d4826260855109bd481e26384eca3d747ac66352058a7e14f426384f0a40702ac04d853f0abe0a4a0ebd03b03ad480608091fb85b60b2a3bec77d23f60d341a185d9067602b404d83e51f4d47ee1b984510bb20cec056809b07ca3eca28ac6950555144628a859d0a2147d68ea8f72a343393408d8eae9ee73dfc73cc3431ee502260a880889ac7358c73c81411ad9358e0a1813d1ac517668d0835506be176419d837308d23e8a213c5910b0a109a8f3c11b1d7d388e0288e23022e376a8ecc5bd0c1946861b991a108a3114421c8846a34317643be8d10a047158404383a48bb30d1419e8349067617646834f2b85c6408a74fc05300a2167c2d382c698ff1c84425c695054920e60df9062903346842eb47ff827e31323cfc79f1862050463f479f828604f4617477d86761766234837390960dcc2ec877d0bc21e7c055809b00a61f74795878b052a47623eec349067a33a23deced119d51e7e1b9877d0bc2176402980510036004440b80ef057a0414170845d0fba1ffc8f387bd0f031a5c355477d8bb20dcc029881910721df408d811723ea11743ff87bd0f021e7c15586950d5a0bd413d81f91d3d47d61b9884b078e0dbc23150e18dae1bac83cc47b094d36e6006800321c11df641c8819015217641b980ad00a21df424e8e268efb014c028801b0022479c090845d020a37246dc81f10ef920e640c85d901360dcc055805300a2006c008883918fa31ac63391e708ba04143be8c4b03de07ac3b08c6d18d20a3c11b907902b520e605480ad1072127464e48399032176404d83730156014c00d801123ce045422e810518c6314c3be81ef052a315240cc0a9109602b424e88388f3f06d40df81bb1032476c3cf51a98ab246a27dacfb506920d547024fb598b60cf462c481780a247d22ecc01b0022176408283731d52178405680a9093a01446de8cf28bb301441b98ea90bc2176402982c30532169c15e82e1109602b4054845d093a3ed440b88150fba207c30887430d420b4c09784749f6b3e0c1a48cf29da30d241aa8f709d53172c16491ae907320e47dd83611a2520e61a483471a55201e0e787878abe18221b9d01b1f6a201c3c3884b078e1e2c41c837323ce47ec7684839813602ac008801d1c7e07a40f68839039e14d48f382951d513ed63c391fb1a49201e3c3884b20363ed464d884d0326201a7dac05106923a6e734885182363b2a3e4c3eb08111e1e3c5901b10960f1c008801d08a61f241b988510a6a073c74d87868f931f2421e87c490a30f1c1b9853510a13a6e0df809b01560a540288e9b194a047c7164e9b80a207b463491fd195939560f381e919c138ae8ca82a4909747ec72a483980a238c4657811b1d211e1e008801d039e38fc41c8e2b087a1e1c3e481bf109538fe0298051198638fc08d8e9a9f1b014c0288f8d18d604946dc4f8d80a6047c08c8c529073014c02888389c57004400e81cf00a601443c287c5107606fc41ccca1023e38aa229cf8d1072114c40a4f8d887a110440b4e559f1a39540288e6f108247fc7b4c11b1da139567c688411caa47fc02881271c4d395672a82c9108210847da8f8d23fe1e2c0298f39015607b48668f68a3ff01446928c7b0842344a72acf8d23f63e447c180511caa47f62108840a3f702b4054849ca3f333c408e8c6e9f1b02b4054849d1f1947d66de91f518ae01448fbc11518dd47d60288c931b7b47d408d81211b7947d66eb91f1822e387a8f0c01b002204127c6d1f11f1a17848f091d51a414786029805123c247d47204f8da3e23e328f0c11b23c23b54766834f0f0147ce0288c7b23e632728fac0511ce639ac1a781f10f0147ce08a8c608efb1e1c0c9877ca3e302a4056849d08ba014400d801123e231ec7138121020a371a8f8c0a9015a))) (q (q (ReplayFast.packedGroup 6 0x5942448823096a0ec43044823987e340425c8d0f0bfe0e441d288228f7f178424480890f6612e42ff8c3124091ece25a87bf0c11090619d83531a1e12d41208c3f0f7e1824044c451011109061a98d0f096a059419d80bb00720ec41208608876302b4055809b008e00741f083870ac20e5c1058d0d19a20ec412d8629042e0a4c66f41d18c7600dc00581d10f6619923dfc0ad01360e6c1f047a380a231c419e8c768efb006c00885b9020a2cfa335c5ff16ae12e2332c33b00a22d04638833d068231dc63e84b50bc219920e8c0510cd607446258c7d047a17848fd466b86823164120c23d190e47820e8c425015600743be82410f46318c624866b08a2339410581d08f4718143038011003a17840e58ff505950906008801d0482072a3bec4250c0e0cec621860718c632c427984510f461f140e0883a866302a400d87a305ba08f409c8c51185631340cc803d00c20cc2183c0370c76002c19d805300a22d1c65f8cb918d6314c65e8425067a0d046608cc7096a1784183860708a230c404484270f4613fc65b430780a62d1c332403780a6014418380371c7a046c74c466596ae182201bc66500660d6c183863b06761efc01b8c47096a2ea43be80510236393a3bec4b5003600443be8c151c2618248f08101190f116c8fd477d896a1df4028811b1b811df62f0801b0022043c3be4ba98156011c00d8011003a376c7588ecf175230c43048e8f08a207a40808089084e04ec6b68ea7041619047504c4798ba00de3df866506b60d54183863b06763dfc70680371f6e30c4621c5e1240930c62f0801d05961c347fa84688f7f1efc332803306aa0c1c005833b015a02ac04d8051008e00747b98e4f1c1605b41f08f7d1d620e1c2b0839b076203041058d9d1e92096c314821705263d6a3dfc66506b60c1c02887bf1cda046c76747bf8c76002c19d85e10f7e2d5e056809b1c0d1efe2ff8489097211a2332c3070cc90b162f082c48cdb131c275430780a20d0c8d0805b06920d0c0058051060e1efc72f4307868601441838dbf02363762183c63b060e12d45ab8055069e0d0c00587b3070e0ed419d80511cca38842f08e0500a2014c71d810f008e006c008860908a204040448427029a35647238e1b00c209543364307869e0d241a1863b067601446188c4302360c1c7324c43a3aa3b02618c33b23e92d5e19d8343069202b404d805116ae0f8472f4b5780b61efc0054b5380a205940b68c6690a30bf482d482b8d3a0aaa3efc5c10ba918ee02887df0c760d0c1a68e6100161ecc31dc7df00a218ec73483591cb918ee31d87de904f174c81082a68fbf002c02887df1a221ecc63c47df8fbe002a3fcc34b06ae34023efc0510fbe31cc20f88408fbf107442047bf884a1e123d9c42510810d8e3d98fa306c63e923d9c35906b63ee2333c343069e0d347d5403798220d54601400b801600dc333834d06860144761811b1cc11e4608d8e708eef0d247d3468b84b64122335c2370e19199e01b800b00a23a6c01b83590ccb3afc028811b1cb918ee08f8850806f002c01b863b1a22343c1a88d008c77176468f833d1a0d17661a2833f1a0912ce39f9068806f002c028803718de33c408e8c92806f0cec056809b006e0f82229c66b0d15074666b82170f45037668a833f1a1500de6e18453001600dc0e880dc8113026c008808883a32d740b0cb55067e2d4206ec1d1070e12cc19d80ab01360144023801d0c76344463c8c9b195e341c0b0803d0cca182470585610736346c149820b188a0ebc67085d9017603743144665995e014c66180ab05f6199c670463b83a202ac31d8cad0cca3f9c3bb8cdf05f70bec866477780a632fc333c1e70f1519966568053197e02ac04d801d0ac20e6c149820b187e337c06e81e70eed18ee028833f18e2047464a423d8036004408041d18036004400e81d10e1a437c11e8fe68bb3014c12a8253196913fe055801d0426082c06e8c33042a30da228c01b002208f616e810081bb085c10d8ca2806f47fc420400b9b86114c19d8ddd001612bc25a8cf31a26327401b8d2b0682342201bcb5f0156178401b8ce3219a480c82d403780a231ec0b08b5f015a026c00d8011018e41ec1f08d090bb20e1c0298cc504aa344c0558047003a382c2b0839b1a3a082c62383af19aa00e410b86288017377400580371a420cf4684403788a6370c6ee800b01b60cec25880dd067a08f401b8ce8847b014c65e4037847a00dc087801b0022342c30485e1240100de04d80111a16178429f855d0abe13a40468cab006e30f211ec051047a342c6388c9502c203242f083ab008e1144667806504b61b2431d853f015a026c00f80110aba157c274808d070a32ac61e8d0304320e2c03c445181560074105855f0a7d08f60878609047a1142087c01b0022043a228c0ab0036004400e810105ba082c667423d875613fc66e842708a202fc0648c31168608f227fc3ab019611460cf825b00ca014400d8011020a04042dc860918e205341988c86884f02ac04d8292821f16e408240dd9b8612c42298ddd0016036c00d801116b633bc69185e10efa002c6ee8cef01b6348c2f0833b1c0a002c6ee845319de036c69191e11a0a104c2f0801b0022040406e810f08e2052c0eecd19071a310a087c0ad003e0e1423c40dd904e20ac3df90690e42) (ReplayFast.packedGroup 6 0x26de26285670a8d26562aa855312d122ee45d85590aae265a45dc9b70ab62ada457c5550aa62652455c8af14a622ac23e88ba94a711fc2428aa0915f120423d8483115d228e5298485114543868ca82a89c23470470844d186221342810d0210ba142ee0df9138a12f0eec1c2506d8d361a7436e85fb0b12103a62ecc5d081d41962d990eca0b7122c8708a90a0931544378503f8bde13042a8902f9fe2137a7fec5c90a2d3f9e6ac85d49f733f1420a4fb5a042175a7d2c52713b93df616c8d189ee703840804ecd8b5a16bc5044ec990e23b16426848b10813b0e90284f2988717046214ec184e23a9e0b982ea9d4303bc3554e9b825e43ca74cc02700320412747c0ef054d39c61ec80b49ccf16d430a86089cc715448754e6181de04bc0ac41ad835a3fda72fc5f11cbb16cc8b44e4785c641a48048ff69c7b1b7437e4e3b8d5640848344cbf997e1d12711c44b15193886808860e9c3710d44fd4e13836a13c2708c5d50e42383634a86d718c9382e2c8840a98ff06d463f85d6993b17b464e4c618de21b94390900518c2174a703c18d029119b6297866c9c0b448c2074ddd8bc2324a6ecc70b1b8740141554dc18ace2a5a6dfc567161d36e62b38ae09adb159c5064d598a2a1c82322c0cb0c89348629490ba999f0fac6674d1d8032073a663c3eb198d346e00e80ab042134662da91329a1b43cc0d690629a131cfc2ea4ce3865e140a2a6c4c50ace153266ec2e31471335e24584a699ab0c7c7fc4ccf81f6331e2e09110998307242784cbf8e4641a265ec8dd01f62ba265ad005054d3276378872120d1326627d824099170b8c3884c898bda1bc439091b8990f1c842e84c85882231ee8bf82aa98a716bc6294c77831a051263ac3690a2131c628b8536888b111422384311515314e2f7855118a531962058c5d8b220a9a62cc5f121ed314e2609118989b17b42de90ec988f41b42eb4a138bda17bc5094c43887643b2618ca070aa2283a320c04d0c8130be3019176875303141d44629878e18a2616c47b23a5199e09091f0847b013411e40db869e036a1b1c66706c52ea62a891c496af146c8a94741817e1d02144c0c705110df61d7837c8e2b16b438a4b538aa24532597c0e723a12a4623d91368c3f140430f491d80c60194879468590ce1f442d9891d0bde153c3d6871700c20194342822903761e3248ec5ef0a9e157c42990fb21dd223613d83049037106407782aa9027117c22d881b0642204a440c0f9230d21ee22d85e690f31164897483b8a3e06f42ac91389047009400a81ce8f7f169428947b38186187a3d1c5a705850cde18683368efb033c0474739842a4132335c3c30af9187e6dc861e8ccb067c8e5464f8c9e2c842ab8ac08c9f154c2a88ab88c77171c2e085c5165d18a61a483068aeb1734263850c8ae70c8418f891c884f2a548a88a9087630fcc23a433982ea041a198c4cf005509062de902f0c1906a60d48ffc8417082c1208887037e2232120c1bb037a2252105c8791102070443d41d18ae602cc2ba414f886e10f42218ad882870c341d583910072435c314863f021a1b0419940478aae137201ac5012399002e028800b0762074401a834d0686398201ac05118f20cfc638400b80160ec40e88c5d0c75002e1d881d1001600d41a180510242388201ac64f095e01441d8833903a2002c5a08c6718f62d4c3328451008e082c01a8c2c808f0ed4028809b0022456c0a78c71070e0e64632830d18ea035c09e8377207e04c201ac0510762193c0e88339095e31ec5a983b518ce002c19d80350176050c0238c7d068231c2023c05100a631ac023842718da0954323863d066201d463482130481199630386648c9f07441d8863b80a21e8c1a183491cbd0ec600581170762002c19c81d101de045431d833b223a119a31dc5e1193e0d0464a457b8c1a3f342ea44ff90a20b2a25ad03b03b1114625a86088417018c0308065015602a400d801d08a230bc61b820b05ba04e2228c06300ce026c008814f22b60e646454427815a02ac04d85e1219a480c1f2853f052616dc7fa43b18016045c1d841db8c6241140ed43b1876247f40e843b18016045464d4339801603bc40b4331843601d2183c30706aa0d6c7db43079f420d847d242c586b6300a0e8c00b03a20b140778e22829f02a400d814f02710b160e88121001509060088738847b01940cf862083a30144639800b022a325a044c4eb006f168c20c400b867602b404d800b07ca00dc0448ceb19d20cf46774089806e02240e88d011a1e0d4c68a41d181b6342c19e8d22811318ec162800b806e18ec005830703a208f464b8c950efa122419d8341193e17840448c9123c619ac428408980a209046338425189e0d0464f85e1096a0ed43be833b04aa0ce43048c31011213fc8ac8330867312243354241867a326211ec1d1006e324a0e8c307006e18ec005833b02ca07445a68c5719d633a41da833d061a33bc11e8241187602243d942418c8602b404d80470036018405d80390c9e09841f08ce7070e01dc09d813f22ae321211ecceb00a231bc21283b5015a02ac116833909ea14042bd8cf683a30c1c01b863b00160cec0558047003a1df40e88d0118b6090468a87bf187e00e41d8860708a230c411e8427195a04ec66f820b03ce190466843b19a021efc61f80390176)) (q (ReplayFast.packedGroup 6 0x4dc93852a9893a11da953c20305a11d0601c8740a1cf16942754e25804a439a644c5ad1911371626484f098f331e46ef8c5f0236371263cd22f18f20484712522f822a045c64d509984e20842508ca1112e93d2684c82c29e8f0fcc9174ccd9e8e33341a18f488d2f1a5c1524f5f99e23d7c0f68f2c9da709d40f247919da61e446934a4f949e272a952c2e305e54a8e56c914120c54a861c0839c9fe70d046884f6f9ede3e443058f9487f70fec09b8ff3247211e27f9c47308ea0e1409b8ff2a53f04d423a51dd8b9a4a3c2d44f239e46329c8ee8ed8a44b1154912529d8376418a94dc2c3253303ac2d44f05813e02741754b359ebe3c1410a8f4a942327441018a10949f2cd41018a4ea52f0d1c1b08ceaa51f0a8494b5009a012175a791d28f1e454a5e151802aa52b31f42128d14a52709dc0f24fcd8b7a3f322bdc5bd0af541fe171901320fe0b52948c17705d54a3e0f981e71971474e8e9860c9ec733d47b181ed1e5d4a362448cbe8743021c1d0528b8b4e0afa62cc5b318b14a267b78f5f05de3ad2943c2e305a110e622484389e473c8c8ee8cdaa50b05e415e52838b9649fa071c0e301ca16a2940c0f920b549fe15182bea3b3476479181f119b549f683182e3035949ee8c79068a4e30fec23a4afd8b7e2bf28ecc1ef03f232e28d2c5ad086a469265fccbf23b1465e0e09196951749c42268437151549e65748437160549de227844315a149d61cb8608a4e711344ee527195a61104542526f8982449a936c5bd0b822c128f8c1c123e149ae0ff926986ea152a780c53f0a193b967728f0b0a8a3c02933c4c10a8d147628e8b2aa4cb149c2948922911b0b844464ae78bda17bc5734a7d864229f2931c9c703822852930c5c50dc6183292fd1ed0c1d49762e4861508be496e29985e2a497185422f91a694fb0c7c53e43db863a14ac8d443d387b60f4c05a50e1a4963f22621c5ad18852d4e0e090e116a5479e8f384de8663133419846e38dc610a28c6c5592319492e390871f0e521b5c37086ef249534262de8d08a4b311ec4f9518d8b5e0704372881ba00a206a891c0cb07993f662eb8fd923191bd6190831f14f5125604b86e70929101e26085ef0b5e0fac31386f50d262d4c20382a89b7f1b5c8c346cb9b7e2c62311c1c122450dde31183b30d960dda800d00105251cbe021872ea247448c4bb4e0b889203e4372900d0db2382a8fad1f50aaa15444dc5257898215226e1c1c11b8608a292ac47b1345455e2f79156a4a70704715ce2b23191bce32c86f2a4a345041534e7187a239c271ec40f1c7a470a45dc51d2271138e0e084e2915f22bc45d503f8b5e40fa8c0c0f92301493e0aa8157249b00fc0824a87889a10dc5434fcd8baa3f34307524ba30e10a4924c115094d31362d68c4ca48f11941b850eb832643ac2fd524584fe2412547c017151d10e656884391505490e1e48a82a483131c91fc55d09d548b69168478954303e4550523d8142127291dc5ed0bde2cd291cc3c107093fe618d8ff8a46f120455a467d88fa2a9a103c19b0c4619f410352358bfe13ca909c44f2299451626384eea1fb170487e49e583260bd24c9c9930ab6154c4d04993954a15544c94995825e484a4b8c99513ca25c22c1c583156d43e62db84c7228929de53b847d150143b687c869d054a162c2c290eca46712248a84e2395c615544d14ad984fe0bc2547c02502091116547844508aa053c5694a8f95b2388c5474ad995962b6421f8a80951f2a3c2198af0a46316b4378522f88d21052916c3c10939445e20a85ff222d48ae22a8a00a453241429689dc988f16b462349e58ab62792913c43d135d48962218457150d488e005881ca01b16cc80650f98e5643e2910cb330aaa27228fed1fd0aa615544cc521f966215544e349c39386154c2aa899a9387270c2ad8ac2a43b10bc20d4e8f87d2164474751efa3de183a90dc1bb054948662ae91aa8483122c21d82409d1f3a3c20c5217834a072a90ac55d0cd9370e6e18682a42703bc0aa52118de2483e35682f48cc706343318148a0b710c482d520d898e1464277520b8aba13c2901c48b204d480610d82aaa3fb2b042ad89c0a3f711fc23e88b2a3eb2c842ac89c0996b32d42bf858b233d47c68348fdb9fb61c842c7884aa3cf16147154d5981de10bc6ac85d6a3c3061c0a246638b66197c33190050bf6162c15351d5a32a44e263bc47f18ed474e28a8742a3a307040df88eca39b173426785a8a39707040df88f286bb168c2cf835c996b16b465a50f58b5a43b21aec1e10a2d0d5e2d690f486970d741ab834b1f4141968de82a8996b41943728585196947160dd8944a37b03bc20c5197a32e0aaa8ceca0308fe22628bbc3f322d3010c20c50398ace26dc81c9154a2cb16cc378515b838244ca315c62b0ba5453e2a8914f238545662ac86f091cf07040df88e6a2af3fc48e1515381f2102a37cc0f91fcd1abe37c86aea2a3159c2e1860ca23f0c8488f514d81f2384289bc5950b2e1432899c1bb1265448e0df88f4a233122c3065111865e148421f85d50e4e1c142814ce3898a159c67150fba32a0aaa87bc5ed0b7a4192877c5cd058543ae35990848cab1abc32a812c956f16c48b247338b622adc3994ba99c160aa255bc6dd11012a868c0888094a7149c5d4482b905617ea457c551115d) (ReplayFast.packedGroup 6 0x231407c88989e4b173416342d78536080c16b4edf837e49ea764c5b91fc53a760778e9c9d8b16e474fc2bf058605dc94d81129d3b1aac2178fb4867311e419c84729cdf07044074e6b8b520ae428b4d81807e0242639c1bf101d114e22991eb1961114e22981ed03d23bda229cedf03e63ca2001cf351e763c940018d808507012414142f98bbe0be2141c04b009e31ca0e2c0c304a6066c018821503e60a0c22981c48e370bbc12b871a9c93181c0ab4e4183424392718c5bd0ab247c2371c3eb0b8a184424584310dc52596020912491cb25fc4b281bf11c9389e2ae84f29c2b0e6401f91249c230384072847486270e041894e0f8b3e4a2a30fc3b70c3d376e1398210808f0c740234dd38b62120c3784dcf8c2a116c2f14cdd94ba33745824dcd9b9a3ccc27b8f3c9b9b13ec27c8fb0827f04fc6a2468f8d1e34e209fcddb027e373a347cdcd027e374a28dc51b0d1e257a6f0c953120e07044794dbb837606f4504451b9b76254428d89569b77148c2948b1c8d1f2c9428f8b2a8cd314ac5924195832a19a43474c6da3f2049c08d8e5298d331a4093811b1c9131a66dd8c6c8f8b31a409387c49b8f19a40ca4dbb823a3382634ccaf023a31a26b0c0e3020134b60d290e4998b0364098487785b6055a438c3bb07c1218e18783af0669213604e80b107c1211e22d901a90830dd4239483792e61aac4c1482d82ea04e240fc7ed257a315235dc06500c6358233dc19b042a19ea321c6bb0c8513b62af84ea83a7185425d400d898e14bc2764009a1d20cd4004800d03a5205e13690a71fd112961dc83ad0949205607c91e8901f203c2c091e6901f3f6c2e9480181f6120c70847b38b7e159c30646cf9c8608646af467f85d20bfa1d9c39922510dee30a845f0bc50de612a87b280f32564002c5531255000e2a2825907660e2c03c8217000a000c1bc82090cfe1b3a03cc38b042e151406583b306f601e231ac0490c691ff61da91ce8fdb048408d8dba8f9734b435647c5823638c23d8c6ab0f2b45fc548478581860172351c5c11c11108e077911c86e71f3c21187cb103e0dcc420842f109a1f7c38f8fcb0e421a542e085cf00a6014423284690f0a122c308857b05c215941638e9f0b4a145c35187ec8f0b1e543fe886320c64a740df87b110ae13f62af91aa88471f2c40f8373108210bc42687df0e421a542e085cf015a02a424e846508461e543fe8e0920c64a7407781b5037e1ec49688856884710bc3ef871f1f961c8434a85c10b5a014c02885ed091618442bd82e10aca0b1c14c84230a0233147358117054d108e02980511e72390427e84230c4d1a8e8de8e0886e7207c42686a3108e0dcc3c292e10036004422e81048f0b1a8c42383730f8a207c426878501f2385441647858d46211c40f884d102e178416487851002064c8ef46a3909a1a8c3ea87d909160dca351ce0f103e02b4054849d0f962134351887700a247cc4078de10236371a407c1170242389a351c0ad01521274426837309161a8c4078817032617840058795102a477c22e80f9106d1a8e42683730916014c02882c90586169c43886a30db230b420c88369c1f207c426801b0022041470788771c2b11749704e0f86e621aa438c05300a20af416182e10b4e11d43fe812f05a5207e43880ad01521274762884123fe014440f8f691cdd34968f692a4903f10f442647f388fa1bc23e5c84d103e1154692881f0b76175439086950fe61f2c2cf91bd0d5534b635082d29a4b02b4054849d1d92207c2e780510036004408284651cde349408b8e149a2711ec8704cc59a26140469642d385360b4a64cc455233d1f2e42687c5015a02a4028849d0fb2122c3e58e6b1c1e344a3e5c84d0f8a1f64245881f08761f2c42687c50fb2122c0298051015a02a424e8e41198a046c74e47cb993217343e54c998a023262971c3431f514b860058814903f172c4354815902a122c40f487790ee122c42352df8152006c30482db02713fc67f88046a5bb045c08a8c9ea5b7014c02885a50b3a0b0a96cc5f10536189a96bc6950be20a6c7478626a5ab32e42808cea8c5b18b42e852d38dae1f22968c55f259f00dc27852cd8b9a145a95ac1af0421437604390dca4cf154493352578aa2495a907c6190971470e2a891c2a403157c95a4a498bda2922766c5b31d99050e02581428443480410fc5f3043e088490752018de21b94356900524020bd28acc5af22b14b2e146828b01694606440829b23014b2622c84b69cd3046c73452c781f61aaa7fcc4811ff1467e07a919ea4a34944952418d831a11fc25352c59662154c563473f8e7e46e2961c24f049a0a2c10852c180d201bc1d14ff386c6341c7f98d268d2f0a6c1718696a57f132427552bd8242045463652bb85b6056a95cc489096d29e60bd82ea94ef29dc23d848114f14ade2e68512988711f462152b58996071c2764afd82b6055c07086b48c7718ec57e52b389161c92710c2e31c42418a958c2032235489e1018224a3ef489c4da4dbd9b7a324c8fb8c568d531aa42a448fb85364ab247cc8fd11f20c6c47d52a383764a8a524c5f10bde2922957c3f508313d0e2ad8555144d3b9e0ff8ff69b2b0b8c56c4d8b88f624ea6bdcd7b1e86365410c8ef49af735ec10a821b1b1535ee6bd82171dcd4ab617182d2a5570264052828ea4e3)))) (q (q (q (ReplayFast.packedGroup 6 0x2741f280af05f641642b08450801300240608d34801323dc43a8d3903e205746a284fb069e0024130888b9a8205dc44548f791ee21146a648f782f2222e4378d30910f031c69a4875900a217e69a885f1a6121161da8d4480030004419cd4b024e34d2000cd35023634c469f884510ca00046a7811b1a6234fc2f08d450182057402481771a8209940b88d3300c641543608179106621d419d87fe90eb0ec423348338a023512000cd3f10ca000469c886f106521961db8d44800307c4131815d1a6a0304432800090df046c69a477b8ef63502432c35b1a8503a6074929890c334d442fc11b1855216e1d58d4490ab34fc422c2b71a7120ce15b8d30900b0adc69f477b856234fa27cc1ed1855000627c80010ef5200e7e3895e800f0acc69f40018002001c81e47ff866a0c346a147f7a22a0b4a0cad04d05de058c0ca47f195b2450490d47778fe21ddc68347f1867a0d0c68f47ef8ab2155c4ce47ed9d6a324c08f8e1e8fb7047c09281271b691eee3dd888b01f2221a3ddc0f501ee25aa3dbd1a119d11e762db8fdc8f2f30a460a850117a91dee13181f121611de62da82cb17051b562da85b90ef21b54218843b13e91b563bc85b50daa24c23bcc5b70b6a1de44988435161a06fc4a547798b6e16d42dc8431087627fa3b9c77309f213ec60b477397ae13dc5e546d5886a280a1e6c6d507991da62da82cb16991d963b28f091e5e07a467a47658eca07c40f58ca68ecb3b640fb8cb88eb747647b1445383d607c4659413f88a61d9409f875b08a61d9409f8ca48ecf23dc47389188ecb114c0fa81f703d632da3adc1ef19411d6616d81028eaf0d2419e8d0a8ea7120c2428aa28e9715e42ba46258b8246922d0c3eb086a102a001c7d3000618943a5806900d603bc0a985a08e97000c3a5869d0e56443443a474b8d561fda312c4431089168607a8772861f116420d40a7814e028c037806b25510c1e034806d0bfe1804126428f89021dea11bc5611fc505062d085a50a190366756811b1c95017e14d9250805f14641a783068007000c052809910de1d2c017805f052a466a02fc78f0e960264052828f03ee07e4024806f00d2017c009806d004601ac0e587791dd63bcc73d8ef11aee3b8c0f282b705620ebc187834f017213d47168eed066a059c12e8624805f1e3c0fb81f90b961d2c0528099002601b4011806b0a3218042f2802f01b20a3c0e587791cf63b8c15882cd1dd903662e585190c0217940fc81f100d20084009806b05ba040406c82370eb21d5c3a981851baa35a40a08e768eaf14642f181f703f2418c34d86dd0eae004c0108101030a03d46ea475980260084080806900d61eec3ac80f50d1e375415b87ec81b3004c010810103ee01a403580d90f761d6407a8d371b9503660098021020207dc034806b01b21d4c0c28d671cea05046e840d98a32178c0fb90630d361b7406c875780b61d6c1bd845d0ed21d9c616876481b3004c0108101030a03d46e8402f83ee07e40108013005e0b743ed87b702021d5c0c280f51baa08dc6e8402f83ee07e402480a5013201bc034805f002601b4011806b051e072c3bc8e7b1de235dc7718ef3056e0ac41d7830f017200bc7168eed0fe2059c06c879d04ba08048204779814a02640098023051e072c09f474b8a323aa209fc1f103f207dc76b40038f2e008c05281e50fde1de40348021002601ac28c886f0b96000c1bd8dcf020a217c0a9813f0e95000e05380a50aee000c3cfc55d2581000e01180a503ca029c04c83e310be000c3cf8cc8800701b43ff806f1b9a01a427c84f700051ffe3ff84f909ee3c7a3ffcf5109f63c823cfc4fb1a2d04fe034806b0f3e479409f47ef814a026428c82951d5221ba3cbc7970ef11efe83590628f2f14643cb87be8fd7080c66547bf8026008c28c81cb22891e5e26384ec8f131ffc627413f9ac604fa3b6cc370eda30cc10a8c388edb085c10c8ca48e971d2c3b685250eb51dfe2d087be8ef745ec4194779995a029405185190ef2218443287ef1d520bac40282e3014a004c01181e50f12073c65d81eb19511de665687790a3213ec3f5851f0f26029405180231d520bac0f287970ef61dfc65d47eb814a028c011885510b61fac75482eb10060b8c0f28cba995b01bc035851908f2167c2d1850d014e02942bc4c81814e028c24e477f8026008c0e7806d00d60b8c40187bb0efe06fc64082cd194530de61b8ca30436332a3bcc86f00d2029404c801300da008c28c8ea9039e32b43bc8c3f852a09123bcc069187e01b4668821925561de40fa8cde806f00dc905517f8bde154c24286f0a16709341278d1b216520b601383f908f220b4239515b8bf231ce2948c72a2af0dfc24c84729983157c6605129849a033404550e98996071c90550e185c6497c95240f3853a03cc1534f3d8b6e3cf27edc3212385306e5b08c1b06923052425c84b0b1e13827dac4f50a6d3ec606280c317c93da6855850e93ff2b7c0df893892df24044ff81bd12dd26c68e891c513613cf611c81cc9e77163c1524ad59e7616dc2dc8ad511d53cee2db85b922b53ce62db85b50a7d2b560df899e93db06f44b549318b6e16e456a8931037e27b279ac12502462d0a438c399019e21c2737c5591cdd12d6361819904aa12d20ecc19904aa0762799c6bd0d6d3ca62a89156918b) (ReplayFast.packedGroup 6 0x131c12e47cb8f960bca6b3c7db0246312e08e8c4a9ac70bcc83b90689aa3154c4f345d9948e154c5144275892e09d42ec4d4f800e3e4a6a6c33b00b9231646280f701ea27d26a5c47d090a23326a4ce571c5e1364726466f81ea120c33785912019351e6f192dd1c5135162d288749a870a6c6a0c1bf199134fe24180fb1cb934f6575847b16312c6e0c2805e96232c4458a9151163534ee5198d39913e03ec4e74d37836a322a69ac13d254934261718d089a6704bc8894ad38aae2b4a3abc5c522310d1e1a38756905b0e044164d318aaa489a697c5291dbd345e1d6912287f700941fd4d138aba0e92682c48321fd340e30c84b685f70eac17d4cdf80d242ba1d9c3bb076519261e186488ffb10743fe463b8b9e18ea35dc0610d7533462d890fc82870cf40a14ccb85b24b0a664c5511c5532ee2d990ec996f154471e4cb38b6241b2656c5c122210fee00a83fa995315549294ca18ab2370a64ec119245d18ee2de863a9517222c5454a8788922a1a3d1c2a123991dde02190188c9b010c7dc86b48bb3167c3d1416f82de19321d0c3a10eee0d342ec43a1874232741ac83511a1d32767d0835f1a010e861d08fa28f7b1ef47bf4c9181fe03f41984c8f89a614da1f3c3e70fbd111e0d18dda81a70fac2e084471a2501f603e80d298db14cc8d84c4588ba44ba41dcfeb077a027424e46af90761abc84241b383c206ca61cc2c9084d30de2e282e3210647b4809441788b6105a615c45b0226037c075841696cb15847644b57898e482a56ccafd049d2b4e240911e8cdf16c4337462d81ee18b2086c5ad1939042e086810b20811e1e2db8786959706147e4907725490e861d08fb289cf14bc75441a7834e139c8724aa39656159c59840d981b2339a540cebb1cb2046c67b4a7f8aba27fe1c083a292630efc1f2473f82ca058c39f492180e612147eb822a91ef06ec0de8a069117115c221844f14fd10e621c8a8715021104565467180ca19c2154c29b0551221e87d913890eb0b041618275016d21be74b8e39023632e22f5c45b0bd521962d8910e90bf16b48374717837e1c5a321c039064a190c03b47178b661c5c2fd86fb0d3a217a430c55903821bdc34a885f9e76137a42dd18f221921562c79268908b11ec2d98e0a8a1f0574287483388761f7a308c2e30c211bd637a8a83063a2a9a402c36907bd1ffe08d811d1889164e25f85c70b250e2e682838b1a0515ce2b9892922c215cc18d89208ae715cc8b045878dca161c26e4527864238f2168c54922ea0b4228ec03f0115001e003851d0a4e148458e451d8a3a2c923f6c49b253d1e36014820e8ce706fc33982aa8ef7111c1ab46e78dce1dec64881e91d291dee0f981e7191d1b9e7458c8d03da3a22366d10509dd1b2637b8695238e137a345c5b31fc9114e2298f3f1e3a07a4697445388a633240fb8ee08d13131c29884ee8ce74654270466f890603dc887465d804e006408044f989f203dc07c889689f3230c07a89f2829f053c27c844f08aa2b2a073c0e71b2e35f410a8d8e8c6b237407a8a148aef17fc303830089f3053c27c8af089f70f5c1d244f9829e112456944978b3e169c16044278c320b6c18143a18eee0d54688437d8ac20f82166cc6d0fd90a2609782cd08f20dd481c4273a1820a9212ec55f09e10926063828483570fac19084810811062e0bd849c82d315841d0415d8b4a167415f4133820636f2049c0c7012504c616d830481cf039c7a282191ded039e10d82171dd1001e2138b571535000600380010226217a05bc1ab03c9024e12c905480af0eac19e8248806b03440ae4007800e217a010c3f7083100263c68634800f001c0108d5104ee34e400482731a7609b469e84f92169002600380211aa2039c69982791a8209cc69d82cd00120354049866e804302dc3378007004234f41348d39009a039c69982671a76067c004806304ba21943238d45006a015c61540b781ce34cc00380211a7a09ac6a082671a760b3400480d50127196c099402190aa13e4432804d110e002400380e71a66018c12e90670d2240ec0108d41051234d2010c2711a76067c01a8d448013039c699815f1a69001e00480071a810026004865d01ce34cc01284fb02d2035416681328013024c00480e71a6605a44028d39009a018c12e809710b6024c0738d3302d2018c12e88051a72013400480970042006c00083a7108a353433980251a9242e469e8c2b03da15dc27a868b09f5002600d8021000202dc00480b5077e3522049c0e71a6605a406a801b004200940008d510d1202dc00480b51a920ef41dd8d451a9a351c30580930d9a0df427d4093801235241de8d4d012619743738131092e062c69a46899aa221946a288051a72140402680e71a66018c12e816920ce40ec012866509f7084469d425d89f6094401282111a7609743bd44fb9a72096c69d8251004a08421aec2a106ba4732130c1ed0f090576136905e819340ec3324009819234d2000cd450012352443a8d39009a057405880af07562184698817702e235046998d3504c2018c06490550d8230ac1a480011aa2427c3ff4001800230aa17dc33d209d0026615888b10de34c469a80c102e234cc03181791a9a21d469c82610012353c026815d16ca00044198d511a7e35141da86c90d120bec69e81ed05110bee1b4884d0162)) (q (ReplayFast.packedGroup 6 0x16b442d84d525ad034e24580d29c3f173c21d8e1f227939662d391070f9d392e22a844315dd24862ad89209c8b12ec25b849b0f15333e2418cce8a1f1734135826d0a1d38fe8318e37a282420a716c0ef23ea44fc327483395ea170441985cf0cd2281c716887915b93826028890e993312642399157241e0e0c84b483390662c2a621c1e1256d20ce503895119322bd42e0843b10662904390829b1c121a54077921b137229042f8913f1572193c6214e2d80a2290270fc47b2299387607e802a9bd30b8c7e64b238bda17bc5914c99961623445208a0705362bd42e08c989bcf0ba405a462d9532130469089228b43113c316413d827a16826e8c2dd1b6f021c0ab4051889e01426b3c4891ab704bc1d84d538c3204c2107c24b034a280a0d7c1af041d346e2ac90ea9923080c92b4c8788862a22634c751201931461018e62987b027c86947c58f8a30f4748811f1c3930f63e28c8c83bb43641814011802207741c4839118812e3e7228e2f03e631ba569d12509752a567ec8a0e8d1f0b743474a85a17e091a53ecb2f02a921ae217841490af168c28b439b82e61d8425c839b1c9121260b981549063170442f408f819a023a005c00b1c3d1dde0058776903f002c648464d80161932366c00b0d990cc60058330903b002c8254035801600d2403c00b23b91f8e00591048fb3002c7dc47d580164b2a1e9c00b07a51f3e005928e8f57002c73847a7801642f205ac00b01691e2e0058fd28057002c015478180163f123bacc7b11011dae0c280f50f011d96005920f006a014a3b0c84d09711d462a88a9885e30bc40ff827b23651d362b08f7c8dcf2b4c643468f8ac2021c12640918122128e01f841887172a1453e8a9486e717bc54c42cd8202040c0728414821f034485540e981d2044a008c38b1879002e008800b05920b32056cd5b1aa502ae186832481530fac432409b9f023cb42808f94802300443c540538c320b6c184405181f23822008c0112445007e7468f0709463c0a00ec1e7168d006e6498cf3094633ba008c3730152007c00d80110faa03e443c88308023006c077876101de014c00e8011039602ac04d8293027e1464005861905b604c40aa86e70f9e1eac170812f024611643f1900905a5006e00e8011039602ac04d82930036014443c81050f9e014c00586e705b6186404d8011257620740aa80ad011a1e9c2ae92de80a3007400881cb00361d3408087510376207200fc00b0d1e186402980510eca007c7fa859b0b2a043c16382f70dce02b60298051103e022c5c781ed1681022e08d8115167d007e00580a9003600442a7855f003e08fc04592bb10f20412045c7750ed631cc3a8401f803e158405683850abe153c00586190eca02ac029813f0a3214dc2e6808b02620b842bc85170b4612f4239848910d612cc42487d910ae170469047ab80a61b9c0288c690f8a31e40f38f8c8117158404d80110116346c122476580160b64008801d21be201a347c00b0c32014c008801d0eca1eac16c86090abe1a3c72547ab8156026c0298011003a0a4c0e58f228ecb014c028859b0b2a0b0a347d2db015a02ac029823b0af21d94966853681531eac6b38011003604ec08080510d1e02a46db8c5102363742347c0f50f9d02a6008800b003604ec080809b00a602a404585611fea2cfc0f48b7e8153006c09d80a90272004400d813b02020004029868e8f1316dc635468f8d1e07a43c44d678f56007400890df0016073c635c55f1fe91eae055809b052604ec00d8011003a072c08087ab103a1d8618787608f571f3c0dd87aa903b014c6f38c5103da37a208cc45f2035002e166800b20f631ac08c878b103a32bc73d91e319c120766b3878b03da478c40e4d67823238fa635c01d244600440e7800b1c5a0b3208cd22300160b34028801d18d638dc6b3811898d7478c3c5805300a21b9c6348127023a1f140f38c6a9c6f4394716c535059520763c58053103a047c77a81e91e4d207602980511c5a07a471b400b859a002c40e82cb1cb20dc2744c3eb0819046602887db18ce04646274e7b80a607cc0f38cc287cf10ec1f34e7785ba021c2b0824e9ceb0b742af8e669cbb155c25f8ff0859b488c0288e5d059a11641b94e5d80a2006c00881051b79396622f83729c97073c791462983e6330a1a3c3471a464b8c7db43478c520d1c68a4e059dd6178477a40898aba0222659ccb3054e162c2c88e049c7b14d422e91170bc526c62cf845d1ff525be4d8896e9c7318040aa46698cd24994549852d12a119a654d866912bd359603080671ac938ae4e4827f14e515c61d682590ae138a613f89c69b13019403080671b11387e7e284189c170c346f1c04f076e414a51fc8d70aa622d21e7c3ad079d280e02081ce8553280c1548a3e8c6b18d45258a71142a2c6c59b4209833e096c1044d4ba52a34aa365c6cb16252ad66a588b508fe2ad26a7c5310ae90f0e1e1838492ef0bec87190d687cb027405883e489c312fc0df84e09213463c2e8416d82ca05b471446238c4624240de81bf12ed14ee29d8d4e8c8b0eb43224dd581a20f92551caa3166d361e03280611b0d37362ac85571331372e0df88390a3e4752270c51f09c1370e20a85a3241536d62d78f289b2f40843554c618b5a31826c7c531240d358e1718d629aef2b8c2a98aa69ad3) (ReplayFast.packedGroup 6 0x3e9c1b08d068c5318a472a8caf03da3bd2314cf270c523b721a3ccc31e620d0c79b402f805e0d1a06ec36301b93b661de84b69cf3034486a47dd9efe3b623dec7bd0fba39e46774fef8aba40a26e0cdc11539269610189a49fcf0f245634ddd8cf207f233bc67703f91bce379812c9937327c6ee8c9a9a6b03fc88e49ab898a159c8a8841d0a0520b641687ce8663451c1988806934339dc3478267256921062fc89b7108245424cbc8fb1a6a1aaa4c7c997134226ac7fc898e8b0f174c39087230dee161a2c6c06d00d245c2207c58d081d3f9618d83729fc700dc87481c900153ee62608fb92411081e89092671cc6097c1034fe18c0e4b3a7eec5cf0a7934ce2408ac898ef15544b9418d831a34cc63b4fd98bde16b48244fd78aba3f4e9028e269f9b06144664fc984fe26b27e2c3690a7d3f0e07f80fd0fc5259e01b920b01fe03f43cf87e291cf239c3b381bd12cd286e2aa898a930f286c10189869f770d0c67a4fb9836a130a466c8a5032623327d6c32f1f09143e134850e87f716cc96c43cf81960f3a013c02707f53e7e264923e9acb018c6b24f9d849e4204126410b8096042a110c5b304413e3e2f7916c8b0f16bc2c345278aae149a3bdc47b0ef5191612c8644828702fc0a145938b5e164a0cac0c70329187e131861e86f307b41bc44dd8be23fba261c68f24d6437218ac3150986137276ccf791f0a0cf47c748db9f5a3eec1a18d2a913b3e7c67f83431f39041e76b83850162041c76c4511913a311a041cddb0a21011604180448b4316242f78ae70b42236a5baca49188d2c0603f815a956717bc57384351601227600285f10afe16242f7889d0b4228c243fd1fb10fe121455949f18be217bc4c08b75113a01cc51349e3a576038443b43f988f62512189c4cd07f20c4a45fc9e3090227c2458c5ff0c02091a14bc8672242214a11cc239052d224e2ae91308ea722fc3a988b091233ee4449848111213ee6241848513bd23067dc88c1090222ca7dcc483090a2a927d9c5ed12b93e8e24288d09f43110c4fd443b887625027c6cf8d118611fc56b4f8d88f6120c4664d0f955e154c57f48b5916a2a9c24288c2955704040054a378a8a19c245fc753117d228e45188c7090222da451c483090a2aaa450c8a309061204450416f877205ba465c443146d21fe8fd88ca90fb21fc241887c9a0329ec24288a89067122441940db8ac240a2017c02f01b634041a98d0e9eff4a5c677834f1efd3d8e0818000916b120c24088b49ea3162420449818be217bc4c04f4585ba1e1a796c26f1e593cee2278d769a7734ec1554f21926e148c5704d519aa2283a784c0410086056a778cb290aa62afa366c0fd01fe1b32770c1bb1345387e4e78a171bd2276233ec5190aba022471380fd1de118be23e862f0ead14867138ac889db18647f044d589aa19f456b44d588f648da002c51909da001426a8521123f11641b844d589aa001448f855f0b9a48348168e2507e6387a42dc9b7108312244204005800a148c42d8ae1165a16f42918a0d00a2291242dc00509aa247c2a7855d0abe216c4f98a171426279c70d85bd1dc1216e7848aeb15a2268c22181bb10b628ca784cf21036a24f6227926d0df1247e78f84d4800b135428c891f120a24dc22780f912b218ec7f381b51c4e00147978f08923f3cbc48f84d5127a153c90c8f08927b13548d5891f923e48a426a84c70a3213ac91f893c923f113c22b891e927b153c49e4f2f926e10d44a0487f924a121443f487d890221f2784c905127b24ac4b08937090243da296c455088624f2276c4ed0a4214b4217851906e114b6276852d036a3c247a24eeda47e21d4044452d89aa146427685211e76173c27784f30b4616942ce85ff0c0e157c20c8875059614b479782c701be044c85183048a5b14b41b748758b3a16942d185b710ea037c08980af02ee3bb27a2c90512c2216c4894f3b89da14842e78519248d3cbe17082f7027e25848568fcc92bb17bc4ae4f2d83ca09a41234f29929211ec49b4f098a462914506885b165915d67e188f08a5b389c27784cb03ca027c05983e28a4314844918523152d1486296852112ad13b62ba84ed0a320dba65dd26d21e913b626a84c70a3213b42e7846909aa131c2e6851919764834289905d083532ee26a84c70a323c840da84eb247e3c2491292290a9e32ea790d20d09a9387e2db80031c3d3c2653b852d124f249c49b457983c615e23a5c4c70b9a144c0f1874a8aeb146426a8f211e1248641f190db0ae93c861df85749e3f131c28c84ea9e13146492083de9263436c4984ef3878a12e2774cee91de3146495f85b7000613ac2d1859d1c3d3bb626581e502b93ba628c84f29dc7122c0c64acd8886113c5664ee1890243d2458c48111613b7e24b80b69db30ec41e08ed787e60ce2493c47b0902249a75dc09d24793ad62e682bf0582078c08886d09d5b16e41f985a89d2b16e43c088069d234b4c3a14e8b893a05d423c4e519ca2046c6774e7b848e280c1254e718902484a70fc777083127ae70d844313d52bce221845515e520ce1ba91028bab05ec05a45298f1612ea26ac8330b9e19a426a913d0a52250422185d510f224da2eac3eb01f217043ef87210dae103426c8fe689ab20cc29485cf1292250470f8937227a14a44b08913087617042ea871f0e42))) (q (q (ReplayFast.packedGroup 6 0x108c65a47538aa63d0c5368d0f147e3b8c5894727956a2b12382c08f10f21c145648705011e00142eb87210e121c7c7e5872715822afc3d98833136d1c9e3828ef1158213142b38d0f195a29ea382c0050bae1c842d68705166645fc46f47058c76173c00285d70e4e1c143a98c4d090a235c68088c919c623523a9c54f1d85160e16585a08a5b12740c5928486af16b41ab87210ba215fc2c143578dae2a12047c0050b5a18ec2e987210e4e1c7c3828fcb011e14b46bb88ab06ae23043a989ab114514b6047863b000a174c39084351e760d5c24084831159023e002852d011d22ae45c8a9f22fe2b3a42bd2b91e551df684c9087048d14b62fc877c86af16b4378810d15650d2e623857f0ba21c841ab8ac51fca2b9a076c0b3201d0046008868901da0d2c296855f1332008c0348cca8a531164294452d80220d2c00285cf10f214b4008834b10f218ec00287910ba21c84391846a8a5b269c9158af31196240429647f38b463f0c20c446b8d2a16b47cd89810fe64a747bf8a3c869703b41a588571f8e03b41a5846b10af157c2db84ec88d7001426a8a49188e35dc8a68d50869703b400285cf19f618ec16d85d10e421a84384834b08d63954013924f025e215c0288ae305ae268a42bd1fd141e22fc4b984c51ada462a3c8d1fd16e916862d18d44838b10bc89740ed8cf616847e380ec811f023c2bf81c48b431684217912f24ee1686008887901db03b42af80111b1e001452485a10b7e3bc40e245a1916a29243be835681db0044344863b23fa0014047c8b5038a32242d040119326173c0088f470f2100462db8c6b011e03b42e78e79241e1e4430c919305b600142db802707e634d430491430fc64aec43b80ef08e2373487c82990022175c3908695054e285a008d2bb01de46e43908695054e2774482801113cd1e462e7879123fa001442b84d516e9215e07685cf1cf2186423384ba88d734cc575408f811e131c12e846a8efb35dc9098d5088d719ec52491fd000a0712047c67b0b9e1e44047434b949247f46f6408fa3fa03b404780050b9e14f44f881c5916a311a076c34b098e097407641b3a0e6376c28b40ed838a0d2c076846b0b9e131c2db917b0c9606cc366c4690a23106c07f87d888d7014c6a982ad07e643e2076c1c505b6173c76185ff061207142e7834b1d8603b42ff91fd000a11ac28882db060a0ac43144511924e2572076c2db00a6354c15690f901da493c23784671a0507161a584c704ba19ec8fe81c5115614420e2c1030b6e0d2c17685cf0c32192c233877d038906ce15081b28c9717340d4864b10ae06ba1a5ca770b9e0d2c8c9853d1b9a168c366841894ef0d2c33dcc8722390d2e2e7834b0a7a476a1a5c67b000a173c23583df23fa14f4610834b14ee311a6f6c63b06ad35ee93f909105791eee29e84f91c2d1e462af8ec28cf700142e7867b00a6354c159853d08ce1e4233dc5cf0cf6040c2af8619000a16dc29e8dcd0b4616740d784671c2e1df46bd87ba8cf73f7427941c5800a35ec3dd8df718be37b46f980c303e6071433d8e3b11e925c60bc83b0920306ec93d47f3942625c450087f313cd23f6480877b11f93e9e23e810c9f37252423e892a9eff11f45144f51949a3954086499984ba3f0c9684981930247f42d689b3230a26627a1c55316653cde2c48c469b832ad46234c878cba041a4aec10d12ba311a562c5ad0de232242f78ac49327115c64344098812264c6448aea950b3d44378451d84de077c54242119b82147404f82109e63340c1b4920e9bd337a452c4dcd8a7a13ba373c44f0dcd23be6e688ee9e4f16f42f6906910be1c8447791590aae23a221ec43d240523be477855b12513b767a189829c5349544d94c3f9c52257a43ac7ab0749029643a8958813301b40348099014a30fa288c0050a21269e4d391f684134144104477d8efa12ea1b5c46506d538a67148a708473010411c4e339c662542465c45511953a4e2ab8aa69cbb0c8472e4e338aae24aa4d3c4550886269a58ace931c66046c65848d991b211fc58a4ea7966215445924b0da01646b2447c88f08fe26d2469c8d308fe2c32732cf851f763de272dcea702ad395e0c59288955342443b0438b95520e2a53cca790ec20baa55ec60109720da425b47ef8fde2af26f4caeb1baa37a45194e559452120451948cf947a11ec519457b8326061446744a5894a12342bd42498772092255ecabd0ab626f2701c4811571020e83980829abb1fb405a4cfba4ee49e263ec11b1cb51fe63fc89c686a30d4463e8c6299f333fc75e81211c05227644e8cfb19f20d3c7cd4cfb86b60d0467d4ae5992635747574a359baa11ec36549a595ca269451a4dd595d636e66dc8ae29b932c942ab8ac69b8344a41234aa995522b7c18d831f15752aa618e831f155135c630a85e69abb0d0c7584d478b5e40ba691d22d08e9347e67a8eb90236395a3fcc55916491bd695a824486c71bd46854353a15237521a8cd470242046c6e4434b86a20d2c1a940dd9fe60d8c3fc80dc86a30d4c68f835906a2348a68fcd0b06be3ea243ac55112a11ffe7638d0b023639921cdc17b07350d866ae87ff1ae10d56263887486a70d8468f835306aa349a68fcd1f06b63efa63ed2dd18f9004602d8010860340c48b183009a0f10543cf87809987370454c43619f56) (ReplayFast.packedGroup 6 0x22b67a4903122ba0b0405781129157156447848a78b9616d476f82bc91471c7453e48a181d2400c089489b8cba4aba448c5ff0c0e0c22445cb1708fa2b1a43fc5a30b4e3a7a43ecb2f12e21df242bc5af090239723f7c5590fdd101e0e0829b0b5e101c8af48318bda4aca413ce910ead1fbe0e08d468f232c5c7f38a9a8efb0fcc69147759b1625323b2d09b21dd1d8626988e68ea735b450740ab9e6602aa0f0c1e11e911cfe035806d00d2392412646e7a13241cc15f46438d2a1a842c340b98172190a364c3d920491a8e01487768d13428401a90a502d119ee1b490228c57037c9274029805234722c3c6ab132a0b4a2c1c24315f905d60ba87608b030fcc252457f86d21052293c897090627ca225c55912e506460088191157206440088fa30afe001422588310a4d15fe0c880111645149e002844b021a06440088af884231c8439586950d421acc4cb41b784223e720c8c67b036e228c0db8191000a15fc45b858118e6149c07d89248b0315445528ccf155915fe4ef8a0f0bde15442bf41b7832200142c085f9036e22422c0d0690e421b5c34a810d0aa2283c5528249116515fe66889e0849303ec15584db18b906460c8808f0cf6155c002858118e615fc737848509022304451889b0ebe1d8c2de8e4705c6358c10284b30e2a18ac0b282488b03155c450810d1442229c52d8a6f1fb646549634191800a19ec0c8457f8aae31cc002852701de44742ab80050afe0c84086893a8323155c448810d032215fe2d685870b0215fc8b9435786ae281a293cc610afe162c41344e581f21dd2235c9b11c7910b61518eb482df09940b7421f8bf2087a1cdc5ff07350f9e8c9876487b7120429341b1840606c21abc55713cd026673788f0811f00141ab808f01320f6c639896087b7155c5644357811e0044593408f813200441ed846b011e3e9c1ab892a811f02641ed808f147a34bc4a443db87b641a4390869501320044520831788461aaa047c31720d21c8435086950dee0264047801107b6193c2168a41122606fc1f386f724121394364831d01de0c3c511442d8c320b6435580ef2576055409782d305c2354c11f8ec887b741a439086f70bda02642c1868907b610b2344c9371a5e06fc9048a308b0700443278ab9021a120456e44a5a32632646ae43db89020f6a235c55706ae38ca225c0110c9d10b649583e79a5e06fc9048a26862f0264008864f062e0f9c639892a87cf31cc086848511090c5e55c8fa3062d0f6e2ab916486af34bc51443178b7a17b4327885e836f31cc43e810c83230c844fb4099942e00442e7913d01320d5c50789e720d21c8437b91c3241200f438491210e521bbc38f86e11f9616f493783171402241423e81b708aa27ec252875709160f9c2b3856b0e7e06440858de308590d5e04c90690e421bdc4f383db141e49bc1ab43db8b7a1b9c4f940998022281a047c0110b06023c04c87ef000a39bc63988f48133285c047c583000a02641ed8e3108d6004422580051c621a2404788ec8d1300147188d2f1305112e0028e31115e112c235c8e91a5e25ea225c0051c6223c471890690e421bdc69781bf0d921394077831d061e25e21edc58312e60f6c4f3844b08fa2802225c00520d2112c39043db8b0602644f3890512e6001483487210dee0f6c1abc87913b9026600290690e4217b42c1801106ae38c404c88ef08d502660028e31115e0262225c5ed22b10d5e3448005089641a439086f706ad1a2600285bd12d21b9c4b5458380222c9c00889b9140e004400290690e421a544a8929d1481112e47785ed20d21c84225846b1c622412235c8e911c623ac2409164889724a449984811e4d102665383431dfd0d5e8d489f30642279a04ccc73021a25ac2408968811f11f47934011811e35a40478689011e004404c84c70b9e0b2c1ab842f244a10542d384f10bfe173426390f91d8a0fdc0f18a7905822aa408943578022023c00285d70e561acc39086950132173426383f31d5a0a6420c80ef054e24141ab8a17139e36544ec43578e421a5441b4275a2f60fcc4034099811e1a2400885cf011e00148fe888b0bae1c7c7e587210dae1a5426385b705220b2c04c864b04ea16f427885ff09aa119c7a58b35131e0d5c42b8f5086af261c24089d500a228621a5c48108960c6c1ab4099a3fa0d2c04c427595d612044f3892f145a4a744ce40998bae1c8436b8f370811023e047809905ba09d42c140998132392c235463b83763baa235c099000a175c390872308d61e4213ad17d1331026604780110b9e160c04c8459061e466407f80fd0596168c12e84f10bfe181c2e9849704ea3c140468e5a8ba7424425b40998022160c04785d3013226622e9c583000a264c31d91fd1492217c1f9911d01de18ec2e9871f1f961c84384877d0ea62c1452686a3142d1d4e42087528efb2bec52286a314191d4e5078e3b148d160e93b808f002216dc2e787530abe0b7412e85a50b3a132c28e82cb0b0605747a481110ef9147628e8f2c8ea700440028de90c761d4c52491fd188e120402889e68ea747f47a847279db212ea382c2cb1f25084601f8210811f1c14217912f011d1c1604780050bae1c8438287530e4e00442e7854f23fa13c4165835525a11d4e0478705002200142eb87290dde1d4c43f85ef1b8121fe507887f1067)) (q (ReplayFast.packedGroup 6 0x77630385ff03ba22421c6cfaf1b660e347de43f9813e09b47b443cd86b206321e4c3c9031901de1d58391067a01da055c2fb00720e44055424184823a5a05fd16f0d45016e02d818c80ef02fc1e6807684e7194c0964241997209cc0908def10de0fe412084450762040a222c1771c1e4a7a1fccb2f10dd09ce74b827319710d761b7818c84e721bc09090951bdd090643781210e3a37ba0d2cb890c11029e45b88cf1e52069412080a7144e22d2120c4d5048209cc00280a7042617d42fc835d088a1dd42de88fd1cde49ec1fc899e86bb111c120c4b304823e3490c80a7042616dc13985cf05b61184268835d1245134649888a889672d5c120c2411e51111e139868922b622da120c8cf1a7a09cc0538241161e148c83487210d2a4a7445b42419a7a28d4139847b1e4209045684273916e09cc4758f8d0b6e0b6c30b90c709a909ce3448f8d05b609cc68c88ea84e723ac05381c1119e0a6c0d2820304e60b847e7427384e609ec1648576888b243423d890a84e70a6c05381c104e634c2198cd3123221a0a0d2cae308f62c4a0b4c6170a6a1cb2053cf8d09be135471480870ac2029c2cc896b010e158416d828d051636dc57e813502d20dfc85940a7814e3e3426f84d51c52021c2b081c705b619d422285a30b4a16744d081a50dce46cc145887702d204dc784833109a111167c684df1c5213542b080870cea029c22381c7096617dc05980b106fe29bc22285cd1e0117de7c684df1c5213542b080870bee19d6428896a8bef029c2b082db1b6e19fc09a87d4896738a426a874d09bd05660ac81ff1d350b4600284b285130a6c17185f50bf217dc2e18567098a455416887430d4219d447d83e90511137e71487b309a9099e26f81b504cd216e0bc90ce8f673e3416e88b5119e1ecc23d8b1914f228023d9c2dd13e629e4575468995ba11ec5854447888e09b434444479cee111c8d947a78bf2216c3d945e38b92178a0b4c1690f4e11ca0e3c94d14f6021c16e913f1b6e038453f81c6929b0b7404384cb129929ee03790dc85e344fc07786ab0d261a5481a86ad05e23fda53cc2e3010e29e435686950d421aac73082d294f3420c13d8db71cee04bc69b4a778b6232ca537c7ab02d1296e2ae85191dd23894713440f8dba103a528c5b322d5160e2c181cc8bab0ef42ea4a25a20e3872477c5af11dd26ee00b90c88a771f8c91f4445888a118429d4991806a3bca4bcc1cd178218b63168de092473c240e5462d8c5a36ec8e5897491530e840c6462d92a636ec4dd418d831a2a6c0028a9d031a2a6c31689dd031a2a6c83487210d2a22a40da9063144922a64ee818d153616f40088a251c7603bc01b80511505101e9058010835b06b435543738b9225e20c6c9dd144a101c546818d150603e41b9475183264a021b9c7b11511063654e818d13220a6c2038a8d0b961d4452882c9235e14641b98a9319522a621b9ca890916139c54b892324361a4c7e59151153106362038a8d031a0dcc54e8f450c2e22a21b9c18d080e2a3454e8373115329443a8c193147e2a221b9ca9d15260b742d9861705921d4454488bf08fa1d3453d418d8536101c5468373115211fc07a86ab0d361984377818d18d22a4a0c6c3f31152157c7be818d14a128fe6928610880f2a242038a83108e28fa203c9dd01f20a6c153869b0dba1a4c81a8a9d0c2a16d48c085c5235a12044548a7b046e264452d8a5105b630e454c910905c2101c5494a5b85364a1c1018a98947f294454e89dd0536248c2e58dcf0a32185417192a30ed626444548a991e8a3504549462d953a16f454989dd0ea218b2124c6d70d2a374c2418248945b06d404746a98aaa080c35486aa944f09fc511c1bb1a62430494e4a2192e2299a4dbc553136d286e359869d0d4e265a0e3c1c9038e00aa4ebc5cb05950c9e19e863f0d721b041868057064e13d464749898b9617a23b3c96f03261d863b0876713ae06ec4c448cd919a061c7e68a60933f267c89989ee9433203c54a49f7903e10624cec0050b7a217a3abc99d06820d6c64b47478862122c23d83eb0eae49843a187470dae1bbc924918693e31864884482b8b6620aa4f6c1031bad278607186b48fb731e43ed89e1193a048c63349e18fb6312c62749df934609fc52c49d584760a424d8c94113573f2452e49a799a63d3c1a18f4c933b3afc1a78c9486fb0a4486680d106f9265605990a686fb02cc1be49938b9635c24c7cd9d18760d0c6cd498787720edc7c14981994e1364674440988123bf2022c0ff008925ee151900690ff0a6c355869d0b251c562cf887e833f001438a404d809a067a4bcc52f0bc925c64a8827f137119c65978e4884b7132c4949198833f067c12d867092d70b7456c49698fe613aa4aec45d203525362af8f9c925f480401581c91c4d230629a8ea88cff0b6433f82ff20860b9c46044cb8abe132c0e384f09253168c6608780924f172c30a85e490f7172c43d4925898a3e3a480c3f30b7245dc90b48f5943629b2477c5b10b6627ba3b2c5cd0ec90636897842f031923b6070802a91d72c5c23d8ae890f7185443d48e9837e27b2133c68f1cee099c866902291cf06fc81f48cb9522405421e48c1810202d245fc48b0b8a44ec38c48b7a4b2280245aca6108f62962459c27f12e522be457904711e122be0de81c11209) (ReplayFast.packedGroup 6 0x241203bc03900ed0156023890500aa257c0028879031a115c8978267036214fc3ee84af1a3e2cbc1d84267928206344ab853d1f5906c61f98005098e43e4203829918fd015643d80478886246c023893700aa23c448280f912c22564489829b0d560b8c0d8869282a3244c68482e304064ac424492a7025e215423b405582a20b7402389370886246c30a89051e8a254405280551256244c53c896080ab03e4240832114ed011e02a81510b96011c0e384e2808f01540a889590b96373c28c890508b618544a8826712560d1c20d894107d213042f7890501de0d84023818d2056255c43f891286c31bfc34e8688868f116c20a426792b2254426080a50c2a0b7422182671faa1bfc20b89130d3a3a820a8c4430595015622188f1120a0b2c02a89510b96373c28c8913053632a44ac40558b96373c22d861508860a4409d878f0a6a14bc0c689571282138c220832f0a2215746e18017004a068420d8e6721163d9c68885d3068e05444d380550c820d82271cdcf0a5e255c29a818d12821104197845b0c2a12ec4268d111d9630ac73444438aea18944af8443085e2414271893724da00142e887210d42244c6cb890901de06d4047803702b219d2221c62512be24142718937000a2504221926d083603bc6cb89128c4b406c22d893709c624122bac63b0cfd138e4a086e70c4a257c2ba861905b61b94495924b031a10cc07c874d221223c427189508c4b0ff4797862510022212312c3fd1e5e49b44a085751f66186416d8959000a174439086f70e121894495910912a221847dc88f08dcf221424186228dcb1204311431b86360632311c623122515d605287890ae91a8e806829b12251a3e4898885030a017c4b0421d88fe086c10e86628d131aac489467f92be221448280f5000a258471d89128cef03d423f91e08ceb22bc4a8463b910a211c49b8913120a120c311d181128117de29791448bc715447dc45c7800a41a22e0d12f1ab244722cfce2b12c10d461a882b319f1163e7cf892e8acb482c16583548a97336c2f08ce4892b06fc13f88610ced115656b80a709c910f659b82e314e110d65b083f7982a0d0c60643a398f610321bbc02f03190d5e3de818c85ab3b3c7638343193d0b4623e918c859b1c1c628429f87e611d488e91771ee509d629785e284530c3c22c80430599089e2cf85a707ee22b20f5c043219506ae0f58c34833f35f46c281e9189106762e185c7160d066e7b28f0b03e633da0c4c55b0dc905f63118955137a06ec505413d8c363b22085d23f0f3e1fca06cc8c51ec502f605d80bd1d5501660858d51000a01644f989e709020362085c05913e6386c50b810b1402016400285d70336225c29387290dde061c66b89fa8217283c02c89cf000a175c390819b112e149c0ce8c770dae1a84085855d0b6e27cc3e687d1093e3fd44ec8a171c3e34246b182e30ad215ac2a0818902fa0b5409e8494833b283c2f78cba833727ec4e78a0f0216071c4b982030aee00142eb87210e121a8434085ef0aba16dc02c89f30b821dec50084ed13b206741ba819a833b152c2c79287142d066e0e389730aba0e8c0389245044d042e02c89f30b5a1f343e88a0713f610d41f585c10fbe1c8438f86f70dae1c240d589e7000a066c5078c31021617bc26092091f720c8c18c862712e606744e7820319220a7c1bb854a833727ec02c89f3086a1f7c39086d7235a225a086c2e3139d03660868a1680b3285c2f6805913ce0364500847d1aa22672085ca0f000a453a06ccfa100b2042c0088a1701b2066c8bb85b9098e09d488e865d139e0b8c4ec86191e8a40b20cdca17221a1c7c7e587210e1201644f38a0d0336440c9198a0e83370dd44db8a0e81b3285c0cf875307e6042c50b819f05a212241d8819b098e173487c8b2f1fa20abc06c419b8aca16e43a984c70b9a39aa085ca07000a042c4ec85d70e421bdc3508a1707e601644f3819b0b1e273c6848d672559066e89391990319042e0028a0700b20d5c04781b51431016602c810b186217dc50b4059821630c402c410b8216285c2bb82288217066c507855d0b72016463b8ff50215066e44b89fb1402115400285c10ba21ca4377843d142d042e4ec8a17112e27ec56589ce80b3285c2dc81c5221a3134390871f0e123f2c1f9889b00b2281c2ae911d141e1e9c50684c7237e09d202cc63b140244bc22c81c513ba27ec88687210e121bdc2e787d109a63e9418a8a0f1432470c29f803d005e12bc46d9103076212441ba8b2f24ce398c6a5856b033601641a1810b1cd918ee44b847f08aa31322fbc00520d21c8438486f7141e08a450392091f7222ba114c7d30fe6482c0da81c712e616e400290690e3e3f2c39087090d02283c4e7810d040608a403883f322ee29fc4208807141915de5078c31038e31da291c8b31209040601f80e1029604020acc2dd010e056434744df99ee07b47b244d5a5aa33da268ccff18fa3af2259c54108c30b8c0cf41bd91fe06f44b64099839a02644dc8a070596134204cc4d5096622bc04c897323ea203a04cc4b309aa026445781cd0522137c4ec88b308c1137e25984d51cdd026604c890489ab001425944d18522288431d895089670a4461f81cd0c5a11861658eea888f38bc653811b1d1911166f58df503e6315a073c00300d201b48b380e70f5d))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee2033c00d123a1fd2006c06700ca1a9438391210a9a21743e887f510a621b403180650abe00340da8d0c804f009c436404788b21f62013c147004e011a056c0f915ad011e0318065008e21cc40487f520fe17144214047909e21cc2458842804f051c031806700ca011c16e8e67015a08d40138e81029637c4751819502463d4a0cac2dd0c2a0652013c5b50c2a08dc16e8e67046a39d40318065004e08cc23684710936044c70c8e7f00ca018c73e827124ba117c8cc885d03a23a1474384211baa13dc41e8821107e10141ff83da84e3018c03288711d060cf46418811023e204c74242338c2a12dc25c845f10e102b60308065015a1aec6c48d8708e236345978d55084a210a056c2dd0c2a02b40cac45b0d0902b630a84b700c2019c0568d6505ba399c1198d79045e364c10982711b4a0184033849f027635bc0ca81f3188109c62da846f04e2172c37a40ad85ba055c2da8615046e39d4839813508e219248858b2f096e12e422d83bb00c20e141888ffd10ba0a5c421841f015a357a20fc061083e10946d58da71b5e368c22f8dd51986182c18f8858852f360c6d885011b59011e3e886d9052e011c3cd872d01de44b2023c7f500c6019468681bb008d1b663e880f90e5a1fd214bc06300ca1e843f28d0d03761e0a0a3c2970c3221b480d845b028e1b6416d86850f421e6407c872d0f351a162da8e67046e1a14417848110491b6614b886d0db21f440a386190e7e0b643a687570ea91cfe03180610e9e1cfc3d247578b6a120434286088eab018c030875d10421cfe5868d048db30a5c436901b08b61f0c3b180f50e5a1f920a3d01b08b620bc3e8901b085e051c030806501f21cb4650875505b61b6424086851ccd1b663f482db0c3244243f041478906051c32f90050db21cfc07d8c648e7f46b43e341478906018c03080f7028d1cb688a891c852f21b414b806300ca213c3b887f510ce11fc3e88c590aaa154c39687ac852f185c2da82db0c12213c3fa86850fa211f448e88250d4a157438382968e5b1d3441247298b9e001473784168e4b27d421b89fc8dcf0b9c6f3424f8faa093a107c20f048d093e847824e8dcb1f5444840c18182031c67241cfa2d2073a36dceaf1d72136474642f99e5a0be416346a3915e26e2271c4e314011a3e2fd900d0d3a0a6c155891503762612345d2131c451a2675392c5038e487a33fd075061119de5c186088ceb068450141ab87be22a20cfc19f035630cc0f88d74835707dc0d540dd81ba0632320c1030d6a08dc712463b813e424a31ac1bb037e26e2226c44d031918be0df851f110d18962df81bd13f116fe0df85be886710cc0c6462390461ad22e9c1bf21f517463ee818c8b8f275c6e745bf837626a22d0c2ab082d07160e292768b2748743924575827e0152271d0631479133e25f87ee8957172492d44a99a420152207c1bf055619cc207869a887716cc34584dd0bf609ec0da86a71dce091a1f4cdc300210e4e16c8fee85ab155c23e871682a31bdc0df884a82933c8c02a40798eae0b5202ac14500aa01e444284e301de24140a889490592406c489842f0d561a6c32b86610dde040c0c38677025a2574097818d0762122476884aa828b01e433f40ff80f222140a88949030e241427180ef0d12138c077815112921a6c36e80ff099e24da07fc07900aa03fc0a2874d0cfd051634e890500f222140a8894908fe16cc0c8895f028a38cc1f4414580aa185c16c855f205103fe27180ef00f222140a8894908fe1a6c3308145025e052434e872b0dde010c07f892b08760e4c254846b89120ec221dc69d120a01e44428151129211fc2d983e99f6617ea07fc90500f222140a8894908fe138c07789610bda1a8c052805512c2158416c90e91a32341c880895e80ab015403cc91302a203fc7cd84e301de24142f8829b00f2403207fc9051226138c077815112921aac3498fcb0876257c07f861712362584308894081ff241427180ef122605444a480ff126e1ec44a040ff8876257c48284e301de244c355869d053617c44a080ff08d61b6c815895107d2164c4ab40ff831a10ec4af85cb0f1e2d9407f855d0fe6240427840ff89c603fc21d895f0b6a241407789130d561a6437d878f12a2073445588af1176255c40f83f3120a138c07789130d561a6437d88ab115e22ec4ab88f105361e3c403878d12b2080c5a98ca906b6328a21dc91309c603bc48281511292001421d881880ab246c4428055120914460c98a3e844f089c20c44e3a23a054405389370c462412267ca91128102ae19e80aa836316740d844578b723fd2227c4cf188506762df819c82cf059c66244438f3e3f8a20dc2dd0e7d105e02c8a14881b45ec05343618c6a23721a3d2411dd90a26960887484cf17b431741b18b2e16820a8c905008e2214221891b00ab03d434740479226011c36f869d00aa24dc1a386ab1209011e0a8895f008e110c48d896100aa24dc4c9845f031a25041f5842f068e461c2068ff9063e24ac4a8921512ae244c482828912b105460238055126e25841a385c70e421b5c0a8818d000a24dc22785cf1282119c1338ff917ea3e4c70085cd125614fc26389e11fad05464b084431236015449b83470b8e1c8438486d70d42113c4a081b112560f5c8c385f9204625640a888f0868f03e448241b19ce2) (q (ReplayFast.packedGroup 6 0x166419e89eb051205f42de83f9037a034c47443f98b7a009c38f86e10b6e16542cd85b90c0616644fc89ef01a70fac0698a011e621f04244842902120b1c13484a4867b16e428c85b7037e2b341448ad502fa03e471d8774851319ec89f8bab16ba0a2408d8b9a82e318142dc8f3d15f904460b88110802b00542dc810309f22cfa00ac0150b72040c30285fd0c060cf45bd867702360dae15b8b78867b045c090872d174900562dc81030b6a0cf400a8465029e2eac0908b86867b16542cd85b51b7a42241654015811617f42dc8103067a12e42db85b50c0605e48488111004a005486f82cb06d609b41e286d10faa033427d808f118a1cba1b5c5b70b2e16542da8c70867b022c2db85970b2a17f42da8369096e1f6c0bc803518e10a2630285b9165e18aa0b8cb4d174a18142fe85b90c061d5409081710cee037c19e4111974a18142fe8603169a1d54090871d0ced022e088808b000a2eb414486050bfa180c38e81a502422d82088c5b9011618142fe8603000a044408184f9034904460028bad0c0a16e4088924f02e20a22088c005175a0444144c783173904765cf86050b7204843c68b7d02e2044419e408b85120dac83e86050bfa022c18181770ea9022e2db85b50b722ba489e80f90a3641f42cd82f707f23c9404581030f1e1d74355869b0dba04745c58b4303ee047c26c411d8b6a03e43ae86ab0d361b742db811d168207dc09384d992a6250c26c8e88823b16d42dc8599023a046c5ae87ed08c9022e2db85b50b722ba489e80f916f6022c5bc43f98b3205c40bc847486d716d430285fd0b72180c5d68783173a05c4088924f020623140d242898b6a0a242db83f90c5a1d8c05a836b0a361d5a1b5c5fd0b6a16e489b83bf13220daa1fcc28907f21d8c05a85b50bfa16e43b8842f0e4e053a3b1c5b504d20a2c16587628ee316d414485b70c0a16e405a877920e2208c35a8afd02261dc4462877a8ef316dc2fe85b50b722f045de851b08ca264489b43f987f20a262da85b7013e027405080cd0ef20a343ca82890c5a2e7c5a287a18f1a048438e8b7c8513180c1444779813a16d41658ba50ed204843aa871d0ef11e6e289851a8ebb16dc2da8a4313a206fc48a43f98b6e165c2ca85b5214642a4149875d07f2146a3ccc5b5158d0a26144808e8f2b16dc8b787d503991e3e2db878f16822d0c5a28e4101151e3e2db878d17162e7c08b8e4116f51e362db85b90242046c5bc862317191d563aa8b928f07046c5b0477b967e046c5bd47758b6e25fc48781bb13991dc62da85b9173a0a5c5bc47638b2a166c84e475d8b6e16d44bc47578b6a07445518c288eab2d3408d8ba48e9f16d428d474b8b6a105c0df80fe8e7f2c842b38b268e5f18b45be472d856e2e2a2f5c561010e27fa07bc0f71195171e2e385ea8e0f0b8c2c347058a7a042a36cc2dd14f11aee231901a8d4b4a7402a468b804e1c8436b80050d16311c2c4915315cd1a7e39080268d0b354483185d88d07119c38243e1818e15e2017c3e1005d138e4b784e28c93286444a441b88361f52323c1470a79082610486648c4314d41bd41fb8f7e07ea30ec5dd0bbe349a2c8d00d0b222192263c34d0319101e1fa90c4828f18842ae84c700b2009c3908695028e384c83141478c4218740e38983080e01642e78146880f0164203893d1465188602c80270e421a543108011036a418c514462180b2009c3908695002206d4831840709361b5c5198a391ff2063230ec40700b2009c39086950c4200440da861c8c8b13e435546218aba131c709840700b2009c39086950c3b418c69d440780b2009c3908695098e101c0da85cd1d5a169c14c9064801b003470545d7801a378a0b7c00d02dd024e00680928b0300343224579801a4102007c00d001d159600686208a9b003430e4097801a025a2a5c00d0c8d151e0069066850b00341424531878a062a27bcac31336080c515449b8a62353c24d83bf0e95126e298836e88db173495b85790a19106e8b7841a883f3b5c88e4405a21214e21f0c5e10f790eee15585f90d321bec11143a18aca00da1a2c54b19c10cfe07c8e0c867b493c08143118e5e1ad2174c34503190a7e19f818c852f0014462423587420db40c640d18f2a0aaa067ca4b053e483c16d829701de056c0678235241e03441f982e8853f0a7c20b42e999320f82068cd03241e0b6c1eb8467082e0ba40ad80ef01a10ba64389102853f2ba407c80d114950a5e20b80d18d561a6c36e8693206a340c9078297053e03440a2429f85c2356c16940d1a41e1864098827b01a20ba459890f3144604bc6e889c681a3483c30c813101a208d414f8e7885d303445988203138e0a7e1458580852f2c0c5748467230e0f5c2408ac684e32e1c59f811f16f108d630c92c8846702bc174915d0579088e28f90ba82b303bc0ac407393d222640398974832b26ec02182cb0f12072a060cdd90a8d02f606080bd1ae5048e20984af0aba16dc228829f029a11d2006c00d0246009a0a3c1bb0289048e3fa87210d42247402c800c80cf040c2dc8d60804f00140e285d6801b051c4048027001a1eb2013c0270fa201960dd805480c71a7c84140278fa2009c030c27f00a9009e013806100ca088c341900501ea0aaa006c00d10e5009e0138770801b219c0a3800d00ce018c03287b52236) (ReplayFast.packedGroup 6 0x1b4c14385710ade345c1e78553071e123c0c1914a8093008c00a80090b6e16d4024805d18223054284853f182e0cec02a81f317de2ee433a82b1056e300c5b88bfd172e0e440b5858080bb0054004805d0a1201a660d835c80bb084c01184f5001216dc2cb85950b6a143429f833b00620174607803300ae1afc116863d0c72435c0928b770cea2f1202ec01300123ec401184f50b6e18142fe85b50c06105c02a81f300ba2ecc5f6867501162db4034867680bb084c2db82b1056e01745c68b950cea022c5b38b7900d303d403b405d84b216dc02e8bb517f619d40a18b6e80bb0964024816b02de16042eb800d0752302c1c3830b24723012018c0131f6230746038259001a2fcc15882b717fe05ac5cc4023802a13d4004801317d22f945a58509018a2f8c5f5834917ba0ac415b8bdf172209940b5800d17c1005600480130b6e180c00a8be5006219d45f083a500462daa018c013002a2d2c2da8bb103ee051200ac01500122d6c2db860300aa07d45a28675074a2cf45a88023872200143cc401583f20142004c015001209dc8304009801214642db85970b2a16d4286851a802b002428c85b70b2e16542da879a8013008c19d803106d22d8400a806d00262fa45e081250c621af400485b50b720174257846480bb0da460a8c0d061a0cec61283b5066a0ccc27a8425173a044415d811c8063008c00a85b70b6a017460f8bbd006214da02ec05d0046002400a809300da058419d814f0c621af4822811f0676004c0348be3178e2f8418681e9012901a619d81f303b2034c5e4830d10c61ff419a8bcd17a60edc037806917ad0586004805d0562049c5d2414f8026049c5d18b9f024b07cc3c2411f86762ee45db830d10c61ff419a8bbb177e0edc03780691789024e011837109ea049202ec5b50b6e2d847da802316c22d545a88015168a2d740098b4b001216dc2cb85950b6a01745a38c7104f2024c0f384b481270cec19b88630ffa1b545ac8b5f07ba05ec40e405d80120ac45a64023831a16dc2da805d0a7e008a02ec5b70b6a14fc5b0400980ba00245b083691e71002602e80090026165c2ca8093023e0cec1b4851317d207cc06190d10c6e1a440a78bac823f3ce45fc80130c0a17f42da86c481a7004c5f181d91795024e02e80150b6e16d47e28bc080bb002427a80150026058419d805d17622d145e08bb9177a01b45db830d012618c435e8335076e2f1428480d3175d024e0098bb104c22ebc08f8bb3056e2e3202ec1610676002427a801300ba2d2c5b08b4f16aa013c5a8830d00aa079c5a3850916c60edc19a86c100262d2c0b88093168505c60b18b4280bb00240b0803100ba004c0938ba280bb07cc02a4031867613d40098c1f16ba2f9c609803103e6030c604805d061a18c435e9045066a0edc611850917a202560cc809482c316dc2da81610a7e307a0b0c18d02c206341ac834d180500260928b61002a2f04600806d00122eb20a7c01317d2300439c904d17b6084c0d4400982c6004c5f4825703e6030c60a802300ba002431b83b7075e1a446148c190e7219ac5ed41258b6e16d429b406d80da2d4401e8b44823b1dcc3cb4117802607c40f78b4a80d317f413c814e802b01a428c80150b6e165c2ca8171022e04742898e4106d5047608e8068822f005403481710a3216dc2cb8595022e049459f41718a32004c2db85970b2a17f42da85b90a360a5c28982b102620b2a092ce410a2604762db874e822f042408b811b16f6001428c85b70b2e16542cd85b51c82144c1638b2b0ee604461df873a80d301a419d80150c0a17f43018111023a303460a8033061a04940d28117173a0adc0b841bd9cf607320b8c01317d2030c60a85970b2a144c5ea81ed0c3e30a40b8873717b505c61df857c824b004c5f480c30b6e16e4720831102062f5435a82130276098406a8633047a18f45ed807504622dca08ec0690b6e16e41b48823023a1ad4092414f9c8a14c2092c109022e09c208ec5b70b72188c2da85b7002a14dc27a8069067604745c28b790066004c5c082b701a62dfa08ec5b5002a01a41b480130c0a17f4165811d05660c1208ec125173504460348b6106d22d742db85b91e6a188c59f4069831a3ce40344015802616dc2cb85950b6a16e40148bdd169a00545fc853f0a6e0da419d84f517de2fd408882410a2e07b41bc83af17e2200c1eb83c2822318142fe86030116049433b40d383da09540ed8260802b004c5ee81f900a9004e00a80d3002616dc2da866916c1034e00a80d28047008c1fb40d3802606342da85b91516119c604835b183d01b60198031176d01a621a802380460b145aa402386820d3c5a840159e72004e00a801300da008c0348c2f22cd022e021879c80a316d40a24015802a05c40288b45173e04743d04051811600542da85190b7201440de814f01a6044439241bd811600542da85b700a218b414485b70b6a18b43a580d2822316d42dc81bf1272250c49680f907d60f6c4ad40d38b6e16d42dc8af715762b7c50484812302290a028c1710b6a044416585b7011e034c0a7828900a206f40be414f8bfa16d42dc842f234e053a0dec5bd0b6e16e44818e09126501462db817d0b7a14640de8ad51c62014447241bd8e52238a069c5b502e20444013871f0dc20b2c04785b905ee16dc2ca859b0c06))) (q (q (ReplayFast.packedGroup 6 0x55c0ba89e3011e044c16487b6811f025416d861902f6023c0ab817513c619a429f838b02261ffa0edc1db0442198a0edc5f9043e381c32f8661200a1ac4155821d05e907662d9873080c7018c47d41d7820613e46f241bd8ac2022a0d3c1bf031a14ac18e8f11034e06fc0c6831d09a61cf477e41af8a0e142c03641a7831a06fc18e81a7195506a65648481160a460452641a79e1a0d3478741a5a41244e459441a383da01520cbc5650d7d060e0a3870482b3418c35581b502b10026004864083030024107417b8012160a0b8c00924e905be004871482db00244bd416b8012228205bc009016d02fe00480be82c30024325414f80121bd20a1c00909d9048e00481ae81d30024074411d80121dda088c0092569038e0048d2c81b7002411b40d38012038a062c0090f4502f6004845081730024428408b80123fd2043c009228d0216004824281030024304406d801216a2022c5af1a35002e005804500da311404c4045a25e0024040842f001601b40e6895d07ae45ec88e83f3008a1e8c091831301a50116004895d010201b428d83d907a245ec373911d008a0da400581cd07ae21f40e88283010a0b6c07e8087020204d468f84d1162a1eac867817d12de09448818397070213fc088802b017a05b4246860b032e077c2a3845303ae3cfa043c3f302ae0e6423c4085885e01b44ae800b01020f5c0914045810210bc005806d039a25741eb80450245020e157877e80db0204041917700d9020e6e183691c4d01b6040879f0016389429d8369225d002e04083d707fa0e1c19d806d225e11741b482cb068e002c09d80870106146c67a8f791f0a368418680b88107113c06d80832365002e2b092c105960d1c045844f01b6031404283990f020ce400540c5889e0b2c1a38083018a091206dc50f2199022e165851b119a3ae2036d12f010201b404382d90ac24b041e8911d0bd634d40ab80fd026a093c015406d8102022c16c80db018a44744dd841305b215841eb83d100da0ecc7ce41119a5639cc08d8ed4818b1c4c88e408b81020f5c2b092c107b20f4437384fd0996110c494841506d2476c2c7923f21ce037c070859d058e4574057877c810304742b0902325820e94042808106da10bc22e845906de226c08885370996110c555810101be022c16c83930286031412e859d05f103160048537088603bc0429023036a069c6b085bb1c2212240628aa3029e1684349869b1f961bbc306902711c1053e58890110551050e0d8920b04661df2045c009023a02042b083a506da11741b7853708b20e8430d8242810300242e69219023a15841d28081010a4b0481b9023225e44741f98c4525420dfc41684590f4600ac06f882302860b2c045842c82870b6437380db05820b1c17e907311610476004917b225e44741f98c4510f210bc08e921906261e8c5128123949247d41f9911d024600140138c470e421a54271847f04161704324412386720dd476691f501de18b40918a4b05561a3c34c888f11b20b344694123941e2824508919d18a50476091887907e644748bd811d1a261bb4905810106fe1fcc23a903309390476622811c824745dc0da911d01de21e462283f3039a422c48092191a26296c2dd810110fa11d42448123024b170402c412383a22a8c08f8a1123a6293a08fccd91d4a046c72140c5818a009a08ec53706dd045e019803d191904462d384a30f9d022e1f9901f01160ec4708813881a7011440f8e9480431c7401081128193048c3de40c58e421a542d040958012186411b40938b961792045c18b02e611d2036c47309623a2a034c6ad05ea049c652405da546015202bc2e30875011e883804680a318f42a54049863e0632018c5350b960dea011c00507d23a7401b401d867e1baa009cf7719e60d0c7c1400d81f22baa004c5b5028a00c4011800d00120074009804916b62d1c5a48255019616dc0e6821309ea1da417686650ca21a3414340498b6e16e40f6862316fe04845d040138062004c006802300122f945ec8bc717c213d40098be300ae03243614031801a002400985b70b6a00c40e681a3211a084c86f802d00a201245f28bc716d62f8408b90d707222fa41938be28093014401881a321be00b42db81cd0426423400680090b6a01240fc81ed179e2da45e48bd521ae0e441938bca80930024018908d00a2068c86f802d0b6e0734109800d0b6a2d6c5a38b3d16a2045c86b839116c20c9c5aa4031801a16d40a2801d806200745a281ed175d00760f9801c8063004c5a58bb103d22f1a011c00d002616dc2da85370a362d845f48bd503da0512006c0130b6e18142da8603001a14dc28d826f16c22fa401180311782091c0f988f08063004c2db86050c0606840de40238b6e084c0e6801317d22f0410a8bda801b16dc2da8049039a00345a28015882e18d402a400d8b6a16dc024809905da0734011801509ea002403485090a7e003419d803118210036036801300123ec427a85b70b2e16542da850d0a7e0cec1b6842f001a305c6078bc500ae42dc092400d8b56096402a81f317722cec5db8057001a1b0c36086910dd21b4c14385711a2e0f3c2ad838f091e06048a540498426008c00a84f5001216dc2da804916c2142429f8b6316b6096419d8b550756032c59c85ab16a20db402b800d085e1b0c36086910dd2) (ReplayFast.packedGroup 6 0x21600292c480eb03e472f4059800a1a22013c005138d008e39f8b1c802326fc13f8a6a800b0294002400f801611a2002c005004e1c8400780590d2a19145194005800a01640539212801f01640078005014e07143458a49004e1c8434a80a70b5a071c00881b50d0a1bc2002c00f012e157400284fb00e24b0404286c907ae1bb405d802300aa173c01387210d02105c03a827b0b3e354c90783c10dcd01d691089c9037608aa002c5cf000a003c0a380970a7a15740e2808500ea050c34140858176025c00785cf017e0214005911d0f3e051c0218e250a7a14ea05fc0230176488402a85ad017e009c39086950de2162c2f789c52436284a05fc69f0bea488446f8dd315d502ee04b8023001e071c05d81c50b9e2bac46f8801082d025e2e78417004e1c8434a800f002206d401190631499008e011800520d21c8434a805500b2025c15581bb106d025e05f807d81de447427c4023801e1e2405f805901ae17e4011807d1a72331c51c407d800a41a439086a10d2a4b1c14d88d7012e2292011c00f00b202fc00290690e561acc39086a10d2a03cc011800f0bb201f451940d7801e016405f800520d21cac35987210d421a542de85ed10be035c0798485004628a405d8a328047008c4cb8a5881e7227c01188c281af16f42f6800510be41a439086a10b5a374c46b88a5113e38ec47d84611c8e10042a182ce817f02fc06b818d001e00440da800500b249ec83487210d2a1a14514834b014a28ca06bc0d7001e157c16e80130b1a096c05f8011036a00140e2805924f6176472a90f681af035c05fc13b001e071c05f40d780b200140078011036a49ec83487230bda16b40528a291caa06244c140bf817e0f5c1b7800f017e157427d80d70082071490c80a500aa03cc14881b503a216f402a85cf03960b2c0d0824109be375437c875281e7157490c800513e2050c079928d1579035e05f800f0aba0f5c90c80a5000a015427880d7028618640798cbf091212e2079c00520d21c8434a875309f20aac71d81bb1111035e00781d100aa173c14882cb06aa066c2228dd501f21d4a05fc00f014a173c323800f0aba00142e781c50d0627c40a18759001e00142e7814708ce1eea052c00f07e6029420c80bf00ea07ac04240bf8016173c7a380bb8f1201f2052c00f002206d40028124811f432c20c400f8176003c520808f001e001483487210d2a173c468841701ea1aaa047c0a5011e02ec002800f00b2290483487210d421a5493d81591459029602a80bb000a41a43908695001e0294503929d137102ee0078b26811f173c04c800f164e023c16e80270e421a8434a800f140e1c1c052c00f1481025e2599286810b173c0428190811f003c5334023a0c606d401140858aba002c7e9407d8016173c0c68005028e14f41658e6480eb173c00581828047008c008400f801e155c02c8c7300a900d64fb806c801f003c56485bd001e134c3278ac1098212a402c400f80fa063402c80270e3e1b8439087090d2a1bdc00280350426025c2fc8315101e06d40e180750982130c0078085223a107c74781c501de0dd41538585053a081c025804f08561f9a042c00f00ea009c39086f700fa06345298a32801f01d401387210e12025c2fc84c1006a0164002880f036a1bdc261807d031a294c0dc81c3062a456c35086950e560e1c35580ef223a029c0de8a59010a003c35580f301ae23ec4634085811e20d2007c0a7093e003c2438211127501d602c8097000a17e440780270e42456c2fa86a10d2a00d403a8085004e1c8434a8059062e291a03ac15900e9025e052809715fd02960138fd90e41025e04b80270e421b5c03e818d19aa10fc02c85f310662b9a04bc0270e42025c9188551148d025e01387210d2a016483181bf09a60294528408f94361d7a045c29d0c4d021649a8249110501f601a800b00fa016401387210d421a540ac87090dee00142f180850a2a03e45184085804e1c843848005006a01f402c86a10d2a056437b85e300e901f600584f900b2009c3908515037e03fc01a4075837e244201bc61b01b500d639480270e421bdc00288af24122702017d01b031a464c2138053073600bc13583d2805b482c01b84150bc20d5200bc65b0a95004e3c480171aa600b40099193006a00b424c801700fa354c028d1930dcd00d61de83dd0dcd00b600980171aa6464c90783dd07aa1b9a00bc013051a0a2c16d808b047e055c8c98135094a1e2c237920e8027004c00b82c905b6004c30c802d0cfe021429f8574805b004c11f8142802f014c11f808a80270b6c04a861902ae05d4009861905b602044f192bb23260fcc64c86e50faa354c15a82e7017e053a009d193012a186416d815702ea4aec4f1818d093e04ec1768105002e023c80d802f095e044c141802d0cfe30e484c82c9083600d4666898f15ca004c7bd83a704be02ec0b28dc7012d00b604a81df0ae60b6c95d8e99011e406c8c9861902ae05d44f18113050606340179097095e05ec0408213005a014c204898f0dca0f9c57280131ef6090411780bb074e05940f482630332333451b8cec805b02540ef857305b64aec047901b232618640ab817513c6044c141818d005e0414016817b042604ec2f08079027e067c20d803505ee02ec1d38453113a01d4132816300a1077e04a861905b6)) (q (ReplayFast.packedGroup 6 0x86c0ac8bc31e260e54492403d833e0164005825b0a921c3c3438d7f234636640f381448073134c1fe81ff040200e46bf8da91b5e00f410a804f061a0bf46cc86b7214642a435e854d01aa039c6d883b505ee109408986ce8073134c1fe8219042e3c4c78a8ef90072013c18690a321520bf435b86bd0a9a03540558f190ffa3c6c073c879093902ae00583fd08b2201424e81131e2e3c6c71a84250155028602c80a50016096c04a8271033e074411e84c5184e028407384ef1e3a168c3f98419019236047c78027043236ca050c059001640b40508f6b215208e41c2838d03bd02867d78059001602841c28fbd02b20e341c489651f81056602c800b03bd028602c800b0166028405890f11eaa0dbc4b2881d071a36cc10b81f4814b09c4189853d00aa029402d8d1482170f7c12f8fb7014b0a9c107408980b2042c449808908d1025e002805511ce067a04ac51b082e001402a828f026901d6057901c80bb0c6c3e44059882e04d4052805d039617c402c8d3e80bb04d42f8805d014e01d405285b100b217ec34e86a7012a056420b409580ba02540028135014e016420b826309b9025602c80a50b6201d409a805d014e071c2f884170bf61a74156405d80ea025402e8417014a157409a828b2302083a04ac07500ba029409a80950192025c1074095800a105c30c8051012a0b6c0138263026a067c1018331111a06b203ac0a503be120402c841700ea04d2130c5fb0d3a009c94e813480bb105c02e80c900b2098472f813484f30b8c2f685fb0d3a1a9c2c3405d882e07dc0528059026a09e402e81df090201d202ec13505e20174013420d891249c204bd181082d016609a8059012e059410780a5056a105a04bc19f0aaa083c0138059012e072c09a814f04f2171415c860f0a82083420b42b983ee1d0c3a486950d421acc4cb8416856b09843d842afa53a06ec86142ad8d4a009a136c0f10af100d672c803484ab17c414d84232019052629785332036211c2f0826d100a1d341a981cd05fe0fcc12a814884db14cc80d82698bc20d5a12ac2b9035d08de16d8b00834339ec0d088b080db01b46fd41bd837a11e20edc0c9039607dc0ed81648457154c5364221846e08aa092c221081a397c09241f18d66279209fc1f1027e09dc72f4251817602fc07f82d10335090e07787f7082d08a62d9802703be121412d823310562484028824e841b090c0d641bda47211d20aac2cb06ad04de4158416826301bc23c411f826a09e40fb82f1082d036626e813480e706d402882330452036412d80c900e5033e3c4811f037a146c138800500a20944067411f800a095c02a827100a218bc20b40cf897e009c8cb841680fb1204226831b082101ee25f82af099d01b662b82cf1bf9014603e80ef0c320b6c95d81dd0592033c00980ef05b6055430c92bb00a203340988309028601fc03d9193056a0ab4237806d026e1f8c2b140518932014421382c90846004c30c82db060a0a4c077815504da09a495d820d165e09542e6811e84ab0b6c182820d058e169428b811f847a105c08f80f904a907761848081019a08fc0ee431f858a0152039c82b00e50c7600281bf082d0c5e0978478862b211c2e34313859a0152185c33b06490bf619d832885f30cec19a42f786760cca0c6c36503190bb61b3818c85cf0cac0c642e5865a0632167c34303190b36292818c858b14ac0c642b186be0632154c44103190a9e197818c853b15dc6a8429788620a5a145c3fd05150a5e23d8826827b157c09e428b8192050c053419588fa066a064c2a9053a002c0c682a705160fcc064829d026a105c14b80548193001420c841516ae065406442af8bf2465a153c29d054e09c40138135223a08f40cf80ef098a1aa420b42a7854e0aa60ef848503950a9e14e828b0ac2115c123429d814a120c0e54089801606342ae84f301120654732429780160634295828f9a86067a145c1cb08fe0592144c31d0319087675885e11d9501e603c818c8323000c092819f000a064411041f9940228f44b784dc81bb0dc406e41eb94021fdc51e41919a8606420e2c00b1e8d058e26085510bde08740b181eb038a07e410385c508fa122c1338e5f0536137438c856b0ad203bc01d8fdf03720b942c983f107de0f2c2bc4005800a2c92143c00509ed01ce0028072819f00140674283800a1a3a13cc005087909de002888a81cf001407340d9800a0362138c005165509960028a1084c700149314261800a32f212fc0050f210976002857a84b700144e14257800a372212ac0051349094600287f8849f001461f4247800a0d82121c005118908f60028aa2846f00141474233800a48ea118c005243d08be0028ea6845700144144221800a1f5a10fc00510d10876002880a84230014406420f800a2c0a105c00515e1081e0028a1e83f3001453141f7800a29c20fac005133507c600289e883df001455841eb800a295a0efc005158d072e00288dc838b00144ed419f800a2cc20cdc005129506660028962832300143c94189800a26d20c1c005131905d600289ca82cb001458b4163800a29d20a7c005166d051e0028b06827f00145154135800a292a092c0050ff50416002891481ff001449640f5800a26ba079c0051285035e0028974817f001447940bb800a241a052c00515d1025e00287891d4d) (ReplayFast.packedGroup 6 0x2b5c015c0030a32172c04985e90bfe1174162831316163c7c587402795de280400cd181147900561be80bc801f016c675400799ce3bec0f98f56800b01540df8a408007001c0018005001e071c123400f800607dc0a78015019204d4171805907e6003c09782430831003e02c800f000a001c2af912f076212c47644015826a053c04284170b6617b439890350de21d0c02c82e311f604bc01b400f801e000c0028059027a001a007c003048d001e01e8007001e005420b8027039601941144015801e01640018417004e053c2f6911d01de09740ed400f801e016400283f3002a1fcc00c860709e1006600380030032105c2d9823304b600ac0ad80ef006a093c14881df05063d641ca8d9080572cbc001814b059636f200cc007001e016400283f3002a000c1d881bd003237142ff860702ae46dc892809f013a3aec2948154801f40b402c911d00b20fcc8b481b5000e005412d800301de03f4007811d13aa275c127908b046606f47ac8f4102960a1c1328d91072a20aa00ac06b0261003e0038059046606d400180fd01de0fcc002811d04b6275c1278291001e00548cc89691eb204fc2bf8f5d071e00fa00ac05b19b5003e0cc80bf020a01cc05d400780b20fcc001800500161064077800712ce19f40da841705561a6433c8055049e016c0fe4007800a01641f98419082a000c16f8fef001e46d4258810107610016003825700b20fcc00a8007005603241108005010e011c13b400584e204d400284171b960152015c02b02ca016443c8014806f01c4107402b826a00f40a780050b5e17b43988fcb0c22083a00ac417029e005409a803d05c6001402c820f04c6322c01c812f0e8a01c200ac417002a053c09a800703be105c02c8005007a0b741718213006e0a24107821f0b8a018c01d86ad0e8600ac952860f00e2032c1d6817f04b204bc142831d0e2100ee17186428057171415482e30d5a1b1c3a192a5031a183c80980c702fe0b1412c849105090056119800704ae00142d780c90bf61acc34e81cb029e00f400382570466076481a89970269001e0018247082e005409a80070db2053a003c003023e000c103829b00b208440058005030615640e082a50d321a4c37d903507e6441c20c80fd000e0314015819f07020c5c16b4007800e001201bc06f002a00ec0338003006d019e01d8135082e095c033831d0121019e01d800500b2105c03785af011a000c00a82dd033e058c12b81350332019c13c408d800a07bc2ab8003007604d4037801505ba105c00285af14ba051c0f7820b08fa09e201dc14f00b2023409a8003082e001410781f705c600ea046c05907e6466402c40878b9a000c01282a105960782003c271000e44e2039c05920c61a4c7e5829b05c6322c3f8812f01e601c62e2846b202500ee03185c5009e0b94173803b2026183c244849304b20ec40978c8b0f961fdc0dc81c3018e09b2031cc371ace018a01dc7430e921a5435086b320c61aac7fb82d3254a06e401d80f104a6057c1f0406f826a01640648417045e0952007c00f00b100f600181f6806b000c16540158132000e02c83f3002a000c01a819f0b9a03140918027082e04d402a82311446080c8cc827b055e016c88e80710e1a1db201ac05907e6005420b8789033e001402c8055026a350c8cc8668802b015400a80350aba157c13b82330a9e105c2d98260806b00542a7803d082e09dc01a4067832a03fa01ec0590006019c062800b082e00f40c886cc80cf0fcc02c401580b20fcc00a40358142036200ac00300e6105c0468059014a01bc04a83b1002a0e0c01a4015833e016400180c5039e17341c2911d003213340438067029611b414c82db0a3200540d9824c802b001400a8cc8812b01bc0398095082e025c04682571d7601d41e080b502f2016488e80ef0f6e04d40ef838f1cbd029600180c5012e02342e68059220601d474583c5033e04440e78ee501430c7402a409780e6023412b8059223a03bc092800307e6031405c8417000a08cc2e6819f006a1974266808705b606cc14c8083030214646a08250806b44741f985cd006a041a04ac05907e621ac039808d04ae3b3404a831d01e603fc0cc819b08fa20c204ac417011a01cc12b8135012309dc26e408d80b2000c8d58f46811333c47ba82cf1f0101ce0e28058807b0324334809680730fcc40d4003812a000c067803900b2132c005855f05b244743c3803d060e26640db403d812a000c067803900b20fcc88e800b010a08f40cf84cb036a072401e81bd00d623b201ec0ef04e2131402c8095082e101c1ba80c0807309c429e83130112042a001c059014a00e428c891f0072009c04a8059014a146411e8003001600f427785a30fe613240838418807308f40e88038807f096c09b4039814a016401c80730016186422c830f007e2b4a039c059001601cc1f9911d037a052c048407380b2002c00c83f5011a027475d841923920ec201cc0a100720164052800b012a13a4013803d028601ca01ec271033e131411981b500b20294005825b223a03bc20b81df10561aa423e8a3c80730164052800b04b600e406b817501ea07d42d983f32332099c0c4403984e2016404a819f098a0284052800b04b6067401c85490e161c3c38186870a0a00f4055841700ca0892055c059033e09c4052800b04b6)))) (q (q (q (ReplayFast.packedGroup 6 0x401d4039800200e2015c0010055005600080148063000411540038062000a008c0010021024e0498002837300043b341b78c42000a0d9c3150005067e30e8002833b0d1400140ed800203b20cdc001136106660008ec0832b09d400141918956000a0c6c0010b3d06262fb8002830f00044eb4183800228820bec001132905d600089aa82d3000483e416590f6000a0b1c9270005057e1b9800282b7229c0014159800223d20aac0010b19053e7028002829739d4001414980021d820a3c001102d05166e780028287000466e413f86f6000a09ec0011e0904de9418002826b492c0014131a4ba000a094c0012199049e0008734824b000480f41239fda000a08fc45f000504762ee800282331854001410d8b96000a085c5c90005042622e8002820f000448c410580022962080c00114a903fe00088a481fb000417540f58002299a079c00114bd03c6000829481cf000453640df8002299206cc00114d5035e297800281ab14cc00140cf80020a42066c001122d032e29a80028193178400140c78bd2000a062c5e700050306000898a817f000453040bd800229ca05dc00114d102e62ed8002816b177c00140ad88b6000a055c0011439029600088cc8143000c28c837b0589027e00988c2813b004c45c4099802622f204bc00114b9025637984ac8123113402482ec811f074c001408d80021472012c00300020a8c01285cb03ca0b0c9489282810f000c16e8c45249d021601180491ba901fe1ab8003000233bc7598127024239447c58dff08ba037c7ff86b5249a01fc38e8f6d1e06367c09d907d1eba07cc38d407f99de040c75981211bfd01e64c9800280e70b3459640278002016c0138cf480e3000c21780790a32178410e8c9b059e3aba037c001039a05f42cf82911de901ae1538b0480a300044ec4043800204344ec40138002296400989f2806b017c519402d8002277a009c4f915d62c6c5194005800213e401a400180060b24002802d09f201540018001000a00b40818043203610bc00983eb00e60464053840b23021b7c32c8051025228f40c3889e80a3001401681090265004e001802d000a040c0398119005a2b5c00281031bae061c46140018026010c07c800300a22304001804300a2015401680050206406c037821305b23aa41b48dff18ae37f46fd8977000201ac6f581bf15e901ae0018005005a040c03586170602415c12081ed1be901be02a8005005a040c02181cd0b7e37aa028c00300aa00b400281032036118c028807280d7000c02a8c6d000a00b408184f900e5019e024840e80cb3bfc77e82cf194d00be2e185c515f5006e2458b0e802700b4568400580060014016901b0036004c231401b8006001400d82db0c2e01ac18440058006001416d861703ba21da002c0030c2e0b6c181830904d62cbc09782e100862304017829300ca08ec11f800480cb3df4001402f8006185c16d830306122cbc460812f05c2010c14680cd039a00160ad80ef0fee0014223401b8006185c16d8303061209ac1708043005a01bc017811918da05a48c48067025e05cc59787ab21520a4c0bd8fe9046e01fc07780650fee3b4c1cf8a3d048211c42238a81003607a4856406780060b6c30b8303061209ac0379000805f000c016802f0d75010e03389e7000601c402188c1140d01c601689f3141e000c4fd901b085e010c08c832107d6154c2f7802d014e2ada021c0030592000c01680430206406c23180511bf601c4039c05b18ad01c6033802d11f1014e1538dfc8087000c016901b08c6019c009804300a601ae73c8356805f000c16d802f1ccd019e001807100d601bc16d86172212281c033897280e3000c035806f05b600b40b488ef23ea27ec0018119140200b40538617059222fc50b406f8006185c06d406b800601ac03788c100060464500802d13f227bc44a80f7141501be035806f140e139c001406f80aa27ec02d8a0d000600b480d846300a2040c1538c5a80d7000c016806b023228044fd89f3112e03dc50b406b863e000c016901b08c601444fd852713e60fac0248cb7141d019e02a80032036016c16288f7039a32c42f08ca680cb00b45474063858a281a023c0ad140100ce0198d4c8087000c80d85e1008d00b600180472036178422e83570006406c02385e1005a052411380032036011c22e8847005a052430b853907be3f847f7402d8006406c02385e108ba0d5c001901b0826011c0a4806308ba211c30b853907be00b41c98043011d018e0018ea900060b6c80d845d108e185c0a48063080a0f7a031c0032036117413440599fd60d5a023cea9000500f60df84e4806b23344f640278006146401385ff0125009e0018519004e00d401e802b0a3e00e402384eb0b3a179430084f303a2029c0da803b06aa06c452e8b0515fe29f40c9856703ad011e4f98a1713f61d4c3a3403f81f20cfc139403d800614647f68035014e009c231849b007200f44fd89d9142e14444e7403d800614647f6842f037e00ec5828ad10bda03e442284d7190900ee01d8a592302287201dc4e515d61444519403995ba2bd45338a070ea22c9a01ac003004e146401a802b0b923fb42f2845d0bfe0b1401b8af514ce2c9c2888a40806f19b4001403580061464189845d131100ae5968a6b15f614445224027804e00ac0534027804e) (ReplayFast.packedGroup 6 0xdda000c00501de36f4000801b023e0d5c257800501de0594597847710e2054c27c40058002058c00d811f001e14e400f8005054603940d78764800b006c000816500aa003c002801f0c46040c08f811905ba0204926867106ae12bc00a924f006609140cc8006803f006c08f806c801f001400081650036047c08c8f45020601b2002c0550002059400d811f0232033c00f800502be003c54783550e1a13c479183570aba30f40f2401f819e059400d811f09a6073402d8ca7029206fc47488b300923d62007c0cf0036047c6fa801100a6066a002c01b023e033c0c18cdb00de3d62000c001000a006c0528070800b0014000c00f0002007c010835707ca030c0128507012618044514025821a03a2010c01f001e000424b8dbd0042009c02a4021821a006c05c80d701c60d5c038806507be036c0dc401f803e003c000810d01aa008459781410581008600080d50126006c084800f0c020434927802b05460b0200fc01f001e000483090a103c603c200fc00f021a007c0ae82bd214203a200fc0010a120dbc2e8400f8002003c06a836f0002003c06a80930c0203b409e812507c6007c0b9884902ae374470a8476803f006c07e812703c631d2007c3570c760f9407e400180360004269800f0212007c01088230d6a36f2010c01f03620434007801b0212029c000842f00420da403f8025174e3abc6498e8d1d62045c26d830d0cce04cc6de813b01a649346b583910e8218fc36086b905f602a418540258036003c0008109021a007c010836900fe06c40128e4f1c9a04cc6de813b01a6493403b8d56804b003c000801f00360424086802106d201fc0d8811b026636f43db8ceb0276034c9268077187500866a486db0236260467a401f965e0084086800f0002134c02a802f0226028c0bb8169003e05bc791802901c6054a00fc02f022602bc012800f0036042459780210056024c1b480a70002134c8ae808723ea07e4457801e805304340148f23057e01043e7402f821a000426980eb02d9009603a8025212100ae300862b1c710086007800580360424002400f8002134c00785390ba1003e00d84630c760f9401080fd02b50006000806b005e003c05e8b2d03260a9c758400f800201ac017800f054e01e406c400f805e01ac24580011f063aec02c400180d600bc007801b0212029c0158a490196006c0848089142e2bac59980010e6606d42a985208113022408280e70ace1d1a044c48b003610bc2888193094e1bac36b8a33185a273a035c02f001e2c3c03582a703a2026a035ca01003604240658455012606d491a402f95de2c1457d8097032600bc2b38afe805f00bc04b90e1147100e60358054801f2c2c007801b021200e2007c00f01762c6403cc19300f20152007c089001e041c04b805b054e33aa007c01b08c60434007807507e602dc0928d7a801f0224058800f127e0b3402d853919e9003e153848b001e2512058ceb703262bb41538f828113006c57d8a051612037c58f875103262b6c084894f00f3016c649406f859e3d6a035c193185a139401f86df03e607c2019c01b023e01c402d8c6f19e6336c67582ef084a025a00dc079011202c403580330036072406581cd00aa01bc0598eff084210745c7885b1e0d02ce47b86a2816300cc067401180220152035c06b0216048c06a81c5018901ae035808880df00cc0e680cf0c4a066c775406b8066043406380cb0a3201e4067807f016201bc03581791ec101ae03c807500d501be01981cd0036033c250896f1dfe01bc77540b1821a031c06580b1016603b40b5815a806700cc076810d018a00cc0be80b3018e022406586010bfe043c7078111030100ce0198169021e08d4094826b01e30af4061c137022500ce087824100663d6c0d18cea8067043c1208079003602240788155034200cc20e8afb03160152019cf831f3233cc7bb8f61061a261c061803282ab0224078814702a9068603c810f0a59055608680c70112032c07880c50c0217fc087873b0afa383c0c0408980f20222014c75b1e46032c014410f821e05540b4817d19bd05560aa810d018a18042ff80c700f2070c0d04155821a031c03c8154821f043403c80c5018e006c2ff8601021e055613780d50111043e0aa824d049605a40be810f22c601fc06a81bc8397351c38b84bf1419071608c80888387032c044418b8482137c26a850123ad00ce28082f9045a33cc7bb863903da00ca0bccf97019607340c188af1e0d01ae0c5806b093903c606a812281371b2c7c340898386006a037c41d0335006e00d812301aa022200dc01b1f223aec03a81c501e23e5402a81cf1e9601bc05e81791f121514599406f80363e4475d807501e207147ca806f00aa073c7a5807f17ee026c0bc8f890d961d4c2a281cb021a3e4c06281d30bfe0e7456041d387920b540658022839f09bc7af41798782395a04dc01b1f2207147ca80d9011b159c073406f9d7601d464090cf0baa01ae0bc815a803701ac57d801b165901ae0e884891f2a3e0404d806b1ede159c15d8e53084a2bfa035c1cb1f2601ac03785ff011901be037808d821a0312035c0cb00d501be300826f00de02348b181a0839714640e4c10d018d071603a912a8387070c67583cd1ee1070e14f84c719d1070608c84b6837b0ac41748cea807726e406d8ab88003)) (q (ReplayFast.packedGroup 6 0x14c003400983a234a2003c001021a005c09f8007001203e407784f900aa016c007913f000204fc08c8f4515ba02841b1400f80020154003800f001203e40168104802f000400785ed0012001c07c81050b66029c0238193002e388c01740178002001c27c800901f204140238193014e003c2f682dd002e2b742af81c7146635dc02b40178002015408281bf0d2e28ca007c00100120034003400b8086285a004ca17008600040038009014e280450b89f3089227ec37181152269002600489fb021a04fc0678973142e014402a85c50a46016c8f78003141a273c0b087eb141d002650b89fb000227cc50780010b8a001c07780090c1e13e46b6813100aa01940a58062801310dc00387430dae0024086813f13ce120402e40098002046406d84f8800f0004004800700aa285c4f980510bda273c005805b089a003c0c28193112e280408c89fb053a02a424080db13cd003e32a92a48017285c028810d027e280428889fa8013001c004800b00a900260008009019e01540078df9062202cc77b400f80aa0024003800f0002029c4b98a1700a2281c50085ed0089003e02a8009000e04340508a068013000400380091402285c4f980510326416c4fd4009800e285c02889cf05c600040038a1713f617140288973021a033c02a806123de003c0018a8f0e1a06245064007800200cc0048105000e025c1f584370b8a043409f8055002e03040dd82ab07461a4c18d8049020203d491f80ab097a0fea00bc00100aa0024003810d027e041404b843707d6005c07a80ab2302120c0a580fe802f000408281bf00920e8a003c0010012041400b8055003203d40df8006803300040048105002e11240538023003200cc0188101038e03fc07b8096803300040048105002e112405381590045005e05f8009801200e401a8aef0002029c00c400980aa000408c80390066043409f844d002e033c0208021130628e400f81bb07d60e8c0248a41001e157400484f280431aac0108e368083000422680411dba012a00bc10d027e046400b403f8906061401f401780b600e42268033009a019c02f82e316360bc40c781ad0ede232446b8205002d019e01c844d006617b451c8a4700ce17e42a884e5148206d471340678cde036c44f404d8002113402085d900973954011404180b6113402f86ab031e1a6c34a86570dba1ab4095807d2106012c557827d002d00e6000803315a2027c2e2803905ba28cc17186ab0d261fdc7e5812f20260834927403980020154016c02d134606ec71f8a32806b00cc01a8001093e029c0198449067e1d443568143202d00d60008193006900ae0008439014e016c01f812d012a027c32b83c724861ac40159023154d00de16280668067000457580bd0066046458283eb086e043409f805500b606a401b8a4d2302120c06d88de806f01544e4818d03760aac1d18699009219e459381fd0aba00dc0394033960a0004053843700722c62011c5910b12162c8c14005813e00060008109225d000602083f3004604340a28b19000a0ec4597804d012e0334000805b1a95000606682c5006603cc00090f8809b0ec4097810d028a28f4171842303d50016086814510760012020c3f300a61052019c2cd161d008e897802300a600ca011c49f10760ec424f911d01c2008c1f281388047440c1d8849f003605340b883de8037010402c80dc801722cc0284003800614642b3856d09ea17b4507806b019601540738023037e01bc005804d148d002e001806b0ace17b428c8a0f00aa039c27a80cb004601bc4e081bf00b201c415586990df60694327800b01b6006c46b4071800601ac2b38a0f00aa039c27a80cb004606fc0908697148d01be24a86af024201ea035c05500b6159c03582a715fd01ae00180531a22159c1548afe809b38fc93e869703f60a040bf804c800701ac001806f00aa0b3427a805b010a342a035c05500060b34037856709ea2b8c3a980f900b6113403881b5055601ac631869b00121b7403e8ac080e3015402d82cd196206ec8ed89c08007159c0388003141d01c603784f51b71000e0388003011a01bc05384f50d96064c224801d067e182c8a4401d8326112400e907880e301bc02a808d0ace13d40118ae3021a1d4c09f81bf01f21b2c28a819308921ab437590790c16405a037c1b3011a159c27a8aff0d961444523406d886e26b2000c083000101ae0cf800080cb0d440004059823a0002029c0c90001010605a800080670dbc002402f820a4844016c10500c2268a015c1051346018417a402980b6317c62a844d0059009e22682a9013900960c98a00804301844e481750002061c0308025136600840db805b02321ea413e82810552005c4d180ad032a00441538d10802f1714171876b053603e440a805f0fee194c3a1817f0256183c80981670772005a012c51102e90086030818310721a4c7e58021136618440ba40218002060c41c86931f960b8c059927d039a018408680a11a860084064811f00b632c2010c001023212dc24487c520260adc15985c304123b6a00fc0611305006e0098483003617b42f8858b14762a844e9401b802a0614009848300aa006c12481bf0d5a13940a182f2803706142418a17139e4a943568dbf13f500565038b2716362902007c1b700b63152003c0d1012d001600082350192) (ReplayFast.packedGroup 5 0x13e401b4005801603d402a80070a3202ac6a180e68007003c001800501e9000e00280130016000c00788d105ba00840068b268043006c06d400d8c9e0034701801580022b72006c5b304f22902002c001000a000c00b84390296000400b8026800b000402a800700a6000c00b800b00b600340a5810318be03e4002400d8002005c00180150206001427c800c802b005c0038053038e06aa009c001001e002c02a813b0042004c07d80148043000409d8013002e00262268008801b001c02980a5150e377a004c05b007d000e00189c90016003c0018055031a06ec00080070a32003459382ab002e1a6402d8ddc80070154010800309ea00940148007002e14640298009089a00b2004c00700a6005c27a827f00da016c0044029804a0084007800b030603e400380cf039a002c05982ab029e1a540344025804a0084001800b01f200040038053019e005c27a802f036a113402d80291a5218a45479292805f00040038053019e005c226805b005232bc5478e2522f21932012c00f01e9008602a800b00420004770800a8043000408280030b863884519401f80022a9a007c001001e00847498001001e041400f80030016170c02a81bf1c42147c01085ed0e2e000472a402180aa006c007802101b60012010c001001e041400f80030016170c0df8e210bda000428f810500de25f200fc00f00022baa007c00b01f2002c02a80250a3e06fc28a84bf0b66003c00f8437005e088c27085f306320c8c1ff82ab0d262c142e1808b004100be00585d300a900960df83ba803f003c28f81bf0a2a12fc00f84e106320c8c8e082ab0d361b74440840b07da2c14010c7430e02000c30685030a0a0ed402781d5032e0bda00fc6fd0dfe1b7434e8ba8801f147c25f80490ce5002e02a800b000e008406b8a0c8017003c00f800b002e281a005c00b0006285a005c4f5004a016c69491bb001633f2016c05b033a051c6944025800e008400080cb089a27ca010ca07003f285c00f8021019e134c0e680510a46001c02c805301663bd4012819124e50096003805300a2008429180cf09a607340598ef50bda007c22585190396100c77740218002285c00380590042000c506802d004a036c2934025800227cc003805300b206440248519004900b600089f3000e014c02c8003141a0644024851913ce1204012cdb5141d008650b800700b2014c0058021032200044f98049000e014c28c80251402070424486130e861bdc8e18a0e804b00044f9829713f500860008a17139e27cc02885ed000e14642698539141a170c42b90e113ce04d4012401f800227ca00cc0d5000d005e0658006801f))) (q (q (ReplayFast.packedGroup 3 0x193c53b401f800e0154029801501660734067844d1de9006e003805500a60054006800509022ae400d8af5004209fc219805b019e3382007c055002a003400580070a3201240a886c700a6007c017808f078e003a00fc0070a3200dc7168716802b0054003800d0016015428c800500b6125401282dd005a069c010801e8037006c01d400180022b5a017c001014d00b600d800102f500a60008104804f000457040258002268a009c001145d0036000800d01320014005805500122342006c01b0002003400380530016015425d83c7013e001c28c804902a21b1c007c05b0121003600080a700aa000404f80010016) (ReplayFast.packedGroup 2 0x2cb2004c017000f003c006800701ae146400580550006016c06c8027089a002446a814b0022033c0ce400f801a001c06b8003161e003400380d70016015400180d9004e03e40c9802a801b292400a800b01f2003c00d8015001a00140058b27004225c400f4021804a008455c40258db22902010c3870636)) (q (ReplayFast.packedGroup 1 0x4d4327802309022afa000c003001a00bc57d8001000a00245848001005e002c01e8946800b0024245800b003a0012000c02900021444009400d8006) (ReplayFast.packedGroup 0 0xe0064001802700062bec00380090002000c21b800b01f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25308 : (runProg 6 (evenMask 217) (s25308,get4 s25308 0) p25308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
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
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h56 h64 h68 h76 h80 h84 h90 h91 h93 h98 h99 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s25308 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4434 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1030,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1030,Z1030⟩,⟨Z2143,Z6594,Z2143,Z2143⟩,⟨(R u126 Z3203 126),(R Z7133 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z289,(R Z4915 u84 84),Z289,Z289⟩,⟨Z1199,Z5665,Z1199,Z1199⟩,⟨(R u62 Z2365 62),(R Z6765 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3528,Z7337,Z3528,Z3528⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5081 u84 84) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1654,(R (R (R Z5813 u107 107) u117 117) u127 127),Z1654,Z1654⟩,⟨Z2632,(R (R (R Z6856 u68 68) u98 98) u99 99),Z2632,Z2632⟩,⟨Z3786,(R Z7525 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z5231 u93 93) u117 117),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u109 Z1902 109),Z6126,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u57 Z2939 57),(R Z6964 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4142 u84 84),(R (R Z7750 u28 28) u99 99),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4519 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R (R Z5520 u93 93) u127 127),Z1095,Z1095⟩,⟨Z2198,Z6695,Z2198,Z2198⟩,⟨Z3319,(R (R Z7194 u80 80) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z322 71),Z4980,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5710,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2459,(R Z6793 u68 68),Z2459,Z2459⟩,⟨Z3591,(R (R Z7427 u80 80) u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u12 Z557 12),(R Z5132 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1729,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1729,Z1729⟩,⟨Z2674,(R Z6875 u68 68),Z2674,Z2674⟩,⟨Z3859,Z7577,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z840 65),(R Z5273 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1974 u110 110),(R Z6298 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2957 121),(R Z6999 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4215,(R (R Z7798 u98 98) u99 99),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1119,Z1119⟩,⟨(R u12 Z2251 12),(R Z6725 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3378,Z7224,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z339 7),(R Z5017 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1390 91),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u57 Z2512 57),(R Z6813 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R (R Z7463 u80 80) u98 98),Z3645,Z3645⟩⟩,⟨⟨Z657,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z657,Z657⟩,⟨Z1821,(R Z5962 u68 68),Z1821,Z1821⟩,⟨Z2723,Z6892,Z2723,Z2723⟩,⟨Z3881,(R Z7633 u28 28),Z3881,Z3881⟩⟩,⟨⟨Z882,(R (R (R Z5307 u56 56) u117 117) u120 120),Z882,Z882⟩,⟨(R u71 Z2018 71),Z6394,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),(R Z7046 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4274 u90 90),Z7848,(R Z4274 u90 90),(R Z4274 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4704,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5635 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2289 u107 107),(R Z6745 u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3456,(R Z7268 u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z418 65),(R Z5056 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,(R (R Z5780 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2584,(R Z6835 u68 68),Z2584,Z2584⟩,⟨Z3716,Z7500,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1837,(R Z6022 u68 68),Z1837,Z1837⟩,⟨(R u126 Z2818 126),Z6920,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4082,(R Z7694 u28 28),Z4082,Z4082⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z5364 u90 90) u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2079 u120 120),(R Z6502 u98 98),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3117,(R Z7079 u80 80),Z3117,Z3117⟩,(R Z4379 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4459 u56 56) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1046,(R Z5406 u90 90),Z1046,Z1046⟩,⟨Z2157,(R Z6614 u98 98),Z2157,Z2157⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7148 u98 98),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z294,(R Z4923 u93 93),Z294,Z294⟩,⟨(R Z1207 u56 56),(R (R (R Z5677 u56 56) u107 107) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2401,(R (R Z6772 u68 68) u99 99),Z2401,Z2401⟩,⟨Z3545,(R Z7398 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z493,(R (R (R Z5087 u84 84) u90 90) u127 127),Z493,Z493⟩,⟨(R Z1658 u80 80),Z5838,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2646,(R (R Z6860 u68 68) u98 98),Z2646,Z2646⟩,⟨Z3803,(R Z7529 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z772,Z5241,Z772,Z772⟩,⟨Z1925,Z6162,Z1925,Z1925⟩,⟨(R u57 Z2943 57),Z6976,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4172 u84 84),(R Z7755 u28 28),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4548,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5539 u56 56) u93 93) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2212,Z6710,Z2212,Z2212⟩,⟨Z3328,(R Z7200 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4999 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1312 u28 28),Z5715,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2478 u64 64),(R Z6797 u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3613,(R Z7440 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5142 u84 84),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1736,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1736,Z1736⟩,⟨Z2681,(R Z6880 u68 68),Z2681,Z2681⟩,⟨Z3863,Z7586,Z3863,Z3863⟩⟩,⟨⟨(R u65 Z849 65),(R Z5279 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1981 7),(R (R Z6322 u80 80) u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7015 u98 98),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨(R (R Z4241 u56 56) u120 120),(R Z7810 u98 98),(R (R Z4241 u56 56) u120 120),(R (R Z4241 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4618 u107 107) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1125,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1125,Z1125⟩,⟨(R u12 Z2255 12),(R Z6729 u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3385,Z7244,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1427 91),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2541 121),(R Z6817 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,(R (R Z7469 u80 80) u99 99),Z3661,Z3661⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1825,(R Z5982 u68 68),Z1825,Z1825⟩,⟨Z2741,Z6896,Z2741,Z2741⟩,⟨Z3886,(R (R Z7645 u28 28) u99 99),Z3886,Z3886⟩⟩,⟨⟨Z909,(R (R (R Z5311 u56 56) u120 120) u127 127),Z909,Z909⟩,⟨Z2041,(R Z6418 u98 98),Z2041,Z2041⟩,⟨(R u121 Z3046 121),Z7051,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4721 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5642 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6750 u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3472,(R Z7274 u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z427 65),(R Z5062 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1585 91),(R (R Z5786 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2599,(R (R (R Z6840 u28 28) u68 68) u98 98),Z2599,Z2599⟩,⟨Z3756,Z7510,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z719 7),(R Z5197 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1861,Z6050,Z1861,Z1861⟩,⟨Z2839,(R Z6935 u80 80),Z2839,Z2839⟩,⟨Z4096,(R Z7715 u99 99),Z4096,Z4096⟩⟩,⟨⟨Z973,(R Z5371 u90 90),Z973,Z973⟩,⟨Z2083,Z6526,Z2083,Z2083⟩,⟨Z3121,Z7084,Z3121,Z3121⟩,(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4471,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5413 u90 90) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2162,(R Z6634 u99 99),Z2162,Z2162⟩,⟨(R Z3234 u64 64),(R Z7155 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z298,(R Z4941 u90 90),Z298,Z298⟩,⟨(R (R Z1230 u84 84) u120 120),Z5693,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2418,(R (R Z6782 u68 68) u80 80),Z2418,Z2418⟩,⟨Z3550,(R Z7407 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u91 Z531 91),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u65 Z1704 65),Z5845,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2662 u99 99),(R (R Z6865 u68 68) u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3823,(R Z7544 u98 98),Z3823,Z3823⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5255 u56 56) u120 120),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1937,Z6190,Z1937,Z1937⟩,⟨(R u57 Z2947 57),(R Z6982 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4182 u84 84),(R Z7763 u28 28),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4582,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R (R Z5547 u93 93) u117 117),Z1108,Z1108⟩,⟨Z2243,(R (R Z6716 u68 68) u80 80),Z2243,Z2243⟩,⟨Z3351,Z7211,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z331 71),Z5007,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1372 91),(R Z5723 u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2486,(R Z6804 u68 68),Z2486,Z2486⟩,⟨Z3618,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3618,Z3618⟩⟩,⟨⟨(R Z621 u45 45),(R Z5150 u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1779,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1779,Z1779⟩,⟨Z2695,Z6884,Z2695,Z2695⟩,⟨Z3873,(R Z7608 u98 98),Z3873,Z3873⟩⟩,⟨⟨(R u65 Z856 65),Z5292,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),Z6358,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7035,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4250 u127 127),(R Z7822 u99 99),(R Z4250 u127 127),(R Z4250 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4682 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,(R (R Z5595 u56 56) u120 120),Z1129,Z1129⟩,⟨Z2259,(R Z6734 u68 68),Z2259,Z2259⟩,⟨Z3425,(R Z7252 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5044 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1469 u30 30),(R (R (R Z5758 u56 56) u107 107) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2556 u117 117),(R (R Z6822 u68 68) u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3689,(R Z7483 u80 80),Z3689,Z3689⟩⟩,⟨⟨Z695,(R (R (R Z5180 u56 56) u84 84) u120 120),Z695,Z695⟩,⟨Z1829,(R (R Z5998 u68 68) u98 98),Z1829,Z1829⟩,⟨(R u62 Z2777 62),Z6900,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R Z4058 u90 90),(R Z7672 u99 99),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5338 u90 90) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2057,Z6434,Z2057,Z2057⟩,⟨(R Z3092 u64 64),(R Z7068 u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4726 u56 56) u120 120) u127 127),Z247,Z247⟩,⟨(R u71 Z1169 71),(R (R Z5650 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u109 Z2336 109),(R (R Z6756 u68 68) u98 98),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3501,Z7288,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z443 12),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5800 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u98 98),(R (R Z6844 u28 28) u68 68),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3763,(R Z7515 u99 99),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5204 u90 90) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u99 99),(R Z6074 u99 99),(R (R (R Z1868 u68 68) u98 98) u99 99),(R (R (R Z1868 u68 68) u98 98) u99 99)⟩,⟨(R Z2850 u56 56),(R Z6942 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R (R Z4111 u56 56) u120 120),(R (R (R Z7741 u28 28) u98 98) u99 99),(R (R Z4111 u56 56) u120 120),(R (R Z4111 u56 56) u120 120)⟩⟩,⟨⟨Z980,(R Z5377 u90 90),Z980,Z980⟩,⟨(R u57 Z2099 57),(R Z6546 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7112,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4490,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R Z5510 u93 93),Z1082,Z1082⟩,⟨(R (R Z2187 u98 98) u110 110),Z6666,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u126 Z3306 126),Z7176,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4950 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1235,Z1235⟩,⟨(R u109 Z2429 109),(R (R Z6788 u68 68) u80 80),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3568,(R (R Z7416 u80 80) u99 99),Z3568,Z3568⟩⟩,⟨⟨(R u12 Z550 12),(R Z5121 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1720,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1720,Z1720⟩,⟨Z2666,(R Z6869 u68 68),Z2666,Z2666⟩,⟨Z3835,Z7563,Z3835,Z3835⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5265 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1954,Z6214,Z1954,Z1954⟩,⟨(R u121 Z2952 121),Z6991,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4191 u90 90),(R Z7767 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4594 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R (R (R (R Z5556 u56 56) u93 93) u107 107) u120 120),Z1114,Z1114⟩,⟨Z2247,(R Z6720 u68 68),Z2247,Z2247⟩,⟨Z3359,(R Z7217 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z335 7),(R Z5012 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1378 91),(R (R Z5740 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z6808 u28 28) u68 68),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3635,(R (R Z7451 u28 28) u80 80),Z3635,Z3635⟩⟩,⟨⟨(R Z646 u93 93),(R Z5155 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1791,(R Z5875 u68 68),Z1791,Z1791⟩,⟨(R (R Z2715 u84 84) u120 120),Z6888,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3877,(R Z7615 u99 99),Z3877,Z3877⟩⟩,⟨⟨Z873,(R (R Z5300 u56 56) u120 120),Z873,Z873⟩,⟨(R u7 Z1997 7),(R Z6374 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7040,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4263 u90 90),(R Z7828 u99 99),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4691 u127 127),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1139 7),(R (R Z5614 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2279,(R (R Z6740 u68 68) u98 98),Z2279,Z2279⟩,⟨Z3439,(R Z7256 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u1 Z398 1),(R Z5052 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1541 126),Z5772,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2576,(R Z6828 u68 68),Z2576,Z2576⟩,⟨Z3710,(R Z7491 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1833,(R Z6006 u68 68),Z1833,Z1833⟩,⟨(R u62 Z2790 62),(R Z6909 u98 98),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z4072,(R (R Z7689 u28 28) u98 98),Z4072,Z4072⟩⟩,⟨⟨Z940,(R (R (R Z5349 u56 56) u90 90) u120 120),Z940,Z940⟩,⟨Z2069,Z6450,Z2069,Z2069⟩,⟨Z3105,(R (R Z7074 u80 80) u98 98),Z3105,Z3105⟩,(R (R Z4310 u90 90) u127 127)⟩⟩,⟨⟨⟨Z270,(R Z4904 u84 84),Z270,Z270⟩,⟨(R u71 Z1175 71),Z5656,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z6760 u68 68),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3512,(R (R Z7300 u80 80) u99 99),Z3512,Z3512⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5076 u84 84) u90 90),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1639,(R (R Z5806 u107 107) u127 127),Z1639,Z1639⟩,⟨Z2620,(R (R Z6848 u68 68) u98 98),Z2620,Z2620⟩,⟨Z3778,Z7521,Z3778,Z3778⟩⟩,⟨⟨(R u71 Z749 71),(R Z5223 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1894,Z6102,Z1894,Z1894⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6953,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R Z4124 u84 84),(R (R Z7746 u28 28) u98 98),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩,⟨⟨Z989,(R (R Z5384 u90 90) u107 107),Z989,Z989⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6562 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u62 Z3191 62),Z7126,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4414 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4448,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1032,(R Z5401 u90 90),Z1032,Z1032⟩,⟨Z2147,(R (R Z6602 u98 98) u99 99),Z2147,Z2147⟩,⟨(R u126 Z3204 126),Z7143,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z291,(R (R Z4917 u84 84) u117 117),Z291,Z291⟩,⟨Z1203,(R (R Z5669 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u62 Z2367 62),(R Z6767 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3530,Z7338,Z3530,Z3530⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5082 u84 84) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1655 u80 80),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2634,(R (R Z6857 u68 68) u98 98),Z2634,Z2634⟩,⟨Z3787,(R Z7526 u28 28),Z3787,Z3787⟩⟩,⟨⟨Z768,(R (R (R Z5232 u56 56) u93 93) u120 120),Z768,Z768⟩,⟨(R u109 Z1908 109),(R Z6130 u28 28),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u57 Z2940 57),Z6968,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4151 u84 84),(R (R Z7751 u28 28) u99 99),(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4542 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1097 u30 30),(R (R Z5528 u93 93) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2204,Z6698,Z2204,Z2204⟩,⟨Z3321,(R (R Z7195 u80 80) u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z324 71),Z4981,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5712,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2463,(R Z6794 u68 68),Z2463,Z2463⟩,⟨Z3593,(R Z7428 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R u12 Z559 12),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1732,(R (R Z5859 u117 117) u127 127),Z1732,Z1732⟩,⟨Z2675,(R Z6876 u68 68),Z2675,Z2675⟩,⟨Z3860,(R Z7578 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5274 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z6306 u80 80),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u121 Z2961 121),(R Z7002 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4218 u107 107),(R (R Z7799 u98 98) u99 99),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1121,(R Z5575 u93 93),Z1121,Z1121⟩,⟨(R u12 Z2252 12),(R Z6726 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3380,Z7237,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5018 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1391 91),(R Z5748 u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u57 Z2515 57),(R Z6814 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3649,(R (R Z7464 u80 80) u98 98),Z3649,Z3649⟩⟩,⟨⟨Z663,(R (R Z5163 u84 84) u107 107),Z663,Z663⟩,⟨Z1822,(R (R Z5970 u68 68) u80 80),Z1822,Z1822⟩,⟨Z2732,(R Z6893 u98 98),Z2732,Z2732⟩,⟨Z3882,Z7639,Z3882,Z3882⟩⟩,⟨⟨Z884,(R Z5308 u117 117),Z884,Z884⟩,⟨(R u71 Z2019 71),Z6397,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),Z7048,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4706 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z5636,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6746 u68 68),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3458,(R Z7269 u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5057 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1557,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1557,Z1557⟩,⟨Z2585,(R Z6836 u68 68),Z2585,Z2585⟩,⟨Z3722,Z7501,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5192 u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1838,(R Z6026 u68 68),Z1838,Z1838⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6925 u99 99),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z4083,(R Z7695 u28 28),Z4083,Z4083⟩⟩,⟨⟨(R u91 Z961 91),(R Z5368 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2080 u120 120),(R Z6506 u99 99),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3118,(R Z7080 u80 80),Z3118,Z3118⟩,(R Z4382 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4461,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1072 u117 117),(R (R Z5407 u90 90) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2159,(R Z6618 u98 98),Z2159,Z2159⟩,⟨Z3231,(R Z7149 u98 98),Z3231,Z3231⟩⟩,⟨⟨Z295,Z4927,Z295,Z295⟩,⟨Z1210,(R Z5678 u107 107),Z1210,Z1210⟩,⟨Z2407,(R Z6773 u68 68),Z2407,Z2407⟩,⟨Z3546,(R Z7400 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z5105 u84 84) u93 93),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1659,(R (R Z5840 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2648,(R (R Z6861 u68 68) u98 98),Z2648,Z2648⟩,⟨Z3805,(R Z7530 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z773,(R (R Z5244 u56 56) u120 120),Z773,Z773⟩,⟨Z1928,(R Z6174 u80 80),Z1928,Z1928⟩,⟨(R u57 Z2944 57),Z6978,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7759 u28 28),(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4550 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1102 u30 30),(R Z5540 u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2213,(R Z6713 u68 68),Z2213,Z2213⟩,⟨Z3333,Z7202,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z328 71),Z5002,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5716 u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2479 u64 64),(R (R Z6798 u68 68) u98 98),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3614,(R Z7442 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1767,(R (R Z5866 u56 56) u120 120),Z1767,Z1767⟩,⟨Z2682,(R Z6881 u68 68),Z2682,Z2682⟩,⟨Z3864,(R (R Z7590 u28 28) u99 99),Z3864,Z3864⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5281 u107 107) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1984 7),(R Z6334 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2965,(R Z7018 u99 99),Z2965,Z2965⟩,⟨(R (R Z4242 u56 56) u120 120),(R Z7813 u98 98),(R (R Z4242 u56 56) u120 120),(R (R Z4242 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4650,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1126,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1126,Z1126⟩,⟨Z2256,(R Z6731 u68 68),Z2256,Z2256⟩,⟨Z3386,(R Z7248 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z344 7),(R Z5038 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5754 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2542 121),(R Z6818 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,(R (R Z7470 u80 80) u99 99),Z3665,Z3665⟩⟩,⟨⟨Z683,(R Z5176 u84 84),Z683,Z683⟩,⟨Z1826,(R Z5986 u68 68),Z1826,Z1826⟩,⟨Z2744,Z6897,Z2744,Z2744⟩,⟨(R Z4052 u84 84),(R Z7648 u28 28),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5312 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2045,(R Z6422 u99 99),Z2045,Z2045⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7054,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4722 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5644 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2294 u76 76),(R Z6751 u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3489,(R Z7275 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z428 65),(R Z5063 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5787 u56 56) u120 120) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2607 u98 98),(R (R (R Z6841 u28 28) u68 68) u99 99),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3759,(R Z7512 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z722 7),(R Z5198 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1865 u98 98) u99 99),Z6058,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨Z2840,(R (R Z6936 u28 28) u80 80),Z2840,Z2840⟩,⟨Z4098,Z7732,Z4098,Z4098⟩⟩,⟨⟨Z974,(R (R Z5373 u90 90) u107 107),Z974,Z974⟩,⟨(R u57 Z2086 57),Z6530,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3123,(R Z7085 u28 28),Z3123,Z3123⟩,(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4475,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1076,Z1076⟩,⟨Z2166,(R Z6638 u99 99),Z2166,Z2166⟩,⟨(R Z3235 u64 64),(R Z7156 u99 99),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4942 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5695 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2420,(R (R (R Z6783 u28 28) u68 68) u80 80),Z2420,Z2420⟩,⟨Z3563,(R Z7409 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1706 u98 98) u99 99),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨(R Z2663 u99 99),(R (R Z6866 u68 68) u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3824,(R Z7545 u98 98),Z3824,Z3824⟩⟩,⟨⟨(R u12 Z777 12),Z5258,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1940,(R Z6194 u28 28),Z1940,Z1940⟩,⟨(R u57 Z2948 57),Z6986,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4184 u84 84),(R Z7764 u28 28),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4584,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1109,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1109,Z1109⟩,⟨Z2244,(R Z6717 u68 68),Z2244,Z2244⟩,⟨Z3352,Z7213,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z332 71),(R Z5008 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1373 91),(R Z5734 u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2488,(R Z6805 u68 68),Z2488,Z2488⟩,⟨Z3619,(R (R Z7448 u28 28) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R Z625 u45 45),(R Z5151 u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1787,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1787,Z1787⟩,⟨Z2700,Z6885,Z2700,Z2700⟩,⟨Z3874,(R Z7612 u99 99),Z3874,Z3874⟩⟩,⟨⟨Z859,(R (R Z5295 u56 56) u120 120),Z859,Z859⟩,⟨(R u7 Z1993 7),(R Z6362 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7036,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4258 u90 90) u93 93),(R Z7823 u99 99),(R (R Z4258 u90 90) u93 93),(R (R Z4258 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4683 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),Z5598,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2260 12),(R Z6735 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3433,(R Z7253 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z5045,(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R Z1470 u30 30),(R Z5759 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2560,(R Z6825 u68 68),Z2560,Z2560⟩,⟨Z3691,(R Z7484 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5181 u84 84),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1830,(R (R Z6001 u68 68) u99 99),Z1830,Z1830⟩,⟨(R u62 Z2780 62),Z6904,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨(R Z4060 u90 90),Z7674,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5339 u90 90) u93 93) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2058,Z6438,Z2058,Z2058⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7069 u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R (R Z4727 u56 56) u120 120) u127 127),Z267,Z267⟩,⟨(R u71 Z1171 71),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R Z6757 u68 68) u99 99),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3503,Z7290,Z3503,Z3503⟩⟩,⟨⟨Z446,(R Z5071 u84 84),Z446,Z446⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5801 u107 107) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u98 98),(R (R Z6845 u28 28) u68 68),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3764,Z7516,Z3764,Z3764⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1869 u68 68) u99 99),Z6094,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6944 u80 80),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R (R Z4112 u56 56) u120 120),(R (R Z7743 u28 28) u98 98),(R (R Z4112 u56 56) u120 120),(R (R Z4112 u56 56) u120 120)⟩⟩,⟨⟨Z982,(R (R (R Z5379 u56 56) u90 90) u120 120),Z982,Z982⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6550 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u62 Z3181 62),Z7114,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R (R Z4410 u56 56) u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,(R Z5511 u93 93),Z1088,Z1088⟩,⟨(R (R Z2188 u98 98) u110 110),Z6682,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7180 u98 98),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4969 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1242 57),(R (R Z5705 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u109 Z2431 109),(R (R Z6789 u68 68) u80 80),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3569,(R Z7419 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u12 Z551 12),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1723,(R Z5852 u127 127),Z1723,Z1723⟩,⟨Z2668,(R Z6870 u68 68),Z2668,Z2668⟩,⟨Z3841,Z7565,Z3841,Z3841⟩⟩,⟨⟨(R u1 Z817 1),Z5266,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1966,Z6218,Z1966,Z1966⟩,⟨(R u121 Z2953 121),(R (R Z6993 u28 28) u98 98),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4199 u93 93),(R (R Z7769 u98 98) u99 99),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4598 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1115,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1115,Z1115⟩,⟨Z2248,(R (R Z6721 u28 28) u68 68),Z2248,Z2248⟩,⟨Z3372,(R Z7219 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z336 7),Z5014,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1384 91),Z5741,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6809 u68 68),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3641,(R (R Z7452 u28 28) u80 80),Z3641,Z3641⟩⟩,⟨⟨Z652,(R (R Z5156 u84 84) u127 127),Z652,Z652⟩,⟨Z1818,Z5899,Z1818,Z1818⟩,⟨(R Z2716 u84 84),Z6889,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3878,(R Z7617 u99 99),Z3878,Z3878⟩⟩,⟨⟨Z875,Z5301,Z875,Z875⟩,⟨(R u71 Z2007 71),Z6378,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z7042,Z3018,Z3018⟩,⟨(R Z4264 u90 90),(R Z7830 u99 99),(R Z4264 u90 90),(R Z4264 u90 90)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4692 u127 127),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1141 7),(R Z5616 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2280,(R (R Z6741 u68 68) u99 99),Z2280,Z2280⟩,⟨Z3443,Z7263,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z5053 u117 117) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u126 Z1542 126),Z5774,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2579,(R (R Z6829 u28 28) u68 68),Z2579,Z2579⟩,⟨Z3712,Z7492,Z3712,Z3712⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5188 u84 84) u117 117),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1834,(R Z6010 u68 68),Z1834,Z1834⟩,⟨(R u62 Z2792 62),(R Z6910 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z4076,(R (R Z7690 u28 28) u99 99),Z4076,Z4076⟩⟩,⟨⟨(R Z942 u27 27),(R Z5350 u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2071,Z6486,Z2071,Z2071⟩,⟨Z3114,(R (R Z7075 u80 80) u99 99),Z3114,Z3114⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨Z284,(R (R Z4905 u84 84) u90 90),Z284,Z284⟩,⟨Z1182,(R (R Z5660 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u62 Z2360 62),(R Z6761 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3519,Z7309,Z3519,Z3519⟩⟩,⟨⟨Z459,(R (R Z5077 u84 84) u90 90),Z459,Z459⟩,⟨Z1643,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1643,Z1643⟩,⟨Z2623,(R (R Z6849 u68 68) u99 99),Z2623,Z2623⟩,⟨Z3780,(R Z7522 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u71 Z751 71),(R Z5224 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1895 u45 45),(R Z6110 u80 80),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6955,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R (R Z4136 u84 84) u93 93),(R (R Z7747 u28 28) u98 98),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨(R Z994 u28 28),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6570 u98 98),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7129 u28 28) u98 98),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4416 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4452,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1038,(R Z5403 u90 90),Z1038,Z1038⟩,⟨Z2151,(R Z6606 u98 98),Z2151,Z2151⟩,⟨(R u126 Z3206 126),(R (R Z7145 u98 98) u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z292,(R (R (R Z4918 u56 56) u84 84) u120 120),Z292,Z292⟩,⟨(R Z1205 u56 56),Z5670,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u62 Z2368 62),(R (R Z6769 u28 28) u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3531,Z7339,Z3531,Z3531⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1656 u80 80),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2635,(R (R Z6858 u68 68) u98 98),Z2635,Z2635⟩,⟨Z3789,(R Z7527 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u12 Z770 12),(R Z5233 u93 93),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1920 u117 117),(R Z6138 u98 98),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2941 57),Z6969,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4154 u84 84) u107 107),(R (R Z7752 u28 28) u99 99),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4543 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5529 u56 56) u93 93) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2207,Z6702,Z2207,Z2207⟩,⟨Z3326,(R Z7198 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4988 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5713 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2475 u64 64),(R Z6795 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3594,(R Z7433 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R u12 Z561 12),(R Z5138 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1734,(R (R Z5860 u56 56) u120 120),Z1734,Z1734⟩,⟨Z2676,(R Z6878 u68 68),Z2676,Z2676⟩,⟨Z3861,(R Z7581 u99 99),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z845 65),Z5275,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1976 u98 98) u110 110),(R (R Z6310 u28 28) u80 80),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u121 Z2962 121),Z7003,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4219 u107 107),(R (R Z7801 u98 98) u99 99),(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R (R Z4612 u56 56) u107 107) u120 120),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1123,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1123,Z1123⟩,⟨Z2253,(R Z6727 u68 68),Z2253,Z2253⟩,⟨Z3382,(R Z7238 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z341 7),Z5019,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1392 91),(R (R Z5749 u117 117) u127 127),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 Z2518 57),(R Z6815 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,(R (R Z7465 u80 80) u98 98),Z3651,Z3651⟩⟩,⟨⟨(R Z675 u30 30),(R Z5172 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1823,(R Z5974 u68 68),Z1823,Z1823⟩,⟨Z2735,(R Z6894 u99 99),Z2735,Z2735⟩,⟨Z3883,Z7641,Z3883,Z3883⟩⟩,⟨⟨Z885,(R (R Z5309 u117 117) u127 127),Z885,Z885⟩,⟨(R u71 Z2023 71),Z6398,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3030 57),Z7049,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4708 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),Z5638,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6748 u68 68),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3469,(R Z7270 u98 98),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5059 u84 84) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1569,(R Z5784 u117 117),Z1569,Z1569⟩,⟨Z2586,(R Z6837 u68 68),Z2586,Z2586⟩,⟨Z3749,(R Z7502 u28 28),Z3749,Z3749⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5194 u90 90) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1839,Z6030,Z1839,Z1839⟩,⟨Z2825,Z6926,Z2825,Z2825⟩,⟨Z4084,(R Z7696 u28 28),Z4084,Z4084⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5369 u90 90) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2081 u120 120),Z6514,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3119,(R Z7081 u80 80),Z3119,Z3119⟩,(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4464,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5409 u56 56) u90 90) u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2160,(R Z6622 u98 98),Z2160,Z2160⟩,⟨(R Z3232 u64 64),(R Z7153 u99 99),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z296,Z4931,Z296,Z296⟩,⟨Z1222,(R (R Z5690 u56 56) u120 120),Z1222,Z1222⟩,⟨Z2409,(R (R Z6779 u68 68) u80 80),Z2409,Z2409⟩,⟨Z3547,(R (R Z7401 u28 28) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z5108 u84 84) u93 93),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u1 Z1663 1),Z5841,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u99 99),(R (R Z6863 u68 68) u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3806,(R (R Z7539 u98 98) u99 99),Z3806,Z3806⟩⟩,⟨⟨Z774,Z5245,Z774,Z774⟩,⟨Z1931,Z6178,Z1931,Z1931⟩,⟨(R u57 Z2945 57),Z6979,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7760 u28 28),(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨Z35,(R Z4554 u107 107),Z35,Z35⟩,⟨Z1105,(R (R Z5541 u93 93) u127 127),Z1105,Z1105⟩,⟨Z2214,(R Z6714 u68 68),Z2214,Z2214⟩,⟨Z3337,Z7204,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z329 71),(R Z5003 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1368 91),(R (R Z5721 u107 107) u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2480 u64 64),(R (R Z6799 u68 68) u99 99),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3615,(R (R Z7444 u28 28) u80 80),Z3615,Z3615⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5146 u84 84),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1770,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1770,Z1770⟩,⟨Z2686,(R Z6882 u68 68),Z2686,Z2686⟩,⟨Z3866,(R Z7593 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1987 7),(R Z6342 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7019 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4243 u56 56) u120 120),(R Z7815 u98 98),(R (R Z4243 u56 56) u120 120),(R (R Z4243 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4662 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1127,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1127,Z1127⟩,⟨(R u12 Z2257 12),(R Z6732 u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3388,(R (R Z7249 u28 28) u98 98),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5039 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,(R Z5755 u107 107),Z1461,Z1461⟩,⟨(R u121 Z2547 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3666,(R (R Z7471 u80 80) u99 99),Z3666,Z3666⟩⟩,⟨⟨Z684,(R (R Z5177 u84 84) u127 127),Z684,Z684⟩,⟨Z1827,(R (R Z5990 u28 28) u68 68),Z1827,Z1827⟩,⟨Z2745,Z6898,Z2745,Z2745⟩,⟨Z4054,(R Z7663 u98 98),Z4054,Z4054⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5334 u90 90) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2053 u56 56),Z6426,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7055,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R (R (R Z4301 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4723 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u109 Z2332 109),(R Z6753 u68 68),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3498,(R Z7276 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z431 65),(R Z5066 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1606,(R Z5796 u107 107),Z1606,Z1606⟩,⟨Z2608,(R (R Z6842 u28 28) u68 68),Z2608,Z2608⟩,⟨Z3760,Z7513,Z3760,Z3760⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5199 u90 90) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u99 99),(R Z6062 u28 28),(R (R (R Z1866 u68 68) u98 98) u99 99),(R (R (R Z1866 u68 68) u98 98) u99 99)⟩,⟨Z2842,(R (R Z6939 u80 80) u99 99),Z2842,Z2842⟩,⟨Z4104,(R Z7736 u28 28),Z4104,Z4104⟩⟩,⟨⟨Z976,(R Z5375 u90 90),Z976,Z976⟩,⟨(R u57 Z2093 57),(R (R Z6538 u28 28) u98 98),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7091,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4402 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4478 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1077,Z1077⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z6646 u99 99),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u126 Z3302 126),Z7167,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4946 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5696,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2423 u45 45),(R (R (R Z6785 u68 68) u80 80) u98 98),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3564,(R Z7412 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5113 u84 84) u93 93),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1715,(R Z5848 u117 117),Z1715,Z1715⟩,⟨(R Z2664 u99 99),(R (R Z6867 u68 68) u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3830,(R Z7551 u99 99),Z3830,Z3830⟩⟩,⟨⟨Z782,Z5262,Z782,Z782⟩,⟨Z1942,(R Z6202 u98 98),Z1942,Z1942⟩,⟨(R u121 Z2949 121),Z6988,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4186 u84 84) u127 127),(R Z7765 u28 28),(R (R Z4186 u84 84) u127 127),(R (R Z4186 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4585 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1112,(R Z5549 u93 93),Z1112,Z1112⟩,⟨Z2245,(R Z6718 u68 68),Z2245,Z2245⟩,⟨Z3353,Z7214,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5009 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1374 91),(R (R Z5735 u56 56) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2497,(R Z6806 u68 68),Z2497,Z2497⟩,⟨Z3620,(R (R Z7449 u28 28) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z5153 u84 84) u117 117),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1788,(R (R Z5871 u117 117) u127 127),Z1788,Z1788⟩,⟨Z2706,(R Z6886 u80 80),Z2706,Z2706⟩,⟨Z3875,(R Z7613 u99 99),Z3875,Z3875⟩⟩,⟨⟨Z864,Z5296,Z864,Z864⟩,⟨(R u7 Z1995 7),Z6366,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7038 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4259 u90 90) u93 93),(R Z7824 u99 99),(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4688,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u7 Z1135 7),(R (R Z5605 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u12 Z2261 12),(R Z6737 u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3434,(R Z7254 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z387,(R (R Z5048 u56 56) u120 120),Z387,Z387⟩,⟨(R Z1471 u30 30),Z5768,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2564,(R Z6826 u68 68),Z2564,Z2564⟩,⟨Z3696,(R Z7486 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5182 u84 84) u127 127),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1831,(R (R Z6002 u68 68) u99 99),Z1831,Z1831⟩,⟨(R u62 Z2781 62),Z6905,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R Z4067 u93 93),Z7687,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨Z921,(R Z5341 u90 90),Z921,Z921⟩,⟨Z2061,Z6442,Z2061,Z2061⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7071 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨Z268,(R (R (R Z4728 u56 56) u120 120) u127 127),Z268,Z268⟩,⟨(R u71 Z1172 71),(R Z5652 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z6758 u68 68),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3505,(R Z7293 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5072 u84 84) u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5804 u56 56) u107 107) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R (R Z6846 u28 28) u68 68),Z2613,Z2613⟩,⟨Z3775,Z7518,Z3775,Z3775⟩⟩,⟨⟨(R u71 Z746 71),(R Z5206 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,Z6095,Z1871,Z1871⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6946,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z4114,(R (R Z7744 u28 28) u98 98),Z4114,Z4114⟩⟩,⟨⟨Z983,(R Z5380 u90 90),Z983,Z983⟩,⟨(R u121 Z2117 121),(R Z6554 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3182 62),(R Z7118 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R (R (R Z4411 u56 56) u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4502 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1089,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1089,Z1089⟩,⟨Z2194,Z6686,Z2194,Z2194⟩,⟨Z3317,(R Z7188 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4975 u93 93) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6790 u68 68) u80 80),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3570,(R Z7420 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u12 Z553 12),(R Z5127 u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1724,(R (R Z5854 u56 56) u120 120),Z1724,Z1724⟩,⟨Z2669,(R Z6871 u68 68),Z2669,Z2669⟩,⟨Z3854,Z7566,Z3854,Z3854⟩⟩,⟨⟨(R u1 Z819 1),(R Z5267 u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1971 u98 98) u110 110),Z6226,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u121 Z2955 121),(R (R Z6994 u28 28) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4200 u93 93),(R Z7774 u98 98),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4599 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1116,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1116,Z1116⟩,⟨(R u12 Z2249 12),(R (R Z6723 u68 68) u98 98),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3373,(R Z7220 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z337 7),Z5015,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1388 91),(R Z5742 u127 127),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2507,(R (R Z6810 u68 68) u98 98),Z2507,Z2507⟩,⟨Z3642,(R Z7459 u80 80),Z3642,Z3642⟩⟩,⟨⟨Z653,(R (R Z5158 u84 84) u107 107),Z653,Z653⟩,⟨Z1819,(R Z5954 u68 68),Z1819,Z1819⟩,⟨(R (R Z2717 u84 84) u120 120),Z6890,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3879,Z7622,Z3879,Z3879⟩⟩,⟨⟨Z877,(R Z5302 u127 127),Z877,Z877⟩,⟨(R u71 Z2012 71),Z6386,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3019 57),(R Z7043 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4266 u90 90),Z7842,(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4699 u56 56) u120 120),Z164,Z164⟩,⟨(R u7 Z1143 7),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2282,(R Z6743 u68 68),Z2282,Z2282⟩,⟨Z3446,(R (R Z7265 u98 98) u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z5054 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u126 Z1546 126),(R (R Z5776 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2581,(R (R Z6831 u68 68) u98 98),Z2581,Z2581⟩,⟨Z3713,Z7497,Z3713,Z3713⟩⟩,⟨⟨Z705,(R (R (R Z5189 u84 84) u117 117) u127 127),Z705,Z705⟩,⟨Z1835,(R Z6014 u68 68),Z1835,Z1835⟩,⟨(R u126 Z2815 126),Z6913,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4079,(R Z7692 u28 28),Z4079,Z4079⟩⟩,⟨⟨(R Z943 u27 27),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2074,(R Z6494 u28 28),Z2074,Z2074⟩,⟨Z3115,(R Z7077 u80 80),Z3115,Z3115⟩,(R Z4374 u93 93)⟩⟩,⟨⟨⟨Z287,(R Z4910 u84 84),Z287,Z287⟩,⟨Z1187,Z5661,Z1187,Z1187⟩,⟨(R u62 Z2362 62),(R Z6762 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3521,(R Z7335 u98 98),Z3521,Z3521⟩⟩,⟨⟨Z473,(R (R Z5078 u84 84) u90 90),Z473,Z473⟩,⟨Z1650,(R (R Z5810 u107 107) u127 127),Z1650,Z1650⟩,⟨Z2625,(R Z6852 u68 68),Z2625,Z2625⟩,⟨Z3782,(R (R Z7523 u28 28) u98 98),Z3782,Z3782⟩⟩,⟨⟨Z761,(R Z5225 u93 93),Z761,Z761⟩,⟨(R Z1897 u45 45),Z6114,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6957,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4138 u84 84),(R (R Z7748 u28 28) u99 99),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩,⟨⟨(R Z996 u28 28),(R (R Z5388 u90 90) u107 107),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2136,(R Z6574 u99 99),Z2136,Z2136⟩,⟨(R u126 Z3200 126),(R (R Z7130 u28 28) u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4418 u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4458 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1044,Z1044⟩,⟨Z2154,(R Z6610 u98 98),Z2154,Z2154⟩,⟨(R u126 Z3208 126),(R Z7147 u98 98),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z293,(R Z4921 u90 90),Z293,Z293⟩,⟨(R Z1206 u56 56),(R Z5673 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2370 u45 45),(R (R Z6771 u68 68) u98 98),(R Z2370 u45 45),(R Z2370 u45 45)⟩,⟨Z3534,Z7342,Z3534,Z3534⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5086 u84 84) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1657 u80 80),(R (R Z5816 u107 107) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2643,(R (R Z6859 u68 68) u98 98),Z2643,Z2643⟩,⟨Z3801,(R Z7528 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u12 Z771 12),Z5237,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1924,Z6154,Z1924,Z1924⟩,⟨(R u57 Z2942 57),(R Z6975 u99 99),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4162 u84 84),(R (R Z7753 u28 28) u99 99),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4546,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1100 u30 30),(R (R Z5538 u93 93) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2210,Z6709,Z2210,Z2210⟩,⟨Z3327,(R Z7199 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z326 71),(R Z4990 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5714 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2477 u64 64),(R (R Z6796 u28 28) u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3596,(R (R Z7437 u80 80) u99 99),Z3596,Z3596⟩⟩,⟨⟨(R u12 Z564 12),(R Z5141 u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1735,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1735,Z1735⟩,⟨Z2680,(R Z6879 u68 68),Z2680,Z2680⟩,⟨Z3862,Z7584,Z3862,Z3862⟩⟩,⟨⟨(R u65 Z847 65),(R Z5278 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1977,(R (R Z6311 u28 28) u80 80),Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R (R Z7009 u98 98) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4230,(R Z7808 u98 98),Z4230,Z4230⟩⟩⟩,⟨⟨⟨Z88,(R Z4614 u107 107),Z88,Z88⟩,⟨Z1124,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1124,Z1124⟩,⟨Z2254,(R Z6728 u68 68),Z2254,Z2254⟩,⟨Z3384,(R Z7240 u98 98),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z342 7),(R Z5020 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1393 91),(R (R Z5750 u56 56) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2535 121),(R Z6816 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3653,(R (R Z7466 u80 80) u98 98),Z3653,Z3653⟩⟩,⟨⟨(R Z677 u30 30),(R Z5173 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1824,(R Z5978 u68 68),Z1824,Z1824⟩,⟨Z2740,Z6895,Z2740,Z2740⟩,⟨Z3885,(R (R Z7644 u28 28) u98 98),Z3885,Z3885⟩⟩,⟨⟨Z897,(R (R Z5310 u56 56) u120 120),Z897,Z897⟩,⟨Z2030,Z6406,Z2030,Z2030⟩,⟨(R u57 Z3032 57),Z7050,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5640 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z6749 u68 68) u80 80),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3470,(R Z7273 u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z424 65),(R Z5060 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1584 91),(R (R Z5785 u117 117) u127 127),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2590,(R (R Z6839 u28 28) u68 68),Z2590,Z2590⟩,⟨Z3754,Z7508,Z3754,Z3754⟩⟩,⟨⟨(R u7 Z716 7),(R Z5195 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1844,Z6034,Z1844,Z1844⟩,⟨Z2836,(R Z6932 u80 80),Z2836,Z2836⟩,⟨(R Z4088 u107 107),(R Z7714 u99 99),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩,⟨⟨Z971,(R (R (R Z5370 u56 56) u90 90) u120 120),Z971,Z971⟩,⟨(R Z2082 u120 120),Z6518,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3120,Z7082,Z3120,Z3120⟩,(R (R Z4385 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4466 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2161,(R Z6626 u98 98),Z2161,Z2161⟩,⟨(R Z3233 u64 64),(R Z7154 u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z297,Z4935,Z297,Z297⟩,⟨(R Z1229 u84 84),Z5691,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2411,(R (R Z6780 u68 68) u80 80),Z2411,Z2411⟩,⟨Z3548,(R (R Z7404 u80 80) u99 99),Z3548,Z3548⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z5109 u84 84) u93 93),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u1 Z1672 1),(R (R Z5844 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2661,(R (R Z6864 u68 68) u99 99),Z2661,Z2661⟩,⟨Z3809,(R Z7542 u98 98),Z3809,Z3809⟩⟩,⟨⟨(R u12 Z775 12),(R Z5254 u117 117),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1935,Z6182,Z1935,Z1935⟩,⟨(R u57 Z2946 57),Z6980,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7761 u28 28),(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4579 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1106,(R Z5546 u93 93),Z1106,Z1106⟩,⟨Z2242,(R Z6715 u68 68),Z2242,Z2242⟩,⟨Z3341,(R Z7205 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z330 71),Z5005,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1369 91),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2485,(R Z6802 u68 68),Z2485,Z2485⟩,⟨Z3616,(R (R (R Z7445 u28 28) u80 80) u98 98),Z3616,Z3616⟩⟩,⟨⟨Z599,(R (R Z5147 u84 84) u127 127),Z599,Z599⟩,⟨Z1773,(R Z5868 u127 127),Z1773,Z1773⟩,⟨Z2694,(R Z6883 u68 68),Z2694,Z2694⟩,⟨Z3868,(R Z7595 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z854 65),(R Z5283 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),Z6350,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7021 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z4248,(R Z7817 u98 98),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4663 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1128,(R (R Z5586 u93 93) u127 127),Z1128,Z1128⟩,⟨(R u12 Z2258 12),(R (R Z6733 u68 68) u80 80),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3390,(R (R Z7250 u28 28) u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z364 71),Z5040,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1464,(R (R Z5757 u107 107) u117 117),Z1464,Z1464⟩,⟨(R u121 Z2548 121),(R (R Z6821 u68 68) u98 98),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3668,(R (R Z7472 u80 80) u99 99),Z3668,Z3668⟩⟩,⟨⟨Z686,(R Z5178 u84 84),Z686,Z686⟩,⟨Z1828,(R Z5994 u68 68),Z1828,Z1828⟩,⟨Z2772,Z6899,Z2772,Z2772⟩,⟨Z4055,(R Z7669 u99 99),Z4055,Z4055⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2055 u56 56),Z6430,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3071,(R Z7061 u99 99),Z3071,Z3071⟩,(R (R (R Z4302 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4724 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5649 u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u109 Z2334 109),(R (R Z6754 u28 28) u68 68),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3500,Z7287,Z3500,Z3500⟩⟩,⟨⟨Z440,(R Z5067 u84 84),Z440,Z440⟩,⟨Z1614,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1614,Z1614⟩,⟨(R Z2610 u98 98),(R (R Z6843 u28 28) u68 68),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3762,(R Z7514 u98 98),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z725 7),(R Z5201 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u99 99),Z6066,(R (R (R Z1867 u68 68) u98 98) u99 99),(R (R (R Z1867 u68 68) u98 98) u99 99)⟩,⟨(R Z2848 u56 56),(R Z6940 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R (R Z4109 u56 56) u120 120),(R Z7737 u28 28),(R (R Z4109 u56 56) u120 120),(R (R Z4109 u56 56) u120 120)⟩⟩,⟨⟨Z977,(R Z5376 u90 90),Z977,Z977⟩,⟨(R u57 Z2097 57),(R (R Z6542 u28 28) u99 99),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4404 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4486,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1079,Z1079⟩,⟨(R Z2186 u98 98),(R Z6650 u99 99),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u126 Z3303 126),Z7168,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5699 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2425 u45 45),(R (R (R Z6786 u68 68) u80 80) u99 99),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3566,(R (R Z7413 u28 28) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u12 Z548 12),(R Z5120 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1718,(R (R Z5850 u56 56) u120 120),Z1718,Z1718⟩,⟨(R Z2665 u99 99),(R (R Z6868 u68 68) u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3833,Z7560,Z3833,Z3833⟩⟩,⟨⟨Z811,(R Z5264 u117 117),Z811,Z811⟩,⟨Z1953,(R Z6206 u99 99),Z1953,Z1953⟩,⟨(R u121 Z2951 121),Z6990,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4188 u84 84) u127 127),(R Z7766 u28 28),(R (R Z4188 u84 84) u127 127),(R (R Z4188 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4586 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1113,(R (R Z5552 u93 93) u107 107),Z1113,Z1113⟩,⟨(R u12 Z2246 12),(R Z6719 u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3357,Z7216,Z3357,Z3357⟩⟩,⟨⟨Z334,(R Z5011 u127 127),Z334,Z334⟩,⟨(R u91 Z1375 91),(R Z5739 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6807 u68 68),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3632,(R (R Z7450 u28 28) u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u109 Z632 109),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1789,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1789,Z1789⟩,⟨(R (R Z2714 u84 84) u120 120),Z6887,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3876,(R Z7614 u99 99),Z3876,Z3876⟩⟩,⟨⟨Z868,(R Z5299 u117 117),Z868,Z868⟩,⟨(R u7 Z1996 7),(R Z6370 u98 98),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7039,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4260 u90 90) u93 93),(R Z7825 u99 99),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4690 u127 127),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u7 Z1137 7),Z5606,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u12 Z2262 12),(R (R Z6738 u28 28) u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3437,(R Z7255 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1472 u30 30),(R (R Z5771 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2572,(R Z6827 u68 68),Z2572,Z2572⟩,⟨Z3708,Z7490,Z3708,Z3708⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1832,(R (R Z6003 u68 68) u99 99),Z1832,Z1832⟩,⟨(R u62 Z2789 62),(R Z6907 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨(R Z4068 u93 93),(R Z7688 u28 28),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R Z938 u27 27),(R Z5346 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2067,Z6446,Z2067,Z2067⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7072 u28 28) u80 80),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨Z269,(R Z4730 u127 127),Z269,Z269⟩,⟨(R u71 Z1174 71),Z5653,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z6759 u68 68),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3509,(R Z7296 u80 80),Z3509,Z3509⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5075 u84 84) u90 90),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1637,(R Z5805 u107 107),Z1637,Z1637⟩,⟨Z2619,(R (R Z6847 u28 28) u68 68),Z2619,Z2619⟩,⟨Z3776,Z7520,Z3776,Z3776⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5207 u90 90) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1893 u45 45),Z6098,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6948,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z4122 u84 84),(R (R Z7745 u28 28) u98 98),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩,⟨⟨Z986,(R (R Z5381 u90 90) u127 127),Z986,Z986⟩,⟨(R u121 Z2119 121),(R Z6555 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3189 62),Z7124,(R u62 Z3189 62),(R u62 Z3189 62)⟩,(R (R (R Z4412 u56 56) u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4510 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1092,(R Z5519 u93 93),Z1092,Z1092⟩,⟨Z2196,Z6694,Z2196,Z2196⟩,⟨Z3318,(R (R Z7192 u28 28) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1254 57),(R Z5708 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2454,(R (R Z6791 u68 68) u80 80),Z2454,Z2454⟩,⟨Z3589,(R Z7421 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u12 Z555 12),(R Z5128 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1726,(R Z5856 u127 127),Z1726,Z1726⟩,⟨Z2670,(R Z6874 u68 68),Z2670,Z2670⟩,⟨Z3858,(R Z7571 u99 99),Z3858,Z3858⟩⟩,⟨⟨(R u1 Z823 1),Z5271,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z6294 u80 80),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u121 Z2956 121),(R Z6996 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4206,(R Z7780 u99 99),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4607 u107 107) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1118,(R Z5570 u93 93),Z1118,Z1118⟩,⟨Z2250,(R (R Z6724 u68 68) u99 99),Z2250,Z2250⟩,⟨Z3375,Z7223,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z338 7),Z5016,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1389 91),(R (R Z5744 u56 56) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u57 Z2509 57),(R (R Z6811 u68 68) u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R (R (R Z7461 u80 80) u98 98) u99 99),Z3644,Z3644⟩⟩,⟨⟨Z654,(R (R Z5159 u84 84) u107 107),Z654,Z654⟩,⟨Z1820,(R Z5958 u68 68),Z1820,Z1820⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6891 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3880,Z7632,Z3880,Z3880⟩⟩,⟨⟨Z879,(R (R Z5304 u56 56) u120 120),Z879,Z879⟩,⟨(R u71 Z2013 71),Z6390,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),(R Z7045 u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4270 u90 90),Z7844,(R Z4270 u90 90),(R Z4270 u90 90)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4700 u56 56) u120 120),Z194,Z194⟩,⟨(R u7 Z1145 7),Z5632,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2285,(R Z6744 u68 68),Z2285,Z2285⟩,⟨Z3454,(R Z7267 u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5777,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2582,(R (R Z6832 u68 68) u99 99),Z2582,Z2582⟩,⟨Z3715,Z7499,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1836,(R Z6018 u68 68),Z1836,Z1836⟩,⟨(R u126 Z2816 126),Z6916,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4081,(R Z7693 u28 28),Z4081,Z4081⟩⟩,⟨⟨(R u91 Z954 91),(R Z5363 u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z2077 u120 120),Z6498,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3116,(R Z7078 u80 80),Z3116,Z3116⟩,(R Z4378 u93 93)⟩⟩,⟨⟨⟨Z288,(R Z4911 u84 84),Z288,Z288⟩,⟨Z1193,(R Z5663 u107 107),Z1193,Z1193⟩,⟨(R u62 Z2364 62),(R (R Z6764 u68 68) u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3524,(R Z7336 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z484,(R (R (R Z5079 u84 84) u90 90) u107 107),Z484,Z484⟩,⟨(R Z1653 u80 80),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2626,(R Z6854 u68 68),Z2626,Z2626⟩,⟨Z3783,(R (R Z7524 u28 28) u99 99),Z3783,Z3783⟩⟩,⟨⟨(R u12 Z764 12),(R Z5229 u93 93),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u109 Z1899 109),Z6118,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u57 Z2938 57),Z6958,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z4140 u84 84),(R (R Z7749 u28 28) u99 99),(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩,⟨⟨Z1023,(R Z5397 u90 90),Z1023,Z1023⟩,⟨Z2138,Z6582,Z2138,Z2138⟩,⟨(R u126 Z3201 126),(R Z7132 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4422⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25308 ok25308)
