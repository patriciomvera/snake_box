import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s16108 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 1117024657037197418) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 14497136776) (lf 3408183) (lf 136347495383080)) (node (node (lf 954848892909928580) (lf 1130525563401519142) (lf 954848892909928580) (lf 954848892909928580)) (lf 53332287348821) (lf 963856087935844376) (lf 8265096202707324796972)) (node (node (lf 125905692565637) (lf 12349145192) (lf 125905692565637) (lf 125905692565637)) (lf 1099008066820260004) (lf 1026943867054456856) (lf 100062672142390)) (node (node (lf 16644513974) (lf 14497022040) (lf 16644513974) (lf 16644513974)) (lf 2007251) (lf 8412670146501176623132) (lf 116561923440716))) (node (node (node (lf 10000343173) (lf 138001997955142) (lf 10000343173) (lf 10000343173)) (lf 1062962225558880396) (lf 3408225) (lf 117653784674344)) (node (node (lf 1677910037) (lf 1130512370872401982) (lf 1677910037) (lf 1677910037)) (lf 16711885013) (lf 94561490010136) (lf 954863182198259764)) (node (node (lf 1400875) (lf 104465953816638) (lf 1400875) (lf 1400875)) (lf 1071983720075411622) (lf 819740897712603164) (lf 963870382929657910)) (node (lf 1564735) (lf 2023543) (lf 123155772080156) (lf 9150593983432754987092))) (node (node (node (lf 1400971) (lf 2056332) (lf 1400971) (lf 1400971)) (lf 14295916691) (lf 3359091) (lf 136347495776296)) (node (node (lf 86321998758028) (lf 81373256810516) (lf 86321998758028) (lf 86321998758028)) (lf 53332690034775) (lf 918834384642424856) (lf 1116998268757737524)) (node (node (lf 1062944631225090188) (lf 972874286468104212) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1630363545429098570) (lf 8855211860285916020764) (lf 1116998268757737530)) (node (lf 14161633475) (lf 206716307161192) (lf 1008900880973791272) (lf 8486529212276024311894))) (node (node (node (lf 10134659219) (lf 134700241584150) (lf 10134659219) (lf 10134659219)) (lf 9003002018649834291348) (lf 9328607284) (lf 7896026213243641315372)) (node (node (lf 11208532131) (lf 82472499740694) (lf 11208532131) (lf 11208532131)) (lf 7181475939) (lf 13690830872) (lf 1026943867054456884)) (node (node (lf 11437512784544503578662) (lf 882806693040783396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 202317723713640) (lf 8264961085922410414108) (lf 15435874362)) (node (lf 125908377182341) (lf 3482023) (lf 954863182198259752) (lf 1035951066711900256)))) (node (node (node (node (lf 1597573) (lf 134700107628564) (lf 1597573) (lf 1597573)) (lf 58829979607107) (lf 3375445) (lf 1080969471201902632)) (node (node (lf 1237015) (lf 1130507971483648042) (lf 1237015) (lf 1237015)) (lf 53332287348761) (lf 85769020735512) (lf 8412679162496524402732)) (node (node (lf 125355869642884) (lf 999917873659625560) (lf 125355869642884) (lf 125355869642884)) (lf 1892455) (lf 1117015860944044056) (lf 8265060179407863906358)) (node (node (lf 4228341787) (lf 130854232637544) (lf 4228341787) (lf 4228341787)) (lf 2023635) (lf 9150539909450900865052) (lf 126457528238156))) (node (node (node (lf 11074117765) (lf 138003608567902) (lf 11074117765) (lf 11074117765)) (lf 13893198023) (lf 3391845) (lf 737320)) (node (node (lf 1261056275853262868) (lf 16845946950) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 50033349713947) (lf 963864884028997656) (lf 1035927976698888244)) (node (node (lf 94569476931722) (lf 6124994653782087483412) (lf 94569476931722) (lf 94569476931722)) (lf 62129454243941) (lf 1026906483658653724) (lf 12214550582)) (node (lf 12886466718) (lf 7986798679) (lf 1035913683316555804) (lf 8855473099850629562452))) (node (node (node (lf 774704907278172292) (lf 1103466581033435156) (lf 774704907278172292) (lf 774704907278172292)) (lf 1531272257522516036) (lf 3375481) (lf 819749693805723692)) (node (node (lf 120956816359564) (lf 738671711876317204) (lf 120956816359564) (lf 120956816359564)) (lf 123160269340830) (lf 1026920777309929496) (lf 1026937269984591924)) (node (node (lf 131954281685164) (lf 1071957876316946452) (lf 131954281685164) (lf 131954281685164)) (lf 16175177901) (lf 954848888547082268) (lf 116555346772026)) (node (lf 14295802051) (lf 136905708437720) (lf 3892740136) (lf 14362165334))) (node (node (node (lf 10403111059) (lf 1130514567479771162) (lf 10403111059) (lf 10403111059)) (lf 52232641372183) (lf 100064886997046) (lf 94564040261676)) (node (node (lf 11476983971) (lf 90169081135140) (lf 11476983971) (lf 11476983971)) (lf 15369789603) (lf 1035944469373550616) (lf 15301640244)) (node (node (lf 105015777091735) (lf 11006705700) (lf 105015777091735) (lf 105015777091735)) (lf 132507124990128) (lf 100066027552796) (lf 16107044922)) (node (lf 15503777987) (lf 3522841) (lf 1035927976698888232) (lf 136354475212896)))) (node (node (node (node (lf 1335435) (lf 137999045165082) (lf 1335435) (lf 1335435)) (lf 113263322349706) (lf 3539285) (lf 13690830888)) (node (node (lf 118208171532435) (lf 1130525563669954602) (lf 118208171532435) (lf 118208171532435)) (lf 66526426865689) (lf 3489988632) (lf 9150593961442522431532)) (node (node (lf 100066766635142) (lf 972858892768444436) (lf 100066766635142) (lf 100066766635142)) (lf 61029808136231) (lf 15301640216) (lf 8412670160794827784246)) (node (node (lf 483373) (lf 1071967769371410506) (lf 483373) (lf 483373)) (lf 2056371) (lf 8412679153700431380508) (lf 8265105231896812109908))) (node (node (node (lf 13221798021) (lf 137998642544660) (lf 13221798021) (lf 13221798021)) (lf 16040714439) (lf 3359079) (lf 1035953265466703912)) (node (node (lf 87421711769747) (lf 1130534361910591562) (lf 87421711769747) (lf 87421711769747)) (lf 15101305045) (lf 1116987273641295896) (lf 117653516009524)) (node (node (lf 97318390292621) (lf 6125057704176870785044) (lf 97318390292621) (lf 97318390292621)) (lf 62129454243881) (lf 1116978477548240924) (lf 123157516910646)) (node (lf 12953567408) (lf 16712130775) (lf 10469851164) (lf 9150666041026793046100))) (node (node (node (lf 7527046286980775231620) (lf 134700107366420) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 119311307530437) (lf 3473785) (lf 1008900880973856812)) (node (node (lf 12819095703) (lf 972858892500008980) (lf 12819095703) (lf 12819095703)) (lf 193520556818520) (lf 116553870163992) (lf 1117009263874179124)) (node (node (lf 3691421747) (lf 1071938082557460500) (lf 3691421747) (lf 3691421747)) (lf 1957999) (lf 85769020932124) (lf 7114276922)) (node (lf 14295867589) (lf 136905573990584) (lf 6040223784) (lf 126450951569498))) (node (node (node (lf 1220629) (lf 134702523777060) (lf 1220629) (lf 1220629)) (lf 119311441649815) (lf 117657073008698) (lf 1080958476085575724)) (node (node (lf 15235113123) (lf 972868788104658982) (lf 15235113123) (lf 15235113123)) (lf 1876069) (lf 14227767320) (lf 131948912394292)) (node (node (lf 105015642742935) (lf 7453376409769309945894) (lf 105015642742935) (lf 105015642742935)) (lf 974899) (lf 1116978477548388380) (lf 117660629778496)) (node (lf 8486466157489704943750) (lf 3457321) (lf 112155286781992) (lf 126459138850916)))) (node (node (node (node (lf 1597603) (lf 16845766792) (lf 1597603) (lf 1597603)) (lf 112713566560397) (lf 3359067) (lf 1035944469373550632)) (node (node (lf 963857191810515078) (lf 2056368) (lf 963857191810515078) (lf 963857191810515078)) (lf 136903762043093) (lf 125351036780568) (lf 11543593004)) (node (node (lf 57727112241189) (lf 972862191303327770) (lf 57727112241189) (lf 57727112241189)) (lf 135805726941383) (lf 16107044888) (lf 116560447045686)) (node (lf 532509) (lf 9224480056518695862450) (lf 1080949679992815644) (lf 117661971955796))) (node (node (node (lf 1630343) (lf 137999850504230) (lf 1630343) (lf 1630343)) (lf 6107603027) (lf 3457387) (lf 126450951569448)) (node (node (lf 86871821664394) (lf 134705073422430) (lf 86871821664394) (lf 86871821664394)) (lf 14832803997) (lf 126450682724376) (lf 131948912001076)) (node (node (lf 130304007577741) (lf 8191093040436098662420) (lf 130304007577741) (lf 130304007577741)) (lf 66527500738601) (lf 7822194192156302082076) (lf 12214681654)) (node (lf 14161584323) (lf 16577650871) (lf 819749693805658152) (lf 8412724221582542372950))) (node (node (node (lf 1695879) (lf 1130512368188047382) (lf 1695879) (lf 1695879)) (lf 9003002018649834406084) (lf 85771235524636) (lf 1116987273641361452)) (node (node (lf 6509797401) (lf 747680010642702358) (lf 6509797401) (lf 6509797401)) (lf 15101313240) (lf 954875276826345496) (lf 1080981565829988404)) (node (node (lf 3557187621) (lf 10067181590) (lf 3557187621) (lf 3557187621)) (lf 16108085454) (lf 7527091322972686172188) (lf 1117018059967332410)) (node (lf 15369543813) (lf 2007261) (lf 131948911951912) (lf 16643981402))) (node (node (node (lf 46732801187861) (lf 1130507971215212582) (lf 46732801187861) (lf 46732801187861)) (lf 9076798002144061571222) (lf 774704900767711256) (lf 7822338316140471222316)) (node (node (lf 55528357437477) (lf 118759068074072) (lf 55528357437477) (lf 55528357437477)) (lf 1603336999258325028) (lf 1080981565829988376) (lf 16643981364)) (node (node (lf 9076653868811560468630) (lf 972868785957175334) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1666396739890462770) (lf 7822338307344378200092) (lf 8855473088855513284672)) (node (lf 14564237449) (lf 3473717) (lf 123151745237032) (lf 136354743648356))))) (node (node (node (node (node (lf 1138821) (lf 16643981418) (lf 1138821) (lf 1138821)) (lf 14497120392) (lf 3547567) (lf 475176)) (node (node (lf 116558702747794) (lf 137999850209318) (lf 116558702747794) (lf 116558702747794)) (lf 66526426882133) (lf 85767946993688) (lf 8412670155297269645356)) (node (node (lf 94569074278532) (lf 107761267179588) (lf 94569074278532) (lf 94569074278532)) (lf 1099004218327990436) (lf 1035951066443415576) (lf 12214288438)) (node (node (lf 136352328261814) (lf 1507432) (lf 136352328261814) (lf 136352328261814)) (lf 2007219) (lf 8486457122796149047324) (lf 8855401037858544992332))) (node (node (node (lf 11074084997) (lf 138002266390602) (lf 11074084997) (lf 11074084997)) (lf 1062970472097464460) (lf 3490145) (lf 1008923970718318632)) (node (node (lf 48929945346069) (lf 1130514569895690302) (lf 48929945346069) (lf 48929945346069)) (lf 16711950553) (lf 94561892663320) (lf 963870381587218484)) (node (node (lf 58827831877675) (lf 1507468) (lf 58827831877675) (lf 58827831877675)) (lf 1108012517094375590) (lf 954848888546983964) (lf 8855401025763917086774)) (node (lf 35738356244535) (lf 8121147495) (lf 8855464061865049227292) (lf 123159530176596))) (node (node (node (lf 1663115) (lf 138003608600670) (lf 1663115) (lf 1663115)) (lf 14430134419) (lf 3391859) (lf 868392)) (node (node (lf 120956816408724) (lf 84671791693850) (lf 120956816408724) (lf 120956816408724)) (lf 123710025162959) (lf 954863182198259736) (lf 12885426228)) (node (node (lf 1062946280693858444) (lf 891813891221798932) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1630361895557480490) (lf 9150359765465805717532) (lf 12885426234)) (node (lf 15235375299) (lf 206716307161176) (lf 1116987273641295912) (lf 8855464093750886432854))) (node (node (node (lf 10403094675) (lf 1130534358420930582) (lf 10403094675) (lf 10403094675)) (lf 1761367) (lf 1105972) (lf 8412535047308448284716)) (node (node (lf 11476967587) (lf 96768030212132) (lf 11476967587) (lf 11476967587)) (lf 7181492323) (lf 963886874261880856) (lf 15033172020)) (node (node (lf 11437512784544503578646) (lf 101166076461092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 202317723713640) (lf 8486322014807327686684) (lf 131948912394298)) (node (lf 8412670172895966150788) (lf 3514795) (lf 963870381587218472) (lf 126458870415456)))) (node (node (node (node (lf 1335431) (lf 137998642511892) (lf 1335431) (lf 1335431)) (lf 927853687049044106) (lf 3391829) (lf 12885426216)) (node (node (lf 47832447000599) (lf 1130512369530224682) (lf 47832447000599) (lf 47832447000599)) (lf 66526426882073) (lf 1116978477548142616) (lf 8855401020266358947884)) (node (node (lf 1368103) (lf 118756383457368) (lf 1368103) (lf 1368103)) (lf 61029942616135) (lf 15033171992) (lf 8486421108292781178934)) (node (node (lf 34638576050203) (lf 909835983359918150) (lf 34638576050203) (lf 34638576050203)) (lf 2023603) (lf 116558702215196) (lf 13691076684))) (node (node (node (lf 13221601413) (lf 16442785896) (lf 13221601413) (lf 13221601413)) (lf 14966972619) (lf 3457381) (lf 1026943867054456872)) (node (node (lf 1269787) (lf 138001997692998) (lf 1269787) (lf 1269787)) (lf 1558297154224275530) (lf 1008900880973791256) (lf 1080963973643681844)) (node (node (lf 11476942986) (lf 828744804740546580) (lf 11476942986) (lf 11476942986)) (lf 66527500755045) (lf 1035913683047612444) (lf 8412724203990356328502)) (node (lf 12819284126) (lf 7986798647) (lf 8855473069064303984668) (lf 126458065109076))) (node (node (node (lf 918820095354028164) (lf 1103472078591655956) (lf 918820095354028164) (lf 918820095354028164)) (lf 1531272257522515988) (lf 3408249) (lf 864785690750517292)) (node (node (lf 10671579287) (lf 747678911131074580) (lf 10671579287) (lf 10671579287)) (lf 123160269275294) (lf 1035927976698888216) (lf 1035944469373550644)) (node (node (lf 16107577516) (lf 118757188632596) (lf 16107577516) (lf 16107577516)) (lf 15906676941) (lf 963856087936040988) (lf 1080980466318344250)) (node (lf 15369543875) (lf 136905708437688) (lf 112155286732840) (lf 131955757547606))) (node (node (node (lf 14161207443) (lf 16845586458) (lf 14161207443) (lf 14161207443)) (lf 103367511432038939215151126) (lf 100064887128118) (lf 1008900880973905964)) (node (node (lf 12013854883) (lf 1071946880395362340) (lf 12013854883) (lf 12013854883)) (lf 15504007363) (lf 116555346771992) (lf 126450951569460)) (node (node (lf 101717107859607) (lf 972867686445547556) (lf 101717107859607) (lf 101717107859607)) (lf 16175169712) (lf 864776894657544220) (lf 16643981370)) (node (lf 14430101703) (lf 3244315) (lf 100062672109608) (lf 1035953265735155812)))) (node (node (node (node (lf 1597579) (lf 134701181370404) (lf 1597579) (lf 1597579)) (lf 1679437) (lf 3359063) (lf 963886874261880872)) (node (node (lf 118209782145171) (lf 134701583761450) (lf 118209782145171) (lf 118209782145171)) (lf 66526963769369) (lf 116553870016536) (lf 9150611975841031946284)) (node (node (lf 126455045701766) (lf 10067476502) (lf 126455045701766) (lf 126455045701766)) (lf 108203214782563847118798918) (lf 1080990361923141656) (lf 8486457137089800208438)) (node (node (lf 483357) (lf 14496366680) (lf 483357) (lf 483357)) (lf 1859795) (lf 8486466129995403804700) (lf 8412679184486756958292))) (node (node (node (lf 1122439) (lf 137998776762390) (lf 1122439) (lf 1122439)) (lf 16040845519) (lf 3408231) (lf 1080989262411497512)) (node (node (lf 711654513434574986) (lf 16846143582) (lf 711654513434574986) (lf 711654513434574986)) (lf 15101305037) (lf 100059182432280) (lf 123151745237044)) (node (node (lf 130304007577771) (lf 828752501322055700) (lf 130304007577771) (lf 130304007577771)) (lf 66527500754985) (lf 10469310492) (lf 125356540198966)) (node (lf 12953518256) (lf 16712130743) (lf 9150666010240467468316) (lf 131955623329876))) (node (node (node (lf 1302667) (lf 137998642249748) (lf 1302667) (lf 1302667)) (lf 117112149942421) (lf 3506553) (lf 1026915279751774252)) (node (node (lf 14966579351) (lf 999880490264281108) (lf 14966579351) (lf 14966579351)) (lf 123710025212121) (lf 117653516009496) (lf 14227767348)) (node (node (lf 3959873587) (lf 828752501456273430) (lf 3959873587) (lf 3959873587)) (lf 62129856929895) (lf 1080949679992504348) (lf 136347495645242)) (node (lf 15369609413) (lf 2056429) (lf 123151745187880) (lf 15435874394))) (node (node (node (lf 29139004497941) (lf 1103500666968145956) (lf 29139004497941) (lf 29139004497941)) (lf 118211661586583) (lf 9328869434) (lf 1116987273641410604)) (node (node (lf 8338730055520019054755) (lf 91268592762918) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 57731139264549) (lf 1008923970718318616) (lf 868404)) (node (node (lf 9076653869361651925158) (lf 909818391173873702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 811091) (lf 10469457948) (lf 12885639232)) (node (lf 14564253893) (lf 3522857) (lf 116553870164008) (lf 15301689444)))) (node (node (node (node (lf 7158066364012550996100) (lf 16443179144) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 121509793800333) (lf 3391835) (lf 1080980466318344232)) (node (node (lf 963870385950048390) (lf 134705074077790) (lf 963870385950048390) (lf 963870385950048390)) (lf 15101272279) (lf 126450682626072) (lf 131952938975276)) (node (node (lf 1333122667058085924) (lf 90169349570596) (lf 1333122667058085924) (lf 1333122667058085924)) (lf 131407143297191) (lf 16643981336) (lf 963870381855916086)) (node (lf 434221) (lf 2040053) (lf 10469720092) (lf 14227816532))) (node (node (node (lf 9195012228) (lf 138000118939690) (lf 9195012228) (lf 9195012228)) (lf 6107619411) (lf 3285391) (lf 1080990361923141672)) (node (node (lf 1286173) (lf 1130534363252768862) (lf 1286173) (lf 1286173)) (lf 14832738461) (lf 7113965592) (lf 136347495383092)) (node (node (lf 130303739076749) (lf 738671709728833556) (lf 130303739076749) (lf 130303739076749)) (lf 66528037642281) (lf 7895981168451274506268) (lf 131953610063926)) (node (lf 15235326147) (lf 1117028512710705334) (lf 94561892663336) (lf 8855446079352376918102))) (node (node (node (lf 1695903) (lf 1130514567211335702) (lf 1695903) (lf 1695903)) (lf 9003002018649834406036) (lf 85771235573788) (lf 11543150636)) (node (node (lf 6510092317) (lf 96767090688022) (lf 6510092317) (lf 6510092317)) (lf 15101296856) (lf 1008918473160097816) (lf 14362001460)) (node (node (lf 3557072917) (lf 8191327228716233981974) (lf 3557072917) (lf 3557072917)) (lf 131957436235982) (lf 7822239228152575868956) (lf 15301640250)) (node (lf 125908377247941) (lf 1941725) (lf 136347495333928) (lf 8486529217773582450784))) (node (node (node (lf 117108525670547) (lf 1130512369261789222) (lf 117108525670547) (lf 117108525670547)) (lf 9076770979996205891734) (lf 85765396856856) (lf 7896125292435443646508)) (node (node (lf 55528894308389) (lf 11812274280) (lf 55528894308389) (lf 55528894308389)) (lf 1603338648727093284) (lf 1117010363385823256) (lf 918834384642457654)) (node (node (lf 136902151184567) (lf 108864000032838) (lf 136902151184567) (lf 136902151184567)) (lf 2023669) (lf 112160655638556) (lf 136352327729216)) (node (lf 14497136836) (lf 3506485) (lf 126450682773544) (lf 15435907174))))) (node (node (node (node (node (lf 1204357) (lf 136355548954736) (lf 1204357) (lf 1204357)) (lf 1663051) (lf 3391821) (lf 1035933474257109032)) (node (node (lf 116558232961156) (lf 1130534359494672422) (lf 116558232961156) (lf 116558232961156)) (lf 48934106603545) (lf 1026906483658555416) (lf 9150539918246993887276)) (node (node (lf 125355869642914) (lf 14496628824) (lf 125355869642914) (lf 125355869642914)) (lf 9003074083391570215076) (lf 123152416636952) (lf 7822338321638029361206)) (node (node (lf 16644571321) (lf 999917876880851032) (lf 16644571321) (lf 16644571321)) (lf 2056439) (lf 954848890023739420) (lf 117661435084876))) (node (node (node (lf 13221568645) (lf 2056328) (lf 13221568645) (lf 13221568645)) (lf 8707854107422429315212) (lf 3514795) (lf 14362001448)) (node (node (lf 5972893719) (lf 16845881406) (lf 5972893719) (lf 5972893719)) (lf 1117015867454570708) (lf 918828887084204056) (lf 100061598367796)) (node (node (lf 1342104577746755618) (lf 12349177960) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 1108016365720617126) (lf 963856087935942684) (lf 117659958689846)) (node (lf 106115691372703) (lf 8121147479) (lf 9150611967044938924060) (lf 9150611997831264501844))) (node (node (node (lf 112711552835717) (lf 138004682342510) (lf 112711552835717) (lf 112711552835717)) (lf 963886882651390098) (lf 3506547) (lf 1117024657037197352)) (node (node (lf 120956816408716) (lf 11812307080) (lf 120956816408716) (lf 120956816408716)) (lf 123710025162911) (lf 963870381587218456) (lf 1117004865827602484)) (node (node (lf 132504104607917) (lf 12349243412) (lf 132504104607917) (lf 132504104607917)) (lf 16175177957) (lf 94568469331996) (lf 954875276826345530)) (node (lf 1613893) (lf 206716307046488) (lf 11543085096) (lf 125358687682646))) (node (node (node (lf 12013707411) (lf 1130496975293464602) (lf 12013707411) (lf 12013707411)) (lf 52232775720983) (lf 100064886734902) (lf 100067101294636)) (node (node (lf 12013838499) (lf 11006967844) (lf 12013838499) (lf 12013838499)) (lf 15504023779) (lf 1008922871206674456) (lf 1080989262411497524)) (node (node (lf 11437512780695877238806) (lf 882795693897973796) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 24696987752) (lf 819740901202378780) (lf 868410)) (node (lf 1630279) (lf 3227927) (lf 1008906378532012072) (lf 15033253984)))) (node (node (node (node (lf 1597575) (lf 134700241846294) (lf 1597575) (lf 1597575)) (lf 113263389532298) (lf 3473749) (lf 1035940071326973992)) (node (node (lf 1252047979033059346) (lf 1130514568553513002) (lf 1252047979033059346) (lf 1252047979033059346)) (lf 66526963769429) (lf 10469212184) (lf 117659287601196)) (node (node (lf 56628540153895) (lf 130851011412072) (lf 56628540153895) (lf 56628540153895)) (lf 61029942616103) (lf 1035953265466703896) (lf 8855355989767643299894)) (node (node (lf 532539) (lf 8781560015069509140550) (lf 532539) (lf 532539)) (lf 2056419) (lf 963856088204754972) (lf 9150666036628746534988))) (node (node (node (lf 11074183301) (lf 16845439080) (lf 11074183301) (lf 11074183301)) (lf 16040714443) (lf 3506533) (lf 1035951066443415592)) (node (node (lf 50031738724379) (lf 1130534361642156102) (lf 50031738724379) (lf 50031738724379)) (lf 1558297154224275482) (lf 1026915279751708696) (lf 12214255668)) (node (node (lf 1417261) (lf 7969669061156398088212) (lf 1417261) (lf 1417261)) (lf 57731273498665) (lf 85769020833820) (lf 8486511180285328752694)) (node (lf 106115691389105) (lf 7986667575) (lf 126454307012636) (lf 1080980466318524500))) (node (node (node (lf 918828891447050372) (lf 134702523645972) (lf 918828891447050372) (lf 918828891447050372)) (lf 1531270608053633044) (lf 3424633) (lf 954857684640104492)) (node (node (lf 12819095707) (lf 96766956470292) (lf 12819095707) (lf 12819095707)) (lf 122609909481630) (lf 1080963973643681816) (lf 116555346772020)) (node (node (lf 16107700401) (lf 9932963860) (lf 16107700401) (lf 16107700401)) (lf 15906676909) (lf 1026906483658752028) (lf 14227767354)) (node (lf 125907840311491) (lf 1121531563521802424) (lf 116553870114856) (lf 136353804124246))) (node (node (node (lf 14161240211) (lf 134700510019610) (lf 14161240211) (lf 14161240211)) (lf 119311441748119) (lf 112159514787898) (lf 1035922479140782124)) (node (node (lf 15235080355) (lf 96768164429862) (lf 15235080355) (lf 15235080355)) (lf 15504007331) (lf 1080980466318344216) (lf 1080990361923141684)) (node (node (lf 135802102669479) (lf 12349390886) (lf 135802102669479) (lf 135802102669479)) (lf 974947) (lf 85767947239452) (lf 112163071557696)) (node (lf 15503843527) (lf 3375401) (lf 1080963973643681832) (lf 8855473108646722584676)))) (node (node (node (node (lf 1335443) (lf 137999850471462) (lf 1335443) (lf 1335443)) (lf 182524098199620) (lf 3424599) (lf 1008922871206674472)) (node (node (lf 118209782210711) (lf 1130534359763107882) (lf 118209782210711) (lf 118209782210711)) (lf 123709622509781) (lf 117653515862040) (lf 125355869110316)) (node (node (lf 1035927981061849222) (lf 972859992280072214) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 108203214782563847118798886) (lf 15435874328) (lf 954863183674900534)) (node (node (lf 532533) (lf 14899019870) (lf 532533) (lf 532533)) (lf 1859763) (lf 8855401011470265925660) (lf 8855401042256591503444))) (node (node (node (lf 1237127) (lf 137999045197850) (lf 1237127) (lf 1237127)) (lf 1728595) (lf 3391851) (lf 1117018059967332392)) (node (node (lf 86871888846986) (lf 16846274670) (lf 86871888846986) (lf 86871888846986)) (lf 15101304989) (lf 3892740120) (lf 126450682773556)) (node (node (lf 97318390243469) (lf 7305649324896429572116) (lf 97318390243469) (lf 97318390243469)) (lf 66528037642341) (lf 774704901304713244) (lf 8855473083357955145782)) (node (lf 13356277955) (lf 16577781975) (lf 131951865233436) (lf 1080981565830021206))) (node (node (node (lf 1695883) (lf 1103472078725873686) (lf 1695883) (lf 1695883)) (lf 119311307415701) (lf 3416479) (lf 1035922479140732972)) (node (node (lf 14966841503) (lf 81372988112916) (lf 14966841503) (lf 14966841503)) (lf 123709958095064) (lf 475160) (lf 1026938369496236084)) (node (node (lf 12282388643) (lf 738672809240461334) (lf 12282388643) (lf 12282388643)) (lf 132507192058063) (lf 1116978477548339228) (lf 737338)) (node (lf 15369674949) (lf 2056413) (lf 125351036878888) (lf 868442))) (node (node (node (lf 46731190542357) (lf 134701181108260) (lf 46731190542357) (lf 46731190542357)) (lf 122609976533143) (lf 9329000506) (lf 11543199788)) (node (node (lf 1351717) (lf 1071947979906990118) (lf 1351717) (lf 1351717)) (lf 1603338648727339076) (lf 1026938369496236056) (lf 1117024657037197364)) (node (node (lf 9076653869361651925142) (lf 8781559997477323096102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 811059) (lf 864776897476165660) (lf 1008911876761583680)) (node (lf 13356277897) (lf 3260715) (lf 117653516009512) (lf 9150666049822886068324)))) (node (node (node (node (lf 1089541) (lf 16845832328) (lf 1089541) (lf 1089541)) (lf 1062970472097464516) (lf 3440987) (lf 1117009263874179112)) (node (node (lf 963870386419851398) (lf 138003608961118) (lf 963870386419851398) (lf 963870386419851398)) (lf 16711885015) (lf 131948911853592) (lf 100059450884148)) (node (node (lf 1333122667058085924) (lf 909820592613048362) (lf 1333122667058085924) (lf 1333122667058085924)) (lf 1108016365720846534) (lf 774704900767809564) (lf 8265105215404137693238)) (node (lf 434205) (lf 2007269) (lf 8486511165991677591580) (lf 8486511196778003169364))) (node (node (node (lf 1155211) (lf 16443179148) (lf 1155211) (lf 1155211)) (lf 14430150867) (lf 3457393) (lf 1117019159478976552)) (node (node (lf 1946378261) (lf 134706147213416) (lf 1946378261) (lf 1946378261)) (lf 1008927826794610844) (lf 136347495333912) (lf 475188)) (node (node (lf 1062946280693907620) (lf 7969741118750436147220) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 61030076801067) (lf 774704903854850076) (lf 136351656640566)) (node (lf 13624729795) (lf 2039929) (lf 954857684640038952) (lf 9150593984532266614870))) (node (node (node (lf 113260301992070) (lf 16845553686) (lf 113260301992070) (lf 113260301992070)) (lf 9002984002601856041108) (lf 94567328546860) (lf 819749694074175532)) (node (node (lf 6510092313) (lf 101165137199126) (lf 6510092313) (lf 6510092313)) (lf 1859683) (lf 1080976068271767576) (lf 136347495645236)) (node (node (lf 1387137825643986964) (lf 972859989864153110) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 16040902862) (lf 7896026204447548293148) (lf 126450951569466)) (node (lf 117111747289221) (lf 137455329968348) (lf 426024) (lf 8855464099248444571744))) (node (node (node (lf 117108525670533) (lf 1130514568285077542) (lf 117108525670533) (lf 117108525670533)) (lf 9076798001593970114710) (lf 819740897712504856) (lf 112161729380396)) (node (node (lf 55528894341157) (lf 1507464) (lf 55528894341157) (lf 55528894341157)) (lf 130307497435301) (lf 14362001432) (lf 100061598400566)) (node (node (lf 12886417590) (lf 1071965575314260038) (lf 12886417590) (lf 12886417590)) (lf 2056437) (lf 7896161312436369653788) (lf 8265096220299510841420)) (node (lf 118760544960648) (lf 3522869) (lf 7114014760) (lf 9150666050922397696102))))) (node (node (node (node (node (lf 1335429) (lf 16845471880) (lf 1335429) (lf 1335429)) (lf 58829979623499) (lf 3457357) (lf 105560230330408)) (node (node (lf 116558702747780) (lf 138001058709546) (lf 116558702747780) (lf 116558702747780)) (lf 66526963769431) (lf 1035913683047514136) (lf 8265105209906579554348)) (node (node (lf 125355399856260) (lf 1114216) (lf 125355399856260) (lf 125355399856260)) (lf 1099008066820014244) (lf 1080987063388209176) (lf 7896125297933001785398)) (node (node (lf 4228341803) (lf 118759604682840) (lf 4228341803) (lf 4228341803)) (lf 2023651) (lf 8855392004271011168284) (lf 8486511192379956658252))) (node (node (node (lf 10000375941) (lf 138003205914712) (lf 10000375941) (lf 10000375941)) (lf 1062970472097415308) (lf 3375461) (lf 136347495645224)) (node (node (lf 5972893717) (lf 1130514570432561222) (lf 5972893717) (lf 5972893717)) (lf 52232909840411) (lf 954857684640038936) (lf 1026920777309929524)) (node (node (lf 11544125578) (lf 6051207677487115059220) (lf 11544125578) (lf 11544125578)) (lf 9076870067985174806694) (lf 1008892084880736284) (lf 1035927976699183158)) (node (lf 12886466742) (lf 8121147447) (lf 125354795368476) (lf 125358553464916))) (node (node (node (lf 112711552966797) (lf 1103464382010146836) (lf 112711552966797) (lf 112711552966797)) (lf 48933972254741) (lf 3252619) (lf 16107044904)) (node (node (lf 990878240020267148) (lf 675621317093015572) (lf 990878240020267148) (lf 990878240020267148)) (lf 123160269340878) (lf 1008906378532012056) (lf 13690830900)) (node (node (lf 12886352044) (lf 101165002719252) (lf 12886352044) (lf 12886352044)) (lf 16175177933) (lf 819740897712701468) (lf 963886874261880890)) (node (lf 55531042086981) (lf 136905775325369) (lf 100059182432296) (lf 126458199326806))) (node (node (node (lf 14161191059) (lf 138001058578458) (lf 14161191059) (lf 14161191059)) (lf 48934106488855) (lf 918834388870463542) (lf 954857684640153644)) (node (node (lf 15235063971) (lf 972867688593031204) (lf 15235063971) (lf 15235063971)) (lf 15369789635) (lf 1026937269984591896) (lf 1117018059967332404)) (node (node (lf 105015777091751) (lf 122056797306916) (lf 105015777091751) (lf 105015777091751)) (lf 16175186156) (lf 8855256896282189807644) (lf 1117024657037197370)) (node (lf 13893165251) (lf 3277079) (lf 1026920777309929512) (lf 131956428636256)))) (node (node (node (node (lf 1204363) (lf 137998776729622) (lf 1204363) (lf 1204363)) (lf 112163810721930) (lf 3490133) (lf 1117004865827602472)) (node (node (lf 100615985488019) (lf 16845717546) (lf 100615985488019) (lf 100615985488019)) (lf 53332287332377) (lf 94560953106456) (lf 8412724198492798189612)) (node (node (lf 127005875298467) (lf 9933258772) (lf 127005875298467) (lf 127005875298467)) (lf 57731273252903) (lf 1080989262411497496) (lf 7896161326730020814902)) (node (node (lf 483381) (lf 13288407110) (lf 483381) (lf 483381)) (lf 2056403) (lf 8265105201110486532124) (lf 131955086458956))) (node (node (node (lf 13221666949) (lf 138004682309742) (lf 13221666949) (lf 13221666949)) (lf 14966972615) (lf 3539301) (lf 15033172008)) (node (node (lf 1270046982634954770) (lf 16845979722) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 1558295504352788506) (lf 1035922479140667416) (lf 116553870164020)) (node (node (lf 97318390292645) (lf 84672327663636) (lf 97318390292645) (lf 97318390292645)) (lf 66528037642343) (lf 1080949679992406044) (lf 1008906379203444790)) (node (lf 12953567416) (lf 16712130791) (lf 1080949679992946716) (lf 14227947604))) (node (node (node (lf 918828892453707914) (lf 138001058529300) (lf 918828892453707914) (lf 918828892453707914)) (lf 1531272257522401300) (lf 3449251) (lf 963864884029063212)) (node (node (lf 14966579355) (lf 101165002981396) (lf 14966579355) (lf 14966579355)) (lf 6510338137) (lf 12214255640) (lf 1080980466318344244)) (node (node (lf 1466419) (lf 8191327227616722354196) (lf 1466419) (lf 1466419)) (lf 15906480301) (lf 1035913683047710748) (lf 1035945568885194810)) (node (lf 125908377182403) (lf 1121531563521802424) (lf 117653515960360) (lf 15301640282))) (node (node (node (lf 7748434236364146507923) (lf 1130534358689366042) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 122610110881991) (lf 116557561364538) (lf 94565114003500)) (node (node (lf 12013887651) (lf 11141185574) (lf 12013887651) (lf 12013887651)) (lf 1035953273856082082) (lf 1117009263874179096) (lf 15435874356)) (node (node (lf 135802102669463) (lf 1071957877524906022) (lf 135802102669463) (lf 135802102669463)) (lf 974931) (lf 85769020981276) (lf 8855392024062220468288)) (node (lf 15503909063) (lf 3408169) (lf 12214255656) (lf 9150621013826612281444)))) (node (node (node (node (lf 1597587) (lf 138000118906922) (lf 1597587) (lf 1597587)) (lf 182524098199620) (lf 3490135) (lf 1026937269984591912)) (node (node (lf 819742003734659206) (lf 2007216) (lf 819742003734659206) (lf 819742003734659206)) (lf 14564384981) (lf 6040125464) (lf 126455380754476)) (node (node (lf 126456052375686) (lf 10335911962) (lf 126456052375686) (lf 126456052375686)) (lf 131407143526599) (lf 868376) (lf 8855392018564662329398)) (node (lf 532525) (lf 1728691) (lf 117658213859356) (lf 9150548947436481200212))) (node (node (node (lf 1368199) (lf 137999716286500) (lf 1368199) (lf 1368199)) (lf 5839167571) (lf 3441003) (lf 15301640232)) (node (node (lf 85772310036618) (lf 1130525566756962392) (lf 85772310036618) (lf 85772310036618)) (lf 14832804045) (lf 125351036878872) (lf 7114014772)) (node (node (lf 130304007577765) (lf 7969732111551181389844) (lf 130304007577765) (lf 130304007577765)) (lf 62129454227497) (lf 6715389547731715719196) (lf 126456051843126)) (node (lf 13624713411) (lf 16577781943) (lf 94561490010152) (lf 14362034262))) (node (node (node (lf 1302663) (lf 1130496975025029142) (lf 1302663) (lf 1302663)) (lf 121510330671253) (lf 3383707) (lf 1080958476085526572)) (node (node (lf 4362313753) (lf 738672811387944982) (lf 4362313753) (lf 4362313753)) (lf 15101313244) (lf 12885426200) (lf 1035945568885194804)) (node (node (lf 12282388627) (lf 7969741119849947774998) (lf 12282388627) (lf 12282388627)) (lf 16108085478) (lf 10469408796) (lf 15033172026)) (node (lf 14295801989) (lf 2007277) (lf 126450682724392) (lf 16107044954))) (node (node (node (lf 46732801155093) (lf 1130496976098770982) (lf 46732801155093) (lf 46732801155093)) (lf 9076798002144061571270) (lf 1105978) (lf 105564659515436)) (node (node (lf 29140078370853) (lf 12349472904) (lf 29140078370853) (lf 29140078370853)) (lf 1603338648727339044) (lf 1035945568885194776) (lf 16107044916)) (node (node (lf 9076626847213796245654) (lf 8191327237512327004198) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 679987) (lf 105563585773596) (lf 123158187999296)) (node (lf 14564253833) (lf 3391797) (lf 6040272936) (lf 131956697071716)))) (node (node (node (node (lf 9463472261) (lf 138001461084222) (lf 9463472261) (lf 9463472261)) (lf 990904631520952460) (lf 3375457) (lf 14227767336)) (node (node (lf 7896026205551422750854) (lf 16443179112) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 15101272277) (lf 327704) (lf 918834384642424884)) (node (node (lf 162734700568614) (lf 12349472908) (lf 162734700568614) (lf 162734700568614)) (lf 1108016365720846502) (lf 85765396955164) (lf 8412679167994082541622)) (node (lf 368669) (lf 2007253) (lf 8855446047466539712540) (lf 8855446078252865290324))) (node (node (node (lf 1269899) (lf 138001461116990) (lf 1269899) (lf 1269899)) (lf 14295916739) (lf 3482023) (lf 15435874344)) (node (node (lf 121506572181645) (lf 138004682096744) (lf 121506572181645) (lf 121506572181645)) (lf 1826911) (lf 426008) (lf 105560230330420)) (node (node (lf 1062946280693907596) (lf 747678908983590932) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 61030076604459) (lf 8412490002516081475612) (lf 105560230330426)) (node (lf 15235342531) (lf 1693419988264484952) (lf 963864884028997672) (lf 123159664394326))) (node (node (node (lf 1812127763) (lf 1130525562327777302) (lf 1812127763) (lf 1812127763)) (lf 9003002017000365523092) (lf 94567328596012) (lf 7527091331768779194412)) (node (node (lf 2886000675) (lf 972859992011636758) (lf 2886000675) (lf 2886000675)) (lf 6913040483) (lf 1117004865827602456) (lf 737332)) (node (node (lf 34638307581975) (lf 972874287541846052) (lf 34638307581975) (lf 34638307581975)) (lf 1974385) (lf 819740900128636956) (lf 1080990361923141690)) (node (lf 125907840311429) (lf 3260675) (lf 918834384642424872) (lf 125359358771296))) (node (node (node (lf 85771907383428) (lf 16845684774) (lf 85771907383428) (lf 85771907383428)) (lf 1777753) (lf 85765799510040) (lf 7896161321232462676012)) (node (node (lf 125905692565667) (lf 118759604944984) (lf 125905692565667) (lf 125905692565667)) (lf 1099008066820260036) (lf 737304) (lf 1035927976698921014)) (node (node (lf 136352328261814) (lf 111063023288394) (lf 136352328261814) (lf 136352328261814)) (lf 2007267) (lf 954848888949997596) (lf 8855392030659290234956)) (node (lf 13289160840) (lf 3359031) (lf 131948912001064) (lf 136354877866086))))))
set_option maxRecDepth 524288 in
private def p16108 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x20ca057c0af145622ac057c6ff0e4e02b42b1408d870a0e34193808d015e21ec43b888303160cfc51840bb870a0e3419383d5110a218c456815f117e0c3c37f8727143602b450b80c50ac502be0af846d0316215a046c189031628ea02fc00100b6288c02980d3011a22cc02f8a1f112102361c2838d064e20544178821059228fa000c001104a010402fc12b0017002c00ec0070075000645482691022119c23488a507220e140bc818b000221f451b885a8003062c0f28391070a05e4000805f003a1d4450e833f02be221200ec1e5000209bc00e405f845e27fc00ec2a710be057c44040018316119437e8701054e287419f820900be221445d8a3501be0b34131808d07ce0f9421d844707be0fd41f58001024a02bc00e812d01760124422446988ce09a44088385071a0c9c234881f114621e445089ef00660c4419f89f50fa111a61c28269071a0c9c2338811072222a40bc818b08d221f442d88b1114e057c37f446988ce09a44088391070a22a40bc846888db057c42c8863143a28b2234c18b08d211ae43f815f10b911a61c2838d064e1c0437f833f110a2904456446784d220441c88385115205e4444887710ae057c0c481e51466119a137c2cd04de268a233c86f0e5106261c6838511160c9c44a81890dfd09a643588a904d2119c01c823106ba11a40f782cc88d30e441c2817907aa0f4c02e803d044622940c5846508e611d4236885f040e057c43e4467914a2914511426987220e140bc83d507a6205c444888d10ee215c019815f04d208c402e803d08d611a4111820708cd09a642b8385071e2844445827d112209a4153871a9153291c454881093eb1d7405685a913ea00ea459c18b1472293445d48a9948e292c45982bf114a02240c58a2f115122ce45788b3054e2922523c86b149600d45278a2304ea291c02e8003105200d401d4a47948e0a9c4574a4f94962294522c8af148a29360c58a20943f0e341c2888b064e225450f4a4b902e00d44f1883a913b0a9c44e4a118466288a432ca1110ca06b40bb4a1d90c60cfc42b4895912a0c4443b47d190f227bc1c68385064e228418887d08ee728743b94a49911e291e4ff88a4948b08cc4594a43867e221a106c043041920e643b8a171071290618788be947f0c443e9483f907e285c4444a3d85360b6a108c043042128ee19f8700945f22bc45a833f145d288e1c68385144528e619f8764945f07941c68385145e21fa51bc15f0e0522a6454885c946b08bc11988ac94670f5411782cd059609bc16d4a3186161d72517c327145b0c443ae4a2b90f60c2c4414a298b6a16c4513c3530b592896458838d070a0c9c453876094470c8c1ae4219843207fa4ffc18b0ea9217e42f82a710b521be4ff82a711212046434881110dd0206040883094430a9c3aa4a1f911a0a9c3e9444388aa110c1bc4a1d8e52068c3aa4a1b943621ba50ac0e31429286e0c588949433038c09f4a17807a04c40934a15808204bc0944a0d835a05e20b3c1670361209e5068826940700b45014a1384760b0415647df85821f7a508c0cd03511d8e11c82488de31bc40c7876293ef276403180c88e7f00fc1ea8005005a00a4507466f831e19ba366c18f032a1cfa2c2c03313e515be2a884eb831e15ba25dc03d026a27da244c48909761b3403a85508913122403980770b091226275807909110fc621f83f0941f032405b4a0d814a203a505c05713e5282611c829113a50f8e1f1840e90d321a43b24a07835a069a20dc455083521a60c786f2889b113c226440b88aa102a432c0cd035502e606580b89023219419f886885930b244084a0580c627a2501c0e1020520c641880bd106919ce0c98672821300d406881089403063c32d49ff911a26dc44549fd904626dc41048ab861a0c4445549fb80b606aa453c87d0622229a454c8a904ea22ca4fcc2f713cf0de44f3842693ef00a40244275845e09d24fac3d5003e0084063427584ea0b324f9c021007527c6014810293df211441789ed803e26924f5c3d3027e050c02080e3025502d601f80b493c30e441c28035006e05dc4f049e9819a27624f3c4570881279602081269363010c4d849e3803e00ea21ac455086904260b48096820b04140038108817300fc03480b893c3015c0d549df806e0384088443d806e038408943e187c210f24eec0090032040a4edc3d5071e0df40ea825893b300fc05c49a393460b2a4ebc38d070a0c7a4eac39f03a20adc12c40eb81d603b41cc43c987360a841e449d38496274620783c307c70f8c22949cf88960fde22a83f6939b0ecc1cd817b0799272e072801a87ff115c1ff49c98472092a4e3c3b107360a741e449c58812106622b841893870e6c1e4441388ae104a4e0c015002e0bba135c3ad0512022c13549bf871a0dfc4d049bd873a0bfc1ed8258937708dc12449b980ca01fa4dbc043045206f410849b580c201fa4d9c07f002a041a073c05500b2006a072c0e501ce0e624d8c22b042126be1d882c6935b00e41e483af076207c24d5c367135308cc02e49a780ce09121e7c3af079d2696019803a87a30e6c1e849a387aa0b6a164c823054e20a2163c2c900b60b1a4d0c2bb07b9267e1e082f7133b112c214c4550851266e10382ae933326643cf82830f752666143828d0f2908fe11f82410035265e160823b0555) (q (ReplayFast.packedGroup 6 0x226625b854d00ea1b2244ac935126e099c4934891847a0ee41cc488f85422752446c37502b9222e17082f491130ad416b4371866a0dc413782f706da0dd41e089cf02b90dc61fc845102ba0dc41e0488786ae27ba442c0fb02ba0fe41fd826f05fe0bdc1b9824a91070f6c06280c3004e0132440c2e5043921fe1a982e3068121f60e581d900350496002812488c300ac028445f80e2057222ec45d08c2117a06fc29d01bd21ee1d7812688bb064422e40c785fe0922007c03d001e000c01f8085018d21e61a283dc90ef081c4cb42238576088a22ec18f08b921be14f815e90bb00f4020814510b904fe1ed813e90cb00f401f886488c3066c230408d876a0232435c2e105ed219e19d83c090cb0ad4062445987ca116242cc33705ed0aae10382aa88b70a3c4e4445990b2116422d485983262162431c237050a092a42fc20706850f9601e800f000600fc1f280c0887f10fc0a0485d869204fa22cc18f08b1037e1d880de90b702f448b4859833a118242bc0e902252116015804c81df03bc078839890870b844cf4841933a0f0241fc36307c2114241dc02d010920e6018801a906b0bac419c3b70731027e0658069013d20be09c804c8deb0aec02380c88bab1bd42ea85db066e1b9a2eac33b066a175237ac6f50bb20ce437248218d7a066c33a41a1834206ba40fc2df05ed205e11b828104952056134842690230b7c4fc40878562057a041c087000a020a403c39b13861f461c283dc8ee70e4c10e475d868a0daa3a8c38d07b91c9e4e1838704b11c06205842905ea0dcc12446ff873a0f7237ec047044d1bee1dc827c8b5307542b7c23d031115b60ea818a88eb08f4123447383b607c2236c28313a511ae21082d088d307544de446780fa04aa232c2e905ce006a22bc29f05a911560a281b086d305141b4444f85c20d0a157c239055d111e0028102888b00ac0254441805a041a21fc39d020d10ee15a80c88873007c0254431819601a40594319869e089204bc0cb012d0c5e18b8319073110ae1778398884b0adc1cf83dc88470ae41ee441793da030220ac22f0075103e01689b4880f034c04b4405800a2692201c13707b90ff61a4814087eb03544d443f3852e08f44ea43eb87360f721f4c1b500750f9e09d83dc8603074c1a589bf043906ee1808260837306ec0dc839887cb021415c80c487bf0e6c4d643cf805a26ca1e6c02d02050f2e01a89f286f3113c20a433f88aa1012193c40307f90c1e20183f2860b100c1f44303884a108a180c425082d0bfe212840e854f10fc21c4275887e101a137c43f0855097e22b825e84d3115c2184261888a0de212fc44106f109761cd83ce84b700b44dc4051807a0142026c03d009909661ce8300822300dc088420b8086082a107c043041d045601b8114822700dc0894117806e045a094c0410251091e1cf825a812f00d404b409d806a027204fc035013d012e01e804a809300f4024404f807a013a04dc0350135026601a8098843b0e7417f4209873a0c1a0fbc39d060507c61ce830483170e7c1304189873e09720afc39f04b104ae1cf825e824f0e6c1e540df87360f32059c03f016502de01f80b6803b081400e40bb808204aa057c3af1385020612384c280af0d3c10e403b807207c200ec00107220e1400e80b910c900764348001003a06ac02d81a7007627940a2835913ae27bc0408001003a06ac06a8a07024d00ee4348001003a281c40e8057015e007c00081ab00b6014c0d383d507a6288c1ac81f5028a00ea057ca4313dd015e000801d140e219c00e83d50002031402b8a070356207402d81a7110e0cfc4f78359028a037c2b681230a79015e00081ab01aa281c44e401d8002015c4f080bb015e010400e812a824f227443340af8176000402b89e1024e02bc1ea80c513e620c42b74127800227844f140af80020e141c8805702ee03440578275142227bc19f883a815f20d40578126810302043eb41278002015c4f080bb07aa03141e9888713e620c42b68123024e14f205dc81d00af00040d681a900ae014c05d8001035a06a4412814700ae278c1e9812780be0502092c01703c500ee10e804c800300044128033007e0f5401d89e3000a0084507408d83de09ea000c001104a00dc4f1884081030d4c3e94001913221ac00088a480bf008c4d24001915e000402981250256005400383d5142e0e14046805f06fa0e341e9838f104a0d9c18f81f703ea096445a83d5018a020451440df941620c2057c2a710850236457800100b60d6402b805307aa0e441c283d3015e05e40928a17024e04ac1118145000e031404680df00762052046c773011a02b42b4412587220e1405781790002017c0928189031621fc02b820902be278c407420987aa0f4c046821d03ea20920c4c05713c6205a092c3d507a6088c447818b08d60232057c00100ae014c05780bb942e04ac003803b100d02be00080af104a015c4f140af81a6223c0c58a211085023638086fd040e1bea02fc00100b6288c02f88a313de02341c2887900b6288c4f788a10622207c1c6832707aa1f443ae80ad0b52282c061408d867e20fa02fc00100be016c51188b1114e0e141c6832707aa28943e9818b015a22342d68a170189017e000805b14460e141c6832707aa0e4402f8179017602340908a17018a02bc41c80df82be) (ReplayFast.packedGroup 6 0x1b0e361819513f1299e53386c68e7b1cf44ec8ab48e7b033455a41a38ed6068c39e4afb876e2bdc1cc4af982ee01ac1cc4af782aa2bda335c18f0cd52bde0ab801a95eb0dbc1244af381a206a2578c3b90486055c1cc4aef857208fc00d807b048d2bb60c7860295d7065436347438e861d32111c04704452ba627f8ae7858213f23a0c02f01091b063608195031a1aea360c7410d811d0e0c786d28df7025437d46c38e861b0a572c2b507d50196032806707310c6615d831895c706140b94ae180c6031256fc3a30f8d2b760c7860095b70ad41ee4ad9845e0802203c27b080e09da51fc201147e269256bc3a50f952b4e0908ad295ab0ad416d4ad3840a0d0a568c18502ed1ed611c82370f69294e07e8a52959f0ad451e4acd875e292a565c2b9048d0bae1da839902530bac0944ac98516142a459c8b305ed19fe143828d0cfd11d614b84748b8b17740cd85c4958f0d1c11348b384de22ca4cec99d07892b161df899d933a21aa279c291050613ca130c3ad02a20982554caa90fcd221619b888495870cdc0a88077051e2212539c69503361ba252dca5b033629ca52dca5b0cb51a360cd868c95830a045204a7d857629f255fc3530ddd124607c8490957b04341f7431585c60eac1a9810d0629284e00c824482fb081c10a40df82fa037a1bcc23b05820de45094abb80be07fa55cc0f105f52ade13c827b045e0b2a55ac0c3018a009c0424ab38062040a21bc3a3086e21fa540c06b0135107e20f82d0932f2a044cb422b84560832135c23b058209aa558c1c50ec52abe103887e955b07640fb4aab81ea07141044aa986a61f8a553c2e5145d2a9605580c288b701dc22d4a9b876a2a6a258c28f09612a8e0f7820095430b940fb4a2f83de28ba54fc34506492a761a28208953707bc1914679833619e254cc27508192a5e0cd867c90670e741728832952b26dc13b4a938f460a4c2784a91874e0e8c39b4a8f8dbe0b0436d4a8d8676177243bc8770db52a2e19d83330dd91c8602680c88e371c8438382070e352a26103846a90f30e7443c49bd847a0ae44de446b858211ac4cb4a87847a26f2128c38904a2270a4cdc0ab13350d0616e8340945b0d2c5164a8581ca040a20ec34b13410de620e837904d52a0e0db820e95030de420e4a7f874e1ce253ec34707d5170607e80fb0b8129ee1db82ed073129e607e80fb0b8529de32d8a75833e155a4d4c9a90aa9070e0ce81c294e703e42ee4a71868a2202537c3b5073118ae07b862a94db0d141b34a6b868e0d9a1b4c34906d12106420888a818f031c21642af838e0aba534c07704951b3636686f294cf06543b64a65838e1c02531ca630cef06540cd867694c7196c530c1970d85297e00489a494bb01d425f431d86f60dfc18e461781ee185a2a4c64d033e152252dc0fb0b8929660cf854694af09a42244a5582a20eac12f4a5381f616f2528c3b702ed293e16e80f504b10ec61d889c2949b03f43304a4b8546270a0e1c19b0a8507060e081c28a9b0c94190854d13bd29260cd8538948f08b402e4a458052012a521c87d0439207e07d881e9483071c4dd4a3f83f600941004a3b847222ba3aac07b0035119e15b81dd08cd11ae20d846a8e83063c3a04743831e1d0a226c18f0ea910de21b844d10cd28e60a8815c946f074c04b4a35802e00240424a33946215ce0c7819d0ae528c62ab81930d7922be17183a3115d03c617f842c81c703c40718258945f0ed418e4a2d83a62202515c1c5110128a61bb824a944b06742c34a2188960f122bac19d0b6915ae0ce85a6833315ac0cc45518aea154250fc07900ee12324e2c22d06cd0abe11c82af138a092250ec24301261bea50dc7010895285e018810688db08dc2364a0980ea2822508c009020d283e0a2836a93ff274412749f9831a1af24fac3530f551ade27586b688db01e41d2846c8333155c0cc86c283bf077c4f9c10103e127be0e981fe93cf051443746bf88960efa2a8c55103321afa4f2c6b90326154a4f1c28709c511fe0c7847e93c30a9c43f44eb833a13aa2b5c195033a063c2b54575832a06742ba49d7874e1ab235bc6b70326154221fc3d7087d22461cf889090df0d1c1b546fd856221ba04bc2bb0df901a60348096816f02dc00b80b500b60844066800093a70a7c16d49cf80ee218a42cc0fb10b126f614b815e93730e244e149b585460b6a1f7c32d01f2047608e881f08520fba4d9c015000a041a4d6c0e1022926a60ce819f0cb1268e1d483a50ffd15361db82e5063904a6176801a81d303a4094453f9346153429a80fb0a7d153607b80f90a99268e28e852901fa147a49ac2b500b11e86142828905161e82457c8af0781246615d80c8922f0adc09548c387020dec13e48c1817a246245fc21d11770e4c09548b5856e08f409548b388a20f12458c3a5078501661a483dc801b00cc40c8059006e00cc00682111047007441148af84be1122192c2e504b10c8619283870641086e10d83dc8dfb0d3c37e48ad918202f446148ab868a08721d9c3b302f6049a454c15105be207c1d589e6914f028446e441f883e09aa452c34d0411228e1728322883f104c20f481780ee205a450c9a5000e044244ec2b902bd070e0e183989133001c03f4581805e078c12a820085ab0a6c16a44e79132139c24280770b01139e039807909cd))) (q (ReplayFast.packedGroup 6 0x8f4043448b8916162403a80730da1122e277848b00f212f2458c395116128661ca815714851df6148877c941f061445849e58aea27924fec3a70e4911ae15c846a93c70a7c56a44b18262052a096c12d0961268e0a28b1e8b530a5c2d44349877a268a191c34916010796191823106b100761198a23136e000400e845903ca27f406a8838806700cc58849d382ae2be2159c2b31479272e0aa8a7a938300b44e5498b826a26822a6c2b305b50d561a2835503da1532380c1c7051a1c023aaca1b0789119e16f8ac1065203c43ce43ab8696076c0e788ab07260ba431984670ea9054e1d58152922f044c21e82e904b118f61a481450c7a2c02486c3af1146277c192490784060fa4100483f907e0f0247fc2b113a509de0f783b5047a09da402c1c7148203c417a48038ffe20141a9880291eb074c45548ef8f320a4427e48eb85ca29ba472c27b00c2101a18ac331062922c650f817691330b7c3ce46cb850e22c231ec105020e0d2450c4581853e02122bdc58103fd153e1ca815702aa21f445544f389e60bbc4e0889889d3074c31e44b98a9e13a403a8079097113a627480730d9513fe108821e88d715ec158846b0fca036428b446b8af611ac477820711d511ae158857b11ca15ec06c827f052e13fc23584fc91df0adc0ce86c691d7067436f48e5833a1b8a2bdc5b105620adc2bd859b040e168413f829708d6165a441c3491105237623281f6911b10a41fb888d05ed233e48688eb11e91ef648388e5023223ba3d0c349141d1e760e382f483bb077448b479785ca2ab2226c44d0dbd1e461b7824a8a1307bc45144f3802e002403f40438f4213cc14882930f2100de0218037148d13ee4c5879c89e71e843de87a1051e1e5a26dc2c10f950a0626d850909de0a0427d44e5819e276226fc8ff11ba028c46744db89b613cc27244db851a278a26cc4d909b60a3426f41b9806e06e2188c1d106212c9e1a681f0964b0e1c1c484688fa30dec3e846b383221aca111c34f04452c0e1ca838702e52ace04188a6934300a402689a109752986070843d029604145598a7094bb26dc10f41b981c206e250fc0eb0225009601289a48017002c089416f82ae01ac0b74911846200ea41cc03300b906e60dc883891070d1c44144b18cee2982255c4ab096120f647684f08a730ee413c4535907a244429c80770a69244603980750c9920f6253847900f2128218dc23116060c6c00c803a8e5305143948145122227b441e49118736061247dc03103c51ca61cd81851035160e16087288a9f121c2c180770a9d23b650f8a5d0aad23ae08c88ea91c7238c47d811911d9230646089108ee707543b986fc95d30754543456d85620a7c2b643fd807a01041fe42cd869e2682029c05500a60b3254cc34b04392a161a483ea93e7074411346ff869a1bfa4c8c34d03c227ca42ec04b02810e061ce83808dc3071c445468f8d1e1b42259c4b3098601e423e445d90ba1172347c1c70d8910fe0088041000600f421f845c8c57174c37080f90ca117062e0862b0d1d0e0609a8104806b0f5c1b3803506f60e044d5805d046209da4c6c05b07ae26aa16ac2c305a91e763ce829309d1262e14682910a0516262c480770aa900e614682910a0d00d61bd8381006a00e413d497595d2142a4b9c3b702f1108e1cf84228e031c0435f4971869a09623fec2b703b6057a0a9c10d02a51bae32a86b502461baa220c0e108811fbe15c8a98803f007c02646e7805e057a155c23b05551a9e1d388668c8b08cc1ac463d86960822319c2b902550c4615b818a86170c2c4b9898b06222642185c63312e20c2c4ba4633861e0c344c6432b86561fbc31a8645065218f22e1c6350bb603f42e1463181ee03e4373432b8ffa0cac319832f0c6118ee31d86a701ee198a31dc0fb01f21922195c32b066a18ea3fec33306720cec3f647f580462a123f7c7fd0fea0cc43f747fd865a0cdc3fe48d791ce029446b416d822e044c0b680ea9647005403f4b21867214ba3bbc06500fd16760c786708aef0d3410e45618ac2149c086859c81bb008404240db845206f401d40d781ae1ddc26b80d90aed035e06d85a101ae142a06dc0dd01b6123258fc34902792c76030809a9637034404e4b198816273a348c9bb07c622c2342c2b108ad12ae58c84ab051a129a258c68509621a4258cc29305221a0254cc23f02bd2a56121827a936326c454a42158502085454c89ba92f70c44186897a88ef10a420582fb02b60932231c1d5069a22020b0c463031e11da0a9c15302c12c5e0ea88aa91770d3445d81f0962b0d14589c1d511012c0e18d81128633011c18c49b5856626d20efc34f03bd11ce1a5847284430d34581421f84420f6c10f4b118046272a587c42905f52c361ae8366961702ec0a04b09807a010c11241cf85ce073c10e4175872a0e1c0ba4b07876e0c8a582c24113b12c0e17480ff04b1038e07180ba8ef7032406280631075068e0d1877a841b016c106800095bf0ba44fb49a393462b7a3bec2930ef905be0b78398914f229c46749f7868a0962223c9f7018900fe00a8446801b003406280c9007e27a40318a05005e00040db801a8cd7066c3354a01832228023a9c6dd031e1d4a468caff11a12c060a2814295ff028446f49e9803200544ec89e900b62bf6108800093f305dc0b980d10131) (q (ReplayFast.packedGroup 6 0xd520fbc1f704120e4c59843e387c61822235c34d097910c624d832f09390f8e1978604875716ac0ce86ec86ab005c00489dd069a035a1a4c19d0a5d0b0e27c833b09290a1e4cc833b03c3188c143406180c22d241a2877303c20e7422c84ef000a26941de87a1030a207449a835505860d241d5435596920d1403081e10f4211642778773073a0ef454f835500be2d34139808f030a207449a8ab308d90b0e1a2829b0486024c29c82c316190eae1d583e306661f4c3d58a090a290f8e30f849f141218a21d5c533066616b2139c29b154507a62f981910b7907865a4834506d6051c5a4806103c2180c1998761031e1bba0f0c34506ce0dac22c854f073a22041db8a9f06aa2d340e581a515fa2984451897303de07a41ee41db800a078457881cf073a116410e8393071a0e1c4e04177852e076c13c40db81b628fa06bc45910fa119410e406196920d141ce845900c2035c0bb81d5162e073c1c9838d070e2ce4319426d93ba07ee5aa8a3e81af035c1de8b4903f60d1410481d5054a08b65868367046228fa0fdc3e3068a1fd4138406181ae2d241a283bd02ee075458b81cf153a0e4c1c6838703f6018423541fb88b2153c1ce8273141d05de06b83bd16920d141d5882302ee0a9451f81e716a905de22c854f068a0ee40fd818502ee024c277814706d507ee0f58a3f07720d143d08367007e277421e805f045a09cc0fd826d0861208e5a48345077a08241f181d9039626943fa82a516aa08023fac05b08b207ac4d58a1c88630e7422c80e5006700cc43e81fe87c70d1422c820915be21f21d5cb4901ae09c2139c4590a9e0d1448b8177035a1d72138c3451619076e06a8ab681af2d241a28881076e2a7c02f82e5162a11642a7839d077a035c0ed8185103a20cc13989d3054a0a040dc806500d60b1c26f89751309076e1a28881039607641aa8a9f162a11642a7839d169a069457e81b108aa2684081803f1076038405c897281af035c5a48345110207641aa8a9f076e2c541de81db08b2153c5a681a50f42040c13880e10a120a02138c3451102111458a808303b22a7c1db810301c2228c4b981ef03e610c4460848d0b16155c2cb83e30b4107ee411875c83b723d41c3838d0726074c2748a2d08b2153c1ce87f5141e076c138820303f627b452e427184e20a920edc34508b2076c1d5806084e323d41738387071a0e4c1ce809304e200cc4f747f591ea0e1c1c6839309d228b41a2839d0f420d9c58687f5046227ba5aac91106cd0186030807f005a2bc25a9c19d0a5527161dc823d048d245e22c89c5115600c4532891702f127161ca89c495e31164104825903c2119248bc345122d271621e817889ff13fc4e2821e82ef245c0bb427385ca0edc1ce845910662bc40dc827315a11186230801f04052bbe0e48aee96a31a5c0c88760969f0a5c0f58a3e968b2d142e24b4996922cda5a6c45900b92d2e0cd85ba96930ce4301c603168f063c2ee4b45867229ca235c18908d604aa123c39f07320f541234a4783ae080c010818a850f184c1438614862f27b40a041e987aa07a418b806b148d0c6e18d89728c170654305446d89fa13c425f846d09192d0e39481469683024c03f46e78dce091a139c39304e62c1a4e0c9c1025523be4778283051613c2564cac90f7e0a4c27e4ac9850e2b2259fc1c900352cf629781930bfd2cee59d87bb0516141a59dc293050e13e259cc07b13812cde374875b831e1d6a372c10f160d058603d81608b47168c0ce86e4966b0edc18f8b0706b307b41ac49d393a627e2599c1a500b914a62d1833b0a512cc61ed815e965f01c43194087852a021a0d5c1af035603544444b2d808e0aec0624afb847622a2175c23d05d528f60c081b2942f053409e481781ca285a365c06901850f8e40b83e30d9505860b08a3c938305844e044ef82c213ba25ec161097928660b08a18875705841d548dd82c223722a7c1610a9d04a60b0812885d705841754af782c22bea232c16108c926360b0898c8fdf05843f74aef82c22bba532c16115ed21f60b0887c87eb05841fa49ab82c226aa02ec16100b9006e0b0801a847f058411f4433886a10ca0b4c16916351c061b9879c85eb0d3c1f540c7838e1c041b6836f018e0bd235fca650d7d28861488a20915303ec19688a896570d3c0238140942700545094a2194ca2882594c0a110112c7e14289ba96030cbc58040c1809a0302588c34d08452c061d18353107d1a46141869084ab09543a048bf850626ea2a0c541033a195a0edc34b03b60adc45f4af983a62a62036c06d01852b064e1838703ed1a1e15c818a8d030d4c1b04469870e0e24150846881c30ba407082588cff19fc34382830d0118ae146864c8b8317043154aad817a243a53dc3d706cd29be54786e2948f0ac41224a43831e199a157c207055d27f61d289fc94830a7c158818a947b08fc095428180860a02511c3530c85287e0ea81068edf1dbc0ca86ce8c470a0c1468622841706dc0e9820a8f23102c3c845558326063c2aa4a1b859e264a476c6db05061b4a463c19d0a751ff606881af028d02e605c80c089df0d34277822110f90906120807e819f1ff41c98472816b033c05a483d852e020a368c0a5118d13be277821c8b1323b441e858b00e61b4a037c09300dd13be2328101041112f61108a42810f) (ReplayFast.packedGroup 6 0x241a260c40d040e278225ec4bd11a9119e26284c3099a132c26084c908ce131a189c2df0626205417b45678f6627d43d745098a121f8a2a7c7df0f9d151640188868a5f0a44285452986a61fc2284c7d305821f1a26dc7e90fb20b043e644d395220f0224bc4970c8113460868486897b0284470447788ee1f9a24bc60f040e189a23bc4db0fad11b64be896f061e2622218c14b036504a641a812915ed101e1d184fa87c70dcc12641418e0211da020c041007a0502173c2e110820b9c43543c3838a01c4343434b83361bca0c1c3bd03060d2600e8982866701f403d8464865f066c25642e781ea071412740c1813e2c7406042c385c62952129c6d5033a1642063c28d018d019e1298066801b0f5400641cd85ce073214dc3d316150a2e15b89f2850f01544c64283963a1b2a127cb2b15a60c62124c8430de5085e1a58258842b0854141829109a50856268828b0e8d0786022802f044d076e01781e2839f0ed40f7823d052e101a0c6c27f05b60a020b0c2a5130d007600e8b49049e08841a6818d042e11b40b081db0a120e9c2dd81cf0665076e2368061065e0cec2f483a70c3210c40e7c0770522175c55581e082c311640ea82b9039e076c0b0801a83c3085428485bb03c20cca10ac061065e0cec2f484310c3207861d3829113fd063600e8061049e2d240888463077a06341a6821703c20a1c44081c5042a1ae412482c30d9d08561de8061169206341278111069a085c0f08a2d11020714231833b097a0a6c0c785fd0bf217c42fa82150bed0a6e2e786f30ba6172c2e88215840e0852127c01d0b8a0cec2ce41e193c606041a4418d9692007403081e1031a0d341f1877311020b9408881c505361dbc12786f6853701844fe833b05360f0c225840b092e187a0f0c061169200740c6834d07c6118c088888103c21dbc35c8b3b038a09264e8824883c32d2403083bd0306063419d8463022207841528980831b00740c6451d856a2b8421d406d87b60f4c1cc806500d9127624d864d03221aba24dc19b14850a6e19d832f003a153c14d849b0b790a6e14d81ef147d0d2615a8a2d03660d241928797105e10ec062806301090d263bd8197009b04d40264335963606ba13bc29704ed085e00e833508da0cd43798349003a01841de85d5145a0b9430d849d033e147419d85cd0b9616dc088834d0b9e22040e288bf0ba210341038275042d12761ce829f056215b44ed8b25148e1dda19ac01d033a0cd4297832f067614aa19ac19d069200742a2829f0562291c19a849d0a5115160ce801d066a14a428e833b0a65147600e80610c0a04441a686ec866b0cd4590449d853e0e7c2b682e513b62c943bb43338a260ccc24e4349803a159c19d83490a3a151423684630ce1151635e851d8ace0cec1978b53069215ac23185ec86930d245468566869300741a4819d0ace0cd419d801d00c215142c3851d02220a1a2c3c01d0a5115160308567067606740cd8521074e0f0c225840b0ad615141a688810a4604440e289bb0a4915ae2b383350ad5159e00e85a30ace161c302846308d9161e2d18567003a18140ce84630a5d159e00e85670d9e168c030860506920d344408111038a1a422b3c5a3003a0184302819d0b0e167c2b3828d074e0f0c225840b06920d344408111038a26ec2ca46918d221b62311c19d14910aae15586de8bdb06740cd85448a6f067431185368a670674299452f8a5e0ccc2d5450980c214242f646ed803a1bb436c86cf08da28ac34846ed803a15d21d5c19d0acd0d262368349065e0cec5a94349803a11b41d5833306911af600e83bd0ba9168e00e85a306722cf2124c7b504911ae61d283a70e451426199873481c30ac407041118442044428446b5852e15ba33fc1d51539062e0eb802d0315007600e827d8f421b0a13cc27903e609f233bc9b703fd126e148849a8a3b06740cd851c8cdb19b428e819b0a3d19b60ce866c8ce3147c336c19f0b6d19760148048803b00742e2833316a1195e5008820825b04b40c8818f0c9104b632e819b0d3903861da81ef052e08f44728474803b007458a8b44803b192c07082b500c204b41ce8345153e1d741b3888913be00741ee412d8c96038403083bd030206ac09646538e620a3438c40e180c22d141a28a71153e07140ec810301c21424329867f0cab06440cd86bc8ca727f41e1844b08161d0c3b189bb0f6d04b633b812d0b8a0ce4329464b8c52196c0ce85448c53066c53a4509876a1422311c19b14b110961a784248b3b167432b81910d710bae1cf82ea8247081c091891c8c43020c48746058a8218140cf8552839b073454c43e387c611b22ddc5bd06661ea20c6c677025a06343254197805200b4064418d832e06342dd833b0ce111b6545846c8c37147c19d855287c706541f1833b06661de2304c19d0b5518160cd85408bb319540c886b489db066c0c7866c807300e43cf829309d916760cd859c892f1d8c24b8b1f0c410186301833b00c21bdc19d8061031e1da2161c18f0e95093e56b82c30a3201dc12745d78786112c20583f714520572127c3c30896102c10e81c5049d16f630c832f0c35125624a810286b30edc4518359063d153e16186130516124a161c28305220b0a25ec5cd031e17ca24ac2e50929019e0338740892b043c59a446d8bae0cbc2ec43558032)))) (q (q (ReplayFast.packedGroup 6 0x195a0d5c9ed0ced031e51980c3018e1bd402382bb018a018c1a78741044d038e1a389be818f031c1df83bd0356038c22581f70955038e178842910d61704071828d03d106ae1708a5b1165031e51983bd030206aa061c28101ea28cc061827f0492031c56a829306da0f04225888d07862c3a149c99f074e0a4c39840c781860afc203828101ea0f2417080c6857f030c25a8a328493092414040c381860afc1d54019803228421d5c28101ea0eaa061c41905e20a0451982b5032e041c07a83fd078a112c44680710876030c09d89e908460ef4519828105e20ff415a81810ef604d40d94419850203d44eb8ac50de5101e1de877d09b10ff6082828087eb06742b44293933e22cc1d38293099d0f264cf88b3074e194a124c0f513ae09221d5c99d0de502ee05d8b0a83330a040cc424d838e0932155c2ab08f50e96327819f0a950e0607e891a845b19ac116437188d20f221b7c9a513da008c41b4177847a05da19cc15514310a561c0898a82db05b40bc4281803a0a5400782810eb60afe57680fb031e21a43ab82e111660a4c26a40c78fca031c3d742818672278c19c82bf06de184430f86430dc210b417f84b505010dbe19c82bf052a195c07d83ab06de1e3c3c0837100ee13821b7c2b5074a1ebc3d982e110d60dc44cf842700e20dbc20c80c313361e6a1d2c1c7096a1d5219cc57305290afe14a800f0eb5050621481408557067423f4295801e1ba42ee86c7067228c414a86e3018e1b4c25f8293078a112c229842906060b44379888b038a26f453742959462003c37485dd06721b1c32b82b50de612fc1d586f714421b4c15583a50db60a5456a42ab8672210443381c50896021c20d86db08ae0afc15543ab856a219422a82d707ea0da2140c1c715ea1afa0a0c1c7028107de1e0819b13ad05860e382fa81c7170407c80fb0c55019e2d3819d0dd100e637980fb0c71003e00785b70ab1003e29b855909da038c0338161001e00741de8357007213ec0c2851682c3110c071c559001e019c0fb839d077a27dc1fe84ef070e038c263828081c7003c2ac83fd09de27dc03381f7003a0e741de8387080e06140498160801f14dc4f183ab00ce07dc1ce83bd0ab20d340078b27072a0e1c17485a3030a101c0718b030abe27e2007c5370ab2019c1de83ab056a07dc0ec800f12e211944b88387069a0e740c284070b462c0c2afc08f03510eae1d585368ab3019c531453d8f0226ec3c240bb804e02ea29bc0670331131e0498407830a14da071c113077214dc5798b0280cf07dc071840705ca2a843cb832512e20f6c1e981cb03aa0b941ce800f15ee019c390440781c6101c0ea8657069a0104263433387260ccc319440781c6007432b87a10a7a101c32b87a1088700741e2845107c20d943b4818f0ded101e20384fb0072110c41f453787260e3445845179312110e2b383530a2d038e325834d01c60c940a286b713ca2c0409ec5ad03261d82071c64b069a038c09e4439800206b440e43bf8ab21bca12cc39d0ea209620fbc1f70d5a063c38141f783060efc0fb834d088600741d383c108a20f841af83250871110e3d0864688732d1c2b543bf8b8a07de0fb83bf0872110c276c5371621131e15c8b27066622ea221c19b031e19d21dfc3bf09da195c1a68443003a0c941d3855e877f195c1a6832503ee195c1a6839d0a6e2b6c1df828d052213b4263444389da0efc13f81f715aa00e21dfc443003a0efa2afc567107d0efe1d385bb077d110e32b843909da00741d383bf089605442af81c5164e0b7422187d704721eca2afc01d074e0efc225840b0fae1d8c3d944ed8cfe13b43d0818289db2a7c21c801d0abe05440cd818f09da19a451d86668abf10e42acc19b0cdd154e0ea8aa0887310e432b834d0de60c9437b856d0ddd14f61a6839d15b614de1c68970896b09fc56a4439830610de3d0865687570d141ce8adb071a27da116c6b30ca107de1d58183077a07dc0a28323087216ca0fbc22d0a6e07dc116c18307562a74222832314ed07de1d5822d030607dc1d5801d074e0efc225840b153a1e840e284b4845b09fc54f834504590eae21b83ab03ee10dc29e8a250d9d14f621b86f7086e06742d7855302a20074302834d0b3208e445783250b5510de2de8559033a171c34f86f3033a14f435282070b6e10dc35445598aca151c2ac85210a6e157c10385b7086e158a2dec01d074e0f042ddc45107c20d922dbc34d06490eae1d586aa8a8306742ad453d833e192225ac549033a066c29e447b896a064c23d453d8ec614f20fbc1d50a8209fc0fb454183aa229400e81d50cfe16dc3368aa10a8116de29b8a590c9115061d383bf08a20f842db819b06ca15022dbc6f30c0a15b42ec45b3830223da2a4c6230a9111e62d9819d033611e22d9c4a1033e11ea297c28d0a5d168e42b8a16817702ec42e45178522145a014c0c900521c82009c01100260bba283c3370b6514161528a3e898f141428185070ada131a215c0e50855167e30783370f19163632083371001161e30e87a5066e1ec20ddc3ad03750136014804c8867081c219457f8c021d9c19b8758899313242be823b0afd10ce43f8433062915b63538a57062915ae2ff85fd0d0217ea266cb1b08a9132e2618684899308e411b858c82cb10241ff8164837706ec13544c395b2) (q (ReplayFast.packedGroup 6 0x2fc1a381c2843713dc25c840683fb1a8c36b864f157a1b520b4c9cd138e01e401380b9064601242c289b5062205a40ce80d90dc505a62a5858f0aba15f42ca8ac30b2101e64e689c7004e02e403c8a81013e2c7444788ad0a9615742c98591099222a203cc02702d227344e383230092045c03c8827084905a64e380a381720e92013c0b9139a028c08b80268147270c1c38af908c229144b8402793da02e401383cf136612ec52289c7139a026c43780a3009313dc27a832d095d009e4f689c7017212cc02480790622009c0fb4079938e02e44e68083088612fc262848109ee13d4271810d01f601e4498404987a227b44e6839b02d2026c04e8005002e016c024803b15fa0d3c10d81fc896702e422289ed040512be25f84c509ee13d408d84f888e712cc26d855b00ee151a217c4430555105e29184be880f24dc052892687f7067420340a7814e23c21fcc6a300e615721f1c4a30d450c1e36b80b908e50a3e23986d684db0e144e141e781f6071c0ae83f907f609bc1f140b9876202e20a1c19b095d02e605c89c3075e1f1a09fc18f0e9d04be07d8416817302e428b89c70d1902fe0cd868b0cc21a24198811a817302e418489cd025e27b408b89c713860e242c2843b159602fa08dc10d05be03ec42c842f060e046a097c0b90a2e27344e3812f069a1f2c39287c50f920b7c42c8815062904be4e18385138e02e418489cd08462b944d78117025e1c8c23b84f90f2a1eec086828f12ed04be19884d90e3a043447940bf8f961c9427e87990f7e0cc4086828f12f1006600c88fb040502e64e689c703ce0f6c05c8145099a050c09780bf014613f2097c145139a0c241ed81170286238c097813e828727b402f81428173079c1ed89c70172070e18489a5001207ea05cc9c3070a29f405c8845040502e618481e707b60ae44e389c3139a045c15a83870a2e09b44fb851f0172070a28fc19b0951070e46b851f01f6070a05ccb1d017109b618489c704d9079e1848a3f00c7270c1c28a850fa229f44e380630012079c292c9a5120d018e01d805b1106276400280630e41148e0c784d48a3f235c478810d0c75145e1d886da8a0f26cc41d44a5833a1492251c19d0ab9124e0e38ab9049911ce0ce859288ab01e403b8480804727b4011863c874b0e940cd88c6882f03dc3444379959223fc47742c58b42165c154c2c10b3506ee1bc82c5055206ea034c93d0142255c4788069082d107e11e88e4877f0a2420f43958de60074435439395521f821b5c32d093d01d6249807500ee147a1b3c38715f1098617f826086ab081c16242ed80be0c92106c1d5077d05de1aa801882070bb437240cd816e0f544f48103026a111c066873f020e145c1064087810e05da097c12f06d506fe4e381bf09d10d8e0e58880848308f412043499446191a19cc0af068a0e5453841bf83a628b40df4335866a24aa18dc10d022e25b2169cabf06c50b164cb826a856711cc007417f82fe1202139c345072509260cd84a4833f12040cf84a88347064c246417f833a12fa029c4bf0336128a027ca0d0301007e00f804f111223fc16c82a30692020c2458944809f007c16c82a3009e1e840c2404f803e222447f82b3009e020c48786290a69007e00f8345135609241398053003e0acc1158345073a016c06a80d308aa00043ae8367161a2a7c026817f07ba0b4c02f8339063608020bfc18302fe068c4904249803e0d144d58acd049229b2139c273056a192a139c2b3003e08ac1a289ab01aa000443c4053803e0b141a289aa803f014c1a28367003e09cc28342b383a628b415981bf09d1145e26886fe8a0f01541ae44fb873a23aa277c63b0b8e16e407e85e689db296c31b869501ee1ba224cc19710e10a361468498876b07bc1da81cf052e2a52270c48b0c41136e03a80730d4112de379801d10811196086896c837f017c1a288ab157606fc23244ad8e761cdc1a98738893312b425b80f709310eae1d585a483871e4c27a828f0f71007e012805f04120f6c27488a5003e271c00785850192070a26cca1b132911b64b6897b08d91076429885107b90c7e1ce841c83cb079418f44938a461734039849289a30e341a681d304390f8e17c82ff07c5133e19589888997139c0f4848a898f001c591423384660b5a0cbc4c70b85040e0cb8102898f131c3188a790cb1131e31a86310d25070e0e189a8892f0a0424b44b591020e560f9890c86770cec41f421786ea21620bac217001d05b61c3839502da05d2255cadd0bb5037606480c500c60372250c29d0809124634186170d91123e018802b161511fe0ca80fb0c0d11ee26d80c308d3153c3e2446596aa07fa22bc1ef076a2392072ca1301c91016202809a8887234405386d088330a141448614829304dc0a4440789a211f2051c8cd11f2028c46d4189937206221e4c29f09950f0e195882c877f03fc11f86fc87270754199821c83e32ab442d892e81ff0d3417480ff03e108fe1c98991047d0b5616a805c80df055c037435186a22a9a1d5c5070a610a36146848f01f612820e0c1c1041d090614b8241074f01f40eb863285e306940d742bf8aaa1aec0ce8570852703bc42e428d81fa1242037c24300dd092602d835c84832bbc3f741f793aa090418841e98186060a063c52f1525030e00e80c3018e074451980c3012e) (ReplayFast.packedGroup 6 0x12c012817f139a098c00c8405001a02e44508585019e020403482c701b6029428480a7021a160a040c04b003227b42c280638b12243a011c063010200644f680230646007c05f804b004a05fc4e68263080a02e42c2809d012e0f6c051832d019212e2051c01900c627b4011832314e5025e00c89a50012007c13181fa8103007c05f804b004a05fc4e6826300321014040808b12b9020600c80810047008c0824081803e02fc025802502fe00644f680b9139a0c8c31d896a804b00644f6804b0172273425f80970b0a009402f80cf06460a341978143065a028c4b589651276043404040cf804a033a04bc9cd003e098c00c84050172039c4c9895904ca099c4ca898f14be025a073c51506621462059c0b3065a0cc428740b38a1a0cdc28940a78dc61e8c11b80a70fb61e1c28180fb00ee124a053c3a9014e140439589cf02a2022c0868164814f0ea411b826301f6207c21682ff139e119c0a888108033105c00f80bf009605fc00c80b904c60b1c4858909014b11dc198850880330064031c9c3070e22ac1a2801f04c6072c0fd4019840600640da8200803300340258203003e098c00c81250e82273404d80bf03c600ac1918443051a239c1008415027e08b2025c0630236012a031c04b0572094437389a500960944565807b05721b9c0e4804b0572270c3e883af070e0e2c05380b9003e098c4e689070402039c05280f311c604cc031814a814f012c15c80a71372057c17e8806814f012c15c839b020a270c1c287d107ce04dc02f88c48097012c02f804b0406003405c801f04c627344e18385075e04741b889b30136110c25f80a704020fa402d8445016607c208ec3cf04ae0bf41f5404b8096062404fc5850405012e05f800d023a02e400f8263139a009405280af06e2075c025809f0556235c0b486e314de0a24484416981f6019a053c4850906121c57d847c813f098c04f8b1d115a05a4053848c82d30aa42d040a79212234c1448561014d04fe1678966825f17040fb828c823b007c13182c7017f0b6c1ed812f0e4e273400f8263023a10144f682b1056a020c56680b905b226940048415017e020c09f84bf01f605a209fc083121e04fc489416989ce243a097c05f023b2b3400f826309860b62067c05f158102fe44a84730972139c08680a2801b26d400f8263058e003405f89ed12320aec0e1811d13a902960578116801b007c00684bf0dc6029413189cd02d22c7404184c7079a033c09788d703ef036429f4169803e003425f86e30512098c4e680bf080a29bc06dc94f0142256a05fc01f001a12fc371828904c629bc48440a5814a0aec15b8083003e003425f854d0dc60a242c4894a814b007c00684bf0a9a1b8c144826305ea29bc16388b6801b26d406d800d017e0412006c0af01b6007c131800d02960d1c5358a3f03f608c40048524801b036c052800d02d2007c0fb817f08f107de05c895f01ee14d44a0413f811611ca06dc00d01b6017c052801f04c627344e1838715f226cc04d842e81b7007c09f802504c6270c1d780db13da087a09fc34f014a00340b4801f04c60b1c39380b9003e27344e183af03ee139c09f832d097107de05c801f04c607dc07d846911a507de00f8263127224dc4ba817f850a0a243d1413f84c6139c239848901f60eb40a882e110d6067421384c904bd029600686f50a4602e40b48301139a007c00682bb04c60a0c09f80770f460a24052413f820a098c09f8937124e09941638938812f08bc1ef400d82d2020c006801f02fe08b41448522801b0e6c1668047001a025a0bfc16901060aec0e18301017209b40bf82f5027d070e041819f93da03720bfc39b11ce020c41d803f1366134416641699372275209fc0fb14e504764f68a0b160a031205cc5dd0a66127c00f80b9023a2b5420c411d803e127c05c82b905120b6c317411b93722272060c09b099a030205cc01f04c6273405c8405120902e605c811b13da245208dc0b911bd030600280c08173007c24f808b139a17ba052c07115fe27b448c409d820a24b449b8079811613ba00fc01f07621892039c19b0b7d01263ce83730499007e057801e804f066c29a401f8092273405c89c7003e009c07a83e3021a028c1294049938e0c1a013c9c701720a3c4e380b9139a027425180730b0a04344e680b900e6131c08a89c7004e007c024807911e2029446c409d938e1b6a039c9cd0172271c013801f009201e404e85930dae1f0403980fb080d02764e3809d004e2734351810d003e07f419186d90daa0cb408f89cd0d460fb413483150de5028e196811c813b273405c89c7004e007c0248079013a0fe4039810d0b220fbc196853b02360c8c2ca409d880e03ec08b871f021a24f40528928809312fc27b84f500920cb41918381095101e604f8b1d080a22b42cb401f93860e1c00f89c712e2028a00fc9c7139a007c01f809b01720dc4041805f0886067a00fc9c3070a02e41b880790dfe027400f82bc813b271c05c817f13860e1c1a6821d03960dc403c89cd135a02e404189c700be110c04e805b00760d6c1058589119605a409f86d682d30c2c086871a80f301e405fc367138501e64e380b9139a01e41e781051366026c4f3804900be110a03cc0b900f202fc097c083004207da05fc9c702d2273403c81fd025e101405c83110436))) (q (q (ReplayFast.packedGroup 6 0x204a00ac72900160e74082806110ea1ca41ce84ec80170e6c0c0881a800f1ca4005843d073a0e7c08b8113000e0054042881310360a340b58b2910190136184831a807f043449f403393660a02016c3450eba09f40df802d06e200cc01f877b04b100ce019806d07660ce41384033868a01b41d98339022e0034019820903f21ef413e85c4807f09f43254033938e01b41d9833906e209f401f805513ba29b411883d5022e003401983c70b8a01344b6406d8eba09f40a3406b8056134a034c3f50d59019616083be809b2d44086812c805b0134422820880530e5c0a7845f0255008e1728175005a008c3258b1307b60b9458b8a2d005201f424a4023805a0b940ba8065031e0854015844b07ee03d40c7840b004613541bb8a69093900b6032802b08960b940c7840b08c615dc0e28379005a11c44dd846e805b01841a682ed105a0b941b1806908c601940c7802d073a2bdc23589a702de018425e84d480cb0b940328b1708c60acc58983db06f200ac2298303092a062c14f86e3151e0b42032c6570056112c205834d0db623b43698a2b137500ae01580650006195a034c10103be003a032c06500c20f140288061078a09fc56a81a30522064c2c5402b80c200aa032c061018e0f12028c74d05221352016c02d05ca01442bb821d10f622ac4c1806100ca043c02f89f100d606bc0b88a0300d101ae0a4891e80cb0b9402888ab06b101461db81270396260c22c81d914ca0edc1ce82e500a2040c030802d00be207441982fd01ae01ac0328069914e146a028c1ed130611641db839d05ca01840f9825d005a017c40e81cb03b229944198069037205cc52880d100b900b64c1806108b20b941ce83b713ee21ec55083250f2e072c1e98af7005a07cc0fa806910fa043c0f2402d93061164550832507a6072c1ce82e50f2e29944b8855310f6018451683b702062c1c43e80e900ca01b40e08051005a01bc339854280df122c49980f7095501a6035806509be146a033c1c701f6079c1ba837705f203c4126404b865a0c4a019c245073a0394019404589160184265404193da248a01ec7a1024e21ec00683b3070e00f408b896d11fa128402f89a512e2008402081190166254c05089328083191c31b83290c7d00f648089ed124900c6023843a805f0cb440f402d8de61b1436e86bb02461962015c3790789009603b87a280370a8c006401380ea127a008c003002209dc07081cf076a02445a782ca8023000c00d80250022030c00981d5147a051440183570302133a008c0250f42004c0ea8297047a0044565806680230d5c012801b0026075400883f300060e7c12b802b03020cac4c4880308060a02015c0250036000c51e402580361b04001818280370a5c001804b01bd004e35a8297013d004614b800307e60f545438a830002069c1d889fb070a08f41c8838d048e276c22b841f06ba07d41b483c2800708f41dc802b010e000c1f9829700220724009838d048e083c00083b9003609e413d822f01aa028c1e7401b80620ee404989a50139004e001839f0056021c00883b9047a205a008ca870d6a26f41ea802d112213cc14b823d16820232001c08700560ee411e839f0006006c008803d00260a6c1cc401b800600944de81c9047a0e9c020807b00fe00bc1dc839f0036011442b80eb030a0f4c18b881c808b01fc017802b07722b4403f802f005602541dc81a915c500960208297047a01140af86e70049011602083f3077208f41cf83db07aa0112020c29707e6021c01583b9047a0e7c23a806f0d6a271456583db07aa075c034804105d6020203fc29707e6021c01583b9047a0e7c001807f1122025c23a806f15960f6c0404097847a0ee403f8003010e00ac448801309e609040768297012e05e413d8539034a07ac051cad50595025e1cf807f07720fcc01581c1047a000c0438891002613cc12080ef134603b401780950796025c0f5805c812f0fcc14080a280ff0a5c1f9802b077208f41e9838d07aa0104123815f0dce2a0c012800100f6069416a8ab707960272001c29707e600ac1dc823d011a09dc0498003071a091c11583cb012d000e14b823d011a024c1f9802b07720e7c41a89cb014a000c12081290dce0f6c0224003852e08f40468095012609dc001805500fe2b3c16540a588ea1ad41ed81d70082006a051c3570ffe200c236830b119e125c0c2409d812e06dc4d84045808a02ea04bc81d02120002043c02b012e224411e84fb07720e7c2d481d5137a0274207808702d902760ea89bd0b520fcc015809711220ba41a680ba812f0f545744025804a01fa040c2ef085601160038292805f0a641dc89c2805700bc015815702aa0a5c35a89bd014601fa017c02b02ae055401782b7069e2c2402288b5003601fc0de8318805f00ac0ab8155047a011445a807f012e2cb2015c02b02aa055c59f81d502aa055c01583e500fe027423a402b82aa011401780310056123c05183db053203240404045847a0d3c02281dd005a2c2a051c23d0dce0f6c15c848f0ade096c05d409d87b6041c020409782ae139437d89d88103066415f406f83921ad2034c02500de0ee41218093016a09e2012c005002a009450f8082804b20f404181d103320ec415f4023831e057424e807709a9007e0b381b28033213442783dc801b02bc011801f017e) (ReplayFast.packedGroup 6 0x144015844b0852018431981c5111611fc379406d81ea017e030802b089610a417d81c5006a21ac0288395111a2cbc2a840518056112c2148061006a00c414080f505f607140288633072a01c4446405180c200ac225842900620a0407a886b0d6d0126024805f018501260188a66806b07a40188743009200d45758050806b00ac225842900c21e741b6803480931d0c015844b081610a4030805f0092071c3ce816106da056c25b405f80620a0401880610056112c21480f510d61e2a02cc031050101463a1806100621db451084d6806b00ac2258061038e050425b4031806207a4015844b004200d40c784d5008a10d421480610e9a014403b879105ce1d9201ac03103d200ac2258061006a223407d8532806b01142c4403183d200ac2258429072a03d421a86f300420b84030888b038a093c518402194c6030c015844b085201840108a5b10d50086010866f0de5008653180c30056112c0cd842914b60e5200fc01f004227b4412402187aa0f4c58589e90189007e02f881907aa04d406680c4800f001c51b82b50dfe1e841a6801b003e0c940078544803f001c432820d056a1bfc3bd89ed026a2062003c2b5000e27b428e843b05b600842c04007800e06c444482b50036206402c8645036621940188035003606cc0f68321003e0602018cacf1112001c0d88031056a0f24036822f03fe049439e406d800e06c44328b33000e006c51e403596660602003c031000e22241158438800f2b5415a80350272031422680ab0876147409b8145003600c413f829f05021fe412a806d1206001c474406d8b0e1634157859e800f03d414087f90d1e03ec003405d853a0032002c00503810166002805880af00141664055800a0e62027ca4d0e3d011e55282ac808b195c1a7828b03a20adc0d580568087294c24840398336129a01bc0770f22175a01ac00507b900ce0cd865e8063001415a834f00620b340238b2d03c227a40838b0a805f08dc13089ce80330d1427481d3039a197427f4015869a002e25a800c800b001444b40078c3a071c3074005887e0064002801d113d00160058019073606040308033000e026400289a51055002e1cf80190736001c1ec83d7002a002c0c081ad00c200ac22883f1005e020c20e80350196034c43688b9017a0b5c1624035873606041bd838310c205e4022810b023e127a017c39b030201841ec839f005e2ad4065803390c2011420b402f873606040308015073a00cc4d980b1011e2cb443a8861008a0a32005c89f035e018406a80391112002a00cc39b07b20e741cf80190e5204140cb881313da070c06e848b1095006601780430032010440d4019873a0e6c1cf851b0baa0cac00a83d9070606040d6803512e6013c0e18019031e00da027c39d07360e7c2c3851b0baa01dc1ec8847165227b406e84e0806b0e6c0c0839d073e161c28d85d500ee0f64065808f156a15fc0418035109202b43a940438736146c1ec839f07ae227c022818110c2032c0478ab50106122c20e402f87360e7402181970e520174027832b005d013e00383d907360e7c0f6831d04661412021c39b0a36001c1ec839f009e09fc16d8042809f013c394839b07b20e741be839f07ae017402a82951366017c41d877b0916202202ac00707b20e741cd839f10ea21cc19582a503da08cc18e404f8736001c1ec839d073e04140a5805d031a29ec11982a510e500de1ce839b0eb21aec07d8600801706bc06a800b113500d61ce839b0755002e1ce839b08f5001e0058035000d00661ce880d10261104594400b8016042c1cd801902d600dc43080450a36127c015845107e2047a022c3d907ae02844158585083900de005801902d60e741cd80610a3600dc3948105032e215405088130b0a212a01bc39b00160e7403085d5031e15fa00cc007001600541ec839d06fe0e6c1cf83d7113e018402287290baa161c0f78a2f0a3601dc00c8083146a0bc401b8223038615ea022c39d0736041424c400b800e0dfc00588a1153500e61ec839d07360e7c1eb808300d900d61bf8a9a802b2d0c0a64007800e0e741cd832b002a001c017c39b06ae200c45e4015873e001c1ce801d06ae22f42b38015142a21d4017803503d200ac2258429086a226401c86f301f60d2201cc2df02420f641eb83530686222c37b878f040a071407e822502621a6a01ac7f306a61fda017c01d06ae22f41ce802f006a1faa017c01d142a21d4090839f06ae22f42b383d907ae07a4015844b085210d401c888b0dc2113c0e28789040a12c41124015800e0e7c00e8357117a159c44980150ff60e7401780358a521fb2017c39f0ace00740f4802b0896114421483e10dc21e2401a802f05a61bda01ac01d067a07a4015844b08520bdc07a888b038a10d4127869703361baa017c609033a289a00ac39d002a0d4c3fb86f703d200ac2258429005e191a00ac39d0fe61f5411c86f3074600740f482df0056112412f8159133d001e22c8015000e00d441c828700aa230a01ac39f002a0f2c39483d9073a0e6c082803503f227b4563814707fa065c0648875008a212a01ac035000f00541ec839d07360e7c1eb8007141627b400c80dd008a227a003c72900de051c003837b07060e6c027406f873602540c087fc80db132c00c4055846229ea00ac39b073a1ca40828015032e)) (q (ReplayFast.packedGroup 6 0x14b422d82390a560b0c204403780060d34015801f089a116c11c80110812104401b860c8063000c1a6800d04fe00c4003844d047227240088409082218b401bc327004100c60188008806b00bc226834d0056116c11c840d0812104413a83271472008407a82090b6e07140be8638805f000c004817b00561484003801f089a00442f285df0bd6116c26085e88047000c0158033001a09fc01a8a69004618dc20683e106ca000c02e8033006a00240bd85ef000600ac006827f14d210441938a3905e600bc312402380061034137800d005609fc011803700ba1f1400ac00308220c1400a4037800600240bd87328067000c015800d04fe127c019803704960ddc11b888500ba13d201bc0030056127c006827f081a09bc01185108067000c0098009001a05ec13f834d089a272420683e1006612d428a4033893e0cc41b24021805628e45278a54802f006c0014013800600ac0c7805d00a6000c015819b001205ec00989cf08220c143328003002b003413f808b0151004e346802a8013000c1d98021002a006400484b9002601342394009800600cc13180150032020c010802b006e127c020803b12da116401e894716a60c3c186894312922444118801702ee026c499800900f224aa020c3b3000500de00180370766010a01bc015003200dc04480411565010e00a8019010600cc13183348077008408b40378006008400a8043005500ce0018019007600dc30983b3006500ee00180150056017422a802b033a000c010805d0f8e00ec00a8019010601142ca802d0b220cb44a340458006017400a80210f8e006401d80830662251a021c3b3022e0fec4b6403b80060054015805d094900e60ce802a8067008400c87c7009a1c3a014c18f005500560148015036500a601e8002802b052c001887b005601741d9803b024e03043d083a10066005401480450072010c0a14039803200e40154045800600b4197802a8087000c006827f05be0dac40240298a3e00aa00ac0030f4221ec016802b022e041401487c7002a11940394015809e00544b14029800621ec08b896d0f4200b4082802b003200a42778963008601dc4998a3503b625840cd81c70cc5010e38985e10e220c3c186804a8053041401580190052022c0218952806700ac124802b006601140cd867a806700cc01540458056006401486788057011401586c6808b000c379804500361b8c006827f15121132023c26b0899011601b86da805700ac00f803b0b3a00ac00f865b00560c0400f8a730006011425f802b0602007c15d8037032204142e483b301f20cdc141869d01162552022c02b003e00dc35881910c9d00ee001800114f9007e00f80568057000c00d86e30056155a01bc05d0005009601286e28063000c00683c71496149a015c19d01b212fa002c0190b11000600c8005010600042c4880a8003000c00280b7070a049c1ea83d30032020c006838d076607e44f6821d044e20c40008a0713d614fc1b740018002297c107400587aa00640cf800307aa0ecc02e8283089a003415182c7003220a440780050142202c51a802b00022814164402b87aa0844107805b0452086422340198032000a014c3ad0116054458c84010342058a011c2171109008643d8002800b2b9c2854003800a063c001401d84760192004c03b07d2005c00488dc80330a8400640158bc60cb438f401187660052007c105025e2322001c0030ed5001637c8003800a000c008800f0046021c32b40118006001451986c3008e1174139400f800a1b0c001801d0c060ef40ea8045001e03d400c86570f42004401b83bb00d6112c1fb8021033a16c42d680310b69008600f82b90052116407f8333047e015200cc003000a2c5423183bd0d8606042184005800600ac00c8657000a0d3400e8111145a22041bc81c5078a112c19f840b0a7a05f42264005803a29fc1e0844b08161ebc002844c803300645a880190092000c51b813c8033012401586c30006180c00c87a1146e279401886b680332a4400c80510d32008434d405186962a4401081910ed1006600c80e311e9012601586c30c06011c3d08b510caa007434c86750cfa0b8c035844907fe112c21a844d10be061c0a98664808f00dc0c7801d00d611441f0804700920d9437840498d021da2023c3650ebd00de00e806b08a20f84023403584721132018c56d00d100ae5198035000600c432b802b08a2112c00e8a37001e03d420b8049004600dc37b83e106a20d8201bc0370e850126015844b0e8600dc015845107c20074023c6f705a61bca018c031018d00d621b86c28063195c51980070d8500861a9833a800b0d34088888106f22ac2001cb3703d20184015844b085200c4001819901ea21ac2758394800707a4015844b0852018401a8021057201440018395111a01c4023813b0191000e001839701ea0e3c1c48031000a07a4030844d00920ef402c86cd040e06144bf405180060e3c2118034808f000c01a823d057207a4015844b083610a4030844d046a21ac17d8395038a22340ca8071148201643b887750582011a001c1e900a200ac225842900c200d4018806d0332000c44e81c511161b32001c05100be000c07d860a800700d40108003006201b40cc806f00f60954015844b0836012437986fd0dc621dc226406f80be00d4018806d0332) (ReplayFast.packedGroup 5 0x1b0c00189ed003200040418062800700140018001000e15d401540038006006400d8001010600ac0168145004e003a002c0190002020c00288cc8003000c00d80030012007c0008a7d000e1672004c003002600ac0088077001a002c03380090f4200b45394013803200243d0849b005500260088003000e00240bd873b002610441938409001a002c003802b0032054400a87a3004a079c00e87dc802b000c0098411064e102420980070032005400b801d800e00ac03b8a39031e03d42ce834d0b6e113411c80210ebd0056001800b0056004c0a8800d000e008c03b81e7002a0072011c0030026102420980070032005e02e80470f29004e0098016803b01743e140178006001c004817b0056006438b807710c60174391401380060034226805d0032001c00987a30f7600944314013800e00ac00c845b0f5a0d543ca400d80060064003802b001a1dfc26e8077002e218c0094017800600ac003800902f61c3426e80190efe01dc00a801380ba1e0a006c7a1152e00aa005c02b000e191c0c787a11695001e001800d000200bc009831f0046001c00c80170f4600ac01485f30e8a1d240cd8667069a1134005805d003a10cc3e3400d8006001c00c80170f4600340048001005e004c18f817b0e0a09fc226805d0e2a2a24387402f8006001c00c800902f600ac2a080030056054401780190046004c00380170f4600e42bc844d00ba2be42be82dd037500be00380190a92084c00b80190002004c15e86fe8027000c009805d000e00643cc4013800e00643d380130047001c00c84f08027004c19b802b01f6098c01189690032141c050894c8047000c0098337005603ec004817b12d226cc04d89588027001c00c861e800f00ac00380770023148c0154007800600ac006827f033a004c0198023069a00bc018801f089a08e400389c9081a1024208840b054e0f8419384210022002c01a82d1058200dc02e87c6806f000c1a6835f001205ec1988021095a0d8201ac34d06be00d4001800902f600ac39687e11472081c07a897107260d0201ac003001205ec0108aaf0e5d0046001800d04fe27242088327081208e41a6800902f600d4384801100421e1a01ac003047200ac22d84090822102c193842100ba000c209834d001205ec006827f001600d4010870705820b4201ac7c704d61c2a005c003001205ec005403180060d34004817b001a00c402e84b5000600240bd802b0ac61f1c00a89ce8063000c0048019010608841af817b06120cc408a803f0aca0d4c1ab8950805f000c015802f006200d401b844d0022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16108 : (runProg 6 (evenMask 217) (s16108,get4 s16108 0) p16108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h3 h8 h16 h28 h30 h63 h64 h76 h80 h84 h87 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u72 := (R u8 Z334 8)
  have u6 := (R u16 (R u8 (R u7 Z336 7) 8) 16)
  have u4 := (R u16 (R u8 (R u7 Z339 7) 8) 16)
  have u24 := (R u16 (R u8 (R u7 Z342 7) 8) 16)
  have u40 := (R u16 (R u8 (R u7 Z343 7) 8) 16)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s16108 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5869 u117 117),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R (R (R u100 Z1869 100) u104 104) u116 116),Z3574,(R (R Z5113 u84 84) u93 93)⟩,⟨⟨(R Z488 u76 76),Z6440,(R Z488 u76 76),(R Z488 u76 76)⟩,Z2243,(R Z4742 u76 76),Z5270⟩,⟨⟨Z909,(R (R (R Z6846 u4 4) u28 28) u116 116),Z909,Z909⟩,(R Z2608 u116 116),(R Z4883 u76 76),(R (R Z5427 u93 93) u117 117)⟩,⟨⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z7759 u28 28) u40 40) u104 104),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u121 Z2952 121),Z5015,(R (R Z5716 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6004 u4 4),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1973 u104 104),Z3759,(R (R Z5157 u84 84) u109 109)⟩,⟨⟨(R u16 Z547 16),Z6576,(R u16 Z547 16),(R u16 Z547 16)⟩,(R u100 Z2282 100),(R (R Z4768 u76 76) u90 90),(R Z5317 u90 90)⟩,⟨⟨Z1023,(R (R Z6992 u6 6) u28 28),Z1023,Z1023⟩,(R Z2662 u116 116),(R Z4906 u84 84),(R Z5477 u117 117)⟩,⟨Z1553,Z3018,(R (R Z5041 u63 63) u127 127),Z5772⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z6084 u6 6) u40 40) u104 104),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u121 Z2119 121),Z3833,(R (R Z5188 u84 84) u117 117)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z6713 u4 4) u6 6),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z2402,(R Z4802 u76 76),(R Z5350 u90 90)⟩,⟨⟨(R Z1127 u94 94),(R Z7124 u24 24),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R Z2740 u54 54) u61 61),Z4934,(R Z5519 u93 93)⟩,⟨(R u65 Z1703 65),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5066 u84 84),Z5802⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z6226 u116 116),(R u65 Z415 65),(R u65 Z415 65)⟩,Z2188,(R (R Z4260 u90 90) u93 93),Z5213⟩,⟨⟨(R u65 Z840 65),(R (R Z6762 u4 4) u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 Z2512 57),(R (R (R Z4858 u63 63) u76 76) u127 127),(R Z5397 u90 90)⟩,⟨⟨(R Z1363 u28 28),(R Z7523 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),Z4959,(R (R (R Z5580 u63 63) u93 93) u127 127)⟩,⟨Z1758,Z3335,(R Z5092 u84 84),(R Z5843 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5958 u4 4),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1888,Z3707,(R Z5124 u84 84)⟩,⟨⟨Z493,Z6460,Z493,Z493⟩,Z2249,(R (R Z4747 u76 76) u117 117),Z5279⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6878 u4 4),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2613,(R Z4887 u76 76),Z5457⟩,⟨⟨(R u30 Z1450 30),(R (R Z7768 u28 28) u116 116),(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R u121 Z2956 121),Z5019,(R (R Z5746 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6020 u4 4),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z2016 71),Z3776,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127)⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R Z6636 u40 40) u104 104),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,Z2313,(R Z4775 u76 76),(R Z5322 u90 90)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z7040,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2667,(R Z4915 u84 84),(R (R (R Z5487 u63 63) u109 109) u127 127)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R u57 Z3032 57),(R Z5047 u117 117),Z5780⟩⟩,⟨⟨⟨(R Z294 u72 72),Z6106,(R Z294 u72 72),(R Z294 u72 72)⟩,(R (R Z2157 u46 46) u58 58),Z3858,(R Z5193 u90 90)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z6734 u4 4),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,(R (R Z2450 u109 109) u127 127),(R Z4807 u76 76),(R Z5376 u90 90)⟩,⟨⟨(R (R Z1230 u84 84) u87 87),(R Z7136 u28 28),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,(R u126 Z2813 126),(R Z4942 u90 90),(R (R Z5547 u93 93) u117 117)⟩,⟨(R u100 Z1740 100),(R (R Z3118 u116 116) u128 128),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R (R Z5813 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z6272,(R u65 Z424 65),(R u65 Z424 65)⟩,Z2207,(R Z4340 u109 109),(R (R Z5227 u93 93) u109 109)⟩,⟨⟨(R u65 Z849 65),(R (R Z6804 u4 4) u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2542 121),(R Z4863 u76 76),(R (R (R Z5407 u63 63) u90 90) u127 127)⟩,⟨⟨Z1373,(R (R (R Z7559 u40 40) u104 104) u116 116),Z1373,Z1373⟩,(R (R Z2928 u104 104) u128 128),(R (R Z4965 u63 63) u127 127),(R (R (R Z5585 u63 63) u93 93) u127 127)⟩,⟨(R u100 Z1794 100),Z3439,(R Z5097 u84 84),(R (R Z5852 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5968 u4 4),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1923 u109 109) u117 117),Z3715,(R (R (R Z5147 u63 63) u84 84) u127 127)⟩,⟨⟨Z532,Z6484,Z532,Z532⟩,Z2258,(R (R (R Z4752 u76 76) u84 84) u90 90),Z5296⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z6897 u6 6),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,Z2632,(R (R (R Z4893 u63 63) u76 76) u127 127),Z5467⟩,⟨⟨(R u62 (R u30 Z1509 30) 62),(R Z7842 u116 116),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R u121 Z2960 121),Z5023,Z5754⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6032 u6 6),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z2022 71),Z3784,(R Z5178 u84 84)⟩,⟨⟨Z626,Z6672,Z626,Z626⟩,(R u126 Z2386 126),(R Z4782 u76 76),(R (R Z5331 u90 90) u93 93)⟩,⟨⟨Z1105,Z7082,Z1105,Z1105⟩,Z2673,(R Z4919 u84 84),(R (R Z5493 u63 63) u127 127)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R u121 Z3047 121),(R (R (R Z5053 u63 63) u117 117) u127 127),Z5786⟩⟩,⟨⟨⟨Z298,(R Z6162 u116 116),Z298,Z298⟩,Z2164,Z3862,(R Z5201 u90 90)⟩,⟨⟨(R u71 Z748 71),(R Z6744 u4 4),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z4816 u76 76) u93 93),(R Z5380 u90 90)⟩,⟨⟨(R u57 Z1239 57),(R Z7172 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2825,(R (R Z4948 u90 90) u117 117),(R (R (R Z5562 u93 93) u109 109) u117 117)⟩,⟨(R u100 Z1749 100),(R (R Z3123 u116 116) u128 128),(R (R (R Z5080 u84 84) u90 90) u109 109),(R (R Z5828 u109 109) u117 117)⟩⟩,⟨⟨⟨Z440,(R Z6362 u28 28),Z440,Z440⟩,Z2224,(R Z4388 u93 93),(R Z5232 u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z6814 u4 4),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2560,(R (R (R Z4867 u63 63) u76 76) u127 127),(R (R Z5412 u90 90) u117 117)⟩,⟨⟨Z1384,Z7612,Z1384,Z1384⟩,(R u57 Z2941 57),(R Z4977 u93 93),(R (R Z5624 u63 63) u127 127)⟩,⟨Z1817,Z3512,(R (R Z5104 u84 84) u93 93),(R (R Z5856 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5988 u4 4) u24 24),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1957,Z3733,(R Z5152 u84 84)⟩,⟨⟨(R Z541 u76 76),(R (R (R Z6516 u24 24) u40 40) u104 104),(R Z541 u76 76),(R Z541 u76 76)⟩,Z2271,(R (R Z4762 u76 76) u84 84),(R (R (R Z5309 u63 63) u117 117) u127 127)⟩,⟨⟨Z974,(R Z6928 u6 6),Z974,Z974⟩,Z2656,(R (R (R Z4902 u63 63) u76 76) u127 127),(R (R Z5472 u63 63) u127 127)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R u121 Z2964 121),(R Z5033 u109 109),(R (R Z5760 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6052 u6 6),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z2089 57),Z3806,(R (R Z5183 u84 84) u117 117)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z6702 u116 116),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,(R u126 Z2393 126),(R (R Z4794 u76 76) u90 90),(R (R Z5337 u90 90) u93 93)⟩,⟨⟨Z1118,Z7092,Z1118,Z1118⟩,Z2681,Z4927,(R (R (R Z5505 u63 63) u117 117) u127 127)⟩,⟨(R u65 Z1694 65),(R u121 Z3060 121),(R Z5058 u84 84),Z5796⟩⟩,⟨⟨⟨(R u71 Z329 71),Z6208,(R u71 Z329 71),(R u71 Z329 71)⟩,Z2183,(R Z4060 u90 90),(R Z5206 u90 90)⟩,⟨⟨(R u16 Z771 16),(R Z6751 u4 4),(R u16 Z771 16),(R u16 Z771 16)⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z4849 u76 76),(R Z5387 u90 90)⟩,⟨⟨(R u30 Z1293 30),(R (R (R Z7285 u40 40) u104 104) u116 116),(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),Z4955,(R Z5575 u93 93)⟩,⟨(R u100 Z1754 100),(R u126 Z3205 126),(R (R Z5085 u84 84) u90 90),(R (R (R Z5837 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨Z459,Z6416,Z459,Z459⟩,Z2238,(R Z4734 u76 76),Z5258⟩,⟨⟨Z877,(R (R Z6835 u4 4) u24 24),Z877,Z877⟩,(R (R Z2585 u54 54) u58 58),(R Z4873 u76 76),(R (R (R Z5417 u63 63) u90 90) u127 127)⟩,⟨⟨Z1393,(R Z7628 u116 116),Z1393,Z1393⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z5002,Z5644⟩,⟨(R u100 Z1859 100),Z3568,(R (R Z5108 u84 84) u93 93),(R (R Z5862 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R (R u100 Z1870 100) u104 104) u116 116),Z3620,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z6444 u116 116),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z2245,(R (R Z4743 u76 76) u109 109),Z5271⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z6861 u4 4) u116 116),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z2610 u116 116),(R Z4884 u76 76),(R (R (R Z5430 u63 63) u93 93) u127 127)⟩,⟨⟨(R (R Z1445 u76 76) u84 84),(R (R (R (R Z7761 u28 28) u40 40) u104 104) u116 116),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u121 Z2953 121),Z5016,Z5722⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6008 u4 4),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1974 u104 104),Z3762,(R Z5158 u84 84)⟩,⟨⟨Z550,Z6580,Z550,Z550⟩,(R u100 Z2285 100),(R (R Z4770 u76 76) u93 93),(R Z5318 u90 90)⟩,⟨⟨Z1032,(R (R (R (R Z6996 u6 6) u28 28) u40 40) u104 104),Z1032,Z1032⟩,(R Z2663 u116 116),(R Z4911 u84 84),Z5478⟩,⟨Z1554,(R u57 Z3020 57),Z5044,(R (R Z5773 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6092 u6 6),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u121 Z2125 121),Z3835,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z6715 u4 4) u6 6),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,Z2432,(R Z4803 u76 76),(R (R (R Z5351 u63 63) u90 90) u127 127)⟩,⟨⟨(R Z1128 u94 94),(R Z7130 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R Z2744 u54 54) u61 61),Z4935,(R (R (R Z5520 u63 63) u93 93) u127 127)⟩,⟨(R u65 Z1704 65),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5071 u84 84),Z5804⟩⟩,⟨⟨⟨(R u65 Z418 65),Z6232,(R u65 Z418 65),(R u65 Z418 65)⟩,Z2189,(R (R (R Z4310 u63 63) u90 90) u127 127),Z5216⟩,⟨⟨(R u65 Z843 65),(R (R Z6795 u4 4) u24 24),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 Z2518 57),(R Z4859 u76 76),(R (R (R Z5402 u63 63) u90 90) u127 127)⟩,⟨⟨(R Z1364 u28 28),(R (R Z7529 u28 28) u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R (R Z2900 u24 24) u54 54) u64 64),Z4961,(R (R Z5581 u93 93) u117 117)⟩,⟨Z1763,Z3337,(R Z5093 u84 84),(R (R Z5846 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5960 u4 4),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1920 u117 117),Z3708,(R (R (R Z5126 u63 63) u84 84) u127 127)⟩,⟨⟨Z503,Z6468,Z503,Z503⟩,Z2252,(R Z4749 u76 76),Z5282⟩,⟨⟨Z917,(R (R Z6879 u4 4) u116 116),Z917,Z917⟩,Z2619,(R (R (R Z4888 u63 63) u76 76) u127 127),Z5459⟩,⟨⟨Z1461,(R Z7821 u116 116),Z1461,Z1461⟩,(R u121 Z2957 121),(R (R Z5020 u63 63) u127 127),(R (R (R Z5749 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6022 u4 4) u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z2018 71),Z3780,(R Z5172 u84 84)⟩,⟨⟨Z599,(R Z6648 u116 116),Z599,Z599⟩,(R (R Z2316 u46 46) u61 61),(R Z4777 u76 76),(R Z5324 u90 90)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z7043 u28 28),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,Z2668,(R Z4916 u84 84),Z5488⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R u57 Z3033 57),Z5048,(R (R Z5782 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z295 u72 72),Z6114,(R Z295 u72 72),(R Z295 u72 72)⟩,(R (R Z2159 u46 46) u58 58),Z3859,(R Z5195 u90 90)⟩,⟨⟨(R u71 Z742 71),(R Z6735 u4 4),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z2451 u109 109) u127 127),(R Z4808 u76 76),(R Z5377 u90 90)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R Z7163 u40 40) u104 104),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,(R u126 Z2815 126),(R Z4943 u90 90),(R Z5548 u93 93)⟩,⟨(R u100 Z1741 100),(R (R Z3119 u116 116) u128 128),(R (R Z5077 u84 84) u90 90),(R (R Z5815 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R (R Z6276 u40 40) u104 104),(R u65 Z428 65),(R u65 Z428 65)⟩,Z2212,(R Z4356 u117 117),(R Z5228 u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z6805 u4 4),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2547 121),(R (R Z4864 u76 76) u117 117),(R (R Z5408 u90 90) u117 117)⟩,⟨⟨Z1375,(R Z7562 u116 116),Z1375,Z1375⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z4966 u93 93),(R (R (R Z5586 u63 63) u93 93) u127 127)⟩,⟨(R u100 Z1796 100),Z3445,(R (R Z5098 u84 84) u117 117),(R Z5853 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5974 u4 4),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1924,Z3716,(R Z5148 u84 84)⟩,⟨⟨Z535,(R Z6486 u116 116),Z535,Z535⟩,Z2261,(R (R Z4758 u76 76) u84 84),Z5301⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R Z6912 u6 6) u40 40) u104 104),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,Z2634,(R Z4895 u76 76),Z5468⟩,⟨⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z7844 u40 40) u104 104) u116 116),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R u121 Z2961 121),Z5024,Z5755⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6036 u6 6),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z2023 71),Z3786,(R Z5180 u84 84)⟩,⟨⟨(R Z646 u93 93),(R (R Z6680 u40 40) u104 104),(R Z646 u93 93),(R Z646 u93 93)⟩,(R u126 Z2388 126),(R (R Z4784 u76 76) u90 90),(R (R Z5333 u90 90) u93 93)⟩,⟨⟨Z1106,(R Z7085 u28 28),Z1106,Z1106⟩,Z2675,(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R Z5498 u63 63) u127 127)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R u121 Z3048 121),Z5054,(R (R Z5787 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z6164 u116 116),(R u71 Z324 71),(R u71 Z324 71)⟩,Z2171,Z3863,(R Z5202 u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z6745 u4 4),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2481,(R (R Z4817 u76 76) u93 93),(R (R (R Z5381 u63 63) u90 90) u127 127)⟩,⟨⟨(R u57 Z1248 57),(R Z7205 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2826,(R Z4949 u90 90),(R (R Z5564 u93 93) u109 109)⟩,⟨(R u100 Z1750 100),(R u126 Z3197 126),(R (R Z5081 u84 84) u90 90),(R (R (R Z5831 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨Z452,Z6386,Z452,Z452⟩,Z2230,(R (R Z4392 u93 93) u109 109),(R Z5233 u93 93)⟩,⟨⟨Z859,(R (R Z6816 u4 4) u116 116),Z859,Z859⟩,Z2564,(R Z4869 u76 76),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127)⟩,⟨⟨Z1389,(R Z7621 u116 116),Z1389,Z1389⟩,(R u57 Z2945 57),(R (R (R Z4978 u63 63) u93 93) u127 127),(R (R (R Z5631 u63 63) u109 109) u127 127)⟩,⟨(R u100 Z1846 100),Z3515,(R (R Z5105 u84 84) u93 93),(R (R (R Z5859 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5990 u4 4) u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1968,Z3735,(R Z5154 u84 84)⟩,⟨⟨(R Z543 u76 76),(R Z6558 u28 28),(R Z543 u76 76),(R Z543 u76 76)⟩,(R u100 Z2273 100),(R (R Z4763 u76 76) u84 84),(R (R Z5311 u63 63) u127 127)⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R (R Z6957 u6 6) u116 116),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,Z2658,(R (R (R Z4903 u63 63) u76 76) u127 127),(R Z5473 u109 109)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R u126 (R u121 Z2992 121) 126),(R (R (R Z5035 u63 63) u109 109) u127 127),(R (R (R Z5767 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z6056 u6 6),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,(R u57 Z2095 57),Z3823,(R Z5184 u84 84)⟩,⟨⟨Z652,Z6708,Z652,Z652⟩,(R u126 Z2394 126),(R (R (R Z4795 u76 76) u90 90) u117 117),(R (R Z5338 u90 90) u93 93)⟩,⟨⟨Z1121,(R Z7093 u116 116),Z1121,Z1121⟩,Z2684,Z4928,(R (R Z5507 u63 63) u127 127)⟩,⟨(R u65 Z1695 65),(R Z3069 u127 127),(R (R Z5059 u84 84) u93 93),Z5799⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6212,(R u71 Z331 71),(R u71 Z331 71)⟩,Z2185,(R Z4068 u93 93),(R (R (R Z5207 u63 63) u90 90) u127 127)⟩,⟨⟨(R u16 Z774 16),(R (R Z6753 u4 4) u24 24),(R u16 Z774 16),(R u16 Z774 16)⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z4852 u76 76),(R (R (R Z5389 u63 63) u90 90) u127 127)⟩,⟨⟨(R u30 Z1305 30),Z7287,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R (R Z2876 u87 87) u127 127),Z4956,(R (R (R Z5576 u63 63) u93 93) u127 127)⟩,⟨Z1755,(R u126 Z3207 126),(R (R Z5086 u84 84) u90 90),Z5838⟩⟩,⟨⟨⟨Z473,Z6424,Z473,Z473⟩,Z2239,(R (R Z4735 u76 76) u90 90),Z5259⟩,⟨⟨Z879,(R (R (R Z6837 u4 4) u24 24) u116 116),Z879,Z879⟩,(R (R Z2586 u54 54) u58 58),(R Z4874 u76 76),(R Z5420 u93 93)⟩,⟨⟨Z1427,(R (R Z7752 u28 28) u116 116),Z1427,Z1427⟩,(R u121 Z2949 121),(R (R Z5011 u63 63) u127 127),(R (R Z5652 u63 63) u127 127)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z3569,(R (R Z5110 u84 84) u93 93),(R (R (R Z5865 u63 63) u117 117) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5872 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1871,Z3672,(R Z5122 u84 84)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6448,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z2246,(R Z4745 u76 76),Z5275⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z6874 u4 4) u40 40) u104 104),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2611,(R (R Z4885 u76 76) u117 117),Z5454⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7763 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u121 Z2954 121),(R Z5017 u117 117),(R (R Z5724 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z6012 u4 4) u40 40) u104 104),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1975,Z3763,(R (R (R Z5164 u63 63) u84 84) u127 127)⟩,⟨⟨(R u16 Z553 16),(R (R Z6584 u40 40) u104 104),(R u16 Z553 16),(R u16 Z553 16)⟩,(R Z2291 u76 76),(R Z4773 u76 76),(R (R Z5319 u90 90) u109 109)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R (R (R Z6999 u6 6) u28 28) u116 116),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,(R Z2664 u116 116),(R Z4912 u84 84),(R (R Z5480 u63 63) u127 127)⟩,⟨Z1585,(R u57 Z3021 57),Z5045,Z5777⟩⟩,⟨⟨⟨Z292,(R Z6100 u6 6),Z292,Z292⟩,(R Z2131 u109 109),Z3840,(R Z5190 u84 84)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R Z6720 u4 4) u6 6) u24 24),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,Z2434,(R Z4804 u76 76),(R Z5371 u90 90)⟩,⟨⟨Z1223,(R (R (R Z7132 u28 28) u40 40) u104 104),Z1223,Z1223⟩,(R u126 Z2809 126),(R (R Z4936 u63 63) u127 127),(R Z5532 u93 93)⟩,⟨Z1712,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R Z5806 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z6248,(R u65 Z421 65),(R u65 Z421 65)⟩,Z2196,(R Z4316 u93 93),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z6801 u4 4) u40 40) u104 104),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2535 121),(R Z4861 u76 76),(R Z5405 u90 90)⟩,⟨⟨(R Z1365 u28 28),(R Z7544 u116 116),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R (R (R Z2904 u24 24) u40 40) u54 54) u64 64),(R Z4962 u117 117),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127)⟩,⟨Z1765,Z3425,(R Z5095 u84 84),(R (R (R Z5849 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5962 u4 4),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1921 u109 109) u117 117),Z3712,(R Z5143 u84 84)⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z6472,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,Z2254,(R (R (R Z4750 u63 63) u76 76) u127 127),(R (R Z5284 u63 63) u127 127)⟩,⟨⟨Z926,(R (R Z6883 u4 4) u116 116),Z926,Z926⟩,Z2620,(R Z4889 u76 76),Z5461⟩,⟨⟨(R u62 (R u30 Z1504 30) 62),Z7822,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R u121 Z2958 121),(R Z5021 u109 109),Z5750⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6024 u4 4) u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z2019 71),Z3782,(R Z5173 u84 84)⟩,⟨⟨Z609,Z6652,Z609,Z609⟩,(R (R Z2318 u46 46) u61 61),(R Z4778 u76 76),(R (R (R Z5326 u63 63) u90 90) u127 127)⟩,⟨⟨Z1076,Z7049,Z1076,Z1076⟩,Z2670,(R (R Z4917 u84 84) u117 117),Z5489⟩,⟨Z1637,(R u57 Z3034 57),(R (R Z5050 u63 63) u127 127),(R Z5783 u117 117)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R Z6130 u28 28),(R Z296 u72 72),(R Z296 u72 72)⟩,(R (R Z2161 u46 46) u58 58),Z3860,(R Z5198 u90 90)⟩,⟨⟨(R u71 Z745 71),(R (R Z6737 u4 4) u24 24),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z2453 u109 109) u127 127),(R Z4810 u76 76),(R (R Z5378 u90 90) u117 117)⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z7165 u40 40) u104 104) u116 116),(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,(R u126 Z2816 126),(R Z4946 u90 90),(R (R (R Z5550 u63 63) u93 93) u127 127)⟩,⟨Z1744,(R Z3120 u128 128),(R (R Z5078 u84 84) u90 90),(R (R Z5816 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z6286 u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,Z2219,(R Z4380 u93 93),(R Z5230 u93 93)⟩,⟨⟨(R u65 Z853 65),(R (R Z6807 u4 4) u24 24),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2548 121),(R Z4865 u76 76),(R Z5409 u90 90)⟩,⟨⟨Z1376,(R (R (R Z7592 u28 28) u40 40) u104 104),Z1376,Z1376⟩,(R u57 Z2939 57),(R (R Z4971 u93 93) u109 109),(R (R Z5607 u63 63) u127 127)⟩,⟨(R u100 Z1797 100),Z3508,(R Z5099 u84 84),Z5854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5980 u4 4),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),Z3719,(R Z5150 u84 84)⟩,⟨⟨Z538,Z6492,Z538,Z538⟩,Z2269,(R (R Z4759 u76 76) u84 84),(R (R Z5302 u63 63) u127 127)⟩,⟨⟨(R Z967 u84 84),(R Z6913 u6 6),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2635,(R (R (R Z4897 u63 63) u76 76) u127 127),(R Z5469 u117 117)⟩,⟨⟨(R u62 (R u30 Z1513 30) 62),(R (R (R Z7846 u40 40) u104 104) u116 116),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R u121 Z2962 121),Z5026,Z5758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6040 u6 6),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z2083,Z3803,(R Z5181 u84 84)⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z6688 u40 40) u104 104),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,(R u126 Z2390 126),(R (R (R Z4785 u76 76) u90 90) u93 93),(R (R Z5335 u90 90) u93 93)⟩,⟨⟨Z1114,Z7088,Z1114,Z1114⟩,Z2677,(R Z4921 u90 90),Z5500⟩,⟨(R u65 Z1689 65),(R u121 Z3058 121),(R (R Z5055 u63 63) u127 127),(R Z5793 u109 109)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z6178,(R u71 Z326 71),(R u71 Z326 71)⟩,Z2177,Z3875,(R Z5203 u90 90)⟩,⟨⟨(R u71 Z751 71),(R (R Z6746 u4 4) u116 116),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z2501 u104 104) u128 128),(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),(R Z5384 u90 90)⟩,⟨⟨(R u121 Z1276 121),(R Z7213 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2857,(R Z4950 u90 90),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127)⟩,⟨(R u100 Z1752 100),(R u126 Z3198 126),(R (R Z5082 u84 84) u90 90),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127)⟩⟩,⟨⟨⟨Z453,(R Z6394 u116 116),Z453,Z453⟩,Z2233,(R (R Z4408 u93 93) u117 117),(R (R (R Z5234 u63 63) u93 93) u127 127)⟩,⟨⟨Z864,(R Z6817 u4 4),Z864,Z864⟩,(R (R Z2581 u54 54) u58 58),(R Z4870 u76 76),(R Z5415 u90 90)⟩,⟨⟨Z1390,Z7622,Z1390,Z1390⟩,(R u57 Z2946 57),(R Z4987 u117 117),(R Z5634 u117 117)⟩,⟨(R u100 Z1848 100),Z3522,(R (R Z5106 u84 84) u93 93),Z5860⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5992 u4 4) u28 28),Z35,Z35⟩,(R Z1971 u104 104),Z3737,(R Z5155 u84 84)⟩,⟨⟨(R Z544 u76 76),(R Z6560 u28 28),(R Z544 u76 76),(R Z544 u76 76)⟩,(R u100 Z2276 100),(R (R Z4765 u76 76) u84 84),(R (R Z5313 u90 90) u93 93)⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R Z6976 u6 6),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,(R Z2660 u116 116),(R Z4904 u84 84),Z5474⟩,⟨(R u62 (R u30 Z1519 30) 62),(R u126 (R u121 Z2996 121) 126),Z5037,Z5769⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z6062 u6 6) u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u121 Z2112 121),Z3829,(R Z5185 u84 84)⟩,⟨⟨(R u16 Z653 16),(R Z6710 u116 116),(R u16 Z653 16),(R u16 Z653 16)⟩,(R Z2396 u109 109),(R (R Z4797 u76 76) u90 90),(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127)⟩,⟨⟨(R Z1124 u94 94),Z7103,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2732,(R Z4929 u109 109),(R (R Z5508 u63 63) u127 127)⟩,⟨(R u65 Z1698 65),Z3071,(R Z5063 u84 84),Z5800⟩⟩,⟨⟨⟨(R (R (R u71 Z333 71) u72 72) u87 87),(R (R Z6216 u40 40) u104 104),(R (R (R u71 Z333 71) u72 72) u87 87),(R (R (R u71 Z333 71) u72 72) u87 87)⟩,Z2186,(R Z4192 u90 90),(R Z5208 u93 93)⟩,⟨⟨(R u16 Z777 16),(R (R Z6754 u4 4) u28 28),(R u16 Z777 16),(R u16 Z777 16)⟩,Z2507,(R Z4856 u76 76),(R (R Z5395 u90 90) u109 109)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R Z7288 u116 116),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),Z4957,(R (R Z5577 u93 93) u117 117)⟩,⟨Z1756,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z5840⟩⟩,⟨⟨⟨Z484,Z6428,Z484,Z484⟩,Z2241,(R Z4736 u76 76),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨Z882,(R (R (R (R Z6843 u4 4) u28 28) u40 40) u104 104),Z882,Z882⟩,Z2605,(R (R (R Z4875 u63 63) u76 76) u127 127),(R (R Z5423 u93 93) u109 109)⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z7753 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u121 Z2950 121),Z5012,Z5710⟩,⟨(R (R u100 Z1866 100) u104 104),Z3570,(R (R (R Z5111 u84 84) u93 93) u117 117),Z5866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5956 u4 4) u6 6),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1879,Z3675,(R (R Z5123 u84 84) u117 117)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z6456 u28 28),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z2248,(R Z4746 u76 76),Z5278⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z6876 u4 4) u40 40) u104 104) u116 116),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2612 u116 116),(R Z4886 u76 76),Z5455⟩,⟨⟨(R u30 Z1449 30),(R (R Z7764 u28 28) u116 116),(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R u121 Z2955 121),Z5018,Z5733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6016 u4 4),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1976 u104 104),Z3775,(R (R Z5170 u84 84) u109 109)⟩,⟨⟨(R u16 Z559 16),Z6632,(R u16 Z559 16),(R u16 Z559 16)⟩,Z2310,(R Z4774 u76 76),(R Z5321 u90 90)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z7039,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,Z2665,(R Z4914 u84 84),(R Z5483 u109 109)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R u57 Z3022 57),(R (R Z5046 u63 63) u127 127),(R (R Z5778 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,Z6102,Z293,Z293⟩,Z2151,Z3854,(R (R (R Z5191 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z703 u94 94),(R Z6731 u4 4),(R Z703 u94 94),(R Z703 u94 94)⟩,(R (R Z2448 u109 109) u127 127),(R Z4806 u76 76),(R (R (R Z5372 u63 63) u90 90) u127 127)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R Z7135 u28 28) u116 116),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,(R u126 Z2812 126),(R Z4937 u90 90),(R Z5542 u93 93)⟩,⟨Z1729,Z3107,(R (R Z5073 u84 84) u90 90),(R (R Z5810 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z6256 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,Z2198,Z4328,(R Z5225 u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z6802 u4 4),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2541 121),(R Z4862 u76 76),(R Z5406 u90 90)⟩,⟨⟨Z1372,(R (R Z7558 u40 40) u104 104),Z1372,Z1372⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),Z4963,(R Z5584 u93 93)⟩,⟨(R u100 Z1792 100),Z3427,(R Z5096 u84 84),(R (R Z5851 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5964 u4 4),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1922 u109 109) u117 117),Z3713,(R Z5146 u84 84)⟩,⟨⟨Z531,(R (R Z6476 u40 40) u104 104),Z531,Z531⟩,Z2255,(R (R Z4751 u76 76) u84 84),Z5292⟩,⟨⟨Z958,(R (R (R Z6896 u6 6) u40 40) u104 104),Z958,Z958⟩,Z2623,(R Z4891 u76 76),Z5464⟩,⟨⟨(R u62 (R u30 Z1507 30) 62),(R (R (R Z7825 u40 40) u104 104) u116 116),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u121 Z2959 121),Z5022,(R (R Z5751 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6028 u4 4),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z2021 71),Z3783,(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z6656 u40 40) u104 104),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,(R (R Z2320 u46 46) u61 61),(R Z4779 u76 76),(R (R Z5330 u90 90) u93 93)⟩,⟨⟨Z1103,(R (R Z7063 u40 40) u104 104),Z1103,Z1103⟩,Z2671,(R Z4918 u84 84),(R Z5490 u117 117)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R u121 Z3046 121),(R Z5051 u117 117),(R (R (R Z5785 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R Z297 u72 72),(R Z6132 u28 28),(R Z297 u72 72),(R Z297 u72 72)⟩,(R (R Z2162 u46 46) u58 58),Z3861,(R Z5199 u90 90)⟩,⟨⟨(R u71 Z746 71),(R (R Z6738 u4 4) u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u16 Z2461 16),(R (R (R Z4812 u63 63) u76 76) u127 127),(R Z5379 u90 90)⟩,⟨⟨Z1235,Z7167,Z1235,Z1235⟩,(R u126 Z2818 126),(R Z4947 u90 90),(R Z5554 u93 93)⟩,⟨Z1746,(R Z3121 u116 116),(R (R Z5079 u84 84) u90 90),(R (R (R Z5827 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨Z436,Z6292,Z436,Z436⟩,Z2220,(R Z4384 u93 93),(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z6813 u4 4) u40 40) u104 104),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2556 u117 117),(R Z4866 u76 76),(R (R (R Z5411 u63 63) u90 90) u127 127)⟩,⟨⟨Z1377,(R Z7596 u28 28),Z1377,Z1377⟩,(R u57 Z2940 57),(R (R Z4975 u93 93) u117 117),Z5614⟩,⟨(R u100 Z1799 100),Z3509,(R (R (R Z5101 u63 63) u84 84) u127 127),Z5855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5984 u4 4),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1949 u6 6) u46 46) u54 54),Z3722,(R Z5151 u84 84)⟩,⟨⟨(R Z540 u76 76),(R (R (R Z6514 u24 24) u40 40) u104 104),(R Z540 u76 76),(R Z540 u76 76)⟩,(R u100 Z2270 100),(R (R (R Z4760 u76 76) u84 84) u109 109),(R (R Z5306 u63 63) u127 127)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R (R Z6927 u6 6) u40 40) u104 104),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,Z2651,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z5470⟩,⟨(R u62 (R u30 Z1515 30) 62),(R u121 Z2963 121),(R (R Z5028 u63 63) u127 127),Z5759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6048 u6 6),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z2086 57),Z3805,(R (R (R Z5182 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z6692,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,(R u126 Z2391 126),(R (R Z4793 u76 76) u90 90),(R (R (R Z5336 u90 90) u93 93) u117 117)⟩,⟨⟨Z1115,Z7091,Z1115,Z1115⟩,Z2679,Z4922,(R (R Z5502 u63 63) u127 127)⟩,⟨(R u65 Z1692 65),(R u121 Z3059 121),(R (R Z5057 u84 84) u90 90),(R (R (R Z5795 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z6188,(R u71 Z327 71),(R u71 Z327 71)⟩,Z2180,Z3881,(R Z5205 u90 90)⟩,⟨⟨(R u16 Z770 16),(R Z6750 u4 4),(R u16 Z770 16),(R u16 Z770 16)⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z4837 u63 63) u76 76) u127 127),(R Z5385 u90 90)⟩,⟨⟨(R u121 Z1277 121),Z7223,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z4951 u63 63) u90 90) u127 127),(R (R (R Z5571 u63 63) u93 93) u127 127)⟩,⟨(R u100 Z1753 100),(R u126 Z3204 126),(R (R Z5083 u84 84) u90 90),(R (R (R Z5836 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨Z456,Z6404,Z456,Z456⟩,Z2236,(R (R (R Z4418 u63 63) u93 93) u127 127),(R (R Z5246 u63 63) u127 127)⟩,⟨⟨Z875,(R (R (R Z6829 u4 4) u24 24) u28 28),Z875,Z875⟩,(R (R Z2582 u54 54) u58 58),(R Z4871 u76 76),(R (R (R Z5416 u63 63) u90 90) u127 127)⟩,⟨⟨Z1391,Z7627,Z1391,Z1391⟩,(R u57 Z2947 57),(R (R Z4990 u63 63) u127 127),(R (R Z5637 u63 63) u127 127)⟩,⟨(R u100 Z1853 100),Z3564,(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R Z5861 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5996 u4 4),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1972 u104 104),Z3758,(R (R (R Z5156 u63 63) u84 84) u127 127)⟩,⟨⟨Z545,(R (R Z6562 u28 28) u116 116),Z545,Z545⟩,(R u100 Z2279 100),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R Z5316 u90 90)⟩,⟨⟨(R (R (R Z995 u4 4) u24 24) u28 28),(R (R (R Z6982 u6 6) u24 24) u28 28),(R (R (R Z995 u4 4) u24 24) u28 28),(R (R (R Z995 u4 4) u24 24) u28 28)⟩,(R Z2661 u116 116),(R (R Z4905 u84 84) u90 90),Z5475⟩,⟨(R u62 (R u30 Z1520 30) 62),(R u126 (R u121 Z2997 121) 126),Z5039,Z5771⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6068 u6 6),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u121 Z2117 121),Z3830,(R (R (R Z5186 u63 63) u84 84) u127 127)⟩,⟨⟨Z696,(R Z6712 u116 116),Z696,Z696⟩,Z2401,(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),(R (R Z5348 u90 90) u117 117)⟩,⟨⟨(R Z1126 u94 94),(R Z7105 u116 116),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2735,Z4931,(R (R Z5517 u93 93) u117 117)⟩,⟨(R u65 Z1701 65),(R (R Z3092 u58 58) u64 64),(R Z5064 u84 84),(R (R Z5801 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z6224,(R u1 Z398 1),(R u1 Z398 1)⟩,Z2187,(R Z4200 u93 93),Z5211⟩,⟨⟨(R u1 Z823 1),(R Z6760 u4 4),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u57 Z2509 57),(R Z4857 u76 76),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127)⟩,⟨⟨Z1358,(R Z7518 u24 24),Z1358,Z1358⟩,Z2878,(R Z4958 u109 109),(R Z5578 u93 93)⟩,⟨Z1757,Z3323,(R Z5091 u84 84),(R (R Z5842 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z6432 u40 40) u104 104),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z2242,(R (R Z4737 u76 76) u93 93),Z5268⟩,⟨⟨Z897,(R (R Z6844 u4 4) u28 28),Z897,Z897⟩,(R Z2607 u116 116),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R Z5426 u93 93)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),(R (R Z7757 u28 28) u116 116),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u121 Z2951 121),(R Z5013 u109 109),Z5714⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z3572,(R (R Z5112 u84 84) u93 93),(R (R Z5868 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16108 ok16108)
