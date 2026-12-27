import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s38652 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441021) (lf 7453340374375221149722) (lf 90117)) (node (lf 127005875298467) (lf 105563585773596) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 125351037190216) (lf 7449731143) (lf 7449731143)) (node (lf 130857723101360) (lf 828744803935240200) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 9740205143287027277830) (lf 11543085067) (lf 936849888971980842) (lf 9740205143287027277830)) (node (lf 16040468655) (lf 126455380754476) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 136347495776346) (lf 1777753) (lf 1777753)) (node (lf 69826975227967) (lf 8191246156226359771144) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1543675923) (lf 136348770959432) (lf 7969903271426765963326) (lf 1543675923)) (node (lf 172627486654490) (lf 15435907174) (lf 172627486654490) (lf 172627486654490)) (node (lf 69825364451407) (lf 1130534358286712852) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490077) (lf 882806691430170636) (lf 3490077) (lf 3490077))) (node (node (lf 1279072873654419468) (lf 15033171992) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 116561454579844) (lf 1026920777310191670) (lf 116561454579844) (lf 116561454579844)) (node (lf 15504007335) (lf 1130507971886301232) (lf 15504007335) (lf 15504007335)) (node (lf 3391829) (lf 828747003898052630) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138823) (lf 85771235328024) (lf 7969786163542802956324) (lf 1138823)) (node (lf 94569476931722) (lf 819740898920677404) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436416017) (lf 139646433312840) (lf 5436416017) (lf 5436416017)) (node (lf 2056371) (lf 828752500516749320) (lf 2056371) (lf 2056371))) (node (node (lf 24740957921293) (lf 15033171979) (lf 972878686393663536) (lf 24740957921293)) (node (lf 12953460911) (lf 116561118134336) (lf 12953460911) (lf 12953460911)) (node (lf 66526426865689) (lf 1130485978969063432) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 828743704692031500) (lf 3195139) (lf 3195139))) (node (node (lf 46731190542357) (lf 125351037157387) (lf 7674755370644922777670) (lf 46731190542357)) (node (lf 140200686117047) (lf 954857684640268332) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457348696) (lf 1130534358420930582) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178801) (lf 8781559983183671934988) (lf 3178801) (lf 3178801))) (node (node (lf 2080595991) (lf 1144014369366392856) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 954868679756546112) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030211084363) (lf 1130512370872401982) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490139) (lf 828755799991205910) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 6039994379) (lf 8781559996377811468324) (lf 1409392645)) (node (lf 103915460059301) (lf 1144000075715379228) (lf 103915460059301) (lf 103915460059301)) (node (lf 1744981) (lf 8486529211176512684116) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 7231889363602151653384) (lf 7986798679) (lf 7986798679))) (node (node (lf 385055) (lf 94563771711499) (lf 7969930285327948841008) (lf 385055)) (node (lf 1396180759832092694) (lf 16643981384) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 51133398212635) (lf 1130517864806744072) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260681) (lf 7969669056758351577100) (lf 3260681) (lf 3260681))) (node (node (lf 47830836387863) (lf 136348770959450) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115557171377) (lf 1008900880974168108) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040483) (lf 1130500274499485732) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 7305658332095684329492) (lf 3473723) (lf 3473723))) (node (node (lf 2617548835) (lf 139646433034264) (lf 2617548835) (lf 2617548835)) (node (lf 12101460473106039095364) (lf 1116998268757917760) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 892973) (lf 1130534361642156102) (lf 892973) (lf 892973)) (node (lf 3424615) (lf 999900282413105174) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1105927) (lf 954848891969896476) (lf 1071957877524906022) (lf 1105927)) (node (lf 8707709974640019669132) (lf 1116978477548650524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406036) (lf 126450951569494) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130745) (lf 999900281473581064) (lf 16712130745) (lf 16712130745))) (node (node (lf 3288473613) (lf 1035927978913873974) (lf 972886383511928902) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 17046683734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761941) (lf 1130512367516958732) (lf 761941) (lf 761941)) (node (lf 3277077) (lf 7969732107153134878732) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 774704900767711256) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 864791190053584950) (lf 14161584323) (lf 14161584323)) (node (lf 15369789637) (lf 1130514568285077542) (lf 15369789637) (lf 15369789637)) (node (lf 3227975) (lf 7453340371076686266388) (lf 3227975) (lf 3227975))) (node (node (lf 6778363941) (lf 123151745499160) (lf 6778363941) (lf 6778363941)) (node (lf 5033730061) (lf 116554004594760) (lf 5033730061) (lf 5033730061)) (node (lf 16040911023) (lf 7231754255613330292744) (lf 16040911023) (lf 16040911023)) (node (lf 3473779) (lf 6493992588950267789338) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 7674755346455666966554) (lf 155659)) (node (lf 1035927981061849222) (lf 10469720092) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966989007) (lf 139646433181768) (lf 14966989007) (lf 14966989007)) (node (lf 203417570787410) (lf 7674521149379438624776) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 9664798854) (lf 12214951990) (lf 7305793452179133595690) (lf 9664798854)) (node (lf 12819226791) (lf 105565330604086) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603545) (lf 9371972933313251541088) (lf 48934106603545) (lf 48934106603545)) (node (lf 1720444884563509310) (lf 8191264170624869285896) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10134659219) (lf 116554273030155) (lf 8781623061066245931070) (lf 10134659219)) (node (lf 12684992669) (lf 17046683754) (lf 12684992669) (lf 12684992669)) (node (lf 105785658228184424395685918) (lf 1130500273559961622) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211559) (lf 972878683977744396) (lf 3211559) (lf 3211559))) (node (node (lf 14832345243) (lf 16643981336) (lf 14832345243) (lf 14832345243)) (node (lf 1630279) (lf 1026920777310224438) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1130517867491098672) (lf 16577781959) (lf 16577781959)) (node (lf 3539285) (lf 6272631657866327261206) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204363) (lf 94560952975371) (lf 936849888569327652) (lf 1204363)) (node (lf 26941055131661) (lf 7822284264148849655836) (lf 26941055131661) (lf 26941055131661)) (node (lf 123159329751184) (lf 1035944469373567060) (lf 123159329751184) (lf 123159329751184)) (node (lf 9224480056518695862450) (lf 7969732104954111623176) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 95118293049477) (lf 15435874315) (lf 7969849220534656024624) (lf 95118293049477)) (node (lf 12953460881) (lf 125357211287616) (lf 12953460881) (lf 12953460881)) (node (lf 66526426767385) (lf 1130494775062216712) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260675) (lf 7453151215494289850380) (lf 3260675) (lf 3260675))) (node (node (lf 83418980732527781374738436) (lf 9329000534) (lf 8781587036667273412678) (lf 83418980732527781374738436)) (node (lf 139650863194294) (lf 1026915279751938092) (lf 139650863194294) (lf 139650863194294)) (node (lf 123710025212121) (lf 1130500273828397082) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375413) (lf 6272568606372032331796) (lf 3375413) (lf 3375413))) (node (node (lf 6375596055) (lf 1008911876090232856) (lf 6375596055) (lf 6375596055)) (node (lf 126457663250566) (lf 1026926274868215872) (lf 126457663250566) (lf 126457663250566)) (node (lf 61030076801067) (lf 1130525565012131902) (lf 61030076801067) (lf 61030076801067)) (node (lf 3342687) (lf 8191120063133374562326) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630683653) (lf 125351036649483) (lf 8781623046772594769956) (lf 4630683653)) (node (lf 130303739125901) (lf 8486457122796149047324) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544200349672429731860) (lf 1117009263874359380) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712130791) (lf 828759097586614280) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187979) (lf 1008900883859898412) (lf 936853188446388286) (lf 1187979)) (node (lf 105015777091751) (lf 123159530176596) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955625000986) (lf 1130525561388253192) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195149) (lf 828747003226963980) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279781031942) (lf 139647305891930) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 869299194305118384) (lf 8412724198492798189612) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789635) (lf 1130514568150859812) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 828759098391920660) (lf 3277119) (lf 3277119))) (node (node (lf 11208532131) (lf 1026937269984591896) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 105560230543424) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 1130525565817438282) (lf 1957999) (lf 1957999)) (node (lf 3441003) (lf 7305793441184017317910) (lf 3441003) (lf 3441003)))) (node (node (node (lf 581639) (lf 85767678558219) (lf 7674737338654227218470) (lf 581639)) (node (lf 3288719399) (lf 1026906484061798428) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 139646433312854) (lf 52232775721031) (lf 52232775721031)) (node (lf 893021) (lf 7674701293364533772296) (lf 893021) (lf 893021))) (node (node (lf 5436219409) (lf 105558888153099) (lf 972888582535184458) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 868442) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304989) (lf 1130534357749841932) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 7969741114352389636108) (lf 3277079) (lf 3277079))) (node (node (lf 2080595987) (lf 1026906483658555416) (lf 2080595987) (lf 2080595987)) (node (lf 15235342531) (lf 100061330079798) (lf 15235342531) (lf 15235342531)) (node (lf 15369543845) (lf 1130534359494672422) (lf 15369543845) (lf 15369543845)) (node (lf 3408201) (lf 7969876226739257507860) (lf 3408201) (lf 3408201))) (node (node (lf 94569074278532) (lf 139646433181720) (lf 94569074278532) (lf 94569074278532)) (node (lf 12249052440094292082700) (lf 1035944469373550664) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 140203773452463) (lf 7969624018563054534664) (lf 140203773452463) (lf 140203773452463)) (node (lf 3375481) (lf 828755800259641370) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 3506559) (lf 828753601907441700) (lf 548883)) (node (lf 58827026571307) (lf 10469851164) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040714443) (lf 1035953265466703944) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 828747002958528520) (lf 2007251) (lf 2007251))) (node (node (lf 221195) (lf 14227767307) (lf 7674755355251759988778) (lf 221195)) (node (lf 1450033) (lf 12214550582) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 1117018059967381604) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204310257855) (lf 8191327221019652587528) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403111059) (lf 116557561544788) (lf 8191246189211708604484) (lf 10403111059)) (node (lf 8523358271) (lf 819749697295401004) (lf 8523358271) (lf 8523358271)) (node (lf 17047486687) (lf 1103490770423824406) (lf 17047486687) (lf 17047486687)) (node (lf 3326247) (lf 7305793435686459179020) (lf 3326247) (lf 3326247))) (node (node (lf 10537312397) (lf 94563771711512) (lf 10537312397) (lf 10537312397)) (node (lf 56630151028807) (lf 8486511180285328752694) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726941383) (lf 138001998348358) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490135) (lf 7453223278585886048278) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 9328721944) (lf 7453340379872779288612) (lf 1597587)) (node (lf 59926672416805) (lf 9371810766343270563868) (lf 59926672416805) (lf 59926672416805)) (node (lf 5704933443) (lf 1008922871206723668) (lf 5704933443) (lf 5704933443)) (node (lf 2023543) (lf 828753600028393480) (lf 2023543) (lf 2023543))) (node (node (lf 774704907479523466) (lf 16644104312) (lf 7453376415266868084784) (lf 774704907479523466)) (node (lf 100067571941522) (lf 139650862661696) (lf 100067571941522) (lf 100067571941522)) (node (lf 136904298930389) (lf 138001058430984) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 8781316788803793485836) (lf 3350935) (lf 3350935))) (node (node (lf 954848892909928580) (lf 139647305891926) (lf 8191327260602071187536) (lf 954848892909928580)) (node (lf 1581121) (lf 1144008871808401452) (lf 1581121) (lf 1581121)) (node (lf 15101321433) (lf 1130512368456482842) (lf 15101321433) (lf 15101321433)) (node (lf 3506485) (lf 7674521155976508391444) (lf 3506485) (lf 3506485))) (node (node (lf 15101075613) (lf 116553870278680) (lf 15101075613) (lf 15101075613)) (node (lf 40136939708425) (lf 954868679890862144) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164705535279146) (lf 1130525565414785092) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3514795) (lf 7674638250666331865110) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 139647305891864) (lf 7453277330577507614758) (lf 13221568645)) (node (lf 103915728511117) (lf 85767947468828) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510599237843) (lf 7114276950) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577781943) (lf 7674638242969750470664) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433739) (lf 1144008871808172043) (lf 891820490707484740) (lf 1433739)) (node (lf 135802102669479) (lf 136353669906516) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1130485979237498892) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 8191048000041778364428) (lf 3211535) (lf 3211535))) (node (node (lf 12215050374) (lf 1144037459110920203) (lf 12215050374) (lf 12215050374)) (node (lf 5570601027) (lf 1026915280154820652) (lf 5570601027) (lf 5570601027)) (node (lf 1035953273856082082) (lf 1130496976098770982) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408193) (lf 855785094202769428) (lf 3408193) (lf 3408193))) (node (node (lf 15235080355) (lf 1144030862041055256) (lf 15235080355) (lf 15235080355)) (node (lf 13826089098) (lf 9150593972437638709312) (lf 13826089098) (lf 13826089098)) (node (lf 69826438324303) (lf 1130534362313244752) (lf 69826438324303) (lf 69826438324303)) (node (lf 3244399) (lf 7453376400973216923670) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1630343) (lf 1008892084880637963) (lf 8781559997477323096102) (lf 1630343)) (node (lf 4228243499) (lf 100067101294636) (lf 4228243499) (lf 4228243499)) (node (lf 52232641470487) (lf 1117015860944044122) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056381) (lf 7453367386077380771848) (lf 2056381) (lf 2056381))) (node (node (lf 14026940557) (lf 9060433992) (lf 999913478834339920) (lf 14026940557)) (node (lf 136352328261814) (lf 126458870415456) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034775) (lf 1130500273425743892) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490073) (lf 7453250294686092181516) (lf 3490073) (lf 3490073))) (node (node (lf 10470252682) (lf 1144000075715018776) (lf 10470252682) (lf 10470252682)) (node (lf 5704818755) (lf 1035927976699035702) (lf 5704818755) (lf 5704818755)) (node (lf 56631493189671) (lf 1130511270018580522) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195211) (lf 8191246162823429537812) (lf 3195211) (lf 3195211))) (node (node (lf 1026915284114751620) (lf 1035953265466703896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465227) (lf 6040502344) (lf 5436465227) (lf 5436465227)) (node (lf 16040960177) (lf 7231790284410349322248) (lf 16040960177) (lf 16040960177)) (node (lf 3473785) (lf 7453277323980437848090) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 100064618266635) (lf 7453250307880231714852) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 7822194192156302082076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 126450951569480) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 7674539163777948139528) (lf 2023635) (lf 2023635))) (node (node (lf 1269899) (lf 1106010) (lf 882806693846089776) (lf 1269899)) (node (lf 1369129474381430800) (lf 12214681654) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 66526963769429) (lf 1130480481410842632) (lf 66526963769429) (lf 66526963769429)) (node (lf 1148555360443547838) (lf 6051198665889813790732) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14161240211) (lf 9328869462) (lf 7969930296323065118788) (lf 14161240211)) (node (lf 4228309023) (lf 8412580083304722071596) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 1130517865746268182) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 7969885229540465754124) (lf 3309867) (lf 3309867))) (node (node (lf 14832345229) (lf 1116987273641295896) (lf 14832345229) (lf 14832345229)) (node (lf 56630687948871) (lf 9150620988537844842550) (lf 56630687948871) (lf 56630687948871)) (node (lf 16711999717) (lf 138002669437008) (lf 16711999717) (lf 16711999717)) (node (lf 3359067) (lf 7305658333195195957270) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 9060401176) (lf 7969885242734605287460) (lf 872488965)) (node (lf 97318390292645) (lf 1008892084880998428) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586627) (lf 8412724220483030745172) (lf 6107586627) (lf 6107586627)) (node (lf 8121147447) (lf 7674593206973476683784) (lf 8121147447) (lf 8121147447))) (node (node (lf 385041) (lf 17046790270) (lf 7674755358550294872112) (lf 385041)) (node (lf 20669825044) (lf 15033172040) (lf 20669825044) (lf 20669825044)) (node (lf 16644776148) (lf 1103490769484300296) (lf 16644776148) (lf 16644776148)) (node (lf 3383707) (lf 828744804203675660) (lf 3383707) (lf 3383707))) (node (node (lf 116558702747780) (lf 125353654517850) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953575613) (lf 94564040491052) (lf 12953575613) (lf 12953575613)) (node (lf 15101305041) (lf 1130525562596212762) (lf 15101305041) (lf 15101305041)) (node (lf 3522871) (lf 828752501322055700) (lf 3522871) (lf 3522871))) (node (node (lf 15033958556) (lf 125351037042712) (lf 15033958556) (lf 15033958556)) (node (lf 48933703852101) (lf 9150539929242110165056) (lf 48933703852101) (lf 48933703852101)) (node (lf 893035) (lf 1130517868967493702) (lf 893035) (lf 893035)) (node (lf 3457381) (lf 891813891356016662) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074183301) (lf 774704907143184412) (lf 909828290939273254) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 1008892084881145884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510599237781) (lf 1117015860944044118) (lf 121510599237781) (lf 121510599237781)) (node (lf 25233924214) (lf 891813890416492552) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695919) (lf 100064618528822) (lf 999906881764573252) (lf 1695919)) (node (lf 100617327796375) (lf 15301640278) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869853) (lf 1130496974353940492) (lf 6241869853) (lf 6241869853)) (node (lf 3326223) (lf 828752500785184780) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346057) (lf 1144040757645852683) (lf 48929945346057) (lf 48929945346057)) (node (lf 6644392003) (lf 1116987273641803820) (lf 6644392003) (lf 6644392003)) (node (lf 1603340847750594596) (lf 1130507971215212582) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3547567) (lf 936849887495585812) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 126450683002904) (lf 1351717) (lf 1351717)) (node (lf 6241787979) (lf 1035933474525855808) (lf 6241787979) (lf 6241787979)) (node (lf 13503584176538181550126) (lf 6051162634893771505672) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3482023) (lf 7969903249436533407766) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9739988966106397196292) (lf 1144000075715018763) (lf 7969786166841337839658) (lf 9739988966106397196292)) (node (lf 7449600047) (lf 11543429164) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151174) (lf 1117018059967332442) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1810621) (lf 8781532959386884407304) (lf 1810621) (lf 1810621))) (node (node (lf 1450129) (lf 126452897726536) (lf 7453376422963449479230) (lf 1450129)) (node (lf 16644571321) (lf 126459138850916) (lf 16644571321) (lf 16644571321)) (node (lf 53332690001951) (lf 1103492969312894996) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293467) (lf 828759097855049740) (lf 3293467) (lf 3293467))) (node (node (lf 15944730714125) (lf 589848) (lf 15944730714125) (lf 15944730714125)) (node (lf 6778691653) (lf 8265096208204882935862) (lf 6778691653) (lf 6778691653)) (node (lf 13208400242012121219142) (lf 1130522265135022122) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178833) (lf 8191264177221939052564) (lf 3178833) (lf 3178833))) (node (node (lf 10847144907794593103878) (lf 1144040757645852696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302214727) (lf 7114244168) (lf 5302214727) (lf 5302214727)) (node (lf 1941713) (lf 7969660047360073564168) (lf 1941713) (lf 1941713)) (node (lf 3219847) (lf 909828290133966874) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 7305793443383040573466) (lf 155653)) (node (lf 127005875364007) (lf 10469572636) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449862223) (lf 126450683035720) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 7231799291609604079624) (lf 974947) (lf 974947))) (node (node (lf 79174032212100) (lf 11543863340) (lf 972878685991010346) (lf 79174032212100)) (node (lf 11745452199) (lf 11543593004) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 139646433312858) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826438225983) (lf 8781541966586139164680) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812111379) (lf 139647037456456) (lf 8191264200311683235902) (lf 1812111379)) (node (lf 21072527386) (lf 136354877866086) (lf 21072527386) (lf 21072527386)) (node (lf 69825364451359) (lf 1130488178931875862) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522845) (lf 891813890684928012) (lf 3522845) (lf 3522845))) (node (node (lf 10537361557) (lf 15301640216) (lf 10537361557) (lf 10537361557)) (node (lf 125357547602052) (lf 1116992771199778870) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577847527) (lf 1130512369932877872) (lf 16577847527) (lf 16577847527)) (node (lf 3424597) (lf 7305604289999667413014) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204359) (lf 1105944) (lf 882806693040783396) (lf 1204359)) (node (lf 95668988559498) (lf 7822239228152575868956) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396644407632502259728) (lf 1144050653250650184) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 7305649318299359805448) (lf 1859795) (lf 1859795))) (node (node (lf 3020136461) (lf 15033524320) (lf 999900284157935664) (lf 3020136461)) (node (lf 106114751766673) (lf 12885606464) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769417) (lf 1130488177992351752) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 7010429357724455305228) (lf 3219847) (lf 3219847))) (node (node (lf 1677893637) (lf 125353654517846) (lf 7969903275824812474438) (lf 1677893637)) (node (lf 140200686117039) (lf 94563771940908) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401457348688) (lf 1130493676758532122) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211569) (lf 7969930265536739541004) (lf 3211569) (lf 3211569))) (node (node (lf 4228112411) (lf 105557948629016) (lf 4228112411) (lf 4228112411)) (node (lf 113263053914246) (lf 105558888218688) (lf 113263053914246) (lf 113263053914246)) (node (lf 61030211084331) (lf 1103492972131467326) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539291) (lf 7305676347593705472022) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483134469) (lf 9328869400) (lf 7969930278730879074340) (lf 2483134469)) (node (lf 95119232770189) (lf 954848888681562140) (lf 95119232770189) (lf 95119232770189)) (node (lf 51133264076821) (lf 9150611997831264501844) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986798647) (lf 7305676339897124077576) (lf 7986798647) (lf 7986798647))) (node (node (lf 647199) (lf 94567328825388) (lf 882809992917844030) (lf 647199)) (node (lf 1396180759362191382) (lf 17046683720) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 52232909840411) (lf 1103500665089097736) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 6051225687487578062860) (lf 3293449) (lf 3293449))) (node (node (lf 47832447000599) (lf 139646433181703) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559225) (lf 1026915279752085548) (lf 12953559225) (lf 12953559225)) (node (lf 7181475939) (lf 138001058660388) (lf 7181475939) (lf 7181475939)) (node (lf 3506491) (lf 7453232284685629177876) (lf 3506491) (lf 3506491))) (node (node (lf 2885984291) (lf 116554004594712) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 1144019866924793920) (lf 1663051) (lf 1663051)) (node (lf 1941733) (lf 1103496271471706186) (lf 1941733) (lf 1941733)) (node (lf 3457383) (lf 7305766419586253045782) (lf 3457383) (lf 3457383)))) (node (node (node (lf 73735) (lf 954848888546885643) (lf 7453340380972290916390) (lf 73735)) (node (lf 8707709976289488437388) (lf 1144000075715526684) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9002984002601856041108) (lf 1117019159478976598) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16711884985) (lf 1071957875511640072) (lf 16711884985) (lf 16711884985))) (node (node (lf 5435957261) (lf 100064887128118) (lf 999907981276201030) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 15033172058) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 1130514566540247052) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 8781388846397831544844) (lf 3162391) (lf 3162391))) (node (node (lf 2080612379) (lf 85766739034136) (lf 2080612379) (lf 2080612379)) (node (lf 15235326147) (lf 8412580088802280210486) (lf 15235326147) (lf 15235326147)) (node (lf 15369789605) (lf 1130517866820010022) (lf 15369789605) (lf 15369789605)) (node (lf 3260743) (lf 7305793440084505690132) (lf 3260743) (lf 3260743))) (node (node (lf 10773348923200854310916) (lf 125351037190168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436383245) (lf 116554273030216) (lf 5436383245) (lf 5436383245)) (node (lf 17114718415) (lf 7305541231908302716936) (lf 17114718415) (lf 17114718415)) (node (lf 3506547) (lf 7453223280784909303834) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 7969903251635556663322) (lf 286731)) (node (lf 1035927981531652230) (lf 123155772080156) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040730831) (lf 1026943867054456904) (lf 16040730831) (lf 16040730831)) (node (lf 2023669) (lf 7969669054559328321544) (lf 2023669) (lf 2023669))) (node (node (lf 9664798852) (lf 12885426183) (lf 7453367404769078444074) (lf 9664798852)) (node (lf 16040452263) (lf 12214403126) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 9150621011627589025888) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884026638398) (lf 7969930263337716285448) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10403094675) (lf 116557561413716) (lf 7453376426261984362564) (lf 10403094675)) (node (lf 105565801250972) (lf 139654620758136) (lf 105565801250972) (lf 105565801250972)) (node (lf 105785658223678075989245982) (lf 138001058545686) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227943) (lf 999900281742016524) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 17046683672) (lf 86322065875085) (lf 86322065875085)) (node (lf 43435608825923) (lf 1035927976699183158) (lf 43435608825923) (lf 43435608825923)) (node (lf 16577781927) (lf 1130525564072607792) (lf 16577781927) (lf 16577781927)) (node (lf 3359063) (lf 6493992586751244533782) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 94567328481304) (lf 972878685588357156) (lf 1335435)) (node (lf 24741897609229) (lf 864776896402423836) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 116555346788436) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 8191093033839028895752) (lf 2040053) (lf 2040053))) (node (node (lf 6346382602072256233604) (lf 15436177510) (lf 7305793455477668479024) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 126456722931776) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103971162662587912732344344) (lf 1130496974085505032) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3293443) (lf 7674512144379207122956) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670547) (lf 136348502523990) (lf 8191327255104513048646) (lf 117108525670547)) (node (lf 139650863194286) (lf 1035922479140896812) (lf 139650863194286) (lf 139650863194286)) (node (lf 123710025212113) (lf 138001058578458) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391797) (lf 828744804740546580) (lf 3391797) (lf 3391797))) (node (node (lf 6375858207) (lf 1026926274868150296) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177349128326) (lf 105560230395968) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 1130534361105285182) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408225) (lf 828759098526138390) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 126452897726488) (lf 828755801064947750) (lf 9463472261)) (node (lf 103915728511141) (lf 954848890023739420) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544182333624451366932) (lf 1144030862041235540) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130743) (lf 7231916385199915925512) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187975) (lf 1035922481624170540) (lf 972881985465417790) (lf 1187975)) (node (lf 105015777091735) (lf 125358553464916) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955624935450) (lf 1130534357481406472) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3244301) (lf 7010456379322219577356) (lf 3244301) (lf 3244301))) (node (node (lf 100065692762246) (lf 1026943867054456843) (lf 100065692762246) (lf 100065692762246)) (node (lf 1597507) (lf 1008900881645305900) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 1130517866685792292) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 7305703368091958116372) (lf 3309887) (lf 3309887))) (node (node (lf 11476967587) (lf 1035944469373550616) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 1116998268757950528) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324327) (lf 1130534361910591562) (lf 69826438324327) (lf 69826438324327)) (node (lf 3457387) (lf 7453367393773962166294) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122439) (lf 85771235803164) (lf 7969885243834116915238) (lf 1122439)) (node (lf 4228259887) (lf 9150611967044938924060) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 1144050653250650198) (lf 52232775720983) (lf 52232775720983)) (node (lf 25502253148) (lf 7969849198544423469064) (lf 25502253148) (lf 25502253148))) (node (node (lf 9731940489) (lf 1008911876090232843) (lf 999910180299456586) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 16643981402) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 1130485979774369812) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 828755799320117260) (lf 3293463) (lf 3293463))) (node (node (lf 6107160603) (lf 1035913683047514136) (lf 6107160603) (lf 6107160603)) (node (lf 14161633475) (lf 100061598515254) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 1130500274902138922) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424585) (lf 7453376399873705295892) (lf 3424585) (lf 3424585))) (node (node (lf 125355869642914) (lf 1035951066443415576) (lf 125355869642914) (lf 125355869642914)) (node (lf 12249124504285399777292) (lf 116555346772040) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1144045712428351662) (lf 5534689829625983565832) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3408249) (lf 7305676349792728727578) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 3539327) (lf 7453232293481722200100) (lf 548899)) (node (lf 7181017131) (lf 136349911810076) (lf 7181017131) (lf 7181017131)) (node (lf 14966972615) (lf 125351439925320) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 7231817306008113594376) (lf 2007219) (lf 2007219))) (node (node (lf 352267) (lf 14228217940) (lf 7969903260431649685546) (lf 352267)) (node (lf 11215908654132681342992) (lf 123157516910646) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106505241) (lf 1144039658134257764) (lf 48934106505241) (lf 48934106505241)) (node (lf 140203773386943) (lf 8781623031379431981064) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013723795) (lf 1144030862041055243) (lf 8781541999571487998020) (lf 12013723795)) (node (lf 69823350956087) (lf 9371765739143089799212) (lf 69823350956087) (lf 69823350956087)) (node (lf 139653010940110) (lf 1130512368188047382) (lf 139653010940110) (lf 139653010940110)) (node (lf 3162411) (lf 7969876222341210996748) (lf 3162411) (lf 3162411))) (node (node (lf 12684861589) (lf 1026915279751708696) (lf 12684861589) (lf 12684861589)) (node (lf 56630687899719) (lf 9371954895824997842998) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 134703731900490) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539287) (lf 7674584207470803320854) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1597603) (lf 116557292929048) (lf 7453367401470543560740) (lf 1597603)) (node (lf 59926672416781) (lf 954848888547246108) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107619411) (lf 116555346821204) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 7231871349203642138632) (lf 8523817079) (lf 8523817079))) (node (node (lf 774704907278172292) (lf 16643981323) (lf 7674737344151785357360) (lf 774704907278172292)) (node (lf 2523172) (lf 14227767368) (lf 2523172) (lf 2523172)) (node (lf 136354476007636) (lf 1130507969201946632) (lf 136354476007636) (lf 136354476007636)) (node (lf 3449251) (lf 6051207673089068548108) (lf 3449251) (lf 3449251))) (node (node (lf 116558702747794) (lf 123151745499147) (lf 116558702747794) (lf 116558702747794)) (node (lf 175926223028272) (lf 954857684774584364) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321425) (lf 1103492969715548186) (lf 15101321425) (lf 15101321425)) (node (lf 3522869) (lf 7969669061156398088212) (lf 3522869) (lf 3522869))) (node (node (lf 15101075601) (lf 5771952152) (lf 15101075601) (lf 15101075601)) (node (lf 48933703852103) (lf 8265096213702441074752) (lf 48933703852103) (lf 48933703852103)) (node (lf 13355929156955920744490) (lf 1130534361507938372) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3375461) (lf 7969786155846221561878) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000375941) (lf 10469212167) (lf 855785095410728998) (lf 10000375941)) (node (lf 130304007577741) (lf 1035913683047989276) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530437) (lf 136347495645270) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144050661371723958) (lf 7969786148149640167432) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1695883) (lf 1144008872681259052) (lf 909834889216999492) (lf 1695883)) (node (lf 135802102669463) (lf 139652204838996) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321755) (lf 1130488178260787212) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 8781343810401557757964) (lf 3244303) (lf 3244303))) (node (node (lf 100065692762246) (lf 1144037459983581280) (lf 100065692762246) (lf 100065692762246)) (node (lf 6644342851) (lf 9150611975841031946284) (lf 6644342851) (lf 6644342851)) (node (lf 1876069) (lf 1130500274633703462) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 882806691967041556) (lf 3440961) (lf 3440961))) (node (node (lf 12013887651) (lf 6040502296) (lf 12013887651) (lf 12013887651)) (node (lf 13624688778) (lf 8486529200181396406336) (lf 13624688778) (lf 13624688778)) (node (lf 69826438291535) (lf 1130534362850115672) (lf 69826438291535) (lf 69826438291535)) (node (lf 3285391) (lf 7674737329858134196246) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 85771235967004) (lf 7969930279830390702118) (lf 1122313)) (node (lf 7449468971) (lf 105564659515436) (lf 7449468971) (lf 7449468971)) (node (lf 65427317907527) (lf 1144037459110920282) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007277) (lf 7674728314962298044424) (lf 2007277) (lf 2007277))) (node (node (lf 1187977) (lf 6040387595) (lf 999917876880851032) (lf 1187977)) (node (lf 136352328261814) (lf 15033253984) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034767) (lf 138001058529300) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 7969759128750899150860) (lf 3162395) (lf 3162395))) (node (node (lf 85772310036618) (lf 11543085080) (lf 85772310036618) (lf 85772310036618)) (node (lf 5704851525) (lf 100062672257078) (lf 5704851525) (lf 5704851525)) (node (lf 65428391780391) (lf 1130512369530224682) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342667) (lf 8781541973183208931348) (lf 3342667) (lf 3342667))) (node (node (lf 125355869642884) (lf 125351439925272) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465223) (lf 123151745466440) (lf 5436465223) (lf 5436465223)) (node (lf 1958097) (lf 7305577260705321746440) (lf 1958097) (lf 1958097)) (node (lf 3506553) (lf 7969786158045244817434) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 9060401163) (lf 7969759141945038684196) (lf 1204357)) (node (lf 783720904639398026) (lf 774704903854850076) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 1117019159478976584) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 7969687068957837836296) (lf 2023603) (lf 2023603))) (node (node (lf 1400971) (lf 737291) (lf 891813893100847152) (lf 1400971)) (node (lf 1369129474381414416) (lf 136351656640566) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 53332287332377) (lf 1103463281693196296) (lf 53332287332377) (lf 53332287332377)) (node (lf 1148555359906676926) (lf 6124985642184786214924) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1220629) (lf 123154362794070) (lf 8191291225207982391364) (lf 1220629)) (node (lf 8523341879) (lf 8486367059599694495788) (lf 8523341879) (lf 8523341879)) (node (lf 53332690051153) (lf 1103500666028621846) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326251) (lf 7674755338759085572108) (lf 3326251) (lf 3326251))) (node (node (lf 103914386137229) (lf 864791188308672536) (lf 103914386137229) (lf 103914386137229)) (node (lf 98530627489893313900199942) (lf 9371981917422762115126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040039) (lf 138003608961118) (lf 2040039) (lf 2040039)) (node (lf 3391835) (lf 7453232285785140805654) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 5771558923) (lf 8191246171619522560036) (lf 1409359877)) (node (lf 103915728511147) (lf 1026906483658915868) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295916739) (lf 1008922871877861460) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 7969741112153366380552) (lf 8523800679) (lf 8523800679))) (node (node (lf 253963) (lf 819749699509993516) (lf 7969903263730184568880) (lf 253963)) (node (lf 1499191) (lf 15301640264) (lf 1499191) (lf 1499191)) (node (lf 16644833497) (lf 1130512367248523272) (lf 16644833497) (lf 16644833497)) (node (lf 3178761) (lf 7305586270103599759372) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 126452897726554) (lf 1237015) (lf 1237015)) (node (lf 106115691389105) (lf 94565114232876) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101272273) (lf 1130534358689366042) (lf 15101272273) (lf 15101272273)) (node (lf 3359035) (lf 7305649324896429572116) (lf 3359035) (lf 3359035))) (node (node (lf 123158188490896) (lf 126450682888216) (lf 123158188490896) (lf 123158188490896)) (node (lf 44535120437257) (lf 105559156768832) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 1103500669249847366) (lf 7315742765) (lf 7315742765)) (node (lf 3506533) (lf 909828289865531414) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221666949) (lf 819740903416971292) (lf 936849888703545382) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 1026906483659063324) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311307415701) (lf 1035953265466703958) (lf 119311307415701) (lf 119311307415701)) (node (lf 206716307161176) (lf 909828288926007304) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 927837190414745734) (lf 100064886964278) (lf 1071964475802632260) (lf 927837190414745734)) (node (lf 105015642742935) (lf 15435874390) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321749) (lf 1130500272888872972) (lf 6510321749) (lf 6510321749)) (node (lf 3178773) (lf 7305649320498383061004) (lf 3178773) (lf 3178773))) (node (node (lf 48929945329673) (lf 136347495776267) (lf 48929945329673) (lf 48929945329673)) (node (lf 97322144410151951708749891) (lf 1144008871808679980) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1603336999258325028) (lf 1130511269750145062) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457347) (lf 972878684514615316) (lf 3457347) (lf 3457347))) (node (node (lf 3020202019) (lf 7114244120) (lf 3020202019) (lf 3020202019)) (node (lf 7315529803) (lf 9150620994035402981440) (lf 7315529803) (lf 7315529803)) (node (lf 110621361574202983892762670) (lf 6272523563778688778248) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3359091) (lf 7969930271034297679894) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79791760533807327459983364) (lf 1144000076588236828) (lf 855785095679164458) (lf 79791760533807327459983364)) (node (lf 11879702699) (lf 11543461932) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151126) (lf 126450951569498) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1126034063100707004) (lf 7453376393276635529224) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1712273) (lf 9060565064) (lf 7674737351848366751806) (lf 1712273)) (node (lf 4228210715) (lf 15301689444) (lf 4228210715) (lf 4228210715)) (node (lf 69825498701855) (lf 1130514567077117972) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326235) (lf 7453277316283856453644) (lf 3326235) (lf 3326235))) (node (node (lf 1279072873654468628) (lf 14227767320) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 125908377182403) (lf 8486457137089800208438) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238163494748198) (lf 1130525563669954602) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3244369) (lf 7969930269934786052116) (lf 3244369) (lf 3244369))) (node (node (lf 10847144912193109417990) (lf 139646433312792) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6375989323) (lf 136347495612488) (lf 6375989323) (lf 6375989323)) (node (lf 1941681) (lf 8191020976244990836744) (lf 1941681) (lf 1941681)) (node (lf 3375485) (lf 936849887898239002) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 7674737332057157451802) (lf 286725)) (node (lf 819750800901554310) (lf 116558702215196) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027448523) (lf 7114276936) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 7305586267904576503816) (lf 974931) (lf 974931))) (node (node (lf 79174032212100) (lf 12214919222) (lf 999900283755282474) (lf 79174032212100)) (node (lf 12819226795) (lf 136350985551916) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603593) (lf 1144050653250650202) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884563640414) (lf 7674755336560062316552) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5570207763) (lf 116557292945492) (lf 7969930293024530235454) (lf 5570207763)) (node (lf 12953559213) (lf 139653412798566) (lf 12953559213) (lf 12953559213)) (node (lf 105784551419033653416149022) (lf 1130494776001740822) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195173) (lf 909828289194442764) (lf 3195173) (lf 3195173))) (node (node (lf 10537361549) (lf 15435874328) (lf 10537361549) (lf 10537361549)) (node (lf 1026937276495052932) (lf 1144014369366655030) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 1103492971191943216) (lf 16040911047) (lf 16040911047)) (node (lf 3473749) (lf 7453178242589612261398) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335431) (lf 1138712) (lf 891813892295540772) (lf 1335431)) (node (lf 1417261) (lf 8486322014807327686684) (lf 1417261) (lf 1417261)) (node (lf 15101206735) (lf 116554273046612) (lf 15101206735) (lf 15101206735)) (node (lf 1859763) (lf 7453223270889304653832) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 15301640203) (lf 1071957878195994672) (lf 80999653353768227677749252)) (node (lf 12953460909) (lf 12885639232) (lf 12953460909) (lf 12953460909)) (node (lf 53332287234073) (lf 1130493675550572552) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 7231790286609372577804) (lf 3227907) (lf 3227907))) (node (node (lf 5704458261) (lf 126452897726550) (lf 7969930297422576746566) (lf 5704458261)) (node (lf 140200551833775) (lf 94564040376364) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401457315920) (lf 1130494776270176282) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244337) (lf 8781623033578455236620) (lf 3244337) (lf 3244337))) (node (node (lf 6375596059) (lf 105558888153112) (lf 6375596059) (lf 6375596059)) (node (lf 1035941177349128326) (lf 105559156654144) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 59930564976683) (lf 1130514569895690302) (lf 59930564976683) (lf 59930564976683)) (node (lf 3277151) (lf 7453250300183650320406) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630618117) (lf 123154362794008) (lf 8191291207615796346916) (lf 4630618117)) (node (lf 130303739125925) (lf 954848888949997596) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933972254741) (lf 9371972926716181774420) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 7453250292487068925960) (lf 7986667575) (lf 7986667575))) (node (node (lf 647215) (lf 94564040146955) (lf 891817192172601406) (lf 647215)) (node (lf 105015777091763) (lf 14227783764) (lf 105015777091763) (lf 105015777091763)) (node (lf 50033349713947) (lf 1130522262853320712) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 6272586616372495335436) (lf 3326217) (lf 3326217))) (node (node (lf 84022336846697872777953286) (lf 139647037456474) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559217) (lf 1035922479141044268) (lf 12953559217) (lf 12953559217)) (node (lf 7181492323) (lf 1130507971080994852) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 7453250299084138692628) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 116554273030168) (lf 2886000675) (lf 2886000675)) (node (lf 6107521091) (lf 1026926274868363328) (lf 6107521091) (lf 6107521091)) (node (lf 1941677) (lf 1130517869235929162) (lf 1941677) (lf 1941677)) (node (lf 3359083) (lf 7453340372176197894166) (lf 3359083) (lf 3359083)))) (node (node (node (lf 188423) (lf 954848892238331932) (lf 7969849215037097885734) (lf 188423)) (node (lf 1433647) (lf 8412724189696705167388) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 1144040757645852758) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521802424) (lf 7305766411889671651336) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288473609) (lf 1144014369970962486) (lf 1071965575314260038) (lf 3288473609)) (node (lf 9076653869361651925142) (lf 15301640282) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761885) (lf 1130517865075179532) (lf 761885) (lf 761885)) (node (lf 3211543) (lf 828753600296828940) (lf 3211543) (lf 3211543))) (node (node (lf 50029725442067) (lf 954848888546885656) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624729795) (lf 9150449851752004452406) (lf 13624729795) (lf 13624729795)) (node (lf 15906676933) (lf 1130522264866586662) (lf 15906676933) (lf 15906676933)) (node (lf 3293511) (lf 7453367392674450538516) (lf 3293511) (lf 3293511))) (node (node (lf 125905692565667) (lf 126450683035672) (lf 125905692565667) (lf 125905692565667)) (node (lf 6241787917) (lf 1008922871206674504) (lf 6241787917) (lf 6241787917)) (node (lf 17114718383) (lf 7453115184498247565320) (lf 17114718383) (lf 17114718383)) (node (lf 3539315) (lf 828753601236353050) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548875) (lf 3408255) (lf 8191264180520473935898) (lf 548875)) (node (lf 8486322024707295297670) (lf 125354795368476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 1117015860944044104) (lf 13893198023) (lf 13893198023)) (node (lf 2056437) (lf 8191029983444245594120) (lf 2056437) (lf 2056437))) (node (node (lf 1138699) (lf 12885426187) (lf 7453376411968333201450) (lf 1138699)) (node (lf 16040583343) (lf 116560447045686) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 1117015860944126048) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310388959) (lf 8191291192222633558024) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12013707411) (lf 1008922874092453972) (lf 7674737355146901635140) (lf 12013707411)) (node (lf 1564735) (lf 819749695013699628) (lf 1564735) (lf 1564735)) (node (lf 140202833862863) (lf 1130507970141470742) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 1071957875780075532) (lf 3260711) (lf 3260711))) (node (node (lf 103914386186381) (lf 94562832187416) (lf 103914386186381) (lf 103914386186381)) (node (lf 47833655337027) (lf 100062672404534) (lf 47833655337027) (lf 47833655337027)) (node (lf 15503777959) (lf 1130534360165761072) (lf 15503777959) (lf 15503777959)) (node (lf 3408215) (lf 828752501456273430) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597579) (lf 100064886702104) (lf 999900283352629284) (lf 1597579)) (node (lf 59926403964941) (lf 8412580074508629049372) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839167571) (lf 1117009263874195540) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 8781388844198808289288) (lf 2007269) (lf 2007269))) (node (node (lf 702640716170477700) (lf 1106026) (lf 7453367408067613327408) (lf 702640716170477700)) (node (lf 12282388643) (lf 12885770304) (lf 12282388643) (lf 12282388643)) (node (lf 103972048106303450790821912) (lf 1130500272620437512) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3318163) (lf 7969660049559096819724) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670533) (lf 136347495612427) (lf 8781623065464292442182) (lf 117108525670533)) (node (lf 1144019871287656622) (lf 94565114118188) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101321437) (lf 1130507970409906202) (lf 15101321437) (lf 15101321437)) (node (lf 3424565) (lf 7305586274501646270484) (lf 3424565) (lf 3424565))) (node (node (lf 12953297041) (lf 1116998268757737496) (lf 12953297041) (lf 12953297041)) (node (lf 44535120453701) (lf 1116998268757803072) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355938164705535475786) (lf 1103490773510832196) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3440993) (lf 7305703369191469744150) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000343173) (lf 136348502523928) (lf 7453250308979743342630) (lf 10000343173)) (node (lf 97318390243469) (lf 9150539909450900865052) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544200348022960848916) (lf 9372062998708729348180) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114783975) (lf 7305703361494888349704) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433745) (lf 94567328989228) (lf 999903583229689918) (lf 1433745)) (node (lf 135802505339063) (lf 126458065109076) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765561280206010400794) (lf 1103463281961631756) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293453) (lf 7305604284502109274124) (lf 3293453) (lf 3293453))) (node (node (lf 10134634630) (lf 123154631311456) (lf 10134634630) (lf 10134634630)) (node (lf 4765294659) (lf 9150593961442522431532) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 1130525563267301412) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 7453277320681902964756) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 116555346771992) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 1144019866924826688) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833871) (lf 1103500669920936016) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539307) (lf 7674728322658879438870) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1237127) (lf 85767946993675) (lf 7674755353052736733222) (lf 1237127)) (node (lf 7449485359) (lf 1035913683316555804) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 1026943867054456922) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056429) (lf 8191210127429340741640) (lf 2056429) (lf 2056429))) (node (node (lf 1187981) (lf 9060401224) (lf 1071967774337515594) (lf 1187981)) (node (lf 136902151184567) (lf 17046683738) (lf 136902151184567) (lf 136902151184567)) (node (lf 123160135106716) (lf 1130494775867523092) (lf 123160135106716) (lf 123160135106716)) (node (lf 3326231) (lf 7010528436916257636364) (lf 3326231) (lf 3326231))) (node (node (lf 6107127827) (lf 85769020735512) (lf 6107127827) (lf 6107127827)) (node (lf 15235375299) (lf 1008906378532159542) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 138001058709546) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 7674737328758622568468) (lf 3457353) (lf 3457353))) (node (node (lf 1026915284114751620) (lf 1117015860944044056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285802430476) (lf 1117009263874179144) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1958125) (lf 6124985639985762959368) (lf 1958125) (lf 1958125)) (node (lf 3424633) (lf 7453250302382673575962) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9059893259) (lf 828755800930730020) (lf 77978150488493595035746308)) (node (lf 7181033515) (lf 139648446742556) (lf 7181033515) (lf 7181033515)) (node (lf 16040714439) (lf 1117018059967332424) (lf 16040714439) (lf 16040714439)) (node (lf 2056439) (lf 7305604282303086018568) (lf 2056439) (lf 2056439))) (node (node (lf 614411) (lf 1106006) (lf 8191264189316566958122) (lf 614411)) (node (lf 1369121227842879504) (lf 125356540198966) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526426882073) (lf 9372063008604333998182) (lf 66526426882073) (lf 66526426882073)) (node (lf 1148555360443678942) (lf 5534689831825006821388) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14161207443) (lf 9060434006) (lf 7674755369545411149892) (lf 14161207443)) (node (lf 69823350956063) (lf 864785691287486508) (lf 69823350956063) (lf 69823350956063)) (node (lf 139653010940110) (lf 1103492969447112726) (lf 139653010940110) (lf 139653010940110)) (node (lf 3195179) (lf 7453376395475658784780) (lf 3195179) (lf 3195179))) (node (node (lf 14832345237) (lf 1035922479140667416) (lf 14832345237) (lf 14832345237)) (node (lf 56630151012419) (lf 9371972910223507357750) (lf 56630151012419) (lf 56630151012419)) (node (lf 9076870067985174806694) (lf 138002266783818) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178841) (lf 7969732112650693017622) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7158066364012550996100) (lf 116553869885451) (lf 7453376408669798318116) (lf 7158066364012550996100)) (node (lf 11068532859376786292772) (lf 85767678918684) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839151171) (lf 1117009263874228308) (lf 5839151171) (lf 5839151171)) (node (lf 8121147495) (lf 7305658325498614562824) (lf 8121147495) (lf 8121147495))) (node (node (lf 139275) (lf 16644137080) (lf 7969885249331675054128) (lf 139275)) (node (lf 2523156) (lf 704584) (lf 2523156) (lf 2523156)) (node (lf 15034163412) (lf 1103489669972656136) (lf 15034163412) (lf 15034163412)) (node (lf 3514795) (lf 6272568601973985820684) (lf 3514795) (lf 3514795))) (node (node (lf 116558232961156) (lf 123154631229530) (lf 116558232961156) (lf 116558232961156)) (node (lf 21475369022) (lf 954857686116761644) (lf 21475369022) (lf 21475369022)) (node (lf 123709890961617) (lf 1130514567479771162) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359031) (lf 6125012668180596998164) (lf 3359031) (lf 3359031))) (node (node (lf 12886179984) (lf 6040387608) (lf 12886179984) (lf 12886179984)) (node (lf 44535120453641) (lf 8412670166292385923136) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 1130514570432561222) (lf 1941613) (lf 1941613)) (node (lf 3391845) (lf 855785094336987158) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074117765) (lf 10469212171) (lf 882806693175001126) (lf 11074117765)) (node (lf 103915460010125) (lf 85769021210652) (lf 103915460010125) (lf 103915460010125)) (node (lf 117112149942421) (lf 139646433181782) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 855785093397463048) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 100064618414134) (lf 936856486981271620) (lf 1433735)) (node (lf 105015642841255) (lf 737366) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241869909) (lf 1130493675819008012) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 6125057699778824273932) (lf 3260687) (lf 3260687))) (node (node (lf 13745439023113) (lf 1117018059967332363) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033746499) (lf 9150620983040286703660) (lf 5033746499) (lf 5033746499)) (node (lf 55531981545509) (lf 134702523793446) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506497) (lf 891813891221798932) (lf 3506497) (lf 3506497))) (node (node (lf 15235113123) (lf 123151745466392) (lf 15235113123) (lf 15235113123)) (node (lf 113263322349706) (lf 1026926275271098432) (lf 113263322349706) (lf 113263322349706)) (node (lf 13503516619794991923246) (lf 1130534363252768862) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3309935) (lf 7969885235038023893014) (lf 3309935) (lf 3309935)))) (node (node (node (lf 40133852209157) (lf 1116978477548142603) (lf 828759099868315690) (lf 40133852209157)) (node (lf 4228243495) (lf 11543314476) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 1035953265466703962) (lf 52232641372183) (lf 52232641372183)) (node (lf 1941725) (lf 7969876220142187741192) (lf 1941725) (lf 1941725))) (node (node (lf 11879456905) (lf 123154362794056) (lf 1071975470918910040) (lf 11879456905)) (node (lf 16644513974) (lf 136354475212896) (lf 16644513974) (lf 16644513974)) (node (lf 69825498701915) (lf 1130507970007253012) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 8191120057635816423436) (lf 3195163) (lf 3195163))) (node (node (lf 10403070090) (lf 12214255640) (lf 10403070090) (lf 10403070090)) (node (lf 6778593349) (lf 1116992771199664182) (lf 6778593349) (lf 6778593349)) (node (lf 61029808136231) (lf 1130514568553513002) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 7674755343157132083220) (lf 3457357) (lf 3457357))) (node (node (lf 1368103) (lf 1144039658134208536) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 125351037157448) (lf 6376005711) (lf 6376005711)) (node (lf 1958065) (lf 7453151213295266594824) (lf 1958065) (lf 1958065)) (node (lf 3539321) (lf 882806692369694746) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 85770966892568) (lf 828759099465662500) (lf 1335429)) (node (lf 783720904639398026) (lf 774704904928591900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465225) (lf 1144040757645852744) (lf 5436465225) (lf 5436465225)) (node (lf 2056419) (lf 6272631650169745866760) (lf 2056419) (lf 2056419))) (node (node (lf 1663115) (lf 1138778) (lf 909828291610361904) (lf 1663115)) (node (lf 106114751783085) (lf 139650191573046) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865737) (lf 1130484879457419272) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 6272559594774731063308) (lf 3162371) (lf 3162371))) (node (node (lf 1677893651) (lf 123151745466379) (lf 8191327254005001420868) (lf 1677893651)) (node (lf 8523341871) (lf 864785693569187884) (lf 8523341871) (lf 8523341871)) (node (lf 53332690018385) (lf 1130522263792844822) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457325) (lf 7969903243938975268876) (lf 3457325) (lf 3457325))) (node (node (lf 121506572181645) (lf 100060390408216) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 1116992771199942710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040037) (lf 138004682702958) (lf 2040037) (lf 2040037)) (node (lf 3440987) (lf 7674593214670058078230) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 9328836632) (lf 8781541981979301953572) (lf 2483101701)) (node (lf 97318390292621) (lf 85769021095964) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 9150593983432754987092) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 8191102041038283653128) (lf 8523800663) (lf 8523800663))) (node (node (lf 385035) (lf 954857688331354156) (lf 8191264192615101841456) (lf 385035)) (node (lf 34638307581975) (lf 15435874376) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007636) (lf 1103492968507588616) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211529) (lf 7453160222693544607756) (lf 3211529) (lf 3211529))) (node (node (lf 47830433718291) (lf 9329000538) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953575609) (lf 1116987273641639980) (lf 12953575609) (lf 12953575609)) (node (lf 1013431976714764496) (lf 1130494776941264932) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391803) (lf 7453223277486374420500) (lf 3391803) (lf 3391803))) (node (node (lf 15033958544) (lf 7114129432) (lf 15033958544) (lf 15033958544)) (node (lf 48933166948361) (lf 1026926274868330560) (lf 48933166948361) (lf 48933166948361)) (node (lf 893029) (lf 1103503967784779846) (lf 893029) (lf 893029)) (node (lf 3539301) (lf 936849887629803542) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221798021) (lf 864776894657298443) (lf 972878685722574886) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 1035913683048022044) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510330671253) (lf 125351439925334) (lf 121510330671253) (lf 121510330671253)) (node (lf 25233924184) (lf 936849886690279432) (lf 25233924184) (lf 25233924184))) (node (node (lf 1187857) (lf 100064886997046) (lf 909835988728627270) (lf 1187857)) (node (lf 135802505322647) (lf 868438) (lf 135802505322647) (lf 135802505322647)) (node (lf 794717) (lf 138001058463756) (lf 794717) (lf 794717)) (node (lf 3195157) (lf 7453223273088327909388) (lf 3195157) (lf 3195157))) (node (node (lf 1261056275853262868) (lf 136348770959466) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 13356277955) (lf 9372062976718496792620) (lf 13356277955) (lf 13356277955)) (node (lf 13134568224772871192612) (lf 1130512369261789222) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3162439) (lf 999900282278887444) (lf 3162439) (lf 3162439))) (node (node (lf 6778298403) (lf 136347495612440) (lf 6778298403) (lf 6778298403)) (node (lf 5436432397) (lf 1116998268758081600) (lf 5436432397) (lf 5436432397)) (node (lf 17114718439) (lf 6493884492663606050824) (lf 17114718439) (lf 17114718439)) (node (lf 3391859) (lf 8191327228716233981974) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740205138888510980100) (lf 11543085063) (lf 882806693443436586) (lf 9740205138888510980100)) (node (lf 11879702695) (lf 123156845821996) (lf 11879702695) (lf 11879702695)) (node (lf 103367511405016791359471638) (lf 1117019159478976602) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089087) (lf 7674737322161552801800) (lf 2089087) (lf 2089087))) (node (node (lf 14027202705) (lf 9329000520) (lf 7969885257028256448574) (lf 14027202705)) (node (lf 21072691242) (lf 136354743648356) (lf 21072691242) (lf 21072691242)) (node (lf 52232909938767) (lf 1130517865612050452) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375389) (lf 7674638245168773726220) (lf 3375389) (lf 3375389))) (node (node (lf 1279072873654468620) (lf 704536) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125908377182341) (lf 100061598629942) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911075) (lf 1130534359763107882) (lf 16040911075) (lf 16040911075)) (node (lf 3342673) (lf 8191291198819703324692) (lf 3342673) (lf 3342673))) (node (node (lf 88859811120685952352403462) (lf 94568469331996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 139646433149000) (lf 7449731147) (lf 7449731147)) (node (lf 15906513073) (lf 8781316786604770230280) (lf 15906513073) (lf 15906513073)) (node (lf 3391869) (lf 972878684917268506) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 7969885237237047148570) (lf 548869)) (node (lf 1035923583015338118) (lf 10469687324) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448519) (lf 136347495645256) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 7453160220494521352200) (lf 811091) (lf 811091))) (node (node (lf 79174032212100) (lf 12214255627) (lf 7453340383171314171946) (lf 79174032212100)) (node (lf 16040452267) (lf 139649520484396) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882133) (lf 1026943867457142880) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563640382) (lf 7969903241739952013320) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1812127763) (lf 116557561380948) (lf 8191327250706466537534) (lf 1812127763)) (node (lf 12953559197) (lf 16643981418) (lf 12953559197) (lf 12953559197)) (node (lf 105785658228184424664121374) (lf 1130496975025029142) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162407) (lf 936849886958714892) (lf 3162407) (lf 3162407))) (node (node (lf 12684861595) (lf 868376) (lf 12684861595) (lf 12684861595)) (node (lf 125358554259588) (lf 1008906378532306998) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040911015) (lf 1130514568956166192) (lf 16040911015) (lf 16040911015)) (node (lf 3490133) (lf 7969687076654419230742) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597575) (lf 94567060045848) (lf 909828290805055524) (lf 1597575)) (node (lf 26941055131685) (lf 864776895194464284) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206673) (lf 1008922871206690900) (lf 15101206673) (lf 15101206673)) (node (lf 1728691) (lf 7674584199774221926408) (lf 1728691) (lf 1728691))) (node (node (lf 95118293082253) (lf 15436144742) (lf 7453340386469849055280) (lf 95118293082253)) (node (lf 11879686289) (lf 123158187999296) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769369) (lf 1103473177297993736) (lf 66526963769369) (lf 66526963769369)) (node (lf 3252619) (lf 7305577262904345001996) (lf 3252619) (lf 3252619))) (node (node (lf 5704491029) (lf 126450683002891) (lf 8191291226307494019142) (lf 5704491029)) (node (lf 105565935550638) (lf 1008900880974020652) (lf 105565935550638) (lf 105565935550638)) (node (lf 1585320401323098192) (lf 1130496975293464602) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3309873) (lf 5682272796012252938260) (lf 3309873) (lf 3309873))) (node (node (lf 4228112407) (lf 105559156588568) (lf 4228112407) (lf 4228112407)) (node (lf 126457193447558) (lf 1008911876090298432) (lf 126457193447558) (lf 126457193447558)) (node (lf 61030076801099) (lf 1130517868430622782) (lf 61030076801099) (lf 61030076801099)) (node (lf 3318163) (lf 7969759134248457289750) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 125353386082328) (lf 8191327236412815376420) (lf 2483200005)) (node (lf 103915460059277) (lf 8412670146501176623132) (lf 103915460059277) (lf 103915460059277)) (node (lf 12544200349672429731908) (lf 1035944469642133588) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17114800375) (lf 7969759126551875895304) (lf 17114800375) (lf 17114800375))) (node (node (lf 81605370723245044590002182) (lf 94567328858156) (lf 909831590682116158) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 14227816532) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287955625001034) (lf 1103503963624030216) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178765) (lf 6493947545257412608012) (lf 3178765) (lf 3178765))) (node (node (lf 84023517438318590189256710) (lf 139646433181707) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526449) (lf 94565114265644) (lf 12953526449) (lf 12953526449)) (node (lf 6913024067) (lf 1130512369127571492) (lf 6913024067) (lf 6913024067)) (node (lf 3244351) (lf 7969759133148945661972) (lf 3244351) (lf 3244351))) (node (node (lf 6644097059) (lf 1008922871206674456) (lf 6644097059) (lf 6644097059)) (node (lf 7181393995) (lf 1035933474257322048) (lf 7181393995) (lf 7181393995)) (node (lf 15906676909) (lf 1130522267282505802) (lf 15906676909) (lf 15906676909)) (node (lf 3391851) (lf 7969849206241004863510) (lf 3391851) (lf 3391851)))) (node (node (node (lf 319495) (lf 85770967367708) (lf 7305793449980110340134) (lf 319495)) (node (lf 3288719403) (lf 9150593952646429409308) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834291348) (lf 136347495776342) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2089211) (lf 7453340364479616499720) (lf 2089211) (lf 2089211))) (node (node (lf 5435957257) (lf 105562176553024) (lf 936859785516154954) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 15435874394) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 1130525561656688652) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 7453232280287582666764) (lf 3227927) (lf 3227927))) (node (node (lf 6107144219) (lf 85767678558232) (lf 6107144219) (lf 6107144219)) (node (lf 14161600707) (lf 954863182198407222) (lf 14161600707) (lf 14161600707)) (node (lf 15906676901) (lf 1130525563401519142) (lf 15906676901) (lf 15906676901)) (node (lf 3342663) (lf 7674728321559367811092) (lf 3342663) (lf 3342663))) (node (node (lf 125905692565637) (lf 7114276888) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124504285802479684) (lf 1026937269984591944) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 140203773452495) (lf 7674476113383164837896) (lf 140203773452495) (lf 140203773452495)) (node (lf 3252619) (lf 7453232287984164061210) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 3441023) (lf 8781559990880253329434) (lf 286739)) (node (lf 1400875) (lf 126454307012636) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 1144037459110920264) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 6272586614173472079880) (lf 2007267) (lf 2007267))) (node (node (lf 106507) (lf 1105992) (lf 7674737340853250474026) (lf 106507)) (node (lf 8781505959783715651750) (lf 12214517814) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348761) (lf 9372063005305799114848) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310388927) (lf 8781587002582412951560) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161191059) (lf 1026937269984591883) (lf 7969885260326791331908) (lf 14161191059)) (node (lf 4362592311) (lf 819749696221659180) (lf 4362592311) (lf 4362592311)) (node (lf 15034212558) (lf 1103489670912180246) (lf 15034212558) (lf 15034212558)) (node (lf 3309863) (lf 7453340366678639755276) (lf 3309863) (lf 3309863))) (node (node (lf 121506572230797) (lf 954857684640038936) (lf 121506572230797) (lf 121506572230797)) (node (lf 47834058006599) (lf 1144014369366687798) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526599) (lf 138001461477438) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424599) (lf 7305649325995941199894) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 9060286488) (lf 1071957877390688292) (lf 1335443)) (node (lf 26941055082509) (lf 864776897476165660) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 1144030862041071700) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 6494001586253917896712) (lf 2007253) (lf 2007253))) (node (node (lf 774698310208405636) (lf 1138794) (lf 7969876242132420296752) (lf 774698310208405636)) (node (lf 12282388627) (lf 136352327729216) (lf 12282388627) (lf 12282388627)) (node (lf 103972048137830297584074776) (lf 134702523547656) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3326211) (lf 8191020978444014092300) (lf 3326211) (lf 3326211))) (node (node (lf 85771907383428) (lf 139646433148939) (lf 7969930299621600002122) (lf 85771907383428)) (node (lf 139650796011694) (lf 1116987273641525292) (lf 139650796011694) (lf 139650796011694)) (node (lf 123710025179345) (lf 1130511268944838682) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473717) (lf 7453160227091591118868) (lf 3473717) (lf 3473717))) (node (node (lf 15100780689) (lf 1144019866924613656) (lf 15100780689) (lf 15100780689)) (node (lf 48933166964805) (lf 1144019866924679232) (lf 48933166964805) (lf 48933166964805)) (node (lf 13355938164705535475754) (lf 1103500669115629636) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3490145) (lf 7453277321781414592534) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 136347495104523) (lf 828759099599880230) (lf 11074084997)) (node (lf 130304007577765) (lf 9371900838335818137628) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544200349672429617172) (lf 125351037190230) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17114783927) (lf 7453277314084833198088) (lf 17114783927) (lf 17114783927))) (node (node (lf 1695889) (lf 1116987274916986924) (lf 1071961177267748926) (lf 1695889)) (node (lf 101717107859607) (lf 14227947604) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287405265141786) (lf 1130484879725854732) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162383) (lf 7453178237092054122508) (lf 3162383) (lf 3162383))) (node (node (lf 100065692762246) (lf 1117015860944044043) (lf 100065692762246) (lf 100065692762246)) (node (lf 5033730115) (lf 9371954890327439704108) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 1130534359360454692) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 7969786154746709934100) (lf 3375425) (lf 3375425))) (node (node (lf 12013854883) (lf 1117009263874179096) (lf 12013854883) (lf 12013854883)) (node (lf 113263322349706) (lf 8412724209487914467392) (lf 113263322349706) (lf 113263322349706)) (node (lf 61030076833839) (lf 1130525566220091472) (lf 61030076833839) (lf 61030076833839)) (node (lf 3162479) (lf 7969876227838769135638) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1368199) (lf 85771235835932) (lf 7969903258232626429990) (lf 1368199)) (node (lf 3154468903) (lf 1144000075715657756) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470535) (lf 123152416637018) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056413) (lf 7305793433487435923464) (lf 2056413) (lf 2056413))) (node (node (lf 11879456909) (lf 9328836680) (lf 972891881070067792) (lf 11879456909)) (node (lf 12886417590) (lf 125359358771296) (lf 12886417590) (lf 12886417590)) (node (lf 1826911) (lf 1130496974890811412) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 7305676342096147333132) (lf 3408153) (lf 3408153))) (node (node (lf 85232590831888008332066826) (lf 1116978477548142616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 1026920777310076982) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 1130507971483648042) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490121) (lf 7969885233938512265236) (lf 3490121) (lf 3490121))) (node (node (lf 125355399856260) (lf 1144037459110920216) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695823) (lf 1144030862041055304) (lf 1695823) (lf 1695823)) (node (lf 16040960209) (lf 828743704423596040) (lf 16040960209) (lf 16040960209)) (node (lf 3449251) (lf 7674611231267590848538) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 1105931) (lf 7305676355290286866468) (lf 1106053)) (node (lf 7181000739) (lf 774704902646890524) (lf 7181000739) (lf 7181000739)) (node (lf 16040845519) (lf 1144039658134208584) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 7453178234893030866952) (lf 2023651) (lf 2023651))) (node (node (lf 1155211) (lf 704523) (lf 8781559999676346351658) (lf 1155211)) (node (lf 11215908654132681342992) (lf 126456051843126) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332425) (lf 1144050653250650218) (lf 53332287332425) (lf 53332287332425)) (node (lf 1148555360443678910) (lf 5682263784414951669772) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12013756563) (lf 6040502283) (lf 7969903274725300846660) (lf 12013756563)) (node (lf 4228309039) (lf 864785692495446060) (lf 4228309039) (lf 4228309039)) (node (lf 17047478478) (lf 1130514567211335702) (lf 17047478478) (lf 17047478478)) (node (lf 3244331) (lf 7674737324360576057356) (lf 3244331) (lf 3244331))) (node (node (lf 12684861581) (lf 94565113888792) (lf 12684861581) (lf 12684861581)) (node (lf 56630687883331) (lf 1035927976967716918) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892581) (lf 134704134553680) (lf 1892581) (lf 1892581)) (node (lf 3277145) (lf 828753600967917590) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1089541) (lf 116557561364504) (lf 7674737337554715590692) (lf 1089541)) (node (lf 11068532857727317475340) (lf 85767947354140) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839151123) (lf 1144030862041104468) (lf 5839151123) (lf 5839151123)) (node (lf 8121147479) (lf 7453232278088559411208) (lf 8121147479) (lf 8121147479))) (node (node (lf 253969) (lf 17046683659) (lf 8191246178216592326704) (lf 253969)) (node (lf 20669825044) (lf 737352) (lf 20669825044) (lf 20669825044)) (node (lf 136354476007636) (lf 1130511267736879112) (lf 136354476007636) (lf 136354476007636)) (node (lf 3547567) (lf 6493929530858903093260) (lf 3547567) (lf 3547567))) (node (node (lf 954848892909928580) (lf 125351037190155) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028272) (lf 9150539918246993887276) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305049) (lf 1130517866014703642) (lf 15101305049) (lf 15101305049)) (node (lf 3424567) (lf 7453178241490100633620) (lf 3424567) (lf 3424567))) (node (node (lf 15033663632) (lf 123151745351704) (lf 15033663632) (lf 15033663632)) (node (lf 48933166964745) (lf 954868681233039424) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742821) (lf 1103496271203270726) (lf 7315742821) (lf 7315742821)) (node (lf 3424613) (lf 882806692101259286) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221601413) (lf 10470121500) (lf 891813892429758502) (lf 13221601413)) (node (lf 130303739076749) (lf 1144000075715493916) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237829) (lf 123152416637014) (lf 121510599237829) (lf 121510599237829)) (node (lf 206716307161176) (lf 882806691161735176) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695879) (lf 954863185889493046) (lf 972885284000301124) (lf 1695879)) (node (lf 105015642841239) (lf 15033172054) (lf 105015642841239) (lf 105015642841239)) (node (lf 761947) (lf 1130494775330652172) (lf 761947) (lf 761947)) (node (lf 3293455) (lf 6272631652368769122316) (lf 3293455) (lf 3293455))) (node (node (lf 48929945346069) (lf 1144040758250029158) (lf 48929945346069) (lf 48929945346069)) (node (lf 5570650179) (lf 9371981911925203976236) (lf 5570650179) (lf 5570650179)) (node (lf 1603340847750594628) (lf 138001058676774) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3522881) (lf 909828289731313684) (lf 3522881) (lf 3522881))) (node (node (lf 8338730055520019054755) (lf 125351037157400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436432453) (lf 9371972915721065496640) (lf 5436432453) (lf 5436432453)) (node (lf 13503584176538449985582) (lf 5460866824533992112136) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3342703) (lf 7674755344256643710998) (lf 3342703) (lf 3342703)))) (node (node (node (lf 40133852274697) (lf 1116978478823964700) (lf 7453277332776530870314) (lf 40133852274697)) (node (lf 7449468967) (lf 116559775957036) (lf 7449468967) (lf 7449468967)) (node (lf 65427317907479) (lf 125351439925338) (lf 65427317907479) (lf 65427317907479)) (node (lf 1941693) (lf 8191237149027105013768) (lf 1941693) (lf 1941693))) (node (node (lf 14026940553) (lf 125353386082376) (lf 7453367415764194721854) (lf 14026940553)) (node (lf 136352328261814) (lf 139653010145376) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701911) (lf 1130512368053829652) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 8781415867995595816972) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 12885426200) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 1144014369366540342) (lf 55531042054213) (lf 55531042054213)) (node (lf 65427854647335) (lf 1130517867088445482) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490125) (lf 7969903248337021779988) (lf 3490125) (lf 3490125))) (node (node (lf 10846928735012479320070) (lf 126450951569432) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449747535) (lf 126450683002952) (lf 7449747535) (lf 7449747535)) (node (lf 16040730801) (lf 7674512142180183867400) (lf 16040730801) (lf 16040730801)) (node (lf 3187075) (lf 891813891624452122) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 85763786211339) (lf 7453277329477995986980) (lf 1597573)) (node (lf 95669055742090) (lf 9150359765465805717532) (lf 95669055742090) (lf 95669055742090)) (node (lf 6510223433) (lf 136347495776328) (lf 6510223433) (lf 6510223433)) (node (lf 2056403) (lf 6493992579054663139336) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 15033491552) (lf 936849889374634032) (lf 1155085)) (node (lf 11879702701) (lf 12885491776) (lf 11879702701) (lf 11879702701)) (node (lf 48933972287513) (lf 1103464381204840456) (lf 48933972287513) (lf 48933972287513)) (node (lf 3187075) (lf 6493920523659648335884) (lf 3187075) (lf 3187075))) (node (node (lf 1946361877) (lf 123154631229526) (lf 8781623064364780814404) (lf 1946361877)) (node (lf 96114251527134608588390430) (lf 9150449846254446313516) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12986944728738600517712) (lf 1130525562327777302) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522861) (lf 8191264172823892541452) (lf 3522861) (lf 3522861))) (node (node (lf 8117414155484147122316) (lf 100061329932312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768226848774) (lf 9372062982216054931510) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16644882660) (lf 1130511271360757822) (lf 16644882660) (lf 16644882660)) (node (lf 3473755) (lf 6494019608349008805910) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630585349) (lf 9060433944) (lf 7674755351953225105444) (lf 4630585349)) (node (lf 130304007577771) (lf 1116978477548503068) (lf 130304007577771) (lf 130304007577771)) (node (lf 116562394103954) (lf 9371954912317672259668) (lf 116562394103954) (lf 116562394103954)) (node (lf 8523800631) (lf 6494019600652427411464) (lf 8523800631) (lf 8523800631))) (node (node (lf 647179) (lf 94567060389932) (lf 8781560002974881234992) (lf 647179)) (node (lf 1396180759832092710) (lf 868424) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 52233044189259) (lf 1130514566271811592) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227913) (lf 7674521151578461880332) (lf 3227913) (lf 3227913))) (node (node (lf 30238650343447) (lf 136347495645195) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953575601) (lf 1144008871808516140) (lf 12953575601) (lf 12953575601)) (node (lf 1859683) (lf 1130496975964553252) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 828753600833699860) (lf 3440955) (lf 3440955))) (node (node (lf 1335331) (lf 136347495497752) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 105560230510656) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693613) (lf 1130525565549002822) (lf 7315693613) (lf 7315693613)) (node (lf 3359079) (lf 972878684648833046) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7231862348606289805445) (lf 85770967253020) (lf 999900283486847014) (lf 7231862348606289805445)) (node (lf 8707709976289488486540) (lf 85769021243420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834406084) (lf 1144039658134208598) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130777) (lf 972878683709308936) (lf 16712130777) (lf 16712130777))) (node (node (lf 1140957193) (lf 1008906381418037302) (lf 936857586492899398) (lf 1140957193)) (node (lf 135801968320663) (lf 16643981398) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 1130507969470382092) (lf 6510321693) (lf 6510321693)) (node (lf 3227925) (lf 7674584201973245181964) (lf 3227925) (lf 3227925))) (node (node (lf 1261056275853262856) (lf 10469212184) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 13624713411) (lf 864791188845625398) (lf 13624713411) (lf 13624713411)) (node (lf 1603340847750348836) (lf 1103492970520854566) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3211591) (lf 7305766418486741418004) (lf 3211591) (lf 3211591))) (node (node (lf 3020201989) (lf 139646433148952) (lf 3020201989) (lf 3020201989)) (node (lf 7315480645) (lf 9372062987713613070400) (lf 7315480645) (lf 7315480645)) (node (lf 16040911055) (lf 828739306377019400) (lf 16040911055) (lf 16040911055)) (node (lf 3424627) (lf 6272631660065350516762) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9740205143286557491204) (lf 11543830572) (lf 909828291207708714) (lf 9740205143286557491204)) (node (lf 12819243183) (lf 125355869110316) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215052822) (lf 1144040757645852762) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826975227999) (lf 7969885227341442498568) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1204243) (lf 136348502523976) (lf 7674755366246876266558) (lf 1204243)) (node (lf 21072691226) (lf 139653278580836) (lf 21072691226) (lf 21072691226)) (node (lf 69825364451415) (lf 1130525562193559572) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440925) (lf 7969786150348663422988) (lf 3440925) (lf 3440925))) (node (node (lf 10478164980977407000588) (lf 737304) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125358554259650) (lf 1008906378532274230) (lf 125358554259650) (lf 125358554259650)) (node (lf 15504007367) (lf 138001058758704) (lf 15504007367) (lf 15504007367)) (node (lf 3375445) (lf 8191327227616722354196) (lf 3375445) (lf 3375445))) (node (node (lf 127005338427555) (lf 100066027552796) (lf 127005338427555) (lf 127005338427555)) (node (lf 6375989319) (lf 123151745499208) (lf 6375989319) (lf 6375989319)) (node (lf 1712305) (lf 6124994647185017716744) (lf 1712305) (lf 1712305)) (node (lf 3416479) (lf 999900282681540634) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p38652 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34aa93fd15d0c0149f693d8d390352340a93dc1a1034a347a93cc007073949de2d58d16a4eb02440498d26a4e703a40728cc0a4df072402a81e8a4db0a2404b925d00de07cc338866d0cce096c195832f06620b2416d80ed01b6497c9378d6d1a1635fc6958273034202441f7809700ca4884072926d196149c669381a11a0d49be6bf926f1a85486e04b8191243549be1138d6c8dc71fdc371526d809602ba935c07924d3031c90ed21d0d75499e23a8148a4cb0a2403792638592081237bc7d30ded49863338a83150e172c540525d839a088a904c66706760b241944d9d85760cc492d41f383e649146c641f3a41207cc338866d0522096c142923d1b39495e13480670cce031c91086d306621a9c194870b057607da928c097015948be9178706a41b06840a25209a41a0aec92b81f3049a363492e8ccb01ca018c1218d7d04ce49443339209065606d414481911ad23404914803b0e0e1a7c35d80791b3a05541658d20a4bf0614920525da4ae01548b8525b8526466c0fb52598fee1c1a92bc1f3248a494a92ac7f90de9494e338866d04be098c04d8285249949460f986710cda199c06480cd06560a8c076825f249f098c926c1cb0445492e2078516a4931fdc3ae52478ff21b42922c667248709fc19f832a83e707cc6ce5241813205c290ac6210c2a01b403782e7242907ce0f9923d8cce0cf4195522b81d6020a0f9c6672456033406886b31afa07cc13f8d8d044e353c1148ce900aa02ac1448d6905760b2c690805503d200bc9018191247948fe37487d30e1948f669d81070342019c68091711996055401d80e52477051403c92398dc648be3fb86ba8dbb1fe436e517f90161f6a359c09b245d0f2604e917e842f1ab438741f39506220c9178d7d042a085c3598a7f0b6e150c43e887f110229ec3338a8703e60c34904832906560aec066828904fe35a46c681f70e161a9c36983c9018e03840728ce9199648de0258082879348641e4868b0b5a48d640687c78ffe1f1a919c2cb029548c638780c70d5a1b5a917c285043d48968ae8dd483e7489469d81a11a4248b46ce41eb83d600740f9522d8cce0b2c915c33d0651489605d80b7013205c40c18177030a34046748041014a1b243518723018202dc333922506560cc419f82931b19488e04c9222a45307140fb52258cce034406c9225244f145c6ea5225835206946908d3b244704440ba52218526487e0638721243b1fdc367521b80a602aa90cc3ff07f6485e6e091a31b95485633380d5065d484e3339211819a0cba907c1c904094836333832924130cf46ce514388b604d2359d1430d66198c6ce5143950a0c3435984812286199c54351438c661a1c59fd1430cad1ace59f859d0d662d626d9c07106ba0e9a3e0c01f006607a2359cb3f1ba6199c5978b5d0b2e2d5431d85452412203c35987c10af20edc1d983af199637446d9920b80a2456a904c66716ba0c3434352078d0e1ae640486b90ff71fec3355205932212444c65203813205d259fc30d167d48062098516967f199c8a28b310cce374c2488b3ea28b18cc8a251ff882614f28fec66723f70a3419547398bba1a5a35bc6b70e71474617f873b0d721fa432c41d1a3a21cea0e7c1cf03a218a235ac4490f0e196c35a87f2a39f13748e751f98c5e19ea8fbc4df0a4147d631a8656a3e7059c0bd51f18c661a228e2d1c50e7547be15a91ed8fd647ae3ff872aa3d31fac32d51e78f5a479635987ed0cad478e3f686b30ea60cca8f0c7e90cb5477e320839308f14776325862b05da19928edc1cb00aa07b28ecc63f0d11475e3a7873590161cd28eac51f0f021ffc3d551d3901247464058728a3030ad4396c66b23021cb28e7c41f0a3d47360a182c08fbf1f7c30447838fde1e0a3ccc79910161bf28e5c6670c8e1a5a378c6b50de147263d087b10e85471e4058798a38b202c3f447378d661cdc16051c388f247063bf878b90161e2a8dcd1b90c511bfe37f91bf8fde1cb28dec2a90542036a8ddc5ed0cf546e601780310aa146de322848f028611ea8dac3070cf5086e142821aa3670a0c10e51b18cae46be28f91ad8fda1fbc3d651ab890a46a62168446a34f006c0188380a34b016c1c342418396090410d51a3813a10341b283d4a3430424097519f825e00bc0f7519d852a466e38391998fee1c828cbc0cf0a1d46563339193860a19ea8c8c0cf036d463e03883a2a31b03cc042518b8ec646263e986e8a30f0e942c4c57f0b1218a28c2c0d301ae00d28c1c66b0f6e46063f78800a2ff103c1ea517d8c8e14428bdc663097945e607981b4a2ef105c06d51758812143a8b9c0f3036d45c60799166a2df199c8ae9162a2db18ac3238664a2d701ac8b4c0f5010d459e0358086a2cb14e433d5163997e130c66443cf813a0d7c1e75161880e457e038835d0749457629984090a25456e03580f701090f3e20283cea2b3101c1d151578c72129c32d515589ae0f1c2dc84c70cd61e648a9c80b0ff54546143821ea29f1fac3dac7ff0f69453611a866b0e3a1f64401514b89ae0f1c266514989a613228a3c6330b2a17248a2c6590d0e450e3f491419016202289fc637092a196a89ec6390cb544ee21d843d006944e618782fca26f134c2788433098d44d6245841f22652dfe89a8b6909462dfa89ac48d09222db2899c3930781) (ReplayFast.packedGroup 6 0x105c281922101d2373c6e284c31a6d140e0b585031a714d161468667065e07d490a86b305b6161c2f5820707de102c20b802f240649d493e8667065e0b6c19583311a1601946b68d9904ce03a491053438816036a944c26704d23542933c0651af635cc94481a924cd4c961aa801483eb0a440fa9325246d4d0633382cb065d4b0e07592c2a67f042c901523380da48ca949c667252617aa0fac1f5264b0a3491e41f5a64a07d299ec01b23194ce61ea9337880a180297cc33d22f107d654186a3017602dc0f986b3245a07d497c927083eb09a40fa80670c3a18542d592610ada49be2ca91a325951a8e14886a28ba749bc03386d50e1a031c2e981fca5e71fdc3894d3f9a7e4bcc66c5329809e45c298fc06b01ee0222353cd75234635ca34fc06704da031c36986a70e161b3c34f8721263d1a8e91b86a303e5495e04d8285043e088c11281bf24ad4c7e333931f24511a8e992931b04da199c91e833d019a034406c8285065206d415d8177266e1a8c929925f07a24ce499480e524e632ac651916f267716ac5745339997e039499453378cce0fdc1fe840307a237148ae8dc88d47199c19e8329057648f414280d901a2019c13686a323460f549848031240649d406386d30d4e1c2c9995335838a15d40fe533380ce48a40fd85751ae51a8e333833d06520aec91e828500ce09b43518cbf1aea039404980c726634a0c91452fd8fce1c2a351c1770cce0cf419482bb247a0a1406c931b00ce09b4998925f0d4616ac99480e524e6328c8b78ae88d47341c94492fd0d454cc604a817700ce09b499580c70da61a9c373870b2662341c94486a303064cba998c06704da48a2997cd0719de32ac996c15502894cae07280e119314ca693a8067018e1b4c353870b2452341c94486a31ae94c9e2cd92609a7f08bc1148d3ea64b01ac19e80f3036a020c991d2bf0036480a98dc2cb260d4c663f386bea60f01b40a852ef997e468c65d529f80ce4bba91bd22d19ba4a7c91b866d0cce341498c9306a53f023404880931a4a4a7c6a8523781ba0394654806b246d4c1e66e8d05260e07cc98d826d0cda199c91e833d019a036419482bb262e145c0de8d6708d6359429d8600a64316ac6b0531f85760ca498ec33105314c6e1fe84011ac2468c6ae5319835249fc6b3531780ca031c9428148a46f03940708ca9246e335a983c0ff020e4c1a98ac66708ea145c6b3531381d2031a988c2b303a20bfa987c80b0e754c3607d930b8a7606f2984c0e501c249cc9528c98a60f480c6925305813a0f42981c2b3260347b432c46a3812a199c9388d27018e1b4435186f502de130c97fc5171af54bf635980dd01ca03846558cd900964bee04b80aea5f31acc901810b19de49040bb826d24be336402080a525174a2c36452f78e2a4a2e9458294a5eb05dc0b752f3844e3352978c04d22e14bbe01d8078a5db199c3108615247a0b9c19752eb9ac215d46da52e98ff21b2290fd21f05294b9e15d9228a5cb349469a8575234634c28a9c6090cd6454c3ed52e38d9e05ac06346b98d721a22970cdb9259a373a96fc55922ff18248bf87b2a5bb015405552db812a4b7403392cd1af6199c0d292db018e488436983310d4e0ca438582bb03f54b7603680dd01ca0384655923719b14b6e9668d7b0986069404a80672446089496c80c701ba03940708cab19b24b0496152d9844a025403386670da21b4c35186a70dea1c2c0fd81f90576003c909832f02de03440bb80a30162336296bc09300ce071495392d584324b4e38492d18ff21c52941d2830e154b3e03392a6a59b104c95052cb9ac232fc95380e523394b2636787f70d8d4b1e02b80aea58b03841178294a587025c02580aaa58301b4042c085257f19c4337804b009a067a95ec0390d5a01f40fc86bb00261a7c3ae839ca54b1014952527987fa10046da46b18ece031c35886d88d5b1c1c387869f0d5a1aec3b29278a5771a9c95cc6d3018d4ade06386cf0da61a7c35386bb0ec249e693c807ca56b1f9c3b052ada446199c195832f06620aec14c87210d3e1b3c38380c703f64ab2959c243043d4ac638392a6a55f019c0348d5ca55b05ac69252ab837e088a954d22d1b354a9e0e281f8a54b025c1e852a386aa11d41d052a18cce145a94fd203050a4a760178222a537019c0fb9229037e35ac94cc28504454a5e1fe840124c7361c8d18d82a4bb468c6df4cdda4ba494c359926319ba35b294ac6e702894a2607f81072406349a6a1cd31234634d266ed28903e6497493192530512199c195832f05b6350c66e529180f2000c0a2528f809e459a6a1cd0b045209cc049806f1a86068403280e104520cc41398093251e4a4406d929387de4882948c66d01f61802947c09d119a16ac6ca4d43866234ac9019241003600bc0bb81e91a860384021928d814a0a4c364928b8ff21c8a944d2631afd49b604e840501b5498e144923ca4bb0a24037926d0392498c92e5281a502031a943c7e70dcd4a1637392838fce1b4a940c6d524df46240a2525d851203b493681c900aa025c92e806f03e6199c195832f01b60cc416d925f24de089493a8207250234ac6bf826d07de01bc2c680871a16019494180e524414a0e03283ef197632ac9418405081245bc65f8cc90b5611d4628528384da49cc91047278d5a1c9a940cd0b0342)) (q (ReplayFast.packedGroup 6 0x1fe420a86a1264a36faa0ac4c302d60244338866d05f650549f7809b26a20a1c10f8223037e072ca0d8db52832101ca0fc0db0bee50760788262a837026c1438223006610441ea541980c6199c6da8dc51ac2105407383f504ea17aca0bc56d2461505617d816b0be60ffc2618091282650460318d751b8a026c9a8828701ce5042a09c09d08220f42a08c223076a35840e582751a92503e063803d281b1b4c98c807ca8170bec6d454098b1a0ea2a03c5931b0617dc6dc54058a7610a2a01cdd508ea3482a00c6671ade341c6bd8d7d08ea1a0c62a53ff99ce4a946e753cf9b52369c66f84c3279d4ff66bd8cd91aee130c9528d74a7f70bec6d353f99ae60bec6d046d98db2031a9fbcd1f0986345a9fad3f504e209cc6d085931b554fd69ba8d6f1ae6164c9d153f38d4e0ff46be53eda7464fb29f8cda11b52468c2618da4a7df1a9c2618d7aa7db35bc1398daaa7430f549d0835f1b3d4fae9c782fb1a0e35ec34184750a154fa61da815500f54f9e0aa8146a7cb11d468b53e382e24d1c69d53e18b560f329d1c27127454e8636987e70ec20d2c019806307624e841ce53df857608129eec3d51ae94d3e9a78422a7b748246cd45938cce164a9ecd3051b694ade03192b6a7af1a0c08384c30b4e16840b785070a16137c23b847122a54f568d18dc8a7a711d498b52958fce4a5293cd2791b820fe46e553d18d9e031a9e7d2a51b494f369d2826b1add4f2e93a8d27279307149184d4387f60ffc6a153c78b0a360a9e2d3c504ee09e46ac53c59ad209d46d5525da4ba37229e1c5ff1aed4f063338d6f1aea1a0c2618c7ea46348c40fc53bfa77607ea9dec5ab1add4eee8cd8298a773198c17947dd8ffe1f7430453b787ba36929dac2fb1af54e7617d8d50979b0c3c9ce4b618cce2d8418d8bcca7670d7422d8380a763016409753af80c600f403c53ada6321c929d5c05301594ea62b685eaa74f35f49b98d4ea74b09c41338d808b27164c2f553a384f235f29d0c56d040d4e7e2c385eaa477018c94887a70e1e07dc007800524754a4603186c30dd64a4290cc40324314a0e94181faa73b199c1888b8ea737031c36787f70e420a629ccc22505554e5e6c082bd1a114e56333827f065d491e00a80c7248e1a829c9c7a70e314e469228d6e9a8335046b5924d813649329c7d38f1a754dce0e59372829f01b40a7538f85f635f29c6c33d05f14e2e0e5825ea71309ec6a85387821248ca9c2c109270701b40a647678e9a1d9a9c0c097047a087a8d0c19123414dfe8a491eda3da0aca964d2c9018d4df636880c6a6f70d1c17c53799ad64dde17d8d80a6eb026c9a85373813608e41105265839249929b8c16713c54dbe03180df26dd33ce0aa8cf2a6df029403d936da6321b2a9b5c4d3086613c426453698cce4d9a8d6c06f23594d9e13f832aa6cb19c4336826304c209ec111473d8ffe1cf28b4c06b009a45a29b1c2b50e661d643fa9148a6c3198c17c535f80e2101c9aec35d07454d6e38c87a70d994d66077824d05554b7604b80ef049a4b729abd2451a514d563f68752a6a701ac0798088a6a307341418222939b1fac8a4496d92da047c0928a4a92db2734093896ca69f1464288534b84fa081291bc659245b19ac3f587ff0ff94876063921d00f5483e0368109029d1ad621784a109aa1ad28d6c27d241d46668d68520a29318cc32c479ba48a480c92f802f0036494c0f4472ba46e354a306c7ff0f3505c60b88aad0cce2c24188833523321d420b8c72b02e234b419e8d2a82e31cac3068ae90cce2c2445688af02ea05c400d810b036206b44c38af3010613d426991490a4205640ab8c9ca29313d43d587af0ffe1ec43cd881122921814344472b8c1a04ec5748667161222bc3108615061a0c6c54c82e505da0d1c4c38b070c661cac0b881b115e613d426984a723cf479c29047ed8fde1fb2395c667161218cc338866d1a52474432d87eb0ffe1cac39e82b306060764113820f04b62a0a8e8d34f130d334636b80c68e7734b49118d0c8c1b2ba43338b090e76342c15a860d244648b44c38d2d023e0c445088aad03624744579460d8e76342c15a811b05660764338866f0c1a19b430f8d0324be33444c38125159e11849a583471a12098c1178a82a6971204574866716122ab4188934b15b91cee39d8d0aa3a314448e8473b8cce2c24394880b0e760bfc1888aad22de2a6439987590fea0bb458389870c66196c9a7c4a9157d342e685934da44634aa9a5c63d086613fc23d86890f221ec440847818ffe1e028ccc7ff0e7a0bfa389c71323320a4a9a4c1c525ab4b549145345867634aa993c63d09ee1a22956cda507fa36aa930c099044200bc90151d189ea34e20c5c099007200ec66f8cf50216062c0b9516f86360bfa43ec0ed24352026405880923e107d6148830d0c3a1854333866d03ea4ab40f98cdd04da2a1c53d8a83110221f493093270ba2165454291a30c6618042cb8a7f0b6e150c9a291d102d6487c072916ea68f349c2d58d34a68b29ec90a86710cde183430f80f3010e006c026804b00a2480c232819f14ee27f4271842f22a5458e8b18ca2a55b1acc30a86210cce0a3419781f5268a0b9c911927525120cac1989215150e29ec441887d268e17ac06d856d01ba06b40d992ad13fa144c28081671a714d1e1f784110816) (q (ReplayFast.packedGroup 6 0x18c9d3827b0382088c0fb8025005e0aec15e814b1a414f6e15e923aa79f4e046da83f10be636e29c0c3f907e617cc6e252bb84d609d46a952a98cce0a1c2c285ea9b63018c6ae8d7301360a1c11181bf03f135362f9941099cf199c1e8c4170a2d08c608382bd262d008601083d10462468c6df8d4d1b620bec6d48ce7255249ea673cdd519ce09cc200809100c60714904c575246136c606f80e727fd353601083d11baa08c48d18dbf080202740488d7b26a2359c13b85751b621cac6d481a31a9936c61e88d7b046203949fe827b1b1535366a691a3256e36fa6a6d1a31b7e0ec41da8db1079e373a118c3d1046203946c580e70bfe373a281c27b270108c601083d11baa37241fe82311b521cac6bd85ab0a06339e6b393db19b9140e01083d11baa1cac6bd809102c2199c6738d8b1612140c34f4ce78cce09fca14832a8e57018c333809b26a20a143598d6704460cbc195822504ee06fc15d833103ee1c1c3fb87210526509a118c3d104624dd49da423187a24ed41e88d67004237541fe80910346018c13c80c7098213143958d8b013609e490f8225044206fc0e592311a9a15cc2b7823122a51cae04d86d10ff21a8436787f70d8e0f44048806304f64e0410f822319ce08940df8039078b02941e2816582ca00521e8c02125761cac17d83d101be039ca1c93ce87a34aec01093f70e560bec6d58273013a48640d2809100c6031c36786d30fee1f9c3bc8761241233749f8942107a2369a904c021243202440d292bb27ee1cac17d8dab04e6018c06386d30fce1d8436787f70ef209f4a0f92092346513ca10c09d00c65082992c09d264948266d392091b3150861da842309e250ea992d42128591cae9fb944527ee513439580e501be039c9e7924528851cae95d8021289a36ac13993f72346027490c81a50122018c06386d30fce1c2ca1e943f0e5651441e8c40507a11cae90c8091034a36ac1398063018e1b4c3f387610d9e1fdc3bc872b0aea4c92395cd590e56355aa1fcdab1b42357434f8d82a87b008490c8091034a4aeca268dab04e6018c06386d30fce1c2c3b093f72346507ca29943d012206941398063018e50fca24543da346199ca1e94559b420cac19d8d90a8a751446dc543fa87e513aa24c6671ab25124195543f8dae1e9c3ea8273287d507e04e941ea8a309cc03186671ac6369c0e28575065e0aec0fe544fa48a3682a26c2fb2575512e2029304a83f101407e941f07a950f603183b5013a13fca1dc39b28430d2c1e952bb804250f495d9375287235ba95dc021287a36ac9fb809d2432069404892bb28760364132828504f60f549f88d591b020d7c2ba80e52842367aa1dd2bb28764fdaa24c33b1aad50ee04e943a9b5707cc6d552bba87a4fdc8d180212432069404880631afa35446b7827728924ff495d9446a8934fdca22c09d2889511e3738667065e0aec9338d07268235b2a1ed3f7013a50f4a22c0d907a1510ea1192a51b1151063368600a87b4fdc01093fd287a50de9ba92190122069403193a3018e1b5c3d387d51afa1a0c2ec856d00de0274a1b8206a7fb027406e80e501be039c9fe8223004a036c2028d8927023392a1ec02127ee0274a1e943b0d06008490c8091034a0c349e28063018e1b5c3d387d527de3544a1fc5750bb150f604e8d7d2877088ca1bc03307a54fde2618021243206940488dcb27ee50dc6ba943b1b4a0a2413f941d287950ee2619433286f008490c8091034a4fdc1328063098609ec6c380e501a24d446e582851b4a1a0c06c80d5286a15b41d492eaa86b031c36b87a70faa1762a0ec0e5283950ce17d8d74a7ef00842618dcb27ee35d41399433243206940488063286a031c07285ff1b0d50d601084c31b964fdca1b8d74a7ef00842618dcb24320694048943b27ee50d2a1dc0e501be361c9c08ce2a86700842618dcb243206940488dc501ce50cca1d8d7505f63694144827f287b358434f8d86a87719b413d8600a867130c6e280e70042372c90c81a50122018ca1994351aea09cc06394378da61f9c385943705f63694a1cd24519b950de13986671ac20bec6d2832f057650c2a1ac06301364d441118d61004a00cc0df8277246215b41d292eaa867130c6e280e70042372c90c81a50122018c333841907124fdc6ba8273018e1b4c3f3870b05f64fc419782bb286235841648d94a863018c91453f781ae034c01084c31b9648640d2809100c6199c9a882231ac200bc0df8277018e1b4c3f3870b03ee0aec0a5832f27ee0af46d2542fa6321c5aa15c3f100c60d54a15542d80c650ae1da839ca7774eec91454298676366aa13d2451b154b1e11292c6a84b018c9a882231ace072c13a940f1a99508e07280df19b55036a0680c6a8430ec495b541da48a361a9eec09b04460094338866d0136087c11180db03965072992c3f501ce018c1da842309e20e7a0b6c0ff029900860b5816d27ba008406a828d264a36a2010c0211b5248f46cd402185f64c946bd80250042088aa0fc02701b54f76a0993dca82b089c0fa53dda7ba130c6d2828d247a36529eec4c305f650540128021004e035406b822327b950661ee8ce6a64b0244338866d05f635ec04d9351050e087ca0d82231ace37240df81cb04ea353401e93251b9e102ca0f532580c6199c07383f12462031c2b686d10bd6) (ReplayFast.packedGroup 6 0x4ebc052811f02ee04bc67e52ab8346024403180c70daa1f4c3d280210c3a185433383890b2a4aac6b38d6928931a0ca2b8c7f07263022955c1a30122018c06386d30fce1c2c06c80d30042199c9a7857518fe0bec18d86831af64aac0fe534f83460244031944d018d335e9a78cd707de4a8266bccd71ab24d3c3338517004202442098417081e36846d58da50aea0d54a1594610ebe50ee3fc877099af335c1f983f707e217d490b4cd7a69e199c66b8516a833026c13d80da99c3018c1da943a99af068c9a780210122018c2098417081e4f1406386d10ff21dc46708d5d1ac235a41aa8cd699c3103c2099419076a3382a0cc4170826103c67082fb0122068c03180c7029615d495b534f80420244031934f2892516ca0c8da91b42069403891a31b4a17d49e28dab018e1b443fc877128c20d2c1d1545b87ea0fc492e5419a8924d3c01085f5278a5064a34545981f2036aa0cd1a30122068c03180c728320bec36a87d30f4a068c01094590295506617d91a30042199c0a5945b283151a63338dbf1b821a0c4a282fb1ae6519613d9464a8cf018c06386cf0fee1aec03e80052461519604d821f28bf0a9c06d5449a69e008404880630cce0fbca248da91b4206948d184151b4a4f146d580c70da21fe438a877128c2004c1ab835928be35bc2d58c83043219fc2e083d922a5518e1ee8cdea8c34f846b7945f87ba140c66f545d8ad2515602e8382a8930fbc9a780210122018c0d19449278a031c36a87d30f4a51448d19455289a0beca2cd4190d06107c28354199b9235ec2819418a8ab468c36887f90ee200843339455289a5164a2dc683181151660d183ef01b2034c0108091284a37249f08d7aa8af1a0c28554558d9e1fdc35d8063000e01f2a29c3470369514601086671b7e3704a27c68315d95126208841519c336d41ee8ce10a060bec6b9534f80420244031861d0c2a199c1c483f3076a4d3c2fa93c50b2a51246d48d591b5606942ba80c718fe1b3c36987f70fce1de43b0842309ee50eaa24d34f0bea4f141da83f3004202440b080630346031c36986d50fce1f4c3b087a5287603e4a24809d07aa009c01880db04f605349f554498da61f9c3b086d10ff21dc430a83890c3a16541f9802101225124a16944d25d615d466bd3e107ba35442818cd6a89b0bec0a554498cce0d541cb8dc91b961a0c63f543b87120e6c1cf834b06aa50a49758dcaa69f0ed41f9838900420244031861d0c2a199c9a78da91ab206942fa8dab278a16542ba80c718fe1b3c36987f70fce1de43b0842309ee0e7a9a7c3b507e60e2420d809100c6068c2fa93c50832031c9a7943b01ae034c0a6944580620f4aa1dc0910346018c06386d50fa61e9406c80d3004205849f59403284a088c23a81bf241234129a7c6d30fce1d8406983b507e6018ca1d4d4d80c61b4c3f38761073605960d1809106aa0bec6a64021804205949a780e501ce50fc9229410a88717cc6d553c7818e4a140a353bf80c6199c146832b065e17ac19882bb0ada16149e393bf1ab94d3e0108667269e145aa1fc66722ba369aa1ec2db065d50e6333915d248a369aa14c09d07a94e4690a80daa69f00843368409082e180433380d902ca008420994550042105c204866d0c02199c06c8165004210249a78da706560cec6cc534f87de02440b28021082e36ac9c8827300c605ac06386cf0fee1de41da8667269d4e460108417081219b49c88600a84f09b413b8d52a7230594010840f01b2034ca1383dd2852140c9c8542982ca491466f54278cce35d46d2821f054a0caa9ffc409082636e20b2c02102ca037c07380e528220bec9ff541780de09f406d54118cce45746c453ff8cce45749fecce50a0635da2c9c28b0b25374e3338dd2a7ef018ca0b42318346024411853f18826105c6e04dc7876e0ed46e3852f1b894ace02a80b29ba70a2c9cf416585f605926b2c409082e37420b2c02102ca356e333924a82cb008467392b31ba609e40d180210122018c33380c70d9e1fdc3bc816526ea4fc46a3d3750cce4a842048d77076a4d3a0b2cdd304f2068c01093a702ca356c01081a3012209e403180c70cce351c04d8667043e089490086cf0fee1c8413c82951b05356e04d82790122068c03180c70da61f9c38583891ab6358497581f903f606fc15d82bd0446345c06a81509ab7024403180c70cce0d541e28cd51a8f036428b4cd581361b443fc86a10d9e1fdc35d809100c6088c00e802f037e072c69e803d002a01f408183b7076233b46b291431ab50f1604d80630cce15d428b80d9044606fc91841658136024403180c7004209ec9b98503043e088c11281bf02ca4b346da86d10ff21a8436787f70d8e02440318d4719c200f41e241658122018c06386d10ff21a8436787f70d8e335401e92091ac2335c1aa8164a413018c9044cd58da21fe435086cf0fee1b1c04880631a9233541aa803902cb059405253a784f202440d18063018e1b4c3f387610cce35d46a893a727e348046b953a78cce15d4a15915d1aed374e0108ce71ba64ace96692789ba735f404d9351061a4f140d1809100c6199c06386cf0fee1aec6e992011b81374e33392b3076e0ed46e98dd1081214bc28952b38136018c333807d007200f428b8ce91a9e0364959414b8da61f9c3858d7d01364d446b4830d278a)))) (q (q (ReplayFast.packedGroup 6 0x35ec6ba8d0706aa499c23a86ed0ece0e6a49dc411082e0ed40a5809100c635349d280c70d9e1fdc3bc842328161b4c3f38761076a0084031866705f636941aa893b07353536208841702a64dd41da814b0042024403186671ade35ec6b5826b1a99054e20d814b0cda054c300475da78a509c0f9415381b2052c0318667082e054c06081a5269e359c6c5832b065e0cc415d85d1277635ea2e8c0d901a6088c10f81bf044a496a0a9c41701b2052c04880630cce054c19782bb0ba2359c6c58269018e4cc494d45d182961744107875d251235fe1378d528ebb174433380d902a60cbc15d832b066210441da814b0122018c06386d30fce1d84385875d1a8250c46b04d418122018c06386d30fce1d8436887f90ee200841aa942b079a15b469ec21325251d7606c80631b0e0d541cd8d7f08ea4d0468445d181b2199c0a9832b0662104406983b50296024403185d10446087c01781cb044a4a6c3ae82691a7a00f403e86bf0fce1c9414d475d81b2035c0a580631b0e35041aa803d00fa1aec3fb875d073611d40a68d08a5370364069866706560cc42e8821f044a018c06386d30fce1c2c910866701b20cbc15d80d32536354a2e8c0631ad63544134939a82a7105c06c80d3076a02440a98da9284a4ed20a9c41101b2034c1da814b0122018c2e881530446072c6c88d591b023514134940e9b230ed40a580210122018c33392bb1a9b031c3678d4d0fee1de4211893b89ee30222e8c411019e034c0a5809100c64e9417d8da51b020f741eb921f19be4b1c6cf4153819e052c04880631ad635bc13580c70d9e1fdc35d872100fa0a5401c803b044a336490d8cee829700843338291127601bc9ba827d02960fbc0a99389280e4f546d583fd1b2203f406d89490ba224f29ead219276a4f0e9668d4aa713054c1f7827d07120fe46c8941f0bee49e26c8d3051b89054e1f783f307ee0fc490b859327b1052e0a9814b03464914a1c934e829749140a58153127609f49ba806f052200849de94071b224e2417d93c29b23369c6d580fd283e364406d53c38cce35f46b78d770d0603f44a480daa77b351c17d93b79b4e101c6d053a1863a37442038dc09a8f35dc2038d72863b102c20a8db8829749140a9893b04fa4dd4010809100c60c742fa93ed018e1b443fc8771276e4e84048806312764dd42fa93ed02950c760a9893b26ea0244031831d274e4fb40638d471b4e10246d44d478da21fe43b8815312764dd401080911a8e4ed4204840f1aca19fc6e253a7882e102c6e7431d82a624ec13e937500420244031831d27da031c36887f90ee24e9c9dbcd6f1b4e36aca0f867f1b494e9e04880630297031c17d86d50fa61e940a9893b04fa4dd40108667029635dc3419457283e320c283847308de35d497ac5a70b4213748a9431d8816369c17d8d7682a7199c0a9831d248a0d5e28b934e863b49140a9893b063a0d5c9c48da9259a36826c8cbc71b490d5e048806302a624ec13e831d27ea031c36887f90ee24dd401086670bea36446b78dab1b42468c1ab8da4863b054c18e92f4a74324ec9c4d3750cce145c9da52f592764dd495093b51b510c760a9893b04fa4dd403780210122018c18e93ed018e1b443fc87711b2235bc6d5867f1b4a02749d04d9182a624ec13e937500de00840b0866701f2036c4a48683271d0c760a9893b04fa01bc18e80f901b6025c04e93b719bd0c7649d827d02a6199c2f5856d00de0084048806301f2036c04e894902ca0c740634153a48a054a62ac4151b2119fe1aa93e087b30e6c00883550292345a0a9c15307b2068c9a784131b410f660a9893b26ea17d49f680210122018c33380c70da21fe43b88c551ade36846d591a3082636946d483578b565184641835706b219fc1ec83db22a5315649d93750bea4fb40488063018e1b543e987a50da21fe437a8153019e0084a268c5505f635ec2098d7298ab4dd403780910cce1a0c641850705f6146435393d71a0e05340db80ff25e9054e49d8c55034606840a98d0c98ab24ec9ba85f527da00840488063018e315436887f90ee24e246d48dab081e36941aa9460a71324ec9ba85f527da024403180c718aa0bec6a3d3751af61b3c3fb87791a8d31561da85f5127600840488063018e1b4c3f38761271236ac62a815382a6363a62ac6671a1a11d4628839f0b9631529c4c41b071213bc20c82fb127609f4a1b415380de0b3c9a5802f02a54d3e0d181a51b51059636987e70ec250aca1681651b4924ee922893a8e571cac6bd5283a506031a955c26f2451335e2729152978f026c9de893c9277335c49d85ff1b4d24ee010866712760fbc28b8bc69a970fbc9829278978f0fbc2fa92191baa10041fe93d528d124ee49d8cd72542008430e86150cce034c06c84090826105c2078d6527fe358c6e285950aea31ec63f85ab06224e9c5e382a5043d24ee66b80210cce352c2fa893b1ace358c6b4868301fa25144a480db05f64e2249dc1a30122018c66b8d4b0bea4f14063893b269e0bec03892ab1b9e35ec07e9418a55701c401086670d06252407c80db04f64f0a49dc0210c3a1854333859528d251342ba893b18fe0bec34194651af5352e0d18cd70122018c06980d90bea4f1406386cf0fee1b1c35d92ab28a2101c17d8d7727fa4dcc111821f0072352c00e802f044a) (q (ReplayFast.packedGroup 6 0xbec10a8153255a468c6a541538be6054a66ac5171b5131fe0bb81b482a708540a98c7f1b72468c6e283fb25c131fe10a815307f20ffc6e28d5b1b9d2d865e68b608deb085437a9219178e315420083fd2786497262ac66724492f1e10a81531ba20ff46a591a31b891d7694b8d8c8deb08541a786f50d4e0fec6738d7a8deb0ffc9c08d5b1af50d3e1f7941b25524f3a18ecd891ad60a1c9ee42158296008410a834f063a07cc66e875d0dea1cae03180730c3a18543338aed15d2172c10985ab24de2b9a37ac14b069e0c7466e875d03e608540a9802101220584031861d0c2a199c1ab86f51a1a35445768ae90b962b9c2ca83890d4e4b6c93880c725b2487a37ac153042a0d3c1ab814b063a33743ae81f30122018c20486f5018e069439546f58cce0d3c06c832f05760cac1988153042a0d5c203840902960c7466e875d0da61f9ca2385d119aa35722e8c0630ba10d5e6bb828506ad0c761a7821502a6199c146832f0dea099c5e385f3057602446b182db1ba6346418e93a7020e06849e94bc7842a1bd41338667069e1dc6146832f05760cac198806327751bd61a7828d042a054c2f983578cce0cbc15d832b0662018c6bb809b26a21acc1118d63044a06fc134925a869f08540a9814b004202440318c55069e4dd49e680c70da21fe437a87150ee20d5c63f8d6d05f6369c6d58da1234636945e385ab27c20044009816f043205dc112822919be03c40584d6d98fe0d5c0a98c550122018c10a814b069e4dd49e680c70da21fe43b880211ada369c6d5867f289636926b6c2fb18ff054c1a793751ada31fc9de8d73190701bca044c7f98fe0d3c9ba81531aee35bc1ab8c550122018c10a814b279a031c36a87d30f4a01bc01081610cce320c8ae815127d5320e9ba8667059e145ca004c7f869e4dd40a98d771ade0d5c6be8c550122018c10a814b279a031c36a87d30f4a00843338409080a4ed46ba94570d0611cc2378c8325ea141a1abc153069e199c1458c7f05f60d5c6d34c7f85164dd43338d7706af102c9cf434f82a63154010809100c60d5c9e280c70da21b4c3fc87e70ee21c2c63f8d7f05f6369c6d08d591b56468c6d292a727c215b41a791611b3d36469908d689aff31fc0a98c550122018c1ab93c5042a36446d093b71ab235bc03883a9013615b46bf4d9182a63154048806306ae4f1406386cf0fee1c8410a80210cce2bb4188829898ff054c62a809100c60d5c9e280c70da61f9c3858c7f05f635646d58575254d31fe1ab93c502a6315410a809100c631fc6ac8d6f1b56026c2ba8d7fa46235360df8221044a487a63fc0210296054c1ab94410c2a18741c4859518aa024403193c5018e1b543e987a50cce31fc6b48d5119aa4a84a248d6699ab03642028cd506aa358263fc02102a60d5c30a861d0712165462a809100c64f1406386d30fce1c2c36787f70e42085463f809b243e0a641128bcd04420aec0df81f698ff0e243338d7d266615d418d8c7e98ab068ca1f934e86af0d5c2f9815327f50d5e2f9821502a6358c6bb8da704ea026c1438223043e068c0df822506ad08560a9814b0042362410a8c551b1a24ec6c192631a83101c686933b1ad5343614293dc927733746a98d8d0c3a18541c485750b2a2b9a10ac1530296362404880631b02068c62a8d8d04f2031c36b87a70faa08546c1840700e236046c682792542362c34185d90ada0ea210ac14b18aa054c01082151b1224ec20492a0842b4dd410a4c558296054c2f98d88842b08546b5415382a60fcc1fb83f128b6339c90b41538836052c33681530c010d5e0488063018e1b4c3f3870b004248840fb82bb1799054e0a9866706ae0a341978d0d1ba60b2462a4d0d82960f6468693bf251209a49548d5c9a1b199c146832f057602440318417082a35746df8269034a495c06393311ae50f666c184152552164c9df8d7f1ad50d5e0a9835726ea374c20a93f886af054c68686671a820d5c0a98d0d1a820244031866707b236846ac92a904d235bc0e293f70bd60344066921f044a08a41138cdf1a8a015405743d985f6024403181531a1a09ac06386d30fce1c2c6a08d4d1ae60f64038858507760e941ae8d709a9b199c14392a90bd615b46d84d418042024403180d301b2105c20a934f1aba368413a80c70d9e1b4c3fb87e70e421c2c90f8299044a2f3410f82bb245235ca686c14b1b061054954937882a7106c0a5866d02a6180249dc3890c2a18742ca86671b02354c6c68d8b02cb1a0c2ba8c7e82a7054c1da80210cce17240b2830d051a17ac2cd8c09228a301a0b2c1531ba6199c1ab8153076a052c04880630cce05949d280c70d9e1b4c3fb87e70d761d8438582fb1ab2519c914807d010215b415d80070bd60e6c06a814302a2343210ac14b26ed05960a5821502ca4aec1348d5882cb08540a983b50122018c33380c707b2506c14393a902c90f660488063018e1b4c3f3870b0d9e1fdc39086bb1aa235bc03e800503ee0c3c14c4215829636046b5941b19ce36446c541538836052c336860102a603643338417042a4d3ca1e927a842b104420b815326ea03641da814b0042018c333893b06560cbc19882bb05920b6c6a683d904ce499c10a8c5087b30ed40a5809100c6031c36987e70ec21b9c1ec92671b3635049f252679b1611d46844d4d8712) (ReplayFast.packedGroup 6 0x34bc66987f700ae02bc3bc822508464a4c28c83310379062e010817100c617d42398d2d0e7636ac04c8175031600c40858cf502aa24ec04982730b5636948d183d51b420fbc202840f19ca369c6d483b50352487249dc473127609ec6b744738bea11cc4ab937504fa3434982875c92af11cc010895712b202748d183d51a6200c40ba495992ae17d49e284730c421854333895924463434175851704f6488c01081710cce054c67086e90d4e49746b08d170d060af4109829f16251ba604c8175021603fc911802102e2018c04a83fd0b5635446778d0702aa0af40a286e90fa61b5406380df24be3362670c02102a602640ba810b01fe488c0318d7d1baa458404992190dd21f4c36a8d47018d25660108d310eba01c4a32495788e6199c28b86150bea18741c48595278a11cc01080630cce054c4ab83c3013a0f54018834b06be480c6978d3b1a724b941d884010d060e744ac87610fce1b4c06380df19ca4a9466949578c2a17d430e83890b2a4f14239802102e21884333927919c2255c9118d0d05d609ec28d80931ab616ac9758dc91a2e1a0c6bf4d5b813205d407f92230042054c69094031ad20af498b8d4781be35b24abc6150c3a0e242ca80210cce34dc69d8d251a721d7407e86830aea026c13d895701b533862fa838924f200840a993c508e605c403186210c2a039c6a38099244605d468682eb01fe042c13d851b1ab6024c06386d30fce1d843738ce122c211d493b4d4781ce0e2493c80211a76349469a857502951d7601093e288e717d4010817101b211cc6b281530eba4dd49d192092742351c2d58db91b6a101c6e2520981b2035c2fa93752412488c0698175005e03fc6b283ef07124d2c15d9225283e33946e78d191aee11d492dc093262d48962ff8418a41300840b88d371a76507c9a3475d804211cc6b2815301b2034c2fa8171278a1d749d09209244605d401780ff0216088c6a385ab244a36e68d1941f1b71489690b8ce5080e36d2904cd37080e34c26b2c0d901a600840b884091aca103c69b8dc502ea16ac01782231aed1d7630a85f50c3a0e242ca847301b20084333875d283e374469b8d631b9e15d491186831a3235fe23a8c648ebb00840a985f5278a036406981710c4218543ae922302ea0bac01780ff0216088c90b80df0a3635b42d5925f19c5146e30a861d071216546bd85a90a351d761f780d901a600840b88d3b1a4a34d49a380950a06088c66981bf01be4822239c3ef01b2035c06985f50042018c07384730eba054c9129375274635fc9118175005e03fc085820724b60f0c8d186a71a2633dc0498155018e4d2c36982bb2529496e20d858d0831489601084730eba054c2fa93c524491d7606c80d3004205c49f892cd081e1d742d58db4a44b039c1f780d901a6018c6bf922302ea00bc07f810b0446485c1e191a30d4e35746898cf701260af40aa9280a42f0fbc010817100c636fc04980c70da61f9c37391610b56358468b8d8319f545860318d211a02360c6b44dbf87de0364069806300e61cac6a88d07012a0af40639285265d35fe01081711a6234ec8d193471a6a140c1ee8cd288e7036406b80d30bea00840b88473244605d4017810b04464e8c2e982070ada35fc2078d9b1b630ed407383ef01b2034c031814b0e56345c67d80930076055490e4d7f8bea35fc23945d381b2034c0ba802f0446042c07f9223004205c4310861505d635fc20785d31b37069c6908d171b2316ac68345d3a746039c1f7802102e2018c2e985a90126031c36987e70dce364403185751a4234046c1c2bd2659174e1c486150c3a165407383ef01b2034c03186670296372c6b0872b1a2e33ec0e280930ba535fe1c480d302ea00c420d83d3083135b692f8ce89ab700840a983890c2a18742ca93a300c6199c6ea8d7b1ace347c67f80930aea07142e9c2bd02aa174c5cd45a99afa15d46a8451b8cce35f46a88d070d060af45cd447381ce0fbc010817100c634ec13c8d5b26ea49d469393470b52168c20781531a72031c34186cf0da61b543fb87e70fa61de43b087a52842141ca2b851b08e611bc8a94d5b804234ec13c83b501ce0fbc0b88d250aea356c9a3840f1a95356e01080630a064af46694d4b804234ec69285750712185430e859504f2039c20d83ef00c6199c0a984191a721a0c4ac80c70da61f9c3b093249a8311d49f34d0d813205d4011945899cb008406f80e719ca497c69b431d8042105c0a9841107de034c18e8d351b92358491181751a2e03fc15e93d28797008469392231a0e02640ba810b19de055401d817100c6104420b84150e5635ec3ae83cb076a11d403d839b178f492435d493b804234b46b786b181321ac23aec0211a621ac46b9472b804234d46ba86b1a53a05d218ec021078e05c20a9c1a70356347c9118d388297018c04a86b128550086010814b01ba03940738153063a508c6c48097254a507437a81f3127635046c146f5851a102c91e9390863b49140a942159ab236ac30e86150b2a36842ba8c7a82a700840a580e501ce08543338153282236046c6944f1b15054e0a580e501be039c2ff8152842b085420585f7029603940739377063908560a580e701be03940a9cd891b4e0bec9fe414b8042052c10a83ef018a1bd40a981f319ba1d745e384011a1a1cac9f946f58dea))) (q (ReplayFast.packedGroup 6 0x2540318667018e0fbc1fd8cd4863b062c0108667063a0f14037937512b2504c2e991a3013a008433686e91a6205d401893388dd3027449386e9288a05d2374c02100c6199c6948d0324ea34ec0728401018e1b4c3f387610dd250a41a5835f1a5e0ec41cd84750a2e34e2493c6e9285200c40a646e98cda4cda1e2c31d0042199c1e285d3a496054a1e2c18b25760c748d1809d078600841e292631a623574072922302ea042c67b43c583160c7495d83a3013a188430a8667078a488c0ba82eb00620f542e98405081e34646b18dd11b9e0af4341847517090f1695d83a3078600840318d3b1a523494972840101ca0f14a14835f1a5e0ec4a3386ad001607e21e2c021080a103c6a58d368747468c01080630822506ca14803106be480c6978d291a6249d401f83b101ca01f435d87f70d9e031c1f985f31a6d0c760108171063a1ba49ba875d2446366c18e86e926ea1d7404c8175021603fc018802f0316341491193a3078a018c33389271b6a345c67d8d7502aa024c1d180c707de486428b8dc8874701bc03186d30fce1b9c1d18144924f0c7437493750eba02640ba810b01fe00c4017818b1a0a488c9d183c500c6199c04a8927018e0fbc1fd83fd244d249e010817126ea01bc03180730da61f9c37389270b5635cc99783a38576081406c83a2924f01bc6e0858d074d1ba61e2831d0316008433393c5124e488c37481a702a6480468946e983160c741e293c5124e02640ba810b1a0a488c6ad831d278a062c1e289270132488c6828175005e03fc0858cfd0dd233841fd83fd07e231546e84ce1a4c2025404c8175021603fc682922300c6031c36987e70dce338404a8cfe99c3018c6848cf11b06354a374c6e925423382493c0211a761d746948d351a62349404a83fd124e4b340a9492781ca026c0108063018e1b3c36987f70fce1c8438589271a060af46a681f6924f039404d8927005e08844abc2250529249e038814c878b0c740c5802102e20f149ba875d244634146cd875d013205d4085922327460e2493c80630cce249c4ab8d751a2e33ec049803b02aa031c36787f70d7601ec1da8dc71aca144a4abc6670a2e4e8c0318095018e1b3c3fb86bb004205c4911809902ea042c2048d6512ae0f742d58d6c924f1d7404c8175021603fc911838924f200840b88063124e025406386d30fce1b9c6758ced0b56500c9f38d0099db018c6778d411af533ae6c88d20924f018c6ba8d1719f63724049815508ea4f1a28dcd871ad616ac6c643c5863a062c01093c5078a146c0a98d0d0ba6359228dc18b063a4f141e2809902ea042c07f802f244634143338cfd0a2e0c749e2818b078a02649118d0502ea00bc07f810b19fa0e2493c8063124e031c36987e70dce33b418e818b278a0f149118927013205d407f86210c2a0bac682838924f2146c675926119ff089467f49278c2a0e2430e8595012a372c68b8dc925d611d44934cff80c6487a675cd87272e34249338095262d146e1e28099244634140ba802f01fe042c67e838924f2018c675851b19c2024c0e292eb246133f606c8223242d0f161c486150c3a165493c80210cce19b469d875d1a6a34941e2927f02a50f162ba8095004234a40728667078a34e45e6c68316090c7618e8dd3063a343418e86670a2e2f32672ca7306222a1a5e6c18b063a2f34672809902ea008c0188cfd1aba16141d54cfd83160c745e68ce50132488c68281750046042c69e828700624aec67e8cf70756351c0e2809300c615b49fb92a707f61c3c68f8cff0f4e0af40aa92909a7b4aec33385eb0b0a35746868cf79a2634f467b4cfd99de34f46834ce5a57600843338d350a2e008469892a91a4e05c404a8d2901ca018c0a98d391a8633925e6c31d1ba60c745e692231a1a062c682809902ea042c310861525760bac67e828719d6356e6b08d479a2e33ec69ec2bd02aa48ea686c0210cce145c0a94d05a4be508a675c35507f2025495d809902ea042c07f922300c6031c36786d10da61fdc3fc87e70d761a84373870b127633ac676cd0519da4c549f34ceb813205d408580ff2446018c0e28015007633ac15e9228927702640ba810b244633bc683893b1aa133f604c8175004600bc91186670bd6036c111856d01ba17cc28b92bb0042054c67e8d611a2e372423a82bd151d33f6031809507f2052c6bb93c91ac52f360108bcd1a69339606386cf0fee1c841098294979b00840b885f31a6e0ed4239c3c7156d0c760c5802100c6034c06b80d907de102c20b841519ca054c239922302ea00bc07f810b0446256418e8db51a2633dc04a8155018e1b3c36987f70fce1aec373929f028a4f7c6ae431d83160364069847302ea00bc06b831d1627161c1034959a74a4f346b5495799ca018c6778d071aee00ec9f4431d81b2034c0c5847302ea00bc111810b01fe488c010841702a6102c67283ef00c64aec6df8093018e1b3c3fb86bb12ae0c746b08d17127633ea4abcce51ac6346467e893b82aa4a7a18ec35507de062c95d8021082e054c2058ce500c60364069847302ea00bc111922301fe042c6df8093018e1b4c3f387610c4218541758171076a36c418e839b0ada2f3469e926688e7008420b81530816339420a83ef019e036406980631a5234d469b8d3104d602540a583b5018e0f5c1ee856d0d9e) (q (ReplayFast.packedGroup 6 0x174a0c5c09b004232b40799329031607ce00e804b26ca08820c5c02122ce32b20b2d39d029a4e3c1fe86210c2a07cc0b282eb0b4e0f120b2c3fd03e603b404b814d010a0a3c03680db05f600846558165080e062a0f9c067010a1a040a692bb03460244010851b05f63364655816501c203cc0c5840703e6031a340c2fb1ad5174e6b480672441168604d86710cda493c10f434f881218020a6c66d0ce202140a6809b050e087c11181cb04c603b4012801d2576068c048834f01b6102c20a92af0b4248ac143809b043e0894939921e8b4300849158cac8a37021417d86710cda097c310861505d600846558d6b1aa235ec68384c3057a1684587414d829a50ca282c0e907ea031a0a6c0850a360bec333915d2576068c0108cab1ad635446bd806707f6130c2d38021195601ac333915d1af603ec0488cd901c2031c36a87d30f4a174c0db85190a7614146bc846b08d2341c6b9814d006245622e9d2bf22e1174636a80c68a37062c28d45a987e24c4a0c5c18b0b4f012c035922a83170bec0c545a1a65234fa28dc02105f632aa281c04f22d50f56025916a878b00843338ca91942332c8b18cc9057a0f520c5cd7707ba33620b2c18b1af5021604280210a3632ca042c085013609ec11180250a0605942c983c50042085610a8cbe8b2703f420380da8a37021404d827b078a088a0b2c085013609ec11180250a0617d40b280f5063905960108cbf042a05941ecc0fd0797102406d43c581ea0f120b2c6150c3a165401086671952332c65d916302ca33221e2c025063b00740414215804233041ee8c98810b00842fa93e3063a085403882fb1966363c07a8347010a06d210ac31d0bea4f8c30a80210c3a16541e28cb31b4a35646d08dab00d603d42ba85ab079608521e2c5f5063a0bec9f1431d8bea4f8c3108615063a0bac3338d6f1aea35446838d7d057a0f141c492010cce35ec9f783d58d062e3a1e2cd7d0c3a18543338d730b2a16a45c58b9b172e131426086810b4e16848a9431d863a17d49f1835707890e8e1d191788797059c0428a6c878b008417d8cb287474afc8c6435780da4cf40a6431d804232ac07a806d011107ce33386d50fa61e9497f8021195635d46be83fd1a4e35bc34184c30a0e14649609172831735f430e86151ae616542d493c08117014404540c581b600a40a64073809648aa010c18b248a01cc0108357031501ce0c5802126ea0314353925f24a601cc0fa879b1a7d01ce010818b0d4e33740628099051201bc920866706560cbc0d680db082e0b6c0398d090352362a062c18b0042199c144832f05b64dd4039927d0dd21d72010c18b018a0274010922302ea00c41ea80d925d90086062809d063a01cc05b80c1031600843338d251a5207cc693828506560cbc1118331057600cc2e883d483e70c740108d291a4a03148d18d31078601cc06180b70182062c0b880630c3a18541d181f30b2a4b941098a81254e494c35692a5076a34da1d1c073016e03040c586670ee103160c580c5013205d40179299018a02640ba801b005e0c740c5802102e21a7c28d925f24a607d40f48d3e84231f4c37040c5863a01cc05b80c10316008403186671a4a34a4062809b0d660a14111822506560cbc0df8d9c818b008403980b70182062c333875d0ee2349a039c18b00e6031410886a706af504c66e40c5818a062a108c073013a08440ba803107aa03642c9421180e60c748d1818b0042018c30e86151a4a34c46948269074607cc2ca84010aea4f2c454925680e7062c03980c5878a49146824073831601cc3338289065e0b6c195937500de174c06286d30132490499f81770d4e337492f81ad01b61bd4395821104ce33bc1ab83cb02aa25fa108c0bd031600840b88cf11ad6336c1ec8d890076055410883b526dd1cae68482671a0d1b4e0c580211a4e099c9ab45d3831601cc3338289065601bc03185d3013249040ba933f01fe06b406d83ef0da6031c04980950e551b4e0c5866705120cbc16482bb00c61b4c3f386e70e7633cc0a2473b8316199c144832f0592008468546a7a48a062a2e9c18b00e6199c144832f0592008469540738316188430a8073078a488c6829369272a0cec17343c581ca062c010935680e7062c0398265078a488c97643c58316199c132832b0042349413493451a5101ce0c583c5013205d401792990ba60c740c5802102e2018c039873b03e6146c20083fd0b9a1a9c10992ca8e770f1434fc18b24460a3497645d3878a062c2c982850ba6024c04a8d748ba700840b8831d03160f142c98285051a146c0f98063018e1b3c3fb86bb127616ac34f8d608b27488c976818a878b0c740c5830d004234a469a8d25078a0ff41f894431a6d0f160108d35012a062c0318667018e495c369875d1a4e1f9c146870b25ce0cba18ec18b0042188430a866704fe0cac197833b269a0b9a0c5c021063a34b404c81750062062c1e98da48317008418e873b1a5a02640ba810b19ea055407f8023005e062c6828171012a0f146ac93751ade25642d58dab0516164c2e981a91b521ba620b8dd28ba7018c2e980c68b270fbc1fc85931b41174e03186d30fce1b9c9ef8144878b008418e873b1a5a0f140d48da9287e497ca3143c583160c746c080210e7634b404c8175021633d40aa8d05253e1aec3fb86cf04d2) (ReplayFast.packedGroup 6 0x117a232c62f08c91996315866482e702640b943a780e20e9a1d4c07107511cae1e1816082a7068c0a9471d80424bba38cc0f7251d1c5602891708e270084665470f80423322385c02119891c1e0108cc08df7008465f46f9804232ea37ac021196d1bce0108cac8dd3008465546e7804232a2370c02119491b5e0108ca08dab008464c46d38042328a368c02119651b3e14693428d931c4c10c46bf844a07a2353cdf502f2379234fc72f0d031f6438e45d381ca4a7a2d4c30504b5031e98380c68a37086438a87190ff21e9c39186cd052602941988c7e89fb08a41138edc83e7012c036922a818f031c0f99063214e400484385a709fa3c3a282d329206113f61348091038a08a410c87150ff21c8c070829483e707cc28d8ff083e709ac2d384fd03e63e9477882bd0a03140499490188a0303841d2c067038208bc8ce81f683e707cc17d8f8483e70af40e2809300ce09ac17d8ecf04524b520bac53322e9031e0f9817520c6429c80090871cce3f1403382690122071407281a1018e05640aa91011ec203b41d240c7818e03940e2809104d2141428040ad812e03b405645058a0a06447b040af812e08940574505820e03940e2809104d2019c01d929f0d761fdc34e870725c600540fc83ef06960e5487c8071075514063408097044a089c95990308757019c28083ab0d7615b43fb92b08a0301e401f935d21ed031e0d080e5038a0244134806701da031c0ac815522023d841d2c19124360c74112910304321c543fc86d10e46141414990ff066214ec0dc40c7820e068407281c5012209a4033850125ae08642b687170e2a1c643f387f90f4e1afc37386d10df24a7c03c8081028e031c0b78f61006e0e3c1f78177025e43e401180310749140607680e50122025c112822710fa40c47b08055253e02ac35d81770fee1bcc0b7417589fa07cc0ba827500ce140470b8ff11fda3e140728093038a069c914923b0e1605543f38f370e2e21f411282188a030bec0d18275012e41dc7d28e4501ca48ec07681551e8a06449d5431d8a6206da0f9c69f03e60c7227ed04d05f63f9a0bac2bd02ea3e1218ec69f0ba61a7c2d4818b063a146a279c34b072a15b41f790b1063f01c41d5431d85f609d40d180911f4a391477880e524760564849831f063a41fc01c909509e61a6432382f289e7039428081a304ea48ec0ac909300ce024427988e50a76424428283f50d9e08c494187f708ea15b435d908d00fa0eec1d3835d21150c7e13a81a301220cc418f9095063b14c418e850e863f041c13a806703460244280831f0e8e1d2c3f387a70dce1b5c0a484fd018d140613a850109fe08c2279c2750d4e08c428084f317251a9e27f84f117251a7e83190a72002421c7338f0f04d202440e280e504521a0697b82188ba73f9c7f88ecf1fda019c13a808f04524d222d4c1f31719146e17d9076878b198c25d43a38a62145218ec06707de104c20b9283211a15d484b4215a32214520f9c1f31fce0af47c241f382ea062e17d904c82eb0af417d8fa482e31d343b94161a48a01ca043c7f70de5020e04780e1045e010c0524073810601cc04c802102ea008c00d918d197e32cc04a9241030605dc92f92230042199c6568ca12656326464e826b00ca069c0208087014a1b243fc86d10b52031c66083fb22ba3322043c021044a08a49308caa8107020c03780730132008492f80f902ea006c2ff80870429053604c83d8810701cc04c81750036008c07c92230c4218541758021029a020c659414d813205d400d802301f205840b8814d010605b60108cb0829b03e41a3808316c200841e38cbe80e701cc0a68d350042328c079806f0106012c0288cd307c234ba0a6c14d00e6008465980f31b4a01bc041804b00a2337c1f08d9e829b0bec0a6416580de2c4a0a6c07326ea01bc0108cab01e635d4041804b00a233641f08d70810b033c28b4073829a01cc67393e3004207cc6514073829a34d404a80851a5a349495d80731a52008465186710cce19b499481f31a46349c12d822719c901ce69681531a52019c69c8d430042328c03583312652348c1e2807319a5054604d9150829b0214333866d029a36940b2927f02a1059667381519b52130c0108cb3265207cc6c08d450ce219b46b7825b044e29ea0a6c14d010a19b4333927f0042054465f81f3286505460a8814d010a00840b6818b02ca0c7466481f381e601ac04d932903e6020a18ec3fd2576068c33384c30d0625141d1809100420c7407681b5037a05dc0c88519193a141c08187a902de1d3437d431d8cce250c2d0932b019a031c0de86d50a321f4c3d285068317062c340416da576068c04880210c4218546658d691baa01ac03384c316c24ca415d82eb1a9e45e40e0817703ee1c3c3d386f902da05ba0a8c14d010a4aec0d1809100420cc40a88cbf1ac2361c6e4806b2652019c90c8d49078a01cc6714151810a0cc40a680210cce059428d831d1952359c03584c30d06250c0398150863b146c198806702a2169c010916319921a0c3338aec82a30ff40c5809b2576068c04886710cda168406a80cd02a24ca4131831d04410f1611780e1244105460108cc926561a0c06386d50fa61d2418f82bb02a20f1228dc18b06624aec0d180910042332c6ea806b2652486428d807319d1146e6a780e1045e))))) (q (q (q (ReplayFast.packedGroup 6 0x954654c19701550ba60768c83044a089c71280550156065c0cc82e8994b1a4c28a42e9997a1bec1744ca38d260a341964c99993208940258ca181da4bea64ec74b247e1d2264cc2bf1907071462ac267051d1e462b483848ebb1e443ae4b9ba38e131a5cbc05501e249425c9c331064d2e3e07892fa971b0d741c24b8b838600f45c2c219285e01e25b0c04303861b1e052935b0431107616582ee857f099c05782bf1dce08a407086c71c6e107482c4b13825212140a3441d867a3b9c01c806301262c4c9c38f9b05de0be40d082bb0cc641bc0ac87490dca462497486c10ba2029403d8177083a06d407d906c96270cf477380391e8605e405286cb250e0bbc4acc2bb05963e6c0aa87488d8f4bc47a181790082029436392f30432070c9949012928b19ac3ab83349287065c0cc867a857f0afc057894320b10d861b183610c51250e15d82cb0fee3e6c7a185a71c6e03940aa803b127701e491c8748924f20140cb819911cb19ec405c0550ff9201602a80ac8ffb095c97d42bf8b4e38dc07280af0ffa0afc3fb8f42857f0c3415f93071f350afe01d81030342055403c86bb0dc605140a3864505660afc3ffc7350e511ff60728267044e070c147d2f7043102be057828e8a03159c0f5438f809a459a1c5c79b0f5e147a119c269018f0384021822f0fdd02be03980c703160e2c7f680af1de20e3c84382bb0a0208cc72246bf81f610a21c8d2690ba508ce01c80e10346024413480670466085c3618cd100fa0fbc20e909101f610a42999095080617cc84b4233834609a415d81f703f6003c0e090190d7e00e4070809104d2019c1c8937d25d249541194391807203841c886bb0d7a021c974823382de029411984d70e1b1d848df82b287230e4403e46bf82ee05e44058f44871f421c1708fa5057602440d185011c8a0384134923b02b2424c1c787e510020f121c7c2bb01c209a40d18091020e1404722923b02aa3d1401c838f0382406402c8159212606fc03386bf0ada00e407082bb0e1a0cc43fe8177251602923fed3b1037200c44008531074e4c5c84a847521191c3601c80e124421fbc4008177100a06e21c7c06703ee1c3410b91890d8633440a483ef00fa1aac1c7834b0ffd140613485008717062c13480af00e6031c15d81c507163b3c11487fd0431202e08493b0900f4bf43a5438b838a09a41c587fd8e2e4bf40fb438b84320bec1148f0e815f02bc14742e98cf6159c12b81ea851f41dc85382fb1fe102be2d3818b00e6031c1748fed1c8a09a407287fd00da03b484381a30122019c15d87f71e8a040c01d838b037e070480c8055015a05dc147815b20fe424c05787e5100206f4402c2ed097502be02a80ed01ca2014057921e900b03941c8807d0d861c9c40081bd06621afc14948018a6214ec84a83f521210e461f7856d07220ea4846428f8076040c07680e5210e068c0488269012e019c2e986bb0d7a021c3d886dd02de0fbc09480db085e1354147880110071ca41594801a38e131c1fa85f321210e2e3fb8f4500760394134806703ee1c2410b86c319a20fbc03e86a106960e2c3ffd18f21191ff684381a305763e9491d81550ff33d143fbc053032202b2174c18b00e6031c0e28269057603b43fb874b0e124b4410c8225044e0ba481847f7857603b40e282690e961c24968821905f608941138fe305d3015497d42e185c2186c174418b9fce062c83146c984ce1b223f7c08f25191f9e03392308fcb019c94147e380e2461a0a5c3f902951ab603486ac8cff025433f423184ea08c23f0c06926691f7e1fd92a28fb701648cf459380e2164a3ecc3f328591f5e13792d68fab00848b147d380b207a203ec06300f901e6031807880ff018c03f407b80c601ea040c063010107de03381f68433024c10c416f812205ba1cec0690739029604780a4873701a41cd43a180d20e821cfc069073d07f603381fc83f3019c0fc41fb80ce07ea0a4c0650291051e0328146828b01940a243cd812a0f323e7c7ef0fbd1e3e3f7878e8ed71fbc3b547b78fde1eda3b9c7ff0ee51a963f386a48dbf1f9c36f47b18fee4f4234ec7f70d391d663fb87ce8eaf1d643ab47458eb21d12399c7590e651c7e3ac871e8e071d6438147af8f621eba3d0c7b10f411e463d887908f0f1ec43c347778f621dda3b7c7b10edd1c063d8870086b71f641ad47cb8fb21f2a3e1c7d90f851dd63ec87748edb1f643b647b98fb21ee2357c80b0d5d1f1640587c48f7f202c3df474d8e9a1f5a3d4c74d0f511df63a6877c8f4f1e9c3ea47a58fa61e923cbc7d30f2d1a863fc86a08e0b1fe4382466b900e19aa3cdc8050cd51dce3fe866a8ee3200c3354761900219aa304c7e50c111d763f186088eb71f8430446af8fb618221adc75b06b5005635780148d571aac00a46a98d520052352c6a500291a8635080148d3b1a7400a474b80ce4aaa3a4c10700ca48323a3c40719051ce633387388e77026c8d9421b8136086a120c09b048102ce04b80b2840b01bc10243d3813a0f4a106c06f041908260378208840f01bc103420b80de082a111c09b0445087604d821c843f026c10f42218136088234dc6670d351a5e33386968d2b199c34a46998cce1a62230c62f08c1022603580888157025c05540b1812e02c22b5c62d0ad5119e317846688c718bc231445f8c5e) (ReplayFast.packedGroup 6 0xf561ea804487b309fc1ec4cad849a4bea057c34d0735011605780452139329603686ce808b02bc022907e98ab13843354b6188260c7a1adc35b0eb52c4e14691769003104c1d44045815e01147fc44f3a22a457c890439186ba0afe209918e815f02bc1c882bf09e6414236fc22b16c113ce83b8ff11df60cf44008e4f01be00e436f8f4d270e3ebc0d084f302b22c4a36fc6df02aa315236fc26f038a019c19e86df18ab4c6c7d746df82f2040c04881a10dbe2c4e9b090ba8dbf00e406f86df25722c4c85c80fb037a14cc2f990bd080642fa589c3bf19d11b7e98c86df250e2c4c03d46c78072037c3634801867a41dc1378efb01e64ca497c81bd203e09640bb84e904562d8407190b9241614ec97890bb215a3d34233844516691fe60e882fc883b4e1c75442bf857e0e4420e8fed1d9e071411480e118a9107615f826900ce0e4405780451de203843fc8e45083a200498d8fa490030cf404881a102aa05647a29093261a3bc401c909110021ec435d807d07760ed4845908d00b64eca400c3ef10020fdc1fa9097194a425220ec7f91c8a0cf40708269195a10747d24cad807201e435d86e3067a024403381a1020e24ec0a387b1057632b484880fb037a2004299909308d64252656c3f707ea425c65190948ff30cf4070826926524be480c8177038208bc02180a5195a1b2a15fcfe7057e41321c8c0af0b4e1bec1c890510ff2393a675c407231d13ce048810704de071403380790d7649643d8869d09e64b3a674c07b0d761ec434e83ef07e60fdc1a590b1217e161418f47f99fe241dc98d87f71f5e3d340aa803b012206843fc833d1b0a32dc673c19703322e1265bc0ed0369320e2038428970b17e433d47f9867a03b404b90b901ce09bc03380790d76332c3d880d519050e462d380af196e413472287f907224244078803b1fda0394048826900ce025c19e931b1f4a06840aa893b0ba60aec35d87b1170a425c201817521292e161f7828d01b60cb40388693211a0ffc84a439181ca3fb4048826900ce025c0768b8526363e940d0815507212e165c283f300e2423212ac25704aa19ea0cec0f1033a4942670c59d03d5337e1ae918e99b707c466ac0330705334e3d886d90d761d9c03e8cc9800e0e6a660c62b0cf532de2d380af061a011470b87f71e6e4c6c7c2815519824c42659c4750291320e1f783f701b60a3485f4b8587de0fdc06d828d212d249e222812891cb332419346a98252084610886a8815b06440da4045815a011415f80af11ca033407d80e5038a2e1465b8c8301ca0714133833d270e32cc03380931e363af40d0832b064e0aec3a5821719a20fd41fb89271e3d320e0e28cd319063c12669c1c519063aa40aa931b1d79320e0728cb2970b03940e2826719062e1264ec07900723c12641c0e504ce0cf466586bb00f202046418039270e3af478d8c9d077e0aec9dc8f1c9997071492c8cbf83ee326615d8326990703942e9807900723aa2472c0ad008a0afc0578c8311c92e16782822900722e12641c0e5038a099c28d8c831e0a07140338093067a4e1c0de8ebd0a3206840ac8f1d0a7614c478d8f1f07ea33442e882170f4a07dc15d81430a1219f41944c83838a146c782833d270e3af465f8c9c924f1a4c79048e5815e02b402282bf038a146c75488e505761d2c10b86c30ba63c140aa82cb1d79239615f81c5008a02bc28d80ad19763c1228dc0e504ce024c11480390a351ff6349832e851f015492840ad808a0afc05780ad051e03b407280211b2632644939026851f03b419e81bd036a13a40c88197051e4c6c47280550ff92396076802102aa345447247fd81da008467c87fc851f03b419e81b50322039414781551906089c38bd31b1f210a3e07281c5051e3cf227ec41522bd02b627e8ccb00aa33040e2806704ce024c3fb80ad1eae05dc38b4ccb89fa409c660c0e504ce089c5c544fd81da00840e28267067a06f40da84e902ee06440cb84fd1016330435d925903ee0aec33d8cc58c560bca660c0ed101606d40cb8191037a13a401085d319f219ea27ec1c500ce099c04984fd044e3cf438bc1030ba600ec35d86bd24b21a7436e81f7259e151c0948643056610c4364c6af0e5113f607281c504ce2e2c10c8f3d0e2e4c642e94045857e02bc02286c901c2379478281c504ce0cf499484fd04321c5c656d2fd19811b260e28267012632b46f282290d91201e349832a85d3201c38b4045808a02bc17480e90b4e3a143fb8df5198a396a3fec7fd0cf53316076833d037a14ec7438157198933261468694998b4c6c7034cc183ee32fe15d82ee8d930864364871706624bf40fb82bb05de396a022c04501c232fc6f2932904b213f44cb4cbf808a02bc15f85a7197e03a474280dd1cb632f437d833d1956202c8b281bc997f07141338e25044e086438b92fd03ee0aec72d8cbb867a0bba3ebc19124a11a9e6ca8d930cf509760259250808b0afc17481c500ce099c0498cad1bca08a43eb82190ada1c5c9c9928725fa1b340fb82bb04ba483c70381a1020e051c668839907de39ec18f834b06ba1aac0228e7084bb3794353825d1be932b69948cac996f3c14659c22918a932c60208179014932b60e284fd18a9097602080a484b3097433b825899330714147c267044e0a3a174c2bf19320ba2655c05501da)) (q (ReplayFast.packedGroup 6 0x1fc2ff8f1a80ff1fdc03f40b9868e06e4662916480ff021c169818b008a34dc07380b901ba34f47ab90e704fe025c2c980b9067e332c35d803b00fe040c36d802101ba34fc0bb8d1702523eec6c990dd08820c9c1d882dd05ae350c8694d3f867e03740dd85390162094c12886a69a7b0cfc13f8ccb0db61aec04b931b1a7a00ec03f8d3f1a8a05dc6a04d4584fe025c2c9803b02060cfc0108d17025234547e8844107620c9c7e582cd058a350e02b83610701350613f833f0376109445680da9a7f4c6c68b8fd69a7b345c7974d37810e0b4c69b80449a730d1433d42e985760ba269bc0e70bfe34aa691cd23128534be0cb867a9a5b101c18f4d2b85f643fa169c08705a6327670b879181ba0222169c08701ba062c02282d3193a45a472d93870f21348e12992fa993b037464e8d2304fe037419f91791a3f06f42748d13833e0c241554c9d8b4e037469147919a2e381a38bc46b028d1a7e3e7879d098d10e69788e5a85a7021c06e823581123412043c045010e10e411a82d320fd1a762f18694886309fc07c8d2a85a70cec13f8fed08623d149c38fa50d3a3bc401c82d28d3b3d149c38fa5067609fc9ac9019007a0b4a218cfed067609fc2188d1f1f4910c601d82d3993224ea11ac08720fe021c0c58439046a011209dc347027606d211ad08705a63bc401c80790d7a4ba434f80a50b8209d41488431061e1a7411a469f82ee03e4a2942d3a10e09d47f681a327b63e941a38977061e0c444ba898b05a61a7480c935905021a5a34ec1c1275e151e91781f6887301140438e45083b03d4044423585661a7c11a41f38bfe4242043c18b008a07cc043841d08723b3c01c80790d763fe4137827f0676332a21cc41d1ff209fc19d93591fc609fc137869d275d107621c841d04fe09bc19f8790887310742a3827f04de4ebc35d833f1995107621c81a104fe09bc19d8ccb0d764ebc03c803900761c5c20e8ebc8e2f0cec13f93590e2d10e613781c500ce10e464e80f904fe024c6898cd1272608641128d2b867e0aaa689c5ff0bea439c1fb90ec993b03e419d827f01260aac112821925a24df45c586c702ee0cec0da4b8b8bfe17d478d83f71e411cb639682b68f23332c35d8c9c887309fc137833f08721a7666586ba88730cfc13f93af0871151e6569026887303bc13781c50126019c9ac82ab044a17fc2fa8219207e344c82043958a6606f2043c1f3010e01140c5839508711416017812e88734004767803900f21aec92c874b061e3fe4218c34712ed0e56800839508621aec9d780791fc600ec96e81911e6d10c692c83190e950f562ff900887570d0433d43959ff203bc800826f27b63e14a2981911e6e00ec03c86bb24b21d2c1b8c2bb260d0d6e1df807b02d31b143be842282c717ec33d413b837a13a40cf824b03d6167417c408783e6062c13781c50126019c02283d50276021c0d1835b1e1e00e403c86bb0d7a496497986dd0e96086415d816302d208ac907869d20623d841a5812908820dc487b805d0f210d6e0d1826f038a024c033850510fa3d84081803b00f21aec35e92590d3a1b743a592cf0a8e190c0b181290862182435b82c0810f01140c581f307aa09bc0e2809300ce0e5417d8f0f007201e435d86bd24b21ec436e874b259e0aec3218087241e3d82043c08706b50e56022818b03e60f5417d826f0a0a01b413781c50126019c43e8f61020600ec03c86bb24b21ec434e92cf07de0d2c1ca83ab21f10d6e08181790d3a05bc0948547072a10e41b8835a87ab34ac13783d524760af486382bb05de2e2c695c2fb1f892e2e137923b057a0d1c8634505844a09345c5903083e7062c022850503e6385c07a827f067e3fe497c917119da02a415541f381f207ca694ce071a3e396a0f9c1f31a47345c703931b1cb5344e96883f726f932c6689937c83e707cc04f8ced067e09fc13781c525e20aac112821927261b346588f5699db0cfc13f932919d9347e13f833b05960c9a0f9cd1f03e63c148b8801b246532fe13781c50126019c95c92fd197d34860d290ea9a3f345c68cc5a71d79345e19f827f04de071419382bb0e921b94689c2ab25a2089410c4505831601142828e1704de344c0bb85a71d9e1b7c2818fe29a2745e4685c3471ff114160c58cf11a1614146824d0d85020aaa282c26f0dbe0bec2824d0b82f2341417d92f11ec1341e17d90c699e333c4682c2fb1ccd33e603680da99e3169c4acc2fb1e1d0f560d181a11f89062e022904d19e2011482683d519f23b9c0c58959067e03e471b8d0504fe037c36f8d07202606540c98d0a8bfb17f433d4d0b9ac2357c155824f0cf525667f38e3712b23d0a684c5410ab9256668280df067e03e413f80390556089405286cb250e0c9c4ac90589a0f03e419f81bb1a0a09fc06f80390dbe404c68386bd25d24e640524d0781f235846af807b0556093c12591650cf641b429b83bf20dd34160bb80f919dd340e13992b89a0303642144cff85f6418a67ec533037533e602280ef1ac241347f38d5f19f2065c0cc82fb20c609fc19f8cfb8556094c33d4cf9808a4164077945299ef005c9284cf580a64942656c0ef00aa32b2679c53b22f533be19f81b487ab3f9c02283d519dd33c613985f520e133be82c80f5209a0d1c99482fb20c609fc676d2f9055633a618485c504c1) (q (ReplayFast.packedGroup 6 0x183630687ab0a41350e1b2831e9a831edc3e44d3f8b8619ea69ec62b070f0c242e2867a86ff0dfc00f83869a6f1e1c3cd4d3389ea134c29047d78b6e1f5a695c7810f6a155c30384469a5313fc267430186220c022d8c5bb0ff61f142d84d2386260b02690c7710f9616ca68fccf10e7e46fc15a4d198fda196268bc73d19e134563c084f70f56147a689c4f50995343604880950b1e10bc3ce87830891342e319865a9a0f0a141954d058a96152401a46df89be1b7a67fc29f28bd33f63d18cfb8e8a33c604880930605163e26a858e99df17942f18cbe99db179406d4cc5a6aa0cd265fc1af01b532f621984ce82ff049c0bf4cb1890e1e9264ec30d06692e2e98786fc92b31fec98783028fbf0a9430047d7812a024c2c847a5a45a196a36fc091011e05f2353d36b23ca1e722edc409084e036a2c8c5430b65163e21784cc8ae7019c3b292b5042e4ae400581f88adf02541fe87b08a13025c07680da8873006c0f443cb80ae49421b4c05903dd0ba607d8cfc85af039c06f80e51df90b361ce8bc700f907ce07d83ca8317019423a87df2316052209dc13b216a0ef4855413b87620edc85740b99e4215d478a408781ea022a03fc1a7057a0512022c04500fe021c83f841d1c8a0d1c05c938505f23e943318159212502e620e8e451e8a056c849834726c102b602b92fa810f01fc02280870276037405680e701be07cc05c8ff901720b340c58f04859b02e46628f051a0e025c13f833f19f210940de40b980420d1c1668ecf01723cdc0ad930b20150b361a38021059a02e416b8ebd270e256216bc15926163c7205cc26f038a21f40c8822504a6094410c82e901710b3616681bd0a764c6c3eb42cda616332a0f9cf1b21ce370c010834703e63f5c0aa81591eea44bc43e819104a609440dc85370cf507ce804931b1a5502b60f980ad087107ce0568ff9015a04ec06e807f008a07cc16682d719f6341a166c53b1a0e08d619f81bc83e704ec056856f015a169c72d40ad8276327409d80dd015a4c6c11a40ad815a17fc02240ad815a04ec02281f31cb6169c2b741f383e6038c1a380dd06d206d40de827f248a13a41958531064e0b3434a850919da3792284c5a7032e32f42f8867a815b04ec03f80450a1202b421c456fa1ce038c78240ad81ba45a41a38e8501c602b46f2450983e6038c284856f02ae3a1c2d38f1c8adf346470345099bea169c754436983e6038c67842d7a1d23d5c0ab8fba849f163c2c8862882770da4010808704de01fc022813b05ae3cdc6858d3301f206d40bb8191032a064c1278ecf0dbe3f8a16bc0f902aa056c7fc8f8520160d1c0de85190a7614c4804900d05ae4c6c80042d787ea09bc0e28067012606ac66885d127261e9c3d28219044a0b5c686900e85af06ac34185db0aea15bc2b985070a1210cc3ae847c8277011403f808706d204ec07c82d704fe0cfc0da819503260cac5c586a7270a3eea2a8c5510c511a9e07c833f037a09fc0ac86a721d214c4193864f0be21a525c5c13b01f20cfc0da8193032a06440bb827f004209bc0e2806701264e1c67781a119620cfc13f80f9036a04ec0c8817704de07145c542d7997e03e4010826f036a05dc0c8819503260bec6d1824f05ad2e2e15582250d8e2e2a677cebd1a2a1b7c1278f90997f0d1c683418b81f2062a09dc0f9027632fc6628cef19f709fc19f81bd065614cc19385f705ba1a52677cd07197f04ec07c8347197e06f429d931b1997332c0aa815b1fb1332e79781591eed32fe1a380f9037a14ec3ebc7d702b60bec880413b81f204ec665827f067e06d40de832b09d2344c662827f012e33e41f7850d1a4209fc65f4cc5998a3eea665c13b1a0d33160aa8f56827703e41a3813b04fe06d40de84e91a2603e41a3813b037a09fc0da84e900424c6c0cb8cc51a2a33ea662c1a102aa05647ba8f770a6232fc1fa8f78827703e41378cc505f63d84787817902760b5a662ccc5003600dc02b82fb21fe3d8487b815507763f1403e814f0d760aec92c874a998b03e401082fb1b46348ca2947d785f63d823c8c2510cf51406275867a86d3021c137807f008a03e41b4850101f2107470b8df51a0a0cfc0de853b1d0e055c69445938c9e1a521b4c04501f2021c13783690a034bc437d8e17197a164c0da8177032206540c98de50dbe3894127c67b049e14022c9c33f1a090da6022808700fe0da472d804500fe021c1b48ff9008a01fc043836901f2164c2d38d0704fe0cfc68f459381f233bc683436986d2107470b4369868e07cc07c826f038a019c049841d1bea06f4682827f2636381c0d081571d0e14c474483f519610b5e78786df206107ce742900921ce03e42d38ced1a5506761b483670c51021e0438e371ac2357c03f804503e6039c06f906d1dce0b5c7a1887d0322014c1298251033a459469c81b885af03e40ad905920de0d1c98541f3a0b2021c71b804500fe3f9c0f98f4305ae3b9c1a380f91ac2357c67f827f037a06d42748177032619ec2c99013049e0aaa2c9c6df04e617c483842d7868e03e405641f39fce055482c8f9b05f64c6c8314087808a3f9c07a85a705f6418c676905880ff0114043807f05ae391407381f287ab48bc0fc42d78f22021a169c19924a101fe043804505a6039c03f83d48317014c3eb407f810e0b4c06f80e7008a) (ReplayFast.packedGroup 6 0x210c41b82131279210e1868db90c8e19942988698906f034404d82fd0e7e1e0c83d832f0c8e199448c84b11216210c27181211bc9028629181b1014220944678877014620dc109895c906f025c04d8eea8a470284412809d013620dc46789410a462572437c54522a51ce6326873890a308bc7754837904a214441b80d3012e026c04c88c30a1e3c2c7ff908505f608a4866833f214520de4288825106e224c48c886f013a026404d80450986025c76488c3014621aa449c9191186026c04c821310d6059c7f44837912613ac4128851117620da464c5b91b9d224e1838851117613bc31588930cf6209406885ed0bf61a5419783489177191c48c891f09ea24c2428c8251e360c1c42884ef1176191c34a88c90cc9214678d8307104a08b406988510c8e19942878695119312d4315889309d646ea428c8251b86034c068832f0a2a026c04c8fff219a0c6c17d885102863ea245dc8bb126a13dc4a448bb89e213fc4a9486f81a200ac102482d86e634da116c22d11ba237c45d88e309a6236c278882d091e216e6b88520906f12d4332422d904a23740d8885b02ce21bc45d40a1904a23240508837045a24a442d4cb18c6e32c2494c8dd120f059c437c0970132028c764422d9b86209446480a1106e21bc11685c109ca19ac3998907056908b60688097013600ac04c84d902ce3fa47648f81045a19ac3a282ff057a08147f2486f90de24a431c84d7246d3bf62df894d8cd61ccc6ce49118f0e111a41bc1b1013a026c49a894d0a47084c1e3907e8143232444980a10a46244441b4d9d83c20aca488c91110de208426991570fd61dcc494c5bb10e5244604b8099060e13ac0cf811b1222134c8c084eb060e16d48fc49119dfa210a41bc523106e136c269890a906f146441b8499125120de41b85bb122124a689e87eb111317043b945238a32216c18388888143232426f80a111c61fec8e388dd02ce4dac46d40a19b86209405088c88633143c34d40a18c72137c04e8097011a026c04c85c10f361dcc3d787eb22ae196c246892909be084c0ea8fe91f423bac83f8319062e02846ce83f107f6148a70bc5c9061a1a5a464cdc31176385c45d88251b86232427584e71e35232646380991056232442c81671f02050c4614f1b819206da464c09701320c1c0d8819f1192046c77ed1ef22ad3bee8f582b49c2f20ac01480190136026445e8135024a0ad439487351c2e230a763c2b50e661fd432d4ec38b722332744c0970032026c01581ef04c1399e2ac8dd18f721cba6e0c305012e026c1528dc09b8b047c15a488991c6237c4168889056a1ccc33584d311b924361fe9434920f047c42148d786364512451c5c10f49209641282f49127034404e8667065e01ca42bc097013602640b380a31b8a3b1c1138ec4906f20dc46b890d245a455a412cdc310ae0c1c19e81b11ba20274183833d00e606c41a3862b012e026441284eb0cf6067c08d85b5056a1ccc8df889309ae19aa449c5b5126a13743b04825812e00a400c809b013204d40cf867509a2097c44e8825120e228a412c2b51126049441249078e66241c74481251cce22f2744c7331056399e2e0866a9c9f0f1c2634907904a1cc43c387290e6a026c04c8e17120e38de24d8df5885e11226e8c82d11be222415a87310e661e1c6e888d70936136c224842f11b9374604e80730c5613ac33d88dd0b6a3742444c0970132046c092819f09d6235a42bc88910ae047c4124889805200640978dc301360264444885b10420ad439487351c2e21aa444cdf51111385e32281431c6e0b026fac029003204bc6e180d1005608146fa809b01320ad43948e171c6e050c15e891902ce3cd271bcf2905f63c9a70bc735261e0bfc0b389191c0f19148e64df58132210c15a81670e523c9c79a930f057a0bfa6f2c42d091211226eac4e30c8a050c244812108f647042244dd3878e40626e8c4d30cd5373e2a18213078e16ca6e5c4491b930ad46e3c7330f11371604b809b01323b0c7ef82291fc1370e014814e8afb15f43144dc18b8a097a6dfc7710f72155a6dcc94906362372407c019005607ba39bc737101d36d616086b70fe9238e2dd88e29a6f34dc2234db1850607341034da984fa368a6d3cacb06ea2aca0eac5bb04261fec98782fc83a7074c0ea86289b4b024c1338cd09b4707241034da1971e0c249284d9f87fa0d542ba83a09b3b041c6b54d9b812a0fec3d84d9581de08f497d4d938c761a1a6c8d0d7077643ba6c6cf5907763d4a6c5c4150751362684d90c50d4309fc19f8326872f041c0d0806526fa4ae498b86a125fa0e5c0fe4d87866a1d446c2d1eb0565202640487e89b07453c32c4d818a86157247bc37906e623da6bfc3dd07ae3a926bed22d227935ee75681591d2935e617786649aef03ec0768eaa9aeb0efc1dd8fce9ae7016409a4d718f5e1e6a493c049124d175e2d585d69adf026c14280da9adb171497d4117822e480a6b5c065278d35a602e8d678ad207ba6b2c05d0069358e13381c3044e08626b0c111029d350e2068d429abf0a141934d5d84a603bc97d4753a37e1d4a6adc1950cf535662a085589aa710b424184488f7f1efc3d94d49885a35226a8c54125bd353e27b93271a9b14846a5c7af10213526241932708921e0c4074d4789ce19ea6a2c4e708bd04ce09c801b0265)))) (q (q (ReplayFast.packedGroup 6 0x393280fc0cb002e407a837d2fd03f132d6038806b198632e41d78cb4a01b035c9504e3d81aa01ac0128225043a38f46ec82271bb539b698082b49c7b08a41178e1c998f009c00b862f0c5a0e1246cc07100d63a447308e81075e39dc46c892b804e005c22e838091b301ac0388e811d220ecc7468e6d00de38f43878cc7019620e4254892b11b206d40c98b849cf33df46fd806b201a39e429785351cc201ac3878cc726c217e48374e79a01a37ec03590971cf23a341d68fa91ced39e62988f7c9c8350543744db987e601ac8538e4104de17b47e28e791b7239c2853c0d5004a171410e509d8046005c84e50a381aa032c01180170556426c837909d8c5e04d284dc0d700d6009ca14872b8e561bea6fac4d51be9425e806806b00e23df42988e80a01b3df4038900d07760ec429d8531224d40366fd900d1ef9425629d911a9f53116c7d45091804e005c1c0500d8046005c8a18071201a0ed42989110a01b14ec298911a8467032c03881b7037a05dc0c8833104663c627ddc07100de41ac7dd90689ee340e41df90369bf7403444f8dfb00e201ac6f990911eda0efc7b785311ee142460388dfb1ee214cc7be508d9b422e127bed00d113d37ee806889f1bf60edc1da8f7d0a6614c47bd507b8046480a7becf7f0a763df26fdc06b1bf641ec478882f097637e283dc06b20f5422e0e386aea10f195c842c6af0fd141fe2368838a0f714c429990779bf20ecc6fb50718ec64ad48c492b90012051a806c519201941be01180170cf60c1c097506d8a8616dc2ac50638bf619ec1a082f8a0a309d49ed504d80de41cc13480cb036e06f40bb81910662031c791503f8ad20da2806c8f1201a107c81f5041a3d60ae281fc8f11162197426e91aea063437c813c3b121a9407e0cd80aa9eaf15a47ab4cf7819633da80cc027002e0e0c69fc62d1a7d404e40b87b0a01f18cc3424fe991e23fa4806c4a3091624aa805c06f00e201ac71a827704ea3a0c3498e649fd301c47bb806b1fd239fa804c33d03793f2e18891f09f8b035c01394289eef0ecc06b8fe90a1e3f12346c06f00d638ec0368e0b0c9e1a3432686911eee3f2c7355001a3de19727ffc027002e3fc62b283829fd323c425d4fe7903635aa7f0cfd71cb123c64788fc09fb31e043d58f8189b614827a6c013000a0b32478c845104523861dd8fc8910b01ac72b485f80e2217c1da83bb1ec5217e038806b1be60eb46f848459fb201b4442866300de23841709215061a3d3424088450c56035c28a8f8111ea23b4481863d264e20443d791f710be0c1c275867b0b6a23c435cc4d30d713e067c0806b076a3982470c8850cc621147ec88e1111e0ed41dd807100da3ee4868815508b63d52470c8e111aa3f8447648e1910a198c038806b112a3f842cd88e1072639627f0c143110a198c036806b1c013f6625a88849faf0ed41dd90d09f970af44704fa18b8e19ea442c885111d3d86092844e910b01ac417884500da3f147d08fc123ba3d848ee807100de01b41da8fd520d60cf487e82bd11093f16038806b1d220ed48954fbb80e201bc03583b3077e38d2364c6c905653dde038806b1d2615d473f48459f823ddc417c82f108a246c25288ec908b123c24988f4905f2114417848b10713d867b08e0a9eef3eec7bb8f4500da3f6c1768f60914f0e4c4534e6d80e201b40358e911c1a11b474048d985da236419e8e6c9f83032c0de4fbb9eee01ac7d08e611eee3e84036807121e6438c7e083b708da23b27d0c0d70cca191c28a4f7781ae3ddc28a8fa09f5f07f491f81489f53008c00b81349f4b05547de4fa18cc6035c065842921e13e6e0658f91837a0c1c0db4e6d80da01ac70682bd1cd93e167308fc102aa3d72482c12512093e0603890e290271d5c4094f778cc63dda48cc67b09d60e02430c86112313de628786989eef035c065842901963ddc0de484b909620bc1c988389eef01b47de8f4d1ec3208c44a814311093d5e00b802503dd3d36037806d06420b827a2c0d71e87032c2144f3d8922223a79bc2690fcd1ab635681f89e6b475c19a4f2f869a0ebc1cd4f2983823c9e13b81f89e3b105418f4f1b819e06f2785c35f28513b2632786969bab01940d48cd09b9f0db43144dcb84de07f26e1c17702ce490470c4db98aea16ac523c1c503f2291c3884d4984321c6c523c74d0ba9254e1be80590ad524f6662865c926310441b6942892531dc43e585ac8f3f1f2c3cf491f923e25a40928a46923f047c09389c892332074093883290c3047c0928860818b01b4062490780de081c01580da91c71fac3da855691bf13243ccc79902f923762f691ca91b71774326869490d716f443548cd88c2119c21d83829197181c2ae88c79ba20ad2461c789117b1ccc15b48bb8a86155a449c6051b9521ce32783210d3121ae1ba855690b316b491a86849087136c6a443ed8ee21dd41f6483780ae02ca415d0db1cc60ec487248219c6241541d890568a47412c82c85ab20c10f566e080a0845b0f5403e412187ae4152050c8251b8608b429181b10142208446181210cca20dc466412190b202740148019013212c409888bd105610b409081431baa3c9c79784c3118d20de06980d10c92191c46585eb065e234c2e5831b219d208641281b11b8620dc43588730426026c41081431f4120de4128907104a) (q (ReplayFast.packedGroup 6 0x11de065807100d6005c07192fb1bc511c60e2826f03fa15b42e1859e8093120403580710fa639f40b1806d1c0a14dc2988e81035211dc23883f510be01c40358e5919721be44268049114f19ec1a9c34305f1012640a807100d601247ff8e6e809301ac0388e7d004201b4702810100de38d403080490cae17ec3f48e4d211609a407492b90d4a0d4c357485f896220cc038806b004e005c1c083731cdd1f4e0b1806b00e201b470285330a763a042358e7e8a37188c232416380d601c472c806b00e220bc1e28e7e8043035c065851b08520084453807100d6058c72c8e57075a39720b1c1630a360f12351cde7075a378228dc021114e058c46c807100d6146c3518e6f1be614ec73e87f707c6378a351cd110fa601ac64d885f1be214ec3518db91ce5217e29d834d075a326c1ff8d110fa601ac030885f194e06a423a86a30fee379c2fd8e511b5a1d9c1d085750bda3a3a6d6c08f04d2038436c4d118046005c29a84e709d204c442f4ca780da01ac70183ad1c11217e035885f1bed326e27780d700da01ac01380230dae50a490184750faa24523e9c06b0046005c31781351935146e01088a702c62364038806f00da01ac3738ca71c6a38c46ff8ded1c6611d41d68e390a6a146c33b90cd0fa6407c85188bf1c7a38ba28dc06b00de329c3738b848043058c038806f1a2236b41dd802120ae41a429d83c48043058c010853b01ae3d0c010c51b1b5a0eec68888a702c601c47b6892b00411a8e858867a80430084858867b0a6e1a8a3e9c6630046005c012813505f21f4c22c91928a3736b41dd8d1100e2009473c851b038a07042fc908f1e5a40da73cc0710bf23db228dcdad0776344403885fb0bf242cc06a80cb00e2005c01285f90b8a17b47e2821d25f64484894908f0a363c5a6d6cd110042229c0b1807121a23d8c6d683c5216214dc73c867a9e5b09143e94e7980e201bc83380d50196005c01285fb0b8a17b47e290ab043a4bec889910b21123c440e2851b8b56146a731c475107134460b188a707620ed46888663097601b4731853b1f99398e73c88d89a230ed4453816301ae032c03894052061229e0138017070634442cb88a711291e4606a80cb07561e441554d119a22058c46c80711cc63df47b6807100d637cc7a5866300da3cb40d483f501ce01bc7a08061004e005c7b592b925fa0e0c2b48f3b038207dc15d82bd05e60cf47af4fa9838207da7b9c18524a13d2e03780711e8209a413b8f4b0bea3dca7b5c0d700e202547858f6a9efb3ea40b14f6f89862452688cd111cc7058c6fcc53b1e8937ae6f78f55076a3d62688c1631a223ea47ac4d119a2201ac0b183b51f5237ba688c16300e23ea47aa491b804e005c22b8380846708cc72c83bd21a108ce1db83af1cad058e0b180270046005c11984e909ce0e046888137123536ee31b865a9a23008c00b813700e201ac6888df3077a3d8a688c3b7075e37c2119cf450465246e038806b1bf23dbc1d88f688467058c7be82330d47032c0ca81b68467008c00b84e909ce04c20b1c8d909de01bc036806b004a058c3518dfb1efa08cc48d83ff1a22394c7458e0b1c7603a413483ad08ea39d440d903f1baa38a410b81c103ee0af4735853d01964022688c4ef0a7a20ba48dc07100d613bc0368e7d1cfe381428e846b0a7a246a119c07100da344411983bf124a3f4a119c0711f7613bc0129125216a0eec887903f1ee214f41194d1189de00941d883b7076a4464860903f208614f482646a380da1a8c0108d1107620edc85e8dbb201a3cca6ddc8d91cf23446351802100e201b46dd8d11201a3cb26ddc6a311b2249401080711ede36ec806400381ca09a43d88d6b0d76000c03c492588d62252351c8d900e201ac3518e591cbe11a41d78e5700de01ac71880711cb2009c00b85f30706249473146a391b237ac0b186a29bfb035c06a8027285248f403946a389de42c406b806d00d6009c01185f3213a2e14a14920324fa01cc35186f29bd72364038806d00d637cc6f58df908ea0ebc6f8806b00de37b40388df3004e005c2f983831bfa24962cb8924a0ef0d0c33d416382c617fc7bec0711efa41dc7b783bf1ed941de1db83b51ef53df6038806b20ee37ca0b1d0b102c539e623a8894924b15d44924dfb80e242bc6dbcdb7076e37361da90ee9b6f438465ac3bf21bd058e0388163198e32d42ff8db69b7b36ec1de8dac9b6f24ac1da83b1076e4462495cdb7077636b20b1d09b02c523666fd8f7d1cf223646de83b507620edc6e6892b223a14ac88c4dcd9bf639e446c8dbd21623732867c1c50fcd43360118017061204ba863c1e30aa60e0a85fc5bf03c20ae485dcdd10abd37361d883b7217a42ec6e650bd998e36ba85dc021170937361db83b1076a008401380171b9a446485ccff10cf536f66fd8e7911b201c40368dbd21720efc7e98159104542e60388021224a0eec85c910ea15b09bc9674dbd9efa37ec73c88d90a660084038912b1b7a0ef41df9111224e24ac806d0b11709236673c8dfb00e201ac46c900d215a42ec73f8e7d077242e473750bb80d6236480690bb1d160eb485c8e74a17701ac46c900d07660ebc85c8e72901320248a450b992564064858c023002e064c09750af80e201ac72c8e5f07663972856cdfb1efa39e429988d8a14f08bc90f5097875e) (ReplayFast.packedGroup 6 0x1ac0aa8caf015705b433d407780d601dc010806d1c0204040558dfb1cba01241f983ad1cae09440d4847508f2392419b86e50dba32bc0b680cb004e005c1c083830882115c2b285691a7238840238c7f025111e6035806d1c0201bc718826901d23f9a128c07700d601240558e5d04a237ea19bc07700d601240558e5d1bf600840368e01020201fc128ce610a623dda055c0770092035c065806b085214ec2998e5f1cc211a441c407780ee039406f8049076a0ec4035816d0156427c84c82d31df102ae2ff807701be01241da806b02da032c03880171bf640c46cb8f07123617ec33d8251195101de010803b00f21af403b80ab004201241da806d1f7a040436e803b004e008c00b8381046211047838129119a05dc0b98ffa815701241db80d7019601b405594051f7d02ae02483b701ae032ca0280491e8a14cc73190f280ff06a423a814680ef01241d8806f20aa0ed486a86c30e4e1aec92c80d500e201ac01285f30bfe20ac84c857504da0a549678225043a41f2024c0d7019601c4024807700fe02ac7eb940521bd02ae03f802100da01c403b8fb90092055400b80251bf2437c07380ab0d764ebc6b39024815701dc024802100da01c47dc8155020201fc6fc90df01ce02ac29890e303520fd419b830d0dc6051415d8d8900e201bc82b806104d2404a19bc06d00e23ee4037905700c20b848628275057a206494042d7866e4d5432e40ab80e201dc03f8df921be107c44f407f80920084036807100ee3ee40aa8db721c23d1429980ab21c501de02480d7019601c403684f300ee01fc85a8fad077e42cc2148533124a42da03fc07700fe0084024803b00e201ac37c82d702aa040423c82d31f76174c35e86dd0463032c013801724a20e040bb823088f30b5c0aa803b00e211e47dd85d30d7a1c147ab8f710db63c5c1df8f188db707040138017045e431a23cc071004e005c1c1859d079e22544588899115a3cf41e3912285af039401d807100d61be40368fd5077e056c7e980790d861c9c1698ebb00da01c40378f9904d2009c00b83830ad20a541178f8e85a7331c065801705a6423203bc07f00420124279803b00e201b43318f571046055403b8fad1f1e0b5c7e186db08f23aea36dc06d00e201bc0aa8f990076047c1f2c1c104d2031c1f283310d964bf40fb82bb05e511e60368071198e37e47e98cf700da01c40378f9904d201ac37c80d701aa018401281851f0602440d182fb1f463c2c10e8fd1044a09241f89221066217c216bc06d00e201bc7cc806b0df23d5c7c781c104d2198c66380cb004e005c19e82d7036a0aec0bb81f70e124ba41f28ebb1fe217c21f2c22f01490b5e19e82f280ff0124010807100fe1e4433184bb009201c4010807f0f22198c3e98155109a120449584f3007601ac37c80cb0a6e11e433d8343036a17c4184818705ae209c179865d05761fac2e0893b0ee640141f28ecc88f30124038802100fe1e4433187d302aa213424085b508f206c440e8839107e18dc26c87a488f30124038802100fe1e4429b86630fa605544268101090200ec08d80cb036a05dc32e87e910361e2c419812908ca1b6c21588390dc618dc23c81a9028a211e15d93b8903719743f585b50b8623dc42384e11a551f4e038806d11c23f4a03fc5f900fd1c5e0d8886080ff3d1429c807100d61be438b907700fd1c5e3178cf31b7901fe279807100d61be406a806f00da1f4c09d8dbd0e2e3f5483581550202174c35d86e300fe43f47a2916508ee401c64c87488e2f01c406b80cb00de01b40ad83bd1f92419c08085d30d761b8c214807100da3f2403586f922ca14cc23b91112006069438b47d38a763f02279c3470bfe4d8406b8071004e005c3c8836f0706165ca1488ad11320f1c27983bf22451e463c883bf077a44323c8d10f077644922f8c0cb1f8206d429b8d2e848f17ec3c84231888204a20b1c311101102ae2358838809301c403580211cb20124038806b015639fc0368e050202035c065824702c610a473e41639f8201ac038806d1c0a0cf473281a700de38d41a38e4d04d20af40b180e90be24c5c118808f1c2a06146f145f180d601c41f88fc51cf511c633e832c848f01c403580ab1cfe01b470286630202058c0d882f882c701bc038806b1c6a01b470280cb063a06d40db8e81068e0cf429d81a91c9a399473e826901d20af41fa881b262d02ae035807100da38140ab883880930084035807100da381472c81630fa639f40248e7f02ae11ac24283b91d0239bc23885f11cca02ac83d8e14815701ac038806d1c0a04040378e3500fe1b9436e885f0196005c4668de30156091c17d8e42919b01040bc812890bf01ac038806d1c0a04040bb8197025201046f145f18be20d0c035807100da381408080d500c211dc70a8091064e0cac15d900b0d263a0c42f83f7032e4a040718de290bf032c0da4477804611da2f8c06b00e201b470280230342385423bc18702e511c61a9807100d632e437c811b002e19ec848856511990d4e013801709ce0e02024c06b00e21f4c73e816300da381472c8cb90df201240a181410a6e14c4740866306a619ec2e283f500de01c40358e3508ee11c413482771c9a17c4741447191b201bc038806b1c6a0354030802525724bf4238885e91b30354038806b004a024c42fc21d1c85))) (q (ReplayFast.packedGroup 6 0x136446f47ef81c21fba0c5c1a90315052e073814a846b03e411a484d89aa38da425c0f11ad9211613f9458907f10cc694483989a6344a33fc3f90cfd1f8613987e08b2701742c9482f8b6e3602413c31323b119ce26d8d52878b03c46d0436589aa3432128c091012a34d48d18d310126349c9ba8d25283634ec30e8615104d09062c08250817f0a1412040b5907e02d404780950b8a170c05f81eb1db902fe2e185c5105d02d62e2883f011e024c2e180b5019e20e4a148033003e0d9205ac0b5107e023c04985c50b8607ac05f436583e202fe4178ed6816b171433b86750ce619b405f8b85016902fe00e801f043a02f606c9428816b459c2e280b5006650a406c821e816b17141e285c3107e02d405f80bd011e08740f880d9050e50a41b2882f1dbe3b6c7718dd91daa0ed4421c5750d5920fe41f80ed0b8a170c97d8055016220bc0488095030a3f8a41fc843019e50a4019801f0b8a20e405985c303e220fa421c5c501624bec00e801f00aa50a406c821d107f024404985c3105e06147ef4839819a033c10e8033285120ce20b828701b520be45281e1110120ae2a28d20904f15d42ca88a890471bfc15a481d83c208da40dc1c9040920660928de4902b12c433247d386423b223c8c27d04151cee017801b03dd1c5e0e482088e13189c173470581e202c2356cf4d0d591bc60e28dca8db7016409b46d792ca258c24e896e8d47139c230468d8c8218dc31e8c948be3049c42145d38232480a12ec1c104ea07da075c0eb04b9164e11c8569039607b223cc4d923e511c62a7803487d318cc23843e58b0a3c721e2c1cd0e750e5e1958593064d0e1e207851286a71714155433781f206d40de82ab05a713a41c342518c2e183c30e8623039e09f4103415f8e0a1c2206bc489091e125461e4077a32606d2035c5bd0aad012631a854111c61962013c4dd07d100968428658804315d4793401781ae032c0368049004a005c01083b7076a3f6c2148017004a012403b8021076e01b41da8fdb07623f3c7ff83531a3601ac36b90770bfe3ecc1698ec1019645947ab8f95045e06d4184887e804301b40358e0b0766382441785331c1a11a444a401780da01ac01286d700ee0124013801700420f140af8c9f1bf2094419b917a82bf01b403586d701ae032c01380170762057c214839704a10f160108f9a82bf01b46638d0e804314ec012802100ee198c24088231162225431b86570fe61bc40af4021809200941288077004200ec1da866300da0d4c663806b0dae3d5c7c990631f623ffc072806d00de3e7403586d7019619ec1a181b50be205dc1f28ebe84a301b465383b1076a3f32012c049004a09441e283b1076a11e429885d3212911e60128049078a00840aa84788ba700841e281551cc601221e2c251004a01dc02483c500d614ec29885d3075a39dc23a8915075a035c065806b004e005ca148e7107ba130c3518f731c25174e29880d700d6009c0118e8d1ce611d448a94291d0a130c1f08e190d4606140b9447988f212ea279c4d5085e111a23cce6311e111c659f86848843070479b439787020cde1c184570aca19ea128c02500ee424412884b108ae331c01380171bfa0e0c2b288a684a3115c6fe8f9b2031091e6b88526846307a42b541458576357a030c5d9067611c2012c02500420554411402580420094024815720fd009601280770092008403582511d160eb41f98e7509e60e5c1a98337048e1084080806b00c2051494086e5011e000436e82311bd1091e0358cc30e16038c0748de9048e394a210c06b004606849018e1a866f0aec03b80210202009403582511d1601241f9833701aa01bc71d82bd1cd60cb41cb83ad1cea0d4c29e868d1946046c038884b0b2a42443118460872f01dc024825100420404012806b1d160fcc19b80d508f239ac64c8077009209440358e8b0042040401283f3066e108406581bb072e13cc030928103523fa444f44f380de01ac71d826904ee394c2fa8e9288f301ac065833703760e5c0378e3b00c209d415e81a708424a021cbc08f012237a40c28e1a866f01bc0358e3b00c20d1c19e8e531cd609a407482bd034e20549404251804a012406b80cb085201ac2998e631d21009603580490042046c06580251cea0eb47458251037a14e429984671d2211d4482425182363d1429c84670e2d00960358cc30e16032c0138017004a06dc7cd8fff123104a630c862705d5009603b806b19861c2c013801706a600941a190b8804b0d4c024806b004201dc0948e8b019606d40128fff00d6330c385867a804b0fcc037806b1c7603540128197030e0c246f48e1b043a023c02080e31c8e09bc0e282fb072e3264735412980d6330c38580cb079e3ffc7438f4506a614cc8b28e9120ee11d40da81871ede386a03bc02100d601dc094825102aa055c72f425182520124036806b1c020edc7df4129804201dc035804900da04a470083b51bf23e92094c02100ee0124065806b02aa094409484751cc214c40de8845097509460358049110a0eb46fc8e5c825301ac03b802102aa032c6fc8e5d1eae38840948fc1036a0d4c0358caf02da035c06a8027002e00941c185650cf6065c1848ddf117e08741ee942904563912094c027002e09441c0838308ae1594094425180ee00840d8811f10cd04a603b80211f36) (q (ReplayFast.packedGroup 6 0x421e08d8460a10b120476b846096fb12345be507f83c215662db85589ec7135c7b144718a9a11c2719c36f1c65336e02e8cda901313dc40446a7891a1a9a83ec5bf0b6e2d62658c4e1196141ee074826d243d419e31c90869e87371c2264f3d9fd21ca2639c5e5035a036a264c4331e7a13225cdcb9b0f6511ee15a8f4308f530fe6398c3ea0c7135c571478d8f1a11ea826c1e1150d3a3e2158e8e8f9f19143e74c3789b6134c61b476f8ede1eea6a6cd4d0d111836269848f0c1a44da413c82723a60aca818c4f509ee274a5ddc4f51775407e2e58b1a8b5f150c2d747538ea60ad2377d1eb0ddd40668e5841711313cf679e847aa027103c287479f8f3e16b264ec4ef193a22621f3c3c707cd00563d48014a01b04948c0500b8c8e35e25a8c5b916a11e7621984f10f3a4daa789c3732232445c1ee8f129fc73f8c5f0848f1361401e7f38bf3091226da353c6370d4d40162e484ef1bd9400e06c828706313ffe79e91369fe3103c98244bf897e273236ec6dd0ebd3fa68e384c89fcf121424f89d49fc7122c25289c29a2b125c68a91aa99430dcc20f849723aa13ca0cfcca100ae067a7efc43309e246da426c1251b9221327abc41f1ead10fe0178033087d37c60928df09fb30dcc8d54dcf89de373a7e9cf4b11013f4627786989f7713847dd4fcd885e0f1c24b8373083e111c1f387750f093f2627788da9f8b18e491b4b118b8216e45884fc38b8216e459a4ca19942067a7e0c01d00660e027ddc4dd09ae30c27d6c7a50c0a34da7a5c5b91e952d2e2dc85c116953e8e7d68fa29bf712646fd4fb18c7218d45bd4fad8936127c6064fa5987e129c4e84bb39766128c5d04fa393da26fc24b89ce9f3b30346478c8d18b2322c1c985cb225922567ce88951efa035e4e780d718593e767d18dfb1f393e8e6138c3d09222f927cecc0d090a31627cdd38305c108c6019801f0a9208c27ccd3051f27103c2088dec9f1f12ec22f4f83882e143a7bec4a7091a128c4d94f77819206f27b7cf6f1ee312542548bf29edf26dc24889d49edb067c07681bc9ed703642874f638ff6471c8a54b5b8b7217045ad4f5f891a128c5fe4f57894a091a7a6c5b90b822d627a5c5c1168d329e2158ca6977713dc5dd4e338856117a25fd149117e1fa48a084bf1c65329e65384649a4f076498144838906349a7a2c4f723ed3d0e8f5878c8f3b1e743c791b69e830d7c1e94f3d8f1e1e7279dc39320713cde31985bd09ba1e92796c5bf1bcd3c9e24684a317f13c760f08b449e2f078453e4edf81de180276ec1e115093b6e27f84f518b13b5e08d91809dab135c6364ecd83c229ea75fc6350c6e3192747d1bf0f6e0adc747855c9d770d7c749c05b070527364e68dca9b6f170c6db4e038a8a380a58cc5b716313a3e1b7811b08c9299e27284dd14cd39ee26e8e7a9d0b13945054e7b89ca299273cc4dd191139de02c846486db170c1b64e718b96372c91a8d928fbf170c98283d3080a10443ef836c9ccf17143ef4e63a3c619626c1c5b71b0622ea728c433185939362df8772922324443dd4e45885e390e2168c529c7b07845394e378c6a1e92719c5cb0c761a12717c42f1a6d386e1bc8d2a9c3324149824e158b722202639c4d509b631ca709c125112538362de8772963316ec58c4e099b92113a701c3930922196c3f887c30af137fe32186ae91c715142e588e29bfb37243394dfb890e12745f94df981f206d26fbc1e123da44f26f8cdc9103137b632386949bcf15046f1ce67056515662ac872f056515662a187b90ab124a62e489289b6f0db46db4dbd89c236f26e7c6950b9216b21b5c36b1b9d1cb60f0872c8ee31dc43e58dca9b6f36dca144de18b7222fa6dec5b71b790db6019801f06d936de06c80cf1b6d372e2a285cb0b5936f61bc8db98a8636fa1f5c0a307d52d462de85c116a136de15589049b5b1e6c3bb83ea86db0db41af82309b430e042b54d978932364609388929b1b22f43de4d898522096a6c0c37900d5224e4498ec694af18cc31b8a569ae3049c8c04bc38c6e2f0a6b6c6350cb1359e34183329aa750a4482c405120934ee2de92369a6b049c7364d31880a50a2697c64f0d3134a609382b4905716e44154d2789ee3f643394d258b721e92690c5bd0f49346e27b885a9a330daca144d13a3061562688c28d0c01343e2a185b712512e2e5c58cf09a1b049c1b24cf782ce28ea492c9250cb533ce25184a71371331e39f863323c9233618788cc9207005c48148ff802e23fa661c01711cd23ee00b88fa9973472418148618c6e218205ec02f006202f41114caf9ae632a6901819e994f046c15a4ca3824a0ad22c8c5b70b21327e67f8600804b151431a802499370c448a491c505f932668e4858e992b19342ca4c7f890e12745fc4b3fa3da19724e6c6331a321f224b8c7eb0cb925966c68dee927713d427b8c249257049c0928970910b126c4424925a0821faa48dc8c3089924666c88e5e922b007c0f749058822180247bc2a304c523c618181d10565238e1c9857891c31f3c3e485b291bf049c33948d986ee46aa466ccc5227922fe3b989cc91631d1418148ad892e126460f48a7824e230c227489f819a088c01781729133191c34c4895892e12642418bfa910b125c24189b2910318cc3d2487fa45a1972433c6370f49218624687a490bf) (ReplayFast.packedGroup 6 0x326e78490ef07c6435a61ec21311e110e6017843897770c1c02a85c30c5a30dc5dd867b035a12f4044870b0daa1b84888822f04561bcc37482a1043d2ee61af80348a4f180420d852717712eee26885c300aa0c1c61b8bd10b8630dc47685c3186e30f45dd8d0b0fe61ebc64d852099bb2d2c45f43e987d213d47a588be989b0f4c2a4835f0ad523b65ad887f189a23b46474c9b89ea3f4a63ec28d065d319e00e80331b4130f65dc8af4986f0a9413148ed992e308c4768c8498630a141114bd19916444435a80d697772b4485b8b0697732d2c4404b9f8d66390210cc5ab043123e644a870a80ab01542d3819911f12d5661e8c0d18e20dcc6e382b2939b10a473348f9860e170c316867b02da1f7c19e807282c74e0c17340558c5a170c2d3816300a923d62758f8e833744ec7c740558c5a3d0402a85c3033612ec275845f11cf187c33d419b80aa13ac7a0819b0976119a451cedb18a613dc63848118b9623e20b1c19721ed01560b18f410b8618b402a856b0c3a065c63447f98666089c64d46858512081a20cc601049b0a342f54231861e2e7a0b1c16300ab015412685970b862e3c97d80ef16a9058e126859711ce058c5d98fbb17a218cc5dd88a30d09058e7a08597049a08c447381630b863d04118856b0332187431684190c02065c5c2441987a6065c4084163852203bc2fa82ab04fe225406c831f0a2612cc0b18f9d083213d46184163a292058c3fa893b0eae359c88487f9223d239e1268c8b186e2d6c43f8b0a8fc30c4419a4231849a3d042e182308d6b31fc2dd88be8b4716ec4e644198622441a126cf410b2e169c2e1862d044a0c2447a841909d231a430e856b07a6090c12688110df601cc37486010de61c4c1948cdd04ce34b42d582bb0dce1be40e287e125a6086220cc5a30ac623d42d183d30a96029c1848597012e170c5dc825b053e17fc2fa83a70a22106435a88e701b52ee60538309047a088c1438fe28b4722542e18f410ad623d42cb83a70b452e9e86590f30d0643d259fce511c8630d247ac3090b4e170c31690f7112a23d23ffc2b30ffe348a47ac5c30a923d042b581d9013e407a2d1c1d91f76027c2d147f986e62e9a2d1c4b311ea2ee459f82b30e521ccc8a0866b18fa17247ce83110ff24c9c2d18c66a16f2bac4768ac0a03f3eec47a8bb91efb0c446c34c7d85660c44394914118f92ee69bf8bd091eb42e45dc8b3f11e936d63198db51a153dbe560841f15e92eee5dd8aa69eaf194442c862896cb0c445b24c4b8b72312a5d3c311174d2ac654e830f1561398e26e8f5695130c6c1888a88987f3df47b74c37986e30fa71bc2e716bb04543144b59819a0caa5aad10b0c012d3e1888e6290b30ab488140d580de035485b4811a1f219ea342cb4f0d0a20440b18b590b962d52408d01f16391a161f48b5916aa1a145a68f4d0a8a18ec4088858969f2d3c5ae8b5716b6137471b510b819a033c2f54f419e82442a888cb2101ad442e07680ac9e8315a47a05103855e00d2880c4090851223e00b888ea1ff0a2c10350f9a3fa01ca7d1cfa31362129c5f24fa3894212644db4ba797762e9a345c5b90e191a16342868b0c760c445ed400380ce000a408c8110f5e450426e851f07b61fea47acc9711ea308a7a0cf411f4543de63490ed85f205b27d1cfa309d60c242d385c30c5a0be405550c789ba431a5b2c31b16c9431e20f85269f47015c18485a70b8618b41c080330332431c12d8fa3044631a41428072a18f1cac33d4fa3814e06f2618c4f718a524ee49d8c3081af3e8c06b5031a1de43a482e90cb21c2397c87a8ffd04ee15d40d1814a9fc7096c3008d0104453f36214860091eb16e420f83ec91db16e47e648e7802e23fc47688f511ce13dc0b149ad976226b235acb0b15a62c14576898b024a18d435a4fa5886613fc8ef4ca189d644ec01a812b08c12f467dd8ca117a1364e8f68d0a991740c47f18fa497732cfc5dc4c7d8d16364c63e84f519152ee6611837318992ece5d98bad1772125c5e84bb39766127424c8ba6a063308c6268497191d3f8e24e8499181d32868638ca09863309c27f8c3093ab40c44f084ff13a922164428fe293d327a427889dea1cb13dc27a8ad4a19b0ac41b0413580b604d2863cbcb09ea2f4285ec64b21750436086810f0c51120e0928482a1770abc17147f985660c443fc4ca197962ee46508baca1732cfc64750a389ea30d4603841f214542be15987330fea42ba85bc06d06560b82859c63715c142c617c8f9aa15f19648a48ebea15718d463250a386e6125c88c4c6989d219ea151c309014e0a8c12f4c2d98d230b424f848513bd31a661789d109262fba4d6c9ad17712ec65d88487176212844d249c5938a121c25089d2985b2ff424489c0938b271424a8c24978330b4851849f09122fea4d6cbc1091226b2599cc21092231a24e1c49d0952270a4c8cb33164612a44c84b33892212544c64b21964212742438b2296432ccc2488b2098ff31fc5f5849118552ec65d08491176130b661689cf09262fb2851c9bf090a277284ed0bb0565426e26b8760a13307849bf45ef8a7a17bc34a50958a7a143465f50918a8616b2847c1431f7d371e6e384f29fd33fa43fd508d89ae138461a4fb78cc63eda845c50d0d3533be67786949ca310bc728508989d61182842d0851af9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36228aec0a704c5140631783090a0145661738e37270540de0f090209a5734ac8f442d58c5216540e782d49c4f389c1db903699ab007466a42d585120b541024811882e20428abc6710cda096c155515385264eba807c4f5201d454633a867904bd2e6e26a842f0a860de403583c71735453e02d845ea29b46a421691c2a2870c6c17e4e4f8866393a897c05b025d448e11780e123394486275846490871004421511f850e088a88ec4070751446e07d853c91fb007c8b341478b5623f2083c107028d445e086812ea22b041c0b7511383a60872888c1cd02c90a4e9d68292a2130e0c018812ea20f490436944ab88da12aa881c03900f543e63d290f78c7218dc5b450ed803643b287ac09301223b12876c031070543360198031219942e61fb822f20f542de0498267044e4882855c1cd05060812851c00d00261f9a850c2411b5215aa848c35f079141d60328067058516a62e285a8a0e3049477d5021a606180c6f1501f80ba07c280dc1df0565405627288be9fc7139443f47ff80ba23e231fc63f0ffd3f662de8c909fa706140b980230a113f46031940c9f9b073c1044f9d8136025c12c88829f1f16348af40ab82de02ac03d4f2f87fe3cba7afc3f308da3cba7a5c09b0506036a7a0c3f906aa0e6a784c3390cf532ce0d48cb28ed31e043b44ef38b8a4652770c30d1fa13b6e072807c89b7136c6f84ebf8caa12ea39bc63d0e6e4c9a738c1251d8d204e40987e09ca3106c7334e4389d646d2717c4db0932479a227c4e3089d356e82b847520bd352e8f586af0ee61344653451b8a3615aa68ac5b7212116be2db85ae9a23199c69f48bb8b6e22ea486c095121933b60329280998b0c1c6ad4c8b80ca41c2632c3bb007e01ea28fc51f1a961a22616d09b0c6e4792098c05b234e04c25efc6470d2a0a3444c45e98c9a17a434b4bb98c5e2e125d9c4e11fb12d5602d838088f3208c23c4b4f83661d4a599ccc50cb1240e08f8ec691f7178c67648f784fe3442477c50d0d39204614094588ea70c8c06d46bd8ea61f822d8cf5b1cbe05547df429d84c6098414e822287d313d48ec4313814e23da0cdc4db1a29035e26a8e2e81ab125425488ee8157495435e4055885e1132012c597004a0c241f480550b8618b418985b103ce0be40558c6922e205b2055c05507d2009418480ab06260be42d881e503ce13ac7bb80d701aa066a06bc3e901ae009402a8309062616c40f283e901563ddc0f384eb03351b1e1878d868d1b0f4c0394313804a0c24055805509d60dec2e1862d0ad2098c33d808707a61caa06bc313120502ae2cb83e905f2009418480550b8618b406b88fb03ce45c40554239819a06f206bc3e905f20094184822500aa170c0bb84e91022079c0f291710d1a08e46d48b33052212f42fa86c71766322c06b8633169d2cce78d930490230c242e188108d8f420c874905d1e12397c87a826f038a16ac363423184622f7a58bd30500e523ee2d885c304c2026c316856116aa4d9433d4811897e1fe62a58b548627005c189881111f51a3612f8223019a03641438fcc8b63170c13082630ad60a7c2a582228b471a3485544bf84c2098c14f8222871713dc1c540258b2e0fa40128f4d0b622c2a012c3e90ff212fc58b862d0b862ee424085a31666064c351842b004a30742488c64962f12fc61687f8897f0fa46b384be8b4731a458b861f1a8912fe2d184be9c8314cc3004d67a292348e3fa8cc38eae1f825edc7e117612ee63fc8bb916163d7c57b4bb987d22ee461f87f8962f1c5487647f98b2e1fe45ad8b0b1986135c57647f987d21fe47a685b1950a16c41888b03160e2bac1e38e708b632f745ed8bcb0426172c1e384d70b611fe61f48b171a161fd43ab87eb23d61fe42d1c5a3154a0f1c5564b179a161fd43ab87e1097f2c6c58b8b1d0b7212fa0fac6f303ea1b523fcc3110ff20aca66ec2270665330e75f87a4995f0dec21d846497732a145578af509ba2ee2633c3330566089c17e4bd18b821d825ddcb5903792ee6583831103a92e7e0ec870c96ab170c63349058a261802428d07510a2405247fd083214208a478448f9813a2ee246ac8d520f23bfc115902091db170c30048d591aa089c1178ef291ab3b84114901a8dc30c4417f45a3955a168c55542ab8de601cc5cf86e081a3032406882aa8a270364289471384260bf2189c903198623fc00b914506262352293c5c11101144e06782aa87d306c4183833100aa170c31683e909d619ec2938225054a30dc929825f03ce079403993750446506c05e91710786468c48292af04ca1c4c90186f30da21c74289840104a24cac0a992208a4f18b42e1830709d619ec0d680890daa149c47686f303ea01cc48286e986da50a20fac6b303ea08a437448eda48a01cca2587070ad20f8c37a45278dc23134039833f173e1bca1f4c30700aa170c3168bbb07d219ec29382a524a6097c03980bd195d149e25e852726521c2c37986d5222208a4374885b83960882293c50311f10fa65dd830700aa170c0d683e9054a079412f822301b20a1c4e643e997761344691856903b2170c5e884bd11da0fa47a68b5510b6091c20d90a287d3342c3f987af0a4e17241f48cdc9a472eec0c484d1068e0cfc6b3911101ae37ec6914d67a6e612f47fe908305f6432a691c1d9052231fc7e182132299) (ReplayFast.packedGroup 6 0x4cea0b7cca51d560e7c74d922b249e3a740e283ef00ce044474b809102ca03fc8f78eb1082e10447578ea9034a130c38d83550ba24ae436c87e70dee4ad40b885710aee05bc7a083cd08de169466b51ef838a0fbc0888e9702ca006c01085750e223e2c3b381a523de3abc1aa9267881e3aa2652d22b249e3a741f780cf24ae3a8c1cf8e9b02223a5c0b28029080e32942048ea71d623abc2ba81a51f1548ae9188eab26a648ac6eb51ef819e1f648f752639aee036a930c0230052037491880db08163aaa92ec2231d39495e0888e97243300bc11191fc873f0e7c017820482cb495c132802f040a495c0b28eb104f248620b2d25704ca00bc0b252579d3609bc74e8265249f00bc11142cb83564c1c1658ea2a3ab06a40d291d4a4974e0c74a523d80660e9a91cc67d0bb148d61fb8279257147367518da9834e3a540d191cc9ac736a40d58ea31ac609fc6678ccd066d36a61da9231080201a413980930f621aec91a92390aea3a6c6d48e99007a01f291cc09304e6100491883b5256d48d691883b50ada4ada10cc2730431487e0498227243d48ce10b86f0a463039c90e4d7f9afe3aa2917c5f31d6148ae0729214a453337c752522783a6088a912c0e5243b4d4c6eb521b81ca4eba90cd1191d45485e2c68206a42b17fc74f520d89ce1192904cea70ada0ea21fec40107fa3a9c900d1a31d5147f617d8e9ca3f317fc75551f7a156024c74e51f3857608128f8c0e71fa147be8b38dd69f5f03e474f4da58be63aaa0fec56d03fa3aac1418e9d04fa3a7c1458eb100ca09946d287a70bb2036433e86831d5e14cc28a41fd85063a74049827d1d3e0a2c758806504ca036407483f70db21d342ec867d0d06145c757400f834e019415e800925724c5c97e800f03f90026004800b1f5d466e074826505120a1474d8e9d1d663a64856919b0bad47a612c822714e9479e74a82db1d45454e13385d696bb044c5ae4b9384ce089c5c99152a3cb11d43e851e3876a0edc755852f1d5909c60498271257147666bb83f307e20fdc7538ea91d6216146a14d6586c235928ebc1a71d420b3c74a51d59d2a47369118e96a2230994133826904da3a7474d91111d61470e06784111d52022c6bf420d8e3601a474f80e9007a01f435d9259041a3a6c13481c11b5a07dc75882bb082e10447578ea91b3637ee0d481a51bf63a52106c71b1d3e03a401e807d0d8a1df436187270d7649241f791cd0ada474c758841708223abc75480951e8211d474a820d24460b6c74b8ea30346470a8e9ce9f01d209b46d88295044e3a728e6c3ef01d250ac75484111d6200360068422a19f03cc6bb8dd70e3600f43ac4d6386763a823e8c14f1d291de61a38ea08eb3039c03e472381d2108a38dc3b5075a375c38a8ea48baf089c14a44f99d663a6c0e480e90eb21de43e892b50f4e100403483b5084600342b68db11b463a741448da51d46069c74a8209073f0b3c750400d876a10043ec942b073e003475484f906963aba18ac5ab04ce024c6b182270e364b443a6872326fa175c18a82969a9309cc6a44bcd84f6433c74d86230c323464208840d081e3ac475385951d5e1a742ba832b179a3a8a88cc2c91d41433e6d8859b05f23a827c5c093219d3ade75987191d553ace6d68e75a652375a6d6c0e904ee0e761da8842870f09a403387e7243e06fc0e2822504363a72116c001001608b21a5c3f3070e1f4495a834b07390e1e13680e907e6176433e834b073a4ad43bd84230a320e1a1a5c34b079100361a68ea5001a0d2c13680e907e601a436c8cd10efa1d349c984231b5a17542b685751d36517474c8d631b623a726d6c4dd06aa0d342dc8dac9bf7358474b45838aea0d3420083a08afb160c2be434f81b623ec1a7869c97af2f5c73a83b522312f5e1d683b11d152e567d18dfb0952128c4e349938b82264a5b2c31115a52d8e5ca830f17ad26be188831b16c526861c7830f135d0e3e1c789a084632d941184a19943208ac1138eb694333acc1148f8a931f24ac4e8496192c2047c0928a1892c3263c0938960a39310cc3cf4f679afe3d9a7bad1c91eea0f8475551c987c647161eb8ea8a38709ac7e8513d80b604da1adc0e706b53fe66d88da904c1175e13985d6991735ac645801180220e6a524c5390d7d266e4b5812514910e3e188899a81ef03dc1c74f639c7a2aa27a8c5b91ec51b262a186390d913b1689e91c52271387e10980970136026405181671d89219627284e110c93776274919e926b135c26e893499d3025c04d8ce89217138426b890a8f3f0f1c2dc879f098d376e0b38ff89bb305547a8494980721fba469c097013621ee6ed887b1bb2089c6ee487b845208ac70f48579292234c42b887a9c7f00b400c83829c3b22bc1098f9c9bb7376c70e822f1c7d4706019803105611f3e2e28cc08b5b16e421983c70f9e1f242d651b389d60c1c68851af8b72469e2728772918f231c45d519f8cce19ea8cec26101de49428c6c62b0c5e12e28c5c5bd2041461e9d68298a2ff0704159517b8c724c0a78bcf1715dd45e69248794978f2f1c7a05177a45a35b28b9c5bf206d45ae8bf8556a2d31aec03c51638a8236fa8b0c0e718c91ffe0e587fe9b7316dc6dc4d898c722cca4f7c125149908360a7802f041927a60938a0293ab27544f489ee86670c3c89c8333041e)) (q (ReplayFast.packedGroup 6 0x5c40888e950316050c15d816f1d460a64753806502ca4ae498c81fd02323a6c0888e9500ca05940178f8b0fce3a740e0821b1abe3a649b982250662488474f41fd8726020490e418b82de3a8c14c8ea702223a542368ead00123abc0c583cd1d6105be14c8ea702223a5408c8e9b00ca059415e816f06e24ae498c92fd03fa0e4c12e84211cea3a620fec16502321f9474d418b82323a6c14c8ea702ca15d43f2817180123abc018809507923aa20b7c03101b205bc04a846e82df046474d81111d2a01940b292b925fa05bc75882870e963a720b7c2991d4e05942ba81fa823304640b7827d1d3e48940888e9505123a8c0d381fc82df04640888e9501b2002475782991d4e05bc2368ead0a62143a0b7c11904fa3a7c91281111d2a0a2475181a705063a74049816501fe00bc0b7411980263a5c08c80310036008c014802f199e333410282070b023d5a010c0230052037491880db08123aaa004c02f00123a6c010828923e6002474d80210512044474a81a905323a9c23a816501fe05c498b80930b4905c6017818a8043002474d802f1d4600840b892251d3e09f40c5c18b0ada081a0b8cea305323a9c07f81111d2a0084659928700123a6c0d4847500ca059498b82711d3a0a0c1b8402180123a6c0b88e9f244a0aec0888e95035200bc10481fd040900260888e9500120af41968ea28013093474f82991d4e008475885750742044474a81a908ea059407f818b00124c5a196c24d1d3e0a6475380211d6215d41d084ef05763a8419d832d1bda0bda1d0c2991d4e044474a80ff04f609fc74e8ea3057a0fec6594021849a3a7c0888e9503520a64753847502ca03fc140926106e24c5c15d802086e300bc049925c849b093490e40618aea0182126d22502223a540d482991d4e11d40b2802f00c215d4758824d0126447c74e424d82223a540b281a91d420a64753847501fe35ac98b8d7b05760af4751833d277101862b990a30741004e03080131d62008c014828124c251640098eb102223a540d0809105323a9c032816507de104420b840b0db23aa47578eab0ece0932030c0131d62044474a81a101220a64753806502ca3a7c91283710db21d9c0308411082e102c7548eaf1d5609361aa84750e360e6a030ce9f244a044474a81a102ca024403283710db21ea42e88e9b049a0af475182bb00c2004c75887fd1d5e0cbc14c8ea702223a5423a81a1006219f428584c308dd0dc60888e950ba23a6c12682bd1d460aec03080131d620a6475383ff0ffa3aba126c06105323a9c0118029049a3a7c1b88ea3244a004c75881111d2a068404882991d4e059407f931708ea11b47578ead079b105c34983a286e3018490c424d87de0fcc931406180260f3475840138ba23a6c0888e9503420a6475381650aea100400980611d3e489475b82bd194a3a8a030c37100270a6475385d11d3615d40888e951b36004c912818b1d3e008615e8ea30e4a3a82009c2991d4e10042e88e9b0aea044474a81a1012201940b28cd10db2085c3b38eb700c23a7c12680211bae004c00283a1028649aa030c1111d2a174474d8eb71d420af475182991d4e10040d081650122019466887a71b3615d40304eb785323a9c20081111d2a06840b280910ba23a6c2ba87e49b370a6475384010ba23a6c2ba81111d2a0684048816505761f940c5c2991d4e044474a80ff004600a406e923101b63aac20484051d5e062c7544cd788122c4e297850e8ba300bc2e88289223208123f1c6930109174675182fb0b4b4dd474e429982223a54018829903520afc757429982223a542d28b131d363a8415e8ea30fc617442b682bb02ca329414c8e9f0e4b0cec193429982ca48943f185d10ada3e2c74e81111d2a169415e8ea305760a641988d5e853348941c38299001641bc3924ca584fe0a1474f8e9d244a3e2a589c58d0ba11f8e01883ef231d0f667518d6f1d3903f60888e95004600a41ec80fd1d46505c15e8e9a8def0f5c90045d180620e9a2d2c031074e16942098eaf02223a541f781a9080e3aac9188165081a3aa404a806519a2085c2b6858d03f63a6a2d2c031231d1086210807c8aef3b6c210c00503ed0fee91f86f082e309f401791f282df4c5c15d8208822305bc0b88eb102223a5c1e6c28d1d460a1c8fe417182223a5c0b781711d3e0dc613f8ea304f647f20b8c1711d363a841679306849b48942ba84211d6e3a620b8c03102e20fdc2008eab19d63a9a0b8d22502e2044474b809102ca05bc06c8031231e3a9c2ba83710fc905c60b780d9019a044474b8115022605940188023005202dc0d281a31d5e3a8c5899353108a0a247588dd71d3e3a6c0b88ea7108636b48f191011d5505c66678ccd0fc505be08a81130062333c666816f049a05c21cfcea90ada350a126c24d1d6200a4011816f01b60e7c74d816501ba4d4c6bb824f8e36210c6eb424d879a05bc92b8ea3022a044c0188ccf199a09342b6824f1d4e0fec237d4291d510fee014802302de036c06e839f1d3605941fc93531aee1c6c3568dd6879b00a4011816f01b6037492b8ea3073e3a6c03381111d2e02440b28031005e1a4c75781a528523aa41fd8d9b19a21c8410b82231d3a1d2c15d8327066246f414c8e9e82e31f8c753416fa49e3a740888e9702de3a9c209840d082a3abc7548eb10986) (q (ReplayFast.packedGroup 6 0x33340d08e970132036c2f684770cf606240b940fd800e3a6c0e2809307e64d4c6eb83b5001e09a4912806300121ec495c8cd30d764bf404081f70286492a03ec0071d36071404983f326a6375c0078269244a018c0048da925724bf40fb8023857a492a006c1a70295001e007922526a6375c003826505160a0c1448eb11d3a3a8c0068eab07ee01f475383b500463a6427c80fd0ada17642ea86830b563abc1a58ea881fb4d4c6eb800f244a001c132828b1d620a0c74e800d1d5601f475383b500463a6414883f701263a8407e866311da167a03ec00d1d56001c06c8f8f0b1a3a946a191c4804700f403e86c30e4e454a006c00d0e8e3a9a006c00d00460f3c7544023800e0a0c74e828b1d62003420082891d46003c91293531bae018c01183151d31008e0e48d68801b4d4c6eb8ea50762003400382831d3a003c14880230e2e47a474c4023a6a6375c75283b1007e001c1458eb108020a0c74e809305123a8c132800f244a4d4c6eb91d71fa10036003828b1d621004141800f244a4d4c6eb856d03fe003475483cf1d4a00fc1a683b1059900367588e9d05224d4c6eb85ab157e0ec47528d691d3209641138a82800f01bc0038eab24da3aa4011800d1d4d008e0038eab00de101c06d802d0b1a34b2006c0071d5601bc0068eaf08123d2c06d8e9d0be6051a006c0071d56003c9a98dd70012008c1db85f31d5a3ac4006826d244a4d4c6eb80630ade1c84136931d2619008e1fc8095000e3aac007922526a6375c2f98eb104da052495b8fd10ada00f46d18e98801b04640d487d0800f003c0888ea7004615b42c38eb104da003491293531bae062c01b8007007e00f43ec8ea51d321d942b481c90e4e255c0f6400d87e64d4c6eb83b5244a1aec36292490efa0032011c1111d4e003c14893531bae368c74c803d03161b0c39391d3040e0534483400f9d3e003c0118e9b04fa04462c681108047485475592311d3e003c03881711d4205aca0c802307de104c20684151d323abc7548eb1038202547948277042e073c3f3416b9d42485475592311d3e003c038817126a6375c0318e9d012609bc85692fd042e07340b580db07de104c6688eaf039f0b2c6ea8e9482d73a7404e88ab02d63aa20e6ce9d012648c49a98dd700c60a0413f8eb11d46473491a416b8b0a051e75885ab115d008e90a8eab1d3e003c03894190b2610346bf400f8bfe003c7538eab00463a7404d9417039a3a6a011cea702e24d4c6eb8eab039e3aa4a158765042e051c0118e9b0de207cc0a5c2bb260e3a52011cea702e24d4c6eb8eab039e3aa4a15875f2876003c01194171d620264139867f1d2e05ac0a54147839e3aa475393531bae3aac1da800f03fa3a6c0119417028e3ac20fec17126a6375ca15875f25a20714137814b0bea3ac48e6821904fe4e620f9c3f326a6375c91880631d420cec75191cd057a09c497e86f0839f003c04e94171d363aac75381cd8bea0814758400f9d4e05c49a98dd7199e33341f781cd0cea19e40e781fd0bea17fc7588eab040a3a6c1208ff903e6162c2cb820d1d52103c7578d631d3a2f340078628841b4d4c6eb83b5246250ac95a877b08460f5c28c8ea506fe13ac0dd420584ee4d4c6eb9231073907f615281ce83e742ac8d68260839f1de428941cd9d4e333c66681cf0a2617ec0e641cf8bf608940b883ef26a6375c6678ccd0bea17fc7588eab0cf608ec1258e9d1d32070c6b18d491d5e16ac93341cd87563a820c5c3b50eb105c60b891f882d305a43ac41718bea3ac40b88e9b0aea3a9c2b68d431d520f5c6d98ea482e347e42b68db11d3a17d4758827d120e05c475393531bae0ed46b18eaf081e3aa42d58abe82e309f4088416f839e081a0b2cea71d3605bc74c81651d6236b490e416f84d201a491883ef019e00247598eb10822105c7548eaf012a0d5438d91d519a21ec495c82170d764ad41cd91e5057610849478dd682cb0a4406c91c3041a375a0a6ceb1082e3abc034923107de07240e68e991d3a099c90f81499bf604660d481ab23cd044691e921681fb3ab41db92650e2e3a8c1678e951af611b40d38c8a80470a2c2c3890680430d741f2401380124e0a007c2c71d41002601882991d4e00241f783f908dd0026011802900123abc00780131d62105c06d8d77001e004c758837100123abc010816f02323a6c14c8ea702223a540328165004600a49a988110e36375c74f8cd301fa1d943b382170d8a15dc09f808081fb0a64753871b00263ac40048eaf02de105c0188f4108dd004e00780091d5e008c0098e9701fa3a7c0a68eab05323a9c08c8e9b004205949a9824e81fb0a6475381191d360024757800f004600a49a981f31bae36b4755400f82de046474d82991d4e044474a816501fa05c47588575001e3a8c13f82851d3e3a748cd90ad1d561c443b38d9f0b063aa41e78ea481fb03640b781191d36002475782991d4e044474a80ff016e48c49128eab1d3e03f4140827b02923ac474e86eb0aea48ca0b8c16f02323a6c0888e9502ca03fc14682871d463a740d382bd24b505be0048eaf05323a9c0888e9508da3ab40b7923100423aac06c8b1282df0a6475381111d2a11b475681191d3600247578023005205bc0d38ea326a614c41e68dd71d6205c40f98eab1b5a3a7ca2c833f1e3505c62988f6a82df) (ReplayFast.packedGroup 6 0x2ff20ffc1eb03de17149c541fd823e049451441fb8a82190430441f78c9a14342f3869483e718d498141ed8692204434b41cf813e28647c4822f1f3d073604f822910a107260ce918e838b03340da41c19b4e07041b98aba83830de46d341a79336049c08f89ca831303b4058417189c6229a0b5c64d0d310596472869882bb0a24193414d861e0c6c5d7414b819206ea0a4c5bd0b72324a0a3c11f02ba1bbc15a4145833a0e9a09fc5c10b7a2d0a08cc8a3191d04461878d8881fb18dc56a40cb8062007c09740c3813a103c06d40bf89e2183205dc677069102067de8f5902aa397203ec5b100fa3cac0ad8e0080fb05640ab8dee80f3186431382e480e30a941a4406f97ae0eec73f403f80de00fa036c4e3024e3822030c5c70ad5008e18d8143092a36d2009c21322850036243800c801f12ec230400d885a0de42708446801741c43f5913e8013189430b82e2800f0a3406d4005871e0c6c4d04003971e007c69840018002001c07c91111d3d000600391d900023a6c0068ea1059232ea000c00d1d420cf49a98dd700023a640e0800701ba033400680050d7649640fb82bb0006008c74f8b931abe3a72001c0011d32070400286bb24b207dc750800d000e03749a98dd700c604fc3d8833d000500160008e9926a6375c01e8007019e35dc03e818b001e3a92000c00701964d4c6eb8009000235dc00586bb00fa3a94002871125fa085c3b380130126025474e87ff1d51004e9a98dd7000e004c74a8d7700fa3a9406e80632572375408c8eaf07223a9c1da8cc903150016003801326a6375c0008d7700161aec03e8ea500ba00140068ea1067a35ec42381f6800b4d4c6eb807d1d4a001c06580c9001206fc002803503160d74753400b801a4d4c6eb80131d2a0004750833d000e03740318009199e333492c80030f6204fc0d081f70e963a5c0df8e9d02e6086c05f8189048a19ea001c09300163a740a281f68003001c06e80231d3e01841989187000e03749a98dd700f201b4000800280c3008c74f800d00263a5400380cd26a6375c030800303523abc6bb806d0d7649640388ea71b5a201c7584071800e35dc06780cb0192002403886f71d4901c602e835d006a06fc0fc856d22bd01b600380131d2a35dc0d48eaf01ba4d4c6eb8c6501023a9438d83911d4d000e0118e9f00263a5400380dd019e4d4c6eb80630f624ae493580030d764bf4002808103f20e4c904406180263a5400380dd26a6375c04980bb1d3a051491d400f99be3a9a006c0071f5e001c06e93531bae018c0098e951d46069c03692b925fa1ec435d80cf01863a940068e9b057a41443f2857700e215b403a818b001d003600680131d2a3a8c0d393531bae018c00380dd00da1ec435d80c31d4a033440d80611d31030e00393531bae01f46bb406d801a004c74a8ea300da3a6c15e888680db47dc006cea3001a01b474d4061800e033c030406d80da025475480931d3a001c0678ccf199a36c475085810ca20b1c68c862880db004c74a81a7000e03749a98dd700c61ec435d807100da01f475240719aee001a036c0131d2a069c9a98dd700c6001c06e87b10d76033c06580c90012333c6668ea1058e0b4401f8e9900c3433c7c78ea6807f07246b2402381f2001a007d15f1d4d003615d80131d2a3a8c0d3800701ba033c9a98dd71aee03e474f800d1d4a337c75383b50222000400585471db5003601f807d07763f4435d800b24b207da003c00d1d4e008c003841323aa3aba003c00d1d4e003c0038e9b0046004c74a81a71d4601c46b78e9d04d2489403086bb0d86496439390ad052a175c2b682251d321f0418f406180da3aac0068ea726a6375c03e9228804701b47558061001a3a9c00780071d3609a49a98dd7244a008c752803f07763f441168095073d008e0068ea706ba0034753918f00c20034753800f000e3a6c912840d1d5202541d3856d00460e1c751407d807e0eec3ac406d8be6003475380c300da3aa4758800d1d4e101c03880fd00fa35bc74e85ab000e3a6c030800f04d2291a07ec06d1d5202540068ea7080e0184038800f000e3a6c134922501fa3e2c01183d881fb003475380c38ada4472011c061001e001c74d8269244a002401187e480fb3a8c20381ab1d5e200429987390a2901b600691a31d4d01861fe8eb1001a3a9c00bc5851b150036004800d0186005a006c00901fa0aec3e8807d01fa003475193531bae003c0038e9b04d201b47558061244a1ab40d48eaf1d42478c804413f8576002409f87d0823300240a0924a81fb001c74d806d1d5601849a98dd7001e09a40fd87110e9a01f491285f31d621ab41db8ead00124e0c74a81a91d5e102491c83a280fb002400bd383002d01862ba922e802f01b4755922f00fa15b49a98dd7001e001c74d8e9500da3aac13492251086100403083b7002e3e2c23a8ead1d3a3abc29784090a2a35bc39c407d9d2a003c0038e9b04d24d4c6eb922500c601f475885750802018445487e70fca1ec4002814322d101f66d2806d8712003c0038e9b04d24d4c6eb92251b5a05941da83f31d6201f474e809b050e036c0368e9501fa205c088c0630f624ae47e88cd30d764bf40028081028607da07ec1a702223a8a03ec0071d364d4c6eb800f1b5a3ac41c48165001201f475180fd249604461468009199e)))) (q (q (ReplayFast.packedGroup 6 0x381a645cd611ed932168e081c88e9b188c313874c98e707845974c65845e29d261bc1b311f50a8615482a111f6422c06d4c2f8e72167a613ca3f090e28d25f2c4e912e1223e31b923681df03bc05847ff911e1ffa04cc88f013116a644785a88fa3223c3e843cd911e0f320f6c88f03d9030e44780c297c7223c9364be1911e3592003c88f000d0d3e447834e97af223c6824753911e1d4a5a7c88f169d23ee44788fa9023223c40848f9911e23e25e6c88f19412f064478cee90b3223c42c4b93911e31ca5c7c88f1add21164478844971b223c67f4509911e14225b1c88f197d176e44785da81b7223c06d4035911e00d25aec88f22752d4e461881888e711cc55f438789e20e1a4b8c88f212924a64a68b2292231c1476f80b08757223c3278cee801b00345d1406b89c20de41d586030c0a2444035486f894225c2401cdff10050c567e483148f07088c88f82850d2d1d962df85b716591d6e44788ef0bb6327a263c4c70f062f8c5f38beb0eb61d941e384d716ba37b23c1c4c70f0621bc6de8c0490df0de42de84e116a6458c2cd8c188f073004217878311b613bc8aa8c128f07300421784e11822304c2a287830eca37b23c1c3c70b7224a23adc43317c1131e2638c0117c6301c2de84e10ec21e0c0068bf0898f135c43785bd0eb62fac5f683c70f361e848bb8be911b613bc2638605246d1d6e3ad88db09de0de42de8b9b183e31fc06b4b5d8b92343a3adc42f06f216f426b8b5d0a862e6c45d88e509de1ee42e486950c621d6a5aed163183123961e388e490df135c5f38c15085e304c2dc915509de236c608863510dd24ae44781ad12552d4e1bc83c717364014472497185ce25c2421c1271086000258ec37d12a61192589cbed06f230523d4c1e114751da63d48768949f060c0da4a47867e0cda514cb5d270528662de909a93df0c1417149cf89ce467a43dc2d325f511ee0a1847a839f21ec46a8159039d271e2e3850093870c3c66e9138937f0c2412d49af891a0e1a1d5c5bd075526862de916293371ca439a8390931f116c09a46498c9219924b7ce4b212e394a4b4c4e70a79255e08d8466914f13c4453492b8ea607b247bc6350c722a5a0eacc1303aa2ca22eac2850ba923b6275846691cb22ec6a08d1481d3084c64340998132036a070c0e11e0e03a477c40e181c2038c84f48af8192459a113c2271db122ae34a832e914f10cc18a489f811e0254767488789ce119a442c6970a2d211e0498095212516a634c85a90a79210e36d913d0ad520ce26e8e84905b12548004823884e180240ec5bd12b1205e6ec8e54900f1044a1447ff813620ca3fec46b020d1f9e27a84f117f91f968f686568fb34e0c17547d18d2e204434c47a9987e303424789be8f4f07840f9477b8126023c7774769987e27745fd84a518b1121683e8b530b7632421e0c48523561da41e04779819e06d23b7c54110d51d9627791548ebf0c942f4474d839216523a5c30914251d1e2de89688e4b16e452547218f561d4419a8ee10a411c6e04b82588e2f23dc19547118cf2101c8ff4709866a4d548a4427d840e36c413e82588def24ac4c7811f149d1bc6018801f026d0a2e0b38127051510360b38f3d05690a2603c828908191bbe02e856917191bae26c86d88dc313640b3811f0db3208c0bd46cfa23606d235ecdc91be91ab6356811f13dd1ab64e7812712dd19fe18789448c43047c35e461b8ff64c3c37046138c4a08b2307ccc70dc118366918d0a8517208c14545ef860a0be22f3c22304b1176644f82588baf26bc5b145d58c36184c3108627244d174618d93268b63228c64242e78b7a0b9a2d4c0fb0d9d0f6626b8e4e86270c1c189417f89c605fa1a5c4e706950b6e30783d882bb0b6c0ae42438486476a0fad25303e9169606f91028b470a942d4459388d23cba285c6550a1513e62e284f88b17023c87a458381e20f2a2c0c2af1c6d0a76182829c8aef171425f457387ee41ea2b7c5c31b41153e33a85ee8a8f16fc40e451f8646400a285c6330b4513e61828c36893709bc5e04477892e3f9a238c4e31b2d11be1ae836708c9113e5f88c0909ee2ffa16fc0ed07950b660768f72820f0684083419d8062053c16c82df0339108602b835f0705105607090a6881b1864384440183561a0ca1a406f80de2f5c1db83b3075e39ca037c06f08020ef41dc8e7c880344341df8e6e80df01bc88743fd9fc2437a1fdc4e7096214f21ecc6170c4a18740a243cd825a04ac23843ab89ba0de424c8d2a874307fc131439f8ede44d21cec4f70a3d0e6e2e2850087230c3c703438f8bba1f4a1c3d1991b750dc62e282a503fe30da1a6c49b1f010d2e2588460865b12c49c18109022a1a8a18ac4d902ce3fa2173c4e11c350506270882c827b050409e924685c718b47d042d1892a423a167c5c523250b362a085bd230621aa165c7a70ba90b1e3178d4680df01bc8924071860a01c214cc127089d0a2e09384e302f50a0e2db85bf163909de2a7822284e330bc25089de84df09bc24889c284df09bc24a84a117c109be4d884871365099e442900717ca271c2498c2684bb116c8d2424f8a761afa0e7c1cf14323ad2126c0f9037909160a1814684830ae46e8906c845b0b94173828902dd086e2a08d8083db07b434c421983c23612106c311264d08166118c0f091a) (q (ReplayFast.packedGroup 6 0x2c9219acb6f16da342c3f491410fd618cc5b5833509ea403c72691b10b923944586465b89d6075460b8b77181e308431c85b70a86196c3f587dd085642142698c088ba318fc7d1863f0d3e1a9c68587e922822ae42e88ab48d93342c3f49141181617445fa46a783aa2b0a34fc63f03aa2ddc3198b6d16ce38bc27b8b688c7f06c4006460d841e168a235c44f09ea13fc5f9400d8d3e07540a6800d0d4e0ca423589a300462e8a235c6b90c1a0bcc6c7839b0d9226344d981e10c7e11ac41346c980462c8c0f08d868d7326e40118bf48d4f07545d789c1119a12545fe400d8d3e1ae435386c917422ec431c865b0fd61e0400646c989361832353c63917ce1a9c4dc46b983aa305c5f785bd19622ff2353c4a11ce11a7e0ea814d16ee2dbc34f8329029a1a9c31782f31b1e0b4c48046a78b7a2d9c6588b688d3f2db44048b688c13050c39b45ed89ea1ae22aec16709b21fec987916e898f33dc6004315984e28ca0a6c219029a2d7a10cc30f06222dda0eac4c703aa08642c88315064221cc80c850e862b0c5426381d5043215742c8c4e7096245b41a1916d0cce330419e88dc8abb2ae4239ca03151625e46778ab483a7074c1104315898e2aec333839b09d629d40f08a8b156e2ad455f86450b21086610c8cbf14e9086633384c703aa0e6c10c83150c8e28e454f8ab912f22ad42de8c9e862b2adc333839b0b36280c272831509de2af42a08ab50c8210cc239869e862b37b42f983fa8433199c263839b147630040b389b9023e1baa0eac1d5043228fc18a8b2f182a31cc60f82130aba3374181421983aa0c545978c150432131c60f8c730c1217b45ba46098426157417e830d0e72306c2758643180e164610985430b7e23241e387c91d1e23822aec5430b7e1cfc3a087b70d021f2c2ae854707c216ca18ac1d5062a303460a84c70cce0e6c6038a3f0b7a229c5fd431583aa305410c84c70c5e139c4158ef317f62dd459786a7147e337460386450866164460f41d583aa16f43648609062a075410c87990f522ffc26f87a68f53131c3178ef316d613447e247998c120c540ea84c70cce1e645ff84dd0f4f3bf45924799873628da304c6090d9320ac10c45ed8fa6131c33385ed0db1182626b81d5062a182436486390ed21e92364cb0d066a1fec5b987c51191182610c84c70c5e199c1cd8ef309a218240b382a5060a17143cc46099f8a288218ac1d504320c54263860903c20acc0f98729261e300c39c830d0e263012304c62f09ce3bcc5924315843220ac0ea86a7098e18bc10c84e71de643dc304882d0d92059c18a843317f2078461e431582ce0c542c887a718311b2651a87a9147a10cc364482da1ee28845b481e108660c546a88b708c1343dc50b8b23161a10cc18a8b2b0a8218246ff848123c116462a182130b2120ae1908c2e83ab07542dc8c128db318bc72141d584321b64605882d1652304c10984dd03aa0c3439c8c1110560f1c600482d898e18bc33385c5060a0a941cd8ef3180228ec26881670f33256410785a3100a097a36cc6a714762fd431b89b9194a240a353c1b1043113361e3843302ce32e426646098c6e15044ab4387891a0e1a10cc21912f113060b386a68433086427282190982047c66e86d88983130410c86090f322e8a304c5bd0c111e6608f882c8ecb1e6426646098ee625143f5830d227e35b439c8bf68b2322c430444c1843205dc6528cc884331d942608a3909821d9426385910432137460645af842616ba19acb6d09a62daa10cc66707361da443382190ea21fac89f91f517ee1ce418683351745219e59384d316491646260876509ba302a260c7651406219c263862f0cce0b4c4948b2f18e6307c60382b304261cbc47887cb09821642494c4c70c5e199c16989290cd240da494cb23165a18dc89f85430fd21abc2198b2492032c3466881e123d9219e652866918591d9648081b9098e199c1cd876510ce24a466785bf165e129c5934929925216fc58a88cd165d24a65d488cd1829219e3b287690cce131c1cd88671afa30523b2c667098e0e6c4948765165216ec60949298ed2131c4cd866707361dcc3f58cff0c9e24a45d68c93181924a689f892893372ea45b78c0b0c9e324a480c9010576266c51f8a3b146a43dc5f2499b898e18bc679899b0b7a34124cdc62f0cce0b4c6878495175a2cbc4cd8d9c9a1f3bf45914d058cce0b4c433c2bb10ce43e45fd4901920228fc51d8a350c6e2f9624a8d20920333cc2de890116ea2da424a8cfe920333cc263862f0cce0b4c3278be50d2e17944804be5864a2406682848117ca03544804be58756176c5f24d059252219e4a68867165d33ce263862f0cce0b4c6528b290b8233ca67fd0f916e933ce60a886717e933be247824499bb059c6034cd38a120962668cb75133a44fc5b445a98b521a52667cc1519e6302a666c1672295332660a8a3b17ea26e431b89029473139451c4cc79ed60c9a51cc4dd147132fe55d907f157d15462a88cbf07ba0f5c7804cbfa1a60f8c78245519e0e439c1f090d485634334158855099771a647c1869699672aec55f88e5156d329e1b788ec994b30544dc849517e930b660a8bf5185a3002650c36f194e419a5f8cc07136a12545f84c9f891e324e3b9872092af07ec8b5873306de255c15a447b8c8a11ea647c30f1e6a) (ReplayFast.packedGroup 6 0x123624690d68b772a340a18ac48af318f4471451b9fae0eb472b432f81b20cba246ce5f076243821e0c3730781035606a883d092220c21c8c33507221232250c43d2405123626b84e514c629444718a5c88fb317c24a89f4888712a424889d6886f139426b8a1a8723135c07e43518c6e380a199c4e1086d0bde59a8b3b17662cb2179c36f0a7e15aa168c09b012e0982160c5b90d4d08462e28e8883fb137491b41dd99d22e348ae80da83b719e433b851a8223169c0438262820b150c2ab8e330d5d002e2a1916a800b0014082800b13b626f2082c00b095212545fc8005800a0414005899f09222672082c00b000a12542548b68800b001400581050c7219643f692050b760444248909b13a5044684d89b4820b044400584a9092a2e8a00ac37911c90016002800b002a04120a6c6550dad041631c86590fd646bc023c9670922258a00ac00b0952125400286390cb21fac8f58dc5146900160058005002a053431c86590fea1d5c3f487350fd61cf48f5830902ee0acc15a907503b2011c08285c7066504164e484430b723f12023c0470cb21fac3e385430fae360c0ee87dd020a0d441088926829b18e432c87eb23d6120461f862f056a046c351861f05a500560058015094212545624015801612a400283090c5e00542e381db1bba05346c441db894e3dc2002c6550016076c4d6865505e607f43178b2705a60ca40028d8e83fb26a424689a483b7002c32a89ad0caa11f400ac00b09520032005c00b1532002c4c38015001618e432b87e90e6a1fac8f58391056900560ed80150c72195c3fa87570fd61cf48f5800b0566270c54141e3a1362ba20edc6390cae1fcc3d787eb23d6002c32a8ca303b607f423e8c3b218e2faa0edc6390cae1fac8f58ca30016195417b8acf0b8a0c2459381e316122bcc79b8afa802b2ab4005c00b0b7219743f6909b1521002e00588cd0c72195c3f591eb12ee3714500400b85821464005865503fa165c012867d119a18e432b87e90f161cd43f887c30fd647ac4bb888b111a29cc5558a9f15460acc0ed901b0a8a37fc1c98399086a00520fec4e903f90b061688fbb0581141e096812b17ad0b4600584eb0b2e0b4475f86390cae1fac8f587e911ba15146ff87a9056911f6184844b89d6255a168c655001607f426882c18c7234920fec30912ad078e27382c703c60b42005c8cd0015078e38a816c801718e432b87eb23d6002c0f1844b1355078e31c86570fd647ac00581e3056a07f44bb41e383c6134459141e38b6e21fa005c6390cae1fac3da800b155238f4836400b8c72195c3f487350caa0bdc0f1847d177a26ac0058143164e175c160447d89d2171418486570fd61ed42db88bb06de219c168c2c70c3e05b4978846483c70c2432a82f708fa26ac5de800b09d6078c168447d8c7216dc91b84d11646219a005c00b17790b4632a84bb05a1112e6e28a2c886f426c61941ab86ee112a005c00b176900560a18e0708fa11fc21b84330356005428343998a8a17341cc8578964f199c1cd489f86ce117a006c655001901ae24c806a826b115409a439581f60e5209ec091113d0196032813c964b09a489141cd852207323cfc4d70f3d078e9078c8a82bf057c0f14b238cba1fac8f587b50a86328445d4391823e29541c88a2e8e9b18643a649db895212444ed4b198b8a0b1a58ac4dd1da92c367dd887e960318a41b0845516a92a3e49a887e946313945184415811e105252fc4e509ae297a525c14f241e10f43514a418c722a3a51ec4e509ae282251dc4e509c2292a51bc409081622aa513c6370c722e02404c3050b8a20242d14a2383da23bc5a74a17988a12844fa49d1972212645bd49b9885e33324d9c5c30c5a46d24d1c4dd09c22de2201c2f506911006201840085070a0c58c8bd4933713842728a22914f1384453498d89ca283246ecb01152e2a0446e8aaa92b3202412d49579a2200924a2c0ed04bd24a62e085b916592406078825e91c3049c00048dd84263b12464c30905c51f6632787d891630c942f28ec8826b043c09a48a789ca2812433caa119622a8a116c6170c4a1874311862d270a08b2416c0cd079520ae31a8b5683eb07d403948278b7230ca404c28f04bd06ee06781ba8f5310ac84347a789ae150c8e4479980f205ba1b8c30506e107d639581f48ebf059c7a8404d809a119239bc28504ed1c2619280da8dd71244254897c8d9316e42de8c128d734bc40b646a7a35e426c522469fa29e118232dcb510ee518fe2548bfc84e309c4243849513a1072620381c88c1b13fc7e545ed83ee1d7c5b145d190e6105c3e9438789a60e1a206c43309b210322aec4e309aa296a224c42d024e230c22444c790b218a219ac4e509ae28da17fc00d1581081626a842f1e860ad2011d211036d003617f800d040a2a2c19a80230d722fc42de855c85ff003450140239a161fac39e802306360bfc0b3860d098d008e4b1802314690cd6545800d06690fa69838fbe840b00341028335040a07540a687091752289c2de855d17490cd60ea8c17148218e42de84e5246d08160ea8b7716de28845af87e10ea216f48d3400d801a075431f85d1066a08145bf8ab9091a2fd479385b70636129c31985ed13690cd632d8d0b0fd2450419a831b0d922ae41f4860d8636342c3f5873d1b2637dc17e81d90c1a))) (q (ReplayFast.packedGroup 6 0xa1e316867b189a0aaa02fc65500be0bcc02f8013053a171c182825b04c601843e985d1050e1422030c0610b8e11c2030c5c7060a098c31688d70c3a0b7c030429d80260a7432788730ba21acc28788730fa606cc2988b1311f50a762858657086e1fc43f687c3053908b64de822d03b510de21b8633105511c639a91910d7e17aa21bc437246e0a16142890316590a762e0850b246e0e440f140b1989a01ca02fc65500be02c4183829d0b8e098c2e383130c5a022425e870b12850a7602f80b10026195425e85c30ff2009411088b10c9e06b4589834e8163017c05885c7060a0a7412d4315a1763e6a14ec7f90e6a088a058c5c30caa017c00984bd0ff20884058829d0fa64b0c41b87050166007c1f2806f14062acc2388ab8816302c414ec8d512c2400202fc6550a3e170c14e862d0ad618742a5805f060a096c8c9911f0a72180202fcc4d053a1954009856b0a96088402f801b016612e418a88b1153221ca02fc29d002615ac312854b00be22c419082070fb1017e099856b0a92152c05889dd0112017c01a88650b62220442b429d8caa0a7428fc30702210a762e18fc10a3e0c1414e825a8a3f3f0400986550a3e22c43e9821d09722c4c61b451f906e3f0411083158caa12e418a449d868634fa18ac8d512c24d8c543429989ca011e02384a9092a28d20f6c3210c9e07b2009c65500260a6400282f3860e112a14cc2990026001432a87f905e60c542d142f385e6165c14c89a316222742179c013000a0bcc2e3862d088e46540cc84f885e7004c00282f3060e1272251c51f043d127632a844a893329cc91b44478caa009218ac0250a3e088a179c2991f760bcc2dc8b951af90bce14c85c31f763f147dd86391f862d2c2e0865909322d1c3f5842f0f02419c17984468533004c32a8111060e0012088c5c30c5a377401240138222004c1374111800a0a642d1820f0b2e004c0888fb10cae1fac3e391eb056a25b42dc8acd0a8a16cc1e38ac68533165c00981111f62281427286571f8648b2088c299090e12740888b688533004c088899b0b2e0a64449812706e6288214cc2990fd6195c31a806d14490a663c0829913fd0a162dc8a1c8223004c08886390cae1fac8f58d290f02281c5d98a028223195424e83150c7234d207ac0f504c5004e142859711ee19643f581110946004a088ca03235e2afa009c5a1050a004c088882c8b430a142dc8abf0223165c47b81110cb10a160098a0b152618e432c87eb235e2bca088c7f30f5e431a009c4e7000a004c18285c705c6187c30e8c4d163a018403989c30222484c14283cb0e561682009c013083a004c00285c30c5a139c32a82f50ca705b469c40138b2e004c273865505ea4d4c0b68d3f03b626f447b811b0c46117c2408ec68027195417a800526a605b42e1862d01420df42b0801311ba23345258653222e01f246ecb5b084a17cc213875311b9004e00286550b86028424088f70cae1fac8f5873d16be0ad4009811f119b23344c289a5130d004e4fe8a1513fe004c5084b5f96b614bc21285f3084e1d4c34d4b5b986e18025abd0c521920ed472a4a398cf2098a416ca3910fd0fae27283ea853b0a744168222816302c4885891096772d6c43f4b3596ca2a82596c5b9132d2cae3198b51246d2ca62478f448afb199c2be4b238be601ba589c09711aa3e72556c62903ae2d72553cb9722a111ae23581d4953323547ce8a7714ea176c7894a8d8816102434d475b9426028c54246918b8a1a44349875a8ebb19143ae41dd8b8a0772539c4dd20c5298e5548aa700d62a824e8c9d110fd29762dc8fd88bd30c8c2f449d193a248da522ca5d148610cc5224a418c6e290252ec42f085a29424d0c37913411d763ae8fde89832b945068ad909822bba321c643170619045cc46438c8619146314a3b89ce32ba4aec1b501f20b7c12c467398a619cc63849419c8a1132042c08512d1228e4518b1285cb193c9c182e490ef257443b88cf1c3e250250dc4b122d91ace0a886b30d2d0b0651d84e10fd61fb41604a019e4a3bfc6f48f231e3236b4774418b807a062a4f8c63513e1110e32a84431949021604281b493db18dc31a8c5a93a318d431c89d093bb442c41149db983e0f1c603488b911637a22f5c5eb0c011c4638883a893af124c87049c9829e01f24e1d19d04b5228e1ba8373188516c62e08ec28233228c08c85b109e231aa4dec5c30ad5205e40b8fb4935b0dcc61c49a98ad2167a445c88b1e4517362e68b06934b172c4c5499f87fe0fd473e499d9eea3d9c7b2497780620e124bacfdb1aea382a4b3ce5321820ed485a496382aa3dfa471c4eb06fd1a769828ff10d3923760ba869a8b2b33ac2ca488b877e0ed478c46a78d4e222a433c8671c611da60aa8fb88df3464435f46d78dae1da2375c6eb0df11b5e61f86d691af139c8c9448da0ba05647cb423384661232466c98912ea235c4c5488ba1c2373472f4867a0ae0ed482d483d9c52410c1da903890630dfc03747e786460d3a3eec7dd1c720ecc71a47dd876e0efc83447a99c7641ac1da90728e6b03340db446ba31e01ba227c46b089e1f9c60746f99312124c56f451b8e0e1bd41d686f887fb0ff428d90271cb91b5e36b84a50916277236bc9ed09263162353c6a71cba0ecc72c46a7876e32d22ebc8011b1637b22e6c3c715d5) (q (ReplayFast.packedGroup 6 0x112206ac27f148d034631e839c80930dd4024406b80d6034418380f10ba222c40ee802b00d6034407885d10fa60e3c06a8151260a03a45c98b51126a253444140e980562d4407484dd10fe48dc25389f081e300ac03580d10caa03c42e282a51b820c4c02f8323069e084e326859e81e303540158b5114821262074cf17169231b464380e91ba503560d880d181a201ac27c80d50ba222c428440d580d603442d184f90caa00ac06a8833045a03c42ee88f71a7503c632a80d52156399c0788c830426167a116c655005601ac06880d50981084e39c8737192903566e08c371b820a942e28e67104610943a98c2e81a301ac06a887309de1f4c2e480d1042607847668a790f4e2a0a109c38f10e613bc2ac81f318c227dc5368c7b023e103206ac0d501a200ac5a8883322e63f1453840d5814201ac06a822c83fb1704386414988661e7a06ac1f7169e1ce2068c02b14fe2bec4c68a0d04262b642668ae480d700ac068829903fa01ac06a814915ee2c2426e918110fe36e408d81e38902329a06acc891cf20352035c29901a201ac0f140d58292035214ec7eb0fd20dbc6a54299836207f60fe80d1142a16f42728287a16648da0fec0d100562bfa0f1c0d100560a1a06ac86118bd034606a80d1005619542e282a50b4606c418981e30736185430e93751c3201cc18691450b92180464191470b3d078e0f180d5036245243f582990c6616f40fe42999592138470641e381aa06c40158aef14e6260c57d84a71c29035606a80d10056168c10782990b7a078a14cd1490fe61ebc73d88bf053229943a38a5b094e34ca14cd1490fd61cf48f582b50606047c9b841e3906622fa06ac0d501a213e407582a50b8a45243f687eb060a16f414c82c71c32078c37d91af078e282214cc5bd114e22fa06ac0d109f203ac2e2830500560354163910715ca059c50640d5923e4d8a068c0d501a245cc54340d181aa00ac14c909901a229f214cc1b1213216f480a89fc81ab00ac06a8afe850f31142708c4513ea285c70940d5805603543198b51131a48da06ac1b101a908b601581d683b7170491b41d78caa167a0aecf17056501ae569806b15ed035657780d189ba2caa02fc3070805011e1ba89ac808b247c0f08960807b16f44c9402b8b2e0a6433380450c5a170c015830907361fe44a185768057170c01580450caa017c225803d0ad6076c030811b126a16c48c0403d8b86004c14c805f189a00ac458821f187e195402382f906fa45c41bd82991b66110401580450026193c33381770c5a034442c84bb108e40ac72f90e9210643845e6856100c600f40e18355005e075c3148b0105ca05742508f5b00fa3ff408186a881a316c4547405f8056195444a865d053a195444a85b9161900ae14c80130c9e0114458802b09020354155402b808a0a640098655008e017c32e87eb0e7a044411688b109d2199c4648287005600a4068820721620c3470e82fc850f0dec1be864f1162199c31682ab10b2114c143405f80260a643278045008e18b432a88b111de12e41558019005a03242b780c500bd0aae2748bc10bb625c214ec7eb0f020bdc2e087ed0fd60ccc3b94299888e0116023804503710a161c98f18808b004c0238045050a170c3168655139e08b418582f90532026c4ae429986f60df432788ef09ce22c42e180db171a216414c8427104610f4229853d0fc60b9214cc64f0cce18b442c82878ac218a2142c28504e2011c8a487e922821fd43ab8285050e0a6445f42878b720a1c2488bab0c1a3012143c7e105550a1614282871fc62852143c50b0b7229bc48189fa845b0be411642858a16195c3f887c3050e0a1445f4287808e195c3fa87570fd21e2c2dc87e105562f645d58fa517910a161c88a5e80bf0be402f427184e2125424889c084e318fc4ef4045914e011414285b918fd011614282870cba1fac16087f10eda004c14e82710ff222c410382230b8e313492085b905e60f7c02242f38b72311c02283db22662faa143c4e1050e0a1424382f30e521ccc8e387f50cb218d407e8c611372294a179c5b91a522952143c87f053a171c32e87eb0fd21e041438637085a46a41b7856b0a7e1aba160ca43235e30aa143c5b91b222952138c50b008e0a1c32c87f50eae2f6c13842ab8b722efa143c29d0a16171c02388a7050e0b0441382ab02ce1c92160c8a70cae1fac3c082c106de15ac29f86570fd2364452286ae85571e94155860f18950b0627991a91b222942155c5b9145e36445db429d8caa126c453887f0cd23f0c2dc85c11c26265a143c65d058221fa142d2370c6e18d45298d711851058606c832a80c3188c283912080bf188c30e8612808f011c61f805e808f004c02f80470fa6035461b40478caa009403082a500be011c61f40ef8fbe0582023c28500c2107427380ef00be18b42e180471322028c36a8d3880c319540128285050e165c030428780be30fc2cb805f00260a142408991008e028c2e084e509ce170c4ee8089050e0d0c116836f053a106c1f6429d8a7a0f4430042858caa126c02fc013050a0a7402f4285888e0a12154c4eb003604b4654428580be0a9402f8013053a017c15480890b8618b4155828509a2194a155c5c30c5a0cec1a087df00e619ec2688285850a18cc59d42858f4a1704142429d8bea1f4a02fc59700bd) (ReplayFast.packedGroup 6 0x1db61b98055851614f427484d112d2015461a8a61024e1db43c4894080ab25a4145853d09d21ab427484d10eda1e2402a847914991db60ec88bc8ecb228c5358c79188610bc093891a85170a2c3b289690b9207046594765802e25a41bf8764851716744b4853d09d219e433a85f505160b7c098826315a2284c3ad88e0851725a429e867509d20a2c2b5854907ca1d969a9806e851728fc5f6828b180d1d7e03e89888e8f1ab44ce47378926477a204c40901b5184e15d81430cc6184c98387368c27184c6d983a7223a00c40a789748e6f198c7ea472d8b8a26fa285c4330a15141600e85048e57024c681471b8fba1ea22bad0db0aea415237bc133174e1bdc7ad431ba05e42941178f0c82a306b406d40879dba2bf2006c01f0066199c38d800d010e01cc3958329242630c48ab805f0f8219c4337859d12ae0542043c01f006200cc8d188f92896146a006c00d003e021c17f859b1516007c38d8abd0cce2afc56185cb063636ac63e86d08e37199c8b380cf24222c5a043c6710cde16746038957147e059c043400d8ce219bc00f8655001a255c38d80868e4b0764015471b8caa0034338866f12ae2adc0b38a02810f18743339107010e459c38cc5972215182618d86088d73199c4e3420d90260832328c1d900d516560ec8d848a9f20f471383bf0766388a0abc3b31be6055c70244bf8876189c30f86190c5e07248c7841307f63c6a235c019115d0f360c9830a872b42441e7853c86e316e46e541f3849e292483b823283c7078c2ce80250b2e0f0c0f9802b1846306c51f84e5183e16e43b843418ea21f820f9c1d903c6165c0f9859d03c6009451f84e503b21c342dc8c1e83e74dfc0f98c1c83cf0be41fe41e5880a093a01ac1e703ca00d2151c2ef0c960be2101ceb9057a3b92100c7e5131107be55783111615021e2e181ef0ad6482c043860083df1c64281860083c73fc4a09869a825b0c14144412b84d23ea203cc71b0ca201e2053c05d00ae12fa03cc55300f2029c375806a818b017c1c140a7814e195417c80c5061218bc169816d054645c2062c07906de29cc2de834080f3029c18485c500f213ac31788e708c9029e2a98b5100f2029c06284d71d9903161a081e310fd029e2a98b51204101e60c980790c5e1c6c32a8553014e0be435c80c5025a116c1b7811b09d62e141c1835d0d4e231c55f40c5825a45c2053c12d03de17842ef80a680f31c6c27585530caa0dc422f861f00f201ac1cd81ea80f313ac22f843b0c3e04ac096862f05f2100c1008203179a46140648f7722ce031463480790a9e0e5423543718902046c80041ef825a01ac40781eb00be07bc1e68e6704021652053c06b101e07ac1b880a701b51c6e00380048e0b396c73084c31c211bfe0f08d088df732148c746eb99aa35a21ffc59d03a90046371924908ea0ffc008807e8d532a24558469f9e8e391c0aa8fa68d0b056c1df81591e6119a678d86be81eb171407a4657803625da1b5c36b2851194e549814315ad03d62d380f5011118fe0668d0084ff09fc8e5461387520e9c06788fc8c1f192c332444988920e9a306ce111ff60ed47fb46059e06377c1da8f068c07018c0348e588bd720046c586948b670abc8dc45a18c9e0c8418a44038c32100a2bbd05707fe417a026d1670116013212fcd0726ce097a279cb03160e1514279428595822c0c56f875b0dd60a122aad11d0752362c482454b8d0a43fc8e5453f8b8e152c0f2856a851325144ac4079851201e228fc48b1a99130632786670c5a1584260450b89e21e7a283c5130a2d13ce56f8b0b15d60e6458340ef8b8618b40778d38899b192c40a44c789e21dcc3c640618ac201820f8c1f1203e39da260c37d08a60dec26344bd8dfe0602253cb37024e287a250c5bf0e590b9e17387ab218d126669b86071b7d07b618281ec892326044be8985073e25e2238c64b0c561e64170437986f225ea226c1e112e51126065846e85cb00bc15682e4888f287c08f8998886f0dac1e9441d8ba2143c439440da17a3e6a201c6230c4e4562200c4e113410e7e1ba839f0edd0f6e2df83da87db142412f43db83c2344a199c4970c760e4c27b914c8337107c0cd42a986f20cca151c0a9055101e619580788427026c38d405f80662452003c3550caa154c003806b07a2203c152805f0646084c2e282a5069e0a8c0e58782800f0d5432a855300d60f4440782a500be06b40d8832f000e27321e8c1eb00d50e7617a8070871f18e4693828686ab0a1c0ec918a850f0a1c015898d06aa0e74447839d117e0a1c0158c5f18ba1fec91b87c50c060e3a1cec02b050e16e462e8a690c6e39b408f89f2873313fc0a4429d86f21132143c5bd050e0e4426b80fd14be19646c1854305390e462de92370c0a18dc56e8a070ebe2b52143c8a706aa16f4810828706820de42aa92370ff61f14567838f8c0a193c07e83c71b9e4552143c391050e13941c7839914ae360a1cccd6714dd0e46035839109ca28c45178633071e360a1c8c5bd117e2f0c91b438f86ea0cd2143c5bd117e0a1a1aac06b00090d0691b86031b7d0cce1ba8be886272e3c66940bb8d3602ec720430388c21a7c884845e85fb04945a942f78c820e6206ad24501a90bce33386d885830c14495429989b21d92116c27908010546152880881e30c843ec40e989c6))))) (q (q (q (ReplayFast.packedGroup 6 0xc9c8294253a0c209b4827423f847e417401c83e30a76416a11fc7a7047e11b4149423f8072094c3b1823f0527415c1f0827ba3464162129c0212312041c0c18fe4847f3d7c2c9905b0a66417a0c5c7a907c633d47724039831600e4133905c831712d401cc0210072416c0c5905d04a626dc11f905704f60d7401c905b0316417428e82bf20bd09ee01c905b047e1e0c82b42538f520ee41df90551c62016c8b3423f8316417401c905b043b0ecc10e8ab4846b0fd428e835a843b11b43d3418b8072416c22d8139a0aa03de1f1813880731ea401c9055190610a4880840b20be062c07b8821089e37b425d418ba0be415c82e83af08d22ad20b4c0210a22275482f41398fee3b9205bd179095900e63d48c8320ae116c82e845d00b600846aa8d570c7e44045f1905f20b211a45c283c51dca00e48b38e3080730edc01c40a5876e11b401ccbc70b4900863ee8e31100e1ea4010905b0a7606dc0bb80b71dca1f74718803901be008482d85f30bfe4184827826d027202943668727052e0cc49864139844a08a4117904b10b64042060c133025e043c22f40b7816e065c0cc802120b635546ab8b84816f008482d87a90b4e38c40db853b20ba12340ad821d1e7d008601080b70b4e38c205bc0b702d200843d481b70a6e417467a879e816f05a401080eb1c6208fc3d48169036a08d405b80c10662355c6aa802101d604e482b822500ee0954129904f0526062a11ac169004203ac7188235047f21f40598f3f003605543ff42359aae35543d4802102d203ac71880e7066204e482b83f300d2095403b90110492094c11f41698272415c1f980690042106c3d48d551aae06440c281991e7e3f9411a8e3110ce055401d8f9702d206f413d82790536417c0cc8191260e16842018465024a24ec569429ba60e1684288427b8f5206f40d281a320be414c98383210a2109e61988e3101ce02446aa8d5704f23c2469c9053209e09ac8f8427980ae1ea44059011015a3574124823fa09e42dc82541698042064479f82351c62146401d81390836219c82b80e707e605a211ac5a7004104e601085a70271087602991a0827338c43c180211aaa355c3fb8f3f02aa15cc7cb40418f52022a010c0410f1a41543d48021091a022c71840218f1a415401080411f2e1ea46aa8d570e2a38c40aa8f3f01aa414c09c81b5149e064c0ca8fe5043a19ea09cc78d20aa01047cb87151c62055479f845b00b608d40d88138846b00840208f971aaa1ea43c690550e2a38c40aa8f3f01aa414c6ab81b7030633147f2821d85f6412c13d823f043d0106010878d20aa3b9407187a91aaa355c9c293072706488c79f802f00523f9402083f702f21bbc82b80690e4638c40ad905d046a12ec298905f07ba069482c829b070a0b74829827904f608721c2d0bb0d2a490a11ad3830062006c983865f081a160411a8561065a0e12391d38300361fe2377cee50b13468c3cc429b8502104467c40218f1a41543d4808b1c62201c3d4878d20aa022c20d8d551aae00847cb829b10ce15ce1ae8113074e105698384030b110a6e14d81771dca1ea43c69055011638c401c904f082a4044041936d0eb110563c690550f4a41641af945c80430a6c3d4878d20aa022c71881551e7e060c0c98fe50342116c772841b0042219c20a837e804338c4031904f011e008437790612172404220ad04f1dca15a42b2901104c6319214dc7a90f1a41540458e3105364174246815b1e7e0424897429b8f520c7482f83f50f1a41540458e3100c6413c772808f08360a6c433802120c209b43918573082a0894808856919b51c8e0d2876c853700e4071875914061b0c36287270efa1c8c28c80a303720cc414d4807a0ba12340ad93851e7d1ffe9c18f9687ef0fdc1fa90611022417a3fcc7a922cd1fce2d38ee48fbb1ea404447d987ae416a13cc2fb20950876047821d223e089483080a504f24b22089c11327051f1e1ee835f20b11f161f190548f53033406785091dca1f143d490588f8b03ec82d80cd019e14243d247a981f6416c06783e31e1641523d3d3851f2d1db60d4876c831738c40c590108f4b0f74772479f82b63cfa3ccc3dd20b11e361f18ee48f07468c82a83d720b11dc60b98fe48edb3f949118f968ecb07846f145958fd6165401544bd8ca20aca15cca05023e25ea14ecb8f0ffe2212145cb170cf5090e26f811f097a37120f1c4e11be1060645885d10f061acc0e5850909f1027e41881d480ab14f42748055050e201404f81e303020a2c00082431ed20f8c7bd428b8a7a13a44b481328487015432a89690935060629e84e900aa0a1c4b48180813f14f42748055050e25a40c0853d09d201541439329013d078e4b4853d09d2078a02ac53d09d225a41459329048601540f1c9e91466047c4d84055851601544b4853d0cea13a433c81e28487060404f41e38b3a17d41bf873b00be07ac14486db0486201c4ce41818ad20dfa04fc017164501564b480550aa6228c14581d90a7a13a426886ad0b7a230c04f88cb0539027e6c6882f189101564b4828b03b214f427484d10eca1ab402a836f0516076429e84e909a225a40f18a4d17da0ae439887010302027c9948b2307ca468c378899c83c725a429e80550516076427484d10eda28fc09982b90e621c040c0809f07c63dd47ac938d03c5) (ReplayFast.packedGroup 6 0x180403f80b11a7d030e31685c3084a14e414540bb815e06c40d980890b2e2c0c2e180b70176180429c816d13de24445838b0b150a172c18d40bb815e165c05b85c909e502de0d980b7186e17942f183d5120e168205bc6670b8618b430080bb0a723c22057c5c3015e180429d8533263e00ac05b8111004a0c241e682f90d2a193c983875e816f170c0578823036902be01585970156178c2f280af116a2d8a057c5c3036a109c07682f9015e15ac4988550815f2c1c2cb80ab09fa06d421382f900fe03cc0648b030b92151405784ef0a621a9c55a8149180d02be2cb8b030a8a1b3c25c84c115d62b7c2d68a9a8157170c01289dd036902765978a3f01462fb42e1809d1085029629c852d00aa180204ec01b006210e42b7407f8a6e14b402a407b96062b7c1c98ac080a729c40f08a948097413457f4041889a260a01cc039229100ee15285c5060a174432788b103020fb201cc7eb23d612f2010c4e9050d0046020905b007200ec8c7801f0042415400890590f5235546ab83e100a63b92020c01120b20084090403b8042415401c801120b2101c3ec402180720d748c783e51b6635546ab80e50042044c20a40218072104c82f87dd1c624d7c82d80e720c20fbc2b680630022416404a80211f2e06a4020803b209e09b4116890d19da414c33e82bb065d01063ee8e3101ce41840089059012a412c29182730596375201dd0610072104c82f87dd1c62039c2b680630022416404a87a9007608b4829403b81b20cfc2188353047608f446d825e80731ea401d81b7009600ec0208d551aae4c1c20180390d46417479f80210f5206d4983922323ba3f94356814d02ce2712025c03b0082004482c80210f524e0c911801b063a06dc7f2905f0a7645c42618867136900ee020801120b200e479f802102ee012c718803b00f6039491193071fca01fc298853b20be416c43381a50986039c055407f8f52041a03dd05d008200e46aa8d57260e100c30790890935012e1ab804180723cfc7cb81010022416482b83f900421ea403d905b008241541f08ee500962084057807f20bd012e025915a80833e5c03d905b20ae02740208ee480ff14cc880404180fe004482c80210082029482e404181be00e479f8101002241641fc809500421ea429d910101ee417c0d480411ad502767cb807b20b635546ab8ce70b0501ee008905907ba0f5c772905500ae0b7c16c81991fca01ec073807f8e2a38c203dc1a1083600e479f801120b2415c1fc8069012a008438a8e3110ce00ec03d827905261aea029c84b190649441e28c68808317fc2f982528023014c0f2905b0082008405b905501c638c48b0931901ce018c0088ee500a61ea403f8f972706488c983801b1fca024404e81a50346417c829840f01860c941d1409d87e602743d492b904ca036c20890610e5609b48258d95209d01fe02980e5004202dc82a80e31c62458435d86e300fe417c298901281cb00e479f80ff02021ffa071c0110fe502be03f84750dda1d9c05740b7816e3b94008c01103ca014a05bc0570f524944056835f1aae0e044e3842080a7468c0858ee5016e012c3d492511fe2417c82e905708d200e479f810f1fca040c010817700a641541e7905b01c62ad205bcff120be042c772905d078635546ab8e31021204dc072905b209e468c6569057076e02dc0cc81970bf902de23480391e7e00842c1828720aa111405b8592826f38c40738108821f1ea40858ee5021e494400d8172821f042c0c28ee482171f741e1810b20be05d4008410b9c62037c084d05d20b200e479f8e3100760084084823520b504263d48405085238c4084905d00723cfc01d802120aa0ef403d86bb2492164c02041099c62042480880210f5217fc2f9904f20c20394136921b0d861c9c96282951dca0894056410980721ea402e8569084a04241bf8e3f19aa2d741278460821310a4273837e81c70ecc020d1a320ad004682d87c50082416c0108e3107c6415408585a50d761b141ee877d20b2468c82b80112122417a008c0e307e6108c010801102123e5a085d05b0b12219a084c5190f524c1c083c1bd0b4205a207bc7a9190644046ad40538b261b74493403980a6042482a810b020e415c203918f020e415c08480f700a600e41b38d450de1042e0c5905a820f042482a80f720ba014c01c851900420ebc085844109ce117c08793851f2e11b425587950dc6041c3b8410b826e416c1c48039270a3e5c08585330aed042e02980f720ba042482a83af00721464010846d015e1d8c8c48797020e12bc7f2828702161b6a09bc1390213087482d823f20ae03dc82e920b1c620edc07b821d20b6482c71880530b063b9411f905700b6417401085a50d761b04371879704f6110409b810902163e5c7f2846d020d09ee07b905d0072146401084ab0f4d087611f905701ee087482e423f847e4d7c82d423f8dde1ea40298cf481ef08fc82d80f720aa116c07b905500a61ea41e58b550f8e3b9211fc53b0071014e6ab8d55007208fc77287a900a621ea11fd2f1047e41540bb8039030606c47f287a70042068413d85330a76417c82e87fd0dca495488a84c3079e416213dce3101be018c047905b052e0a4c1f983f104f6415a14bd05b1c62008435d83dd0b4a41648d188668527068401086e30f621d2413283170576)) (q (ReplayFast.packedGroup 6 0x16f4320854122d50516004830281ef28f426b889d01ee12c43238591055622c46bc40f789ae2bb456a8ae909ae00242cd8ae515ce041c2bc87bf0edd02be0bd803d815e00f44bd81971312121c4be403d8302260c2de8197131203dc45f803d131503de4c481810722260a057c97d0302260c2de80af12f60de424c40af830e066c31580f7023606044c181a1130a05e42a09089015e1864313839b028a01040f58f3b020d06862cd819a830f061c0cd4109830204244c1419b931206044c185bd1102262c38681d9050e0104333839b12f60de47d641978302260c2cd898503170b3408341878302260c084859b130903de0c080f713050606004859d0dae26240c089890e4a08020c0c63712f905e62588490821325f40848179130102be3338987134a02ba0bdc4d712fd04264af84e5059a04220b8c17115962b242cd8acd02f30e7c08341719f76166c083847702e205e41738afe82f305e4241898282f313dc46c83770f020ccc3d5834d130905c66f88980826f184409b416986e6066a090c4d7024105362e083ea829323dc32141058b6e041209cc09b1625002e2db800a826f187c3a6413186120772090c5b907cd044e06c8a368223047c26f817a821f17cc8ba8694821716745654107956a04244bc810315663eec6f84103956a042455c8979091e041c08184eb02162a7c1839353021e2b0c3048a8b05da05b466085b509ba346a087c10b153e041c8d981d48217042455c84dd02062ad44bc81091572323c545864b041a2b0c0ea81070d7229d424788890e4104260848ac300120752084cab5020e18f40d88a9f06221f843a791410d1213fc55b400d801a1a32083c979020e280c54f810b0c422b0a083ca03020e04245594107820e042c5618a03020612c44bc8ab9156a047c5948efb0f55041e0878ab9020647745458a0312f23714394930f0e5e1ee4004859b15762af42a08dff085604440838a750dfe0dbc6a281c0820f042c56181070b46083c8a1411180121b22087c10323ba11ca083c10702170ffc0814107820e280c0818ac302162a2c17689790c422a7a085c10f00122ae40858ab4821f2ad40888abd03b20acc3948abb0a82043a088c59b0205042e5018cef12f1042627189791be22ad2083c10307fe2b0c0858109020d042e08183ff158607645018ab3156a042c26689791572047c59490410f55042e0818ab50b362af40858abb03b22a2c15985410e52043e6ff8433156d042e2ce81028213280c220810303b2192c2ce8665090207040b841078cfa040c083830d04322a7c0388ce0820f280c0ec8127056e1ccc081859b157a2ad42f8842d157207ec0048aba8207041c0ec8abf0b722b04081870c820f2afc2dc8ac10056075455d8ac30a8618cc8a48d830fd61fa41b78d4b0381040e8c58abb09ba002455c40f5a65203d2080c2ed03d903de2de918081df16bc70b871281db076414340e79eb2198c7bd40e59ffe3f7a071c41d07a900f6593803d089a408206fccc30cd5030e2ff85e68177167401240b78bea1a6a057c98b12fe0e644c340ab89c237947b083731569027645885da80270db41e44009813a167417c809d001215a4009853909d220143bc93050aa1027600985390b8614dc29680550c020024274880509ce4ca42b485630b3a399c19f834702661a6c37b80ab013a1ab44b240ab89ce134413886b51641004e00493290b2e004c0d881b3051e03bc0578d3f068602dc2e1801301de002499481b303620a3c05789ef0f82354c316885b1a7e0d0c2b48597015602ec18f81b10aa214ec0f98929066a22fc598827111fd02ee0098009265206cc0d8828f015e27bc2e180ef0f82354c69f83430ad210942a840af8fbe07d2055c59d002603bc2e18009265215a43e080ab0a7618041f28ac107fa146c24e40ab8012004c3e0859d0b2e03bc2e193290ad202ac29e860116c22c8c56040ab802606c431685c3001216747a687c103660a3c99485690b2e076421280bb1a5a07d40f983350e19004e31685c3002602bc0049329015602ec0fa91650be614cc29d85690b3a07641858025032623b417c84390d2a4e0c318849b00fa080205dc4250dd102ae00980af289602aa057c59d00122e5c6558110815718b4004932903ea0b4c0098021884e06d2009c5970b3a004c055859d0012008431680130cce095405782f9001202c62b48550815f170c70c40218012170c00986010ad2167431680210bc6467c3748cab05f21542010c0130b2e1674055401380124ca42b4859d0bea32b40098d3f049610c4010869b004a37e2010c021001215a499485f5195a004c69f824b086202bc34b82a30aa102be0048569265232b40098d3f0496141a010c0090ad24ca465680131a7e092c28986e880271bd438383e30da900262ce80af26f600242ff80ae8013002405780f9002600840da408b8c0a18340bc8dea804302bc07c80890c5a03540048597022200941848193030e1a6c34b8ec90a2614c440086190f224c14844849b2061004e2fa80ae801300242b080af01f2022c19f834501860a940d885c30c5a05b433d82c70a6e00841e581310d5a02747ad8f59077e37ba004c0af067e0d1406185c3054a06c42cb856b214218742a485f500120b1c1e98911002604cc3a340af815e02c401580ba8163170c19e83430186) (q (ReplayFast.packedGroup 6 0x4240a780371bd2055400081951a79053e99481a31e9e42a40c183691fe6072c17d9078806f00dc132826904d6206c83240378fde00dc0ff40c7844a05dc68e8fc71f6609ac0638f952652382c08489491d81042612b8942818f09ac68e8177015e031c76085a7032206144a182491f0e0bec34f40ada60e05dc05781eb02123e547e38fb304d6031c7608199032202b423381c11f9d04265a881430ca6137468d8a9d11f6472a02dc0af00b62b1455a84e1024a0dcc24f8e0880b704242758add00b634f44d98a7920fe2b62084cab50b3a2b642cd8adb015e281c08f82b50e5e1ee43b740f98ace057a065c71525e2119a064cfbb1a2502c62ce837e80b7008c8ee833d001900f69a9870a8047008c01e86650c32192408380af00b6127c24984a5158a351456b405b9eb64bc4119911d1231008e2ce80b1157619246d991dd22da016c33286150192029403880c311c6008a064cad903d60e4c4eb80412049030e18287ce8163016c2a0836f007a0ad439787b90aae156c0ec85530cca18543248715020e36cc3538b51060a1f3c27c88e30b05016e2ce86650c32016c05880c9007a192406184a115f10326268845f1f75030e02d86650c621854324916d15e22c145408adb060a13dc3e78071020e1344186851e816319240588a810b3a0dbc01e8649217e2be2058c59d06fe02c402d864922da171403882a50d7e1062058c05b0cca18541cd919080b7199430c805b09ce06c42ce830280b7199430a805b014b18ac16785c5054a029202dd353036204cc01e864923ba4c1c0c4807d000225ac0518994807b016c01e8649034e06c4058916d0b3a099c1bf80c3024a310415490d68187272c4fc89eb02d226ea058c03d0cca046c30c8649016230a48448a53023e2762058c649007a04944ec403d810a00f4562805b8b3a199408d861923ba016a01ec665023618648ee80b108c2118c268859d21da1c544e4803c816302c40bb8085057102c605880c3010a199408d861922da28141a58a0b0a224394879848f0211030e0428665023618648ee81b121122b244bd85bb091e0fa2058c0850cca046c30c916d0162422456940b1a2da2852042c125015d016e23190ed0e2a053c02d40779c163a4423a8e7e807f21143e84035806a0c1433b86710a0206e401f84b1008614ec6558779260a01dc2f780b1060a06e43bc85ef231e167c99485310a76092c33b83050c02161c39d8f9b02d501de33b8043060a19c428081b9019628ec02f4035860a19dc3388501037200fc2588043265214c429d8481195607143bc86790c5e0c3419583970d1e01dc19392410b9203249828085006a032c21d8a3b08de48340ea836f06c20b140de808b127a28b451788e5145500d68c78034810b18bc21e8009055e15f42d94035806a0be40ea945507f900fe02186770ce2140418281c5037219e431780c3110e1a8c30c8627087a03e429e81b5010a1c549c180c9007e06dc3488128836f1a8c21e9383060a0bbc02d40f9860a06e433c81dc8187010c33b86710a020c140dc80090fb5010e33b86710a020c140dc81b70086030c14380f909621d2c0df8df9037212c43bc81c504b2088c00e803322e2463c0f340f9808606dc33b86710a020c140e28679036a030407c801d0bcd030e02181b70cee19c42808305038a06e433c853b0182007406140438cee19c42808305037219e4021853b03bb14cc36740998bfe096202dc07d015d010e18286770ce2140438a81b70ef2071404c81b9260a0a1c3178cdf037a17bc25880850c8e016c021834a837f02bc3708c06837b19dc3388501060a07743a581bf037907762588a1b010906fe35384b108b6022c3a541bd93b6376c60341b78cee19c42808305196d05ae00282ff16ae08c40b5859e813302647e980f90bb1041661f8009037a47440db81051bc211f20decc3f001247440db81050b722e7c14392370c6e289c4f689230bd906de8e88c3f0b6e09bc08284811b720dbc76b8886820b135c0db80fd037a06fc32c87eb0f6a120426881050fd106fe628849513cd06f626b89c4836f30fc004844283531e7407284c50eb9069624784d309e202fc26484c5098d068e7d981551ca506862c282bf1bd9066e140827e832f060c099418787fa041a0c0c5d707f905ee2e280cd17be0a7c2f286010a5644020afc5c503d5055e245838a827704ec4b741458a820f6a060c0c108cd04d6176816c814b14dc05240e7a35e1faa06ac1250571010e21d8043015e05e408384b101aa47741a18a4b028a0fec1e482bf00de04d416f81571116039c1ee8ccb1d0d039e7458fdb02aa039a0a2c17b09ce2ee206ac2ef0ef212fc30c86270962139c19686cf110a0bac17485170b0e01bc2a5800919a9010e08384b109ce010c22f84670c324bc4332833d097e1b3c174806e808712c427380430c320512021c4b10cca4c6c27384b10c5e02bc0bd805b08c2199438a8179020e0b7c19e80d505de071425f86cf036a0aec16482e9019203743f1871b02ae259c5008269008601741d2854e80871c6c21d86270c4618bc5ae8383037e154c2b4854f155a087c112812b0086057a0abc4930d0a055c6e18ad480b7016c065812f1d261584086417b8962139c30f8d4506960e5438a87f703e905e608384b109ce00242cd8303141a283c503842b06ea) (ReplayFast.packedGroup 6 0x2b444268988811b191c0038071150a18c4046808f15d6024c6ce8afd086646cc3ad80911425024e323864f153610cc3948dff0a8a2c1a048c16710bd001e32780710c62191c046800701222bbc53e802b14e607640fe409194e626ba047c6470c9a2c0c578838715cd023656a8adf15ae29e426981da804f301c60f850b1819000e0018d170fd6196431b88968007000c04a808d004e21b4438886919fa44da013c08d004e02ac4994027804e0234048808f012623ac47484f10866217a049c093011a02d40488095011e02e405e891c8173136404880950dbe1bf438091c70eaa3274265408d800602e404680bf10da135443140bf89b2138c484408d811a02d404986470172134425885a909de02d40018091012a33c468f874302361e841a5842b099e02fc43640b9816a024c3238003011a024404a80b909ce12c42d484ef19f61e8c265886d1a3e02fe08f884081732e2c0018091011e02e4436817f121102e60018091011e05f4431881f024a0d9424488688127024c0018879128e024404a808f017102f62198298812702f405f809112660254049883f1239024e05a80bd017e024c49984d90f421e6c2ce85bd129502fe004889b0126039405f892109b202442de861a81cb024404a8433011e0a6205fc02711d1024e001886d0126024404a883f10d102f60018091012a02ac43c886d1072024e3d18745012502e614c8433125d024e00180270122024c180885c816b000c43a80bf129e02ae5c586de800722cc01380ab111a000c0488093116e0c0439e8340800702d405e80b90122024c072858b0006169c707809301223fbc2cd8d431fd604261da810681cb191c35940b58c8e02e435980bd016a404c7c986470cce18ac047809311322f7c1938eeb058a0daa05ac6670c5606340c780b50cf502f605c86470122025404980bd0d663fb205ec0b9030a191c04a808f01261acc77840b9812a023c04980e5017202f4778813d02122f7c3584109822e039405e808f012a024c77881091e1e2d645c74109812a02f404780e502123c8405c81111e3d0426072808f012a02f409e91fb1e1e488c75e80b91e3e042423a80171e29045e07280bd027a025404780931de2036435840bd822e03647c98411065602f4091411781720394315808f0126047466c858b0246050c323811706d5050e047809323f63bb4049808f0b16488c75a8ef523461dec23a8108824703942c5808f0126336405c862b1bda048c19481170c9610da091c08f01ca024c77b80b91bda3bd40888eec823b02e4a0d8ded1a0e02f605e80b91bda0394048808f1da23b4c76581118d0604244a884f1128d02e6072901322fa18ac04a808f19c604f490181170ba600bc314850f011e02540498ef101b2105c2098277115202e41038ee6821323a4188892e81cb04240728251012202540498111023a14041248f991fd904767dd809101262072088c0e504a2024404a859d126e33c405a87430a021e842c7890e82130394128839b012202540848947122633f42c7410981ca09441cd8fbb0222042408e87fb0b7a167449b411d8122025467e88388223024404a809311d624cc5648c99060103960c780e4815713a405580e59a7a0254047809304a2039466c80bd19c5039692f82508157039405584e9112204440468091012a23046788d1f0e86046c3d086a3118a186465e883f09de16a446841118122024c47881e100122292072c4b1112202ae072808f012620a467887410d02151c0048848804f009c0d880aa817b02f490140ab8222048c00084810156207c686884081570244047812506ca02ac436811d0f11048e0138111000212c441a8863023e347a088c027017f02fc088895a823b1c0c0bf41118fae33ec3e640bf80122552013c8a1004e213c4508027127e025405f892c804f02440138111107633f49b54111816a02540488cfd226e20e4000808f096a24bc179824310d1009e48b88410122136c48488f319e21cfc3a08743237e1dd438082b50222046c43684eb012a023c20f8027016a0dbc36c861f08c904269878cf081cb328c0e88cf081ab3d247d581551c91031e15285c50fcd01d603a8106818b17141528288815b4e2c131405d980e02bc3708a3e80b72bac1028ad0804701742b480c4801745c4037400180b602bc01b80af00b64774000800b02360914011400b82120004057805b001647740578001023e008e23c8a908017050c08f8f32800300040118a0b00b602bc8ee89ff0016046c504843309e211ea011c00102f202b2005c023000247744ff805b015e050c32280ad141210cc0638123023a03545058a4b09ce221c68e836f068633042b28a0d0016284206ac1430c8a21544298fdf035203943c983590d6e381c1618275038e1aac10b81f90ada15c43098106818f02bc4ff8143260e3cca056c05b23ba000405680c7015e229c40c87890e66035415a4109a3ba4c1a063c0af140a16ec0a340ad815e00dc02d400180b602bc00080378926041a000c001006e13ac01e89b2806f008c0568ac723ba016c05785bb0002166401b862b06620cf41a393070362031c5648fc3034902b602d81e3015d00de3208645152d00060118307015e016c8ee862b06620cf41a39307035a06c441280ad018e000427c85a703321c2c69e4001844a05dc31593290e16)))) (q (q (ReplayFast.packedGroup 6 0x3c60698fbb00ca1fac013865a81a7034c00280650fd603c445880c711de0024184821116c503c6078890b0b621dca078c8b1018e23bc5b180d3850e03460ec807a818f043c323864f000a2a6c06386670c160b4c323864f000a193458180f101a22cfc0698dff0e5234a4509410f8c8e193c002864d160603c40688b3f010e200c323864f000a42340698b8305fa02ba078c009018d034e32380d315a1031e06380d38c9e0016003800481a315042a28c90818f191c326800e815b1674056859b000220040ba81d526a6026432380010c56199c66a837f21da114c04882b0815b166c056859d11320cf49a98ded0be606040ea40ad9132000419c8ded0c56199c2ce837f08ae46ea046c5870fa501ae428808d044e3be2003c0f107a2001c063806b015a03440698323022606b43508753101e0c4a069ca8d1ef1034608286310ca21f92003c0c701a632ec06980ad00d606b41838007069220940684007868e001a081c699082e1a5a069c06b015a06b406983d50ea5034e05681ad01a6034647d8e66818f06c4056c1d700d61ce41ea85dd0bd2193414383d1249a0c142e282a51cce240406340a18016004e05681d900f602842ce80ad03b2004c05980091f7603440818c1f1892320415988ad06e6371a081c0091f761a2a068c68b1919004e056800900ba167406880090b3a299c02e80ad03b21c3408180130b723232081c5b917b9004e2ce80ad03b20acc39887af0142193c0048a670b2e2c0c6c3830d0d2e34bc56f85c909de1484245801281a3299c0ec80d10d162e72050c00900ba167405d80ad03b2165c05083c302062c0c53382b30e5e1ccc8f587cb0cd61d4408785b9192d043e1b887e117b9028605d80ad001216742b481d90b2e20cc28880a1021e436487583df0e19043e85781188207076485740d18d8e2aba05ecb8d0c0102b62ce8597001200ac05680bc817f122c06840bd801201740dc40ad8612112c00740a18b3a0be402ec5c7060a0a9402e80bb0142180405685c7054a0284300805d0e3102b64ac911f003a494405640a1817a14fc05080090c7e088a05ec05d017615a42c184f88143017415285c7017604b202ec597021e0a9400485c70cce1b642ce80a1060a03c405e860105ea03d425d8d8b0d4e017205ec10f001218b477985c70cce1b642ce80bf0246040c92684f90b0602f2087c0f10b2e00242ce800e82070a9455385a281e300ac2cb80a103b219540a4930281672c9c00540a18076009a03ec59500c9009e2ce80a11162165c05980271b4610e4078807c81c701bc08340b38b86189408d864f0b2e17ac0138569020e193c5918233058a1a5a050c009001612da03ec00b00121674259802708724ca40578d7327060be403e407ba3da0192013c00b001216742cb802b001f3eec0838ad115be3dbc03d83c08017038c2ce8027001e170c00485970aaa040c093810f0c02172405980a1003a12ec00540a183d2013c05040b38cfa024c26b80b2824f170c00781030b3a00242b5862311ea06e2081c59d0b2e26a4004802b160600ac1b7810315be2a1457a84dd226a1dac5e840e3804e003c00485f50a26143c34a40b3956a24a444780131605009e0078db70c9a193c32385c30aaa0bc400285cd00f64372009cab5183e1514013400f80260df42e182f30012199c31685970b3a15844d4802b001e18643138123094621dc556841d0415003e2ce80130ac202bc38a80b306f60df400486670c5a003c22b81270c9e18a40718858824f0bd4983807c801f00242ce800f0167004c2cb859d135200ac6d985c305e60df4059845b0509004e00985f30012170c09382f30b3a062419e86d70976326a093c0091976170c00985970c2e18c432389bd1b1607649818ac102360024050c4bb1645004e00485c3028626f43e980a10b3a004c09e861905e610e40978126827b048c09e41438fa6028400481230b86185c09ec6970d2a465c19f834e802704f430b869500261a5c3e980a10012048c2e182f3232e0d3c204833b1222154209ec7d30b3a170c004812312a6050c19f860122ea04f445541438012170c4a9859d0d2e04f630c81278976118a091c0d90646179418c411d8c6e11fa08dd3290e2a15aa032c1050cb9000e0018064822f000c352411180064882072c0090b3d0316286829c817f00ec1ce40bd8a7e30c204fc49315a9010e2cd80431d9a29ec7968ae68133198c1fe4043813219f405e80c5017e024c2a9859b0cce175c331935300de027c37580431631031605e8667014902f62cd867d01262b54571839f15cd02e6913843f0445026604c80bd017d02662a980b905de026404ec5f31bd902668ba809d0136025c4078098817f45b405f85f319ae37b205fcf99017e19f4049855306fe166c2eb83fd0b4e154205fd16d09622c9c0dc40bd8b8a191c333862b00020a9477983051b8205ec1a780cf0172288c16080c509da114491340b98cc6000205bc0011af102461768321012102d62588000812b0004805409395da024c04a81d481572c0c5308c53186a2cfc32081270d5e1dfc33940958b3a301a035c06b007607aa049c1d5005600240ec8bff09ba1c342dc8c048123191c172854b0629023e114822f202d023642881cd04564072003c64f06920f541508007069213bc05b40078c8e001c5758af5011a) (q (ReplayFast.packedGroup 6 0x442016d0d921a6130c7fa4019803214c400c84b1016200646f6802d020e198c00b935307f900b601a8019812a00fc00c8db306ba068200cc59d005a472c44c852d007e017c0d791cb00020064333830b0219017e71f88fa805b017c6f68325007e16740168e3f0bb500b68b680af0c8e0064016803f26360c94164805f1bda041c2868715057610c4284806f0d66124c0e78a7880df1c54083854f0e3614344b3812b0a122c94500405f8d2617cc08d403f820e4d4c016916d0002191c17788b10b3623bc2eb80e30bfe109c06d813b0136025c09c8f9d11a60edc1de808f1e2100b66708019805a37b40ba8018805b17cc00cc02d003200fc02f82bf07ca37b201fc5990bad00b601f8019005a008c071403fa6520062016c019265200b401ac52f013900b601685d70b32006401685d703ee044a016c4b1020e16741bf8098803300d415380350c8e00b42ff859d0b3623bc5c68e3f0bd6041c00c916700dd00b601a8647096200b427485290a6a1a6447786750cf20b440cd86470cce1c2407e803f0172098201fc1070b4e0f2c04c402d805a191c081811d06720c243bc402d820e12c401f8019005a11ac8c78381013214bc2fb8dec807f191c01f411d8cce03162e28038806b084c08f811d0c8e096401a80c50b5212c45ef8126806b03cc21385c5025a047c01a811d04b2003409181070e2201ba096c4b1019a047c12c8647024f199c05c4123820e07dc323866700de16142bf858d239604dc2ea802a823f047c08385a70962191c2ce837f0b3617ac29d8098823f199c0688001196d047633a8a38806b096408d850d0a5a191c14e80cd0cce088c05c8cd5006a0b8a08dc0551bd902ce21d854d016502e608d80b8821b046c8dd41058236072207ec11b0df503b608d816e81cf046c0e940dd823628a2068c11b05a5030e08d819c817f046c5f040b382360b52055c11b2225028608d8fcc813f046c2c040938236043203cc11b066d012608d8d388087046c5c2403d8236459201cc11b0cf500ae08d8628801b046c8cf40059432000e0028aa5001a02ac001400d80722b8c01e8049000600045768107083e137405f830d007212d40158043001a1b642da81568093049c001403d95aa041c001800109022bb401584f7239e1eac3d687b50f1e2a4408380af236e181c43540398362010a015c0030b3a2b940018043005600e408385bd06ea42740ec8ecd09f206640614039826a4c8c8b8402b800a2a92003c3a71b66227a002c0050056001c0f08f7c805700ac0218039000e19f40018511007a012425a84eb21ca34f49a9870e809300ac571403d80562b8c003867d0056000c05080430072000c05784eb06121f3c01e84a5020d00e601580071682083459c402b94f602bc083800300860c2427487cf26a605b4331809f0079001e00180ab15d90016097800380862bac0158aed012600140598b270072001c31a804912722e245a1806511621fac3f887e90fda47ac3e1878b027e31dc3b08545162a04141d5850d13c6313c27780db07260d4439b82f7086a03742bd811d0b9e45fc15981df00050126003802b01262bac31a86590fd61ed43b74007808600ac5768aeb000a2c9c003807922e62d12003c04300562bb45758005164e02cc0038bc5168631d403287390fd61fd418691eb0e7a1d5c633403980720124021802b15da2bac0028b2700f23c748bd4049808600ac5768aeb000a2c9c04980b3007204fc0244039808600ac5768aeb000a001c31c80b3178a0c3c599402b80722bac03287eb23d6001c15981d90056359c5e2403981a22bac03287eb0f6a22ec1b785b70a861fa43198d4b1ace00e2068caeb1ace001c5e44039800e2bac4d3886f1541001e575800700722bb203dc375020d010e02180ae80db0ddc0834043820e010c5758a09023e03f425480ed1249010e504807b00da2bb4021800915c901ee50480af00f62bb4036c62100d901ee03d80ab8b3a010c57240a18b3a05c456a406d80da2a9203dc06d00f62f2c0368a2b01422f2203dc07b14b231c463780a181ce019203dc0ab03b201ec53380a10e1a31e42db8c8081570a1c57540a18b2e2c0c0688aed1902151405080aa81a30834629406d80da2bac14381d9000e4dfc576406d80da04b4068406d825a01b41768001020e16742cd808d024627844e989e5073e278a091ca090a222bb408f8123020e3d7422c845b25e2112486c8e610762438a046c2ed0b420234048412d800212c445380af15aa37c4563406d825a01b41aa838f171104b6096806d80da2baa096c00715da0a1c0ec805d22f600244198b87161e2df4293406d800204b42588107090204f45288c250b3a01b41bb8c4e827b02bc0a18001020e12042ce813c8287000409684b1158d04f6092842d194637c4398855d0f0e06aa097c59d15c904b656a812d15c62bb4021812f0b3a278a097caed008604bc2ce8b88825f2bb40218cef0b3a296a096cae3025a02bc08f8a08825b041c27b800109020ad439887af239d049e2ce8c4e82474394571411ba31a046c316862f06fe07046d7411b8c5618bc24d411981f62e3a089c05f231d043e331816c81e3138480640d38cc6408a068c4b50001001600280d1002603c2068c0f10612084400380d30b8a22c406380d10262033c081834f061a0a4408282d714c5) (ReplayFast.packedGroup 6 0xfe0588004806b40ec823808b012238ac98f9044804b166c0024019a24e44c40458e8c802b001427584e700a1004e2ce8004801300243388013000a139c05a80190962166c2ce830319aa43b430c862716ba02fc05b8057270609f40948b590369004e00284e70962119c0608d4501c614149c287f700b218642cd80b70bfe09f412c8c3102510026002859d000a12c42738b190c3e0c0a002c0050012002c0954009801602740398009000a01a2004c63d10261a2427f8002800b00240128035010e00fc2ac80048013165c02d859f002a002c004801300de027403980a9024e170409a402580ca021402a8fbb004a460202ac009000a015401f805b010e0114120405580ca002c04e8069004a330c62a402580aa170408e8025025e002404b80991bfa01f206bc18301a7011c00140c99c423e340aa8f38818f07ac0408041205102ce08487691ea902b62108057030a02b400183830a220d7405940b9808e00b6016807f0e0902ce02387050212438c7fb84c321b9023e861808f2189028e7de90ef02b24bc472e409ba1aa397404790de808f02cc87340458146011c0d8809b0012046c000804503d6247c08d837f00f6034a051c1b101364d4c08d810f0001026e0d880b501ca002405a805b03d6021c002807b0246047404d855f0f761ef43bb871f016a0024002807b00b604740c4803f0172028c0a682370b563b8a05ed0251c420424814409b816a17842ef81b30136036a05cc0b500b602e4004800520fe00fa05dcf07213e08bc81440b3a1e2130c7fd40a7879e1f52052c38d020d02561d6810681230ecc083408f8762041a045c3b7020d01fe1dd810680f30ef40834067893e041a02fc3bf020d01761c98106808f029402d403b803a029a013c59d19a9009600580ba802b002c012401389ca03f2007cadb14f2051456c400b801e004c005859d16a1003e005803b164e16741bf8309002a003407a800f0bae12d4071400f801e0cc400686688027002c2ce803b002a00343338013004e2b241cd8f1702ba1cbc3dc8aef1ab22bc2013c1071cc602ba009c1070026125c001842f0281004e006800b0b3a000c2208107008e3f9c06b400b8016004c013811d0016004c0138015025a00340028541010e356468987bd09ba1ccc0ae401380762c9c0328013000a0054200812c801f01740078015025a00ec02f8013164e00142008aa080bf002c02e800f002a04b404a8027000a15042df8764801f00ec02d800b0c9e22c401385d1001e054202ec03b0b3a0174184821100be0404005405f807601745938667020e017c1ba8aa11a7a134400a806723562a8a033c7850f72086c555405f807601745938aa1000616740068bcf109a26aa02ec00b011a1674554800b0b3a02347b1805d0506379a02ec59d002a3d8c5e98b1b0b7e01ec84e403b801600ec00a80270b3e003404881b880a300040dc403b801600ec00681b8801f00fc002800f011d002e028800b0c8e003465d8cc702c90146056800a801f0784159872f0e521f2c98780ee801700540288013001600340074051800a16f402e808700a2016c033867f00d1017600285bd002a379c0964051801a199c7dd839b0219005600188db0b2e041c277800d0b36001401f801511761ecc3dd91c70eee040c20f8120802b01ec002400d8006006401f800d018e005434a84ef001200145cd8064802b0064001803f001a17240048005002a0192006c00300320024002800d0b921774096803f078e34543e487b70ede041a006c019007e003400c805d0032039434b869d11de000c00c8009000a041c1ba83c70cce07ac0439033105e337c3dd80b3206a1ddc1c1812100a20ed4712400d8032017c006869680bf006402ec64d01c90156009805e802f107c083400d801a0a7c02d924500f10036006805b05f1003600985c500b6005c006800500aa052c0dd80bd0b9200fc2a180030152142c039405580aa016c0068b2717750156006805b177600142e2805b002e015400683250c0200fc02f85e300ba076409881b880bb150c064405586520c9c2f28600804317141d04017801a016c334400d80b6003400b85c50e2e1714300828d01e6178c9478312802f0034079842502324a3c12c872d01d5003602d816d01a200842e2805b02da034400487170c020a342f1869300fe49042848055001a044c083801707fa0974045405b806a02bc02e811f00ca049402d4035806a000c05786e101f904d60ab810682070f640814005800a2bf2007c005001d016e002805a825f0014253412d800a2c0a043c005010d04ae00281ee824f00147b74123800a111a08fc005114504760028484823700143564113800a1d2a086c00514cd040e0028c5881fb001450940b9800a287a054c00515e902760028b0a8137001445a4099800a2cda04bc005169902560028b1e811f0014467407d800a2cf2039c00515bd01be0028a8480d300145574067800a2a6a032c00515a1017e0028a5c807f2c1c002c07d000a2bec03287ed0b72426c0014035806a0e6a002c0650fda001201ac0350cda0c1c15282630b4e00d43368307054a096c9ba826301520894379816d0dce019c1348331067a0b6403986d3260a3fc4984934f07de044201ad32902da0cc419e86d100e60d1c1e1871d00d20894379826b26124c147f883ef02a6))) (q (ReplayFast.packedGroup 6 0xc0ba8025001a005498f80130be6010c0f5819300322b6c018801b000a002200dce2d207a022c824401980264c7c00c8041009600dc27f8fdd12c601da00cc01303d600d427f80088003000c00381750002018400c809300260e6c0f58f170059001e0018009003a4d4c012800d000e006c28b808d082e024400f831100b5007e02e8005225a44a402f8e82803b4d4c0128019009225a40038517011a024400e80088033000457b804718ae135c2dc80de80031464012807126a614541d4800d0006000400c84f50011000628c8000803b0c4402340058b96004c57d840103162b3c26e800515e5003602c800c802f004c00b401b80f6024c00c4017a5e2115400a83030326060c001801702ea029c00085f90079005e22a80150606064c75d87f725e207d400b85fb0071005e0068cd525e240fc0368455002a0c0c0c98e9306c63aec3fb938503ea00ac0058027018a02bc16280e70122073c03a401180760036005801100260034041801706fe007a00bc025002e05b41d483a705b6006c061801c803f01440088025002e14ec0c3401b804a005c0b6801b07510076006806b011a0072008c0250021007606e82e08037003406c808d01010046008806f00a10046006801700a212d40358011010e006c0178033055a0e9c0b1818708a603b200dc2070036003401f9382803701940064017801a02248b880cd003a006c103938300c9004630f866f02da03cc026400da60e0094006801100160114042805500510046009800b00a20dfc22d80af008a021440b400d801a013c009800b263e005c2d3871522e2007400f820901120334067921102620c7c0088053204a0254811404f8026169c02781eb0a060c240ff400d801a0182008c01100a2015c15e820307c601f202ac0551ca9015e8618095218900369a9800c8053023c72a400d8052003400b40298a760142006c05700a202bc0b6800d010a395440b807f0052430a02bc00d0089014602b9353004a01cc022805080af01ac02b406580ca0b82048c099012e017c0488e64813339a487d808b2209025e735810921f9006600c80971d020244748409780be0424895409389e213fc57b4051810a0142000c0010cd102360008160810f000411c400581ee0012042c0010d51020e2668004810311c4002407d9f6e001203dc3fb000901e6196800480eb00046724073a2da0012038c0011e3501be000930c80db1984002406b8c960012034c00115510196000832a80c700040da4061800206e202dc00115550166331800480af1994002404989620012023c001154501160008328807f0014000802f040e0cac85e403195b2078453c40238016002200bc0af1b324d4c00b80810146008c8d1809b0053263c12e80050cbe15840494023800a005c9a980810146008c2588531032e034a011c001002e4d4c04081b91e36143c06b4017800200149a98e5d00ea018c6cc9223270a4e0c9838f59005e00a401880ff022a0abc325815b005643bc00b84b103723c6c11c824d02ee13ac8c78509213e3db486f8f07061201840f880ab205202ec840808314f2070c36580a5022d005e002864b1b320abc0159353096a14c400180472346026c2b086568013004c57f80af0b7a00fc5698ae1006e002457b84dd002e091a004c0050962139c065870b15c201ec45c859b160a001c02e910f004640e4826839b001100fe2de80f0800f0054003403b80020bba016c005006a198c8164027816e0012010c10b0009003e59a8001800a000433180050042000400780450969003e010802d0266009401d800f1bde3d640138db3223a3d4c03f8f5880771c5498f808922e23d4c7ac80cf003e025418f8f54801f0014000803f005a008429d8fbb083612042ce859b001e00ec024824709ee14943d5878100ae46a446f806d1419015e53b85bf159501260248a0a807f00141828021000214ec7dd800b005a12042cd82a500e217cc186911d00ae00142e2859b0b3a00fc14481c11b6215d4868403b801600b401d8a1480930014000848100422b2478b80e88077001400084810042012c0748ad2805b00140108001036212d2013cdef02123d52010c0050002198c0108059004e0b7a010c02d000a0164182859d0b8a0a9401d8020805b001402c8001005a482c0b684570086001401680b501f63e42016c02d000a016400087150b3636cc301859d03d6002c0b6845708b6114c01380b50662197c0509307042a0044063804901c202bc0648f850166035478b804b133e13ec6ef8269045e0442024c5fb009100b600280590e2a166c6d9802d0b3a07ac02080bc805b00142cd805900020234325871502da116c2298027016a167439a80ed005a18948768162805b001410a81eb0c9605b404f9383005a000a02cd353000a000c2cd80010cc6009c05a800b0a2201640c391a3074e00c40b980b880b3001405a80270df100b60648f85009613d478b4027800a000433180590db217e4002800109d64d4c331859b004e061c40083a7000611bc0c391a3030600b406b4027800a13ac1838001004e33043318059a6a605b2013c0050cda000422d84eb060e02d433185650bf21f3c2fd802726a603e4110819f015a488c03580c7002e29f202bcadb15e2353c58240559b664474861807f2191014672a90cb011601e48628db32185) (q (ReplayFast.packedGroup 2 0x8c003863b000a0024057800b0d0e41c4406400b80260c44034400980020084003c0010802001c002863b0cfa16f400184d7001e481a003c4010002002c56940018016001c00680150002117c230935f002d000600380fb00c6187c008806b000e189c082800101a2187c008806b000e189c082800100f2) (ReplayFast.packedGroup 0 0x940028001015e000c09280670d7900060008acc800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38652 : (runProg 6 (evenMask 217) (s38652,get4 s38652 0) p38652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h38 h64 h76 h79 h80 h84 h90 h93 h100 h102 h107 h109 h116 h117 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s38652 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,Z7364,(R u1 Z4 1)⟩,⟨Z958,(R (R Z4908 u20 20) u84 84),Z958,Z958⟩,⟨(R u7 Z1996 7),(R (R Z5681 u100 100) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6754 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4123 u20 20) u84 84),(R Z7647 u28 28),(R Z166 u20 20)⟩,⟨(R u71 Z1165 71),(R (R Z5068 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,(R (R Z5833 u109 109) u117 117),Z2242,Z2242⟩,⟨Z3229,Z6866,Z3229,Z3229⟩⟩,⟨⟨(R u1 Z389 1),(R Z4508 u100 100),Z7783,(R u1 Z389 1)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2415,Z6168,Z2415,Z2415⟩,⟨Z3456,(R Z6993 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R (R Z4761 u20 20) u76 76) u84 84),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5475 u107 107),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u116 Z2643 116),Z6500,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3708,(R Z7178 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3976 u76 76),Z7518,(R u65 Z24 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4954 u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u38 Z2043 38),(R (R Z5704 u100 100) u117 117),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u121 Z2960 121),(R Z6796 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z261,(R (R Z4163 u20 20) u84 84),(R Z7693 u28 28),Z261⟩,⟨(R u120 Z1217 120),(R (R Z5117 u20 20) u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2258,Z5964,Z2258,Z2258⟩,⟨Z3319,(R Z6891 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z453,(R Z4599 u107 107),Z7818,Z453⟩,⟨Z1586,(R Z5248 u100 100),Z1586,Z1586⟩,⟨(R (R Z2477 u16 16) u64 64),Z6232,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3545,Z7026,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z716 7),(R Z4812 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,(R Z5588 u100 100),Z1791,Z1791⟩,⟨Z2722,Z6576,Z2722,Z2722⟩,⟨Z3739,(R Z7228 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4019 u76 76) u109 109),Z7556,(R u1 Z40 1)⟩,⟨Z1107,(R Z5001 u100 100),Z1107,Z1107⟩,⟨Z2136,Z5774,Z2136,Z2136⟩,⟨(R u57 Z3032 57),Z6821,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4219 u107 107),Z7723,(R u7 Z314 7)⟩,⟨(R (R Z1364 u25 25) u28 28),(R (R (R Z5136 u20 20) u84 84) u100 100),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2304,Z6012,Z2304,Z2304⟩,⟨Z3355,Z6913,Z3355,Z3355⟩⟩,⟨⟨Z500,(R Z4644 u109 109),Z500,Z500⟩,⟨Z1643,(R Z5285 u109 109),Z1643,Z1643⟩,⟨(R u57 Z2509 57),Z6360,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,Z7100,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4848 u76 76) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1839 u52 52),(R Z5623 u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6652,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3787,(R Z7254 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z88,Z4082,(R Z7596 u28 28),Z88⟩,⟨Z1127,(R Z5034 u109 109),Z1127,Z1127⟩,⟨Z2185,(R (R Z5807 u107 107) u117 117),Z2185,Z2185⟩,⟨(R u116 Z3106 116),(R Z6845 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4350,(R Z7750 u28 28),(R u7 Z337 7)⟩,⟨Z1388,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1388,Z1388⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6076,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3417,Z6955,Z3417,Z3417⟩⟩,⟨⟨Z599,(R Z4734 u76 76),Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z5435 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2589 116),Z6428,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3645,Z7139,Z3645,Z3645⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z4876 u76 76) u109 109),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u38 Z1931 38),(R (R Z5663 u100 100) u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u120 Z2858 120),Z6723,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3839,Z7309,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,Z7383,(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R (R (R Z4913 u20 20) u84 84) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2012 71),(R (R Z5686 u100 100) u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6759,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4132 u20 20) u84 84),Z7660,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1172 71),(R (R Z5089 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2246,Z5842,Z2246,Z2246⟩,⟨(R (R Z3234 u61 61) u64 64),Z6871,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4559 u109 109),Z7793,(R u65 Z415 65)⟩,⟨(R u126 Z1546 126),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2426,Z6192,Z2426,Z2426⟩,⟨Z3500,(R Z6997 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u80 Z682 80),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1765,(R Z5482 u109 109),Z1765,Z1765⟩,⟨(R u116 Z2647 116),Z6516,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3715,Z7203,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3983 u76 76),(R Z7526 u28 28),(R u65 Z28 65)⟩,⟨Z1079,Z4981,Z1079,Z1079⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5756 u107 107),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z2964 121),Z6802,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z290,(R (R Z4171 u20 20) u84 84),Z7701,Z290⟩,⟨(R u120 Z1228 120),(R (R Z5121 u20 20) u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2262,Z5980,Z2262,Z2262⟩,⟨Z3323,Z6895,Z3323,Z3323⟩⟩,⟨⟨Z462,(R (R Z4608 u107 107) u117 117),Z7826,Z462⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z5252 u100 100),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨Z2481,Z6252,Z2481,Z2481⟩,⟨Z3563,Z7041,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z723 7),(R Z4831 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5592 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2732,Z6592,Z2732,Z2732⟩,⟨Z3757,Z7235,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4027 u76 76),Z7563,(R u1 Z44 1)⟩,⟨Z1112,Z5016,Z1112,Z1112⟩,⟨(R Z2159 u58 58),(R Z5784 u117 117),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z3046 121),(R Z6829 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4228,(R Z7736 u28 28),(R u71 Z318 71)⟩,⟨Z1372,(R (R Z5150 u20 20) u84 84),Z1372,Z1372⟩,⟨(R Z2318 u61 61),Z6020,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3373,(R Z6922 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z519,(R Z4648 u109 109),Z519,Z519⟩,⟨(R Z1654 u128 128),Z5292,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2541 121),Z6380,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,(R Z7118 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z840 65),(R Z4862 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,(R (R Z5628 u109 109) u117 117),Z1885,Z1885⟩,⟨Z2825,Z6664,Z2825,Z2825⟩,⟨Z3805,Z7265,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4087 u107 107),Z7613,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5043 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,(R (R Z5813 u107 107) u117 117),Z2194,Z2194⟩,⟨(R u62 Z3191 62),Z6851,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4435 u107 107),(R Z7755 u28 28),(R u7 Z344 7)⟩,⟨Z1392,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1392,Z1392⟩,⟨(R u126 Z2390 126),Z6100,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3427,Z6967,Z3427,Z3427⟩⟩,⟨⟨(R u29 Z611 29),(R Z4745 u76 76),(R u29 Z611 29),(R u29 Z611 29)⟩,⟨(R u65 Z1701 65),(R (R Z5445 u100 100) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2602 116),Z6448,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3653,Z7148,Z3653,Z3653⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4882 u76 76) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1946 38),(R Z5667 u100 100),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2869,Z6727,Z2869,Z2869⟩,⟨Z3858,(R Z7333 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R Z7491 u28 28),(R u1 Z16 1)⟩,⟨Z1027,(R (R (R Z4917 u20 20) u84 84) u117 117),Z1027,Z1027⟩,⟨(R u71 Z2019 71),(R Z5693 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),(R Z6769 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4151 u20 20) u84 84),Z7673,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R (R Z5094 u20 20) u84 84) u109 109),Z1182,Z1182⟩,⟨Z2250,(R Z5858 u117 117),Z2250,Z2250⟩,⟨Z3256,Z6878,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z424 65),(R Z4576 u117 117),Z7800,(R u65 Z424 65)⟩,⟨(R u29 Z1557 29),(R Z5218 u117 117),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u109 109),Z6206,(R (R (R Z2450 u79 79) u107 107) u109 109),(R (R (R Z2450 u79 79) u107 107) u109 109)⟩,⟨Z3506,Z7009,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4775 u76 76) u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1771,Z5489,Z1771,Z1771⟩,⟨Z2656,(R Z6544 u28 28),Z2656,Z2656⟩,⟨Z3722,Z7209,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4004 u76 76) u100 100),Z7533,(R u65 Z32 65)⟩,⟨Z1089,Z4990,Z1089,Z1089⟩,⟨(R u57 Z2091 57),(R Z5761 u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3018,(R Z6808 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4182 u20 20) u84 84),Z7712,(R Z297 u102 102)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5126 u20 20) u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2280,(R Z5992 u28 28),Z2280,Z2280⟩,⟨Z3328,Z6900,Z3328,Z3328⟩⟩,⟨⟨(R Z488 u76 76),(R Z4620 u107 107),Z7843,(R Z488 u76 76)⟩,⟨Z1606,(R Z5257 u100 100),Z1606,Z1606⟩,⟨(R u80 Z2487 80),Z6268,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3569,Z7048,Z3569,Z3569⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4839 u76 76) u100 100),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1822,(R Z5608 u107 107),Z1822,Z1822⟩,⟨(R Z2743 u61 61),Z6620,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3763,Z7243,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4048 u76 76),Z7582,(R u65 Z65 65)⟩,⟨Z1116,(R (R Z5021 u107 107) u109 109),Z1116,Z1116⟩,⟨Z2163,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2163,Z2163⟩,⟨(R u121 Z3059 121),Z6834,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4251,(R Z7741 u28 28),(R u71 Z325 71)⟩,⟨Z1376,(R (R Z5155 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2348,Z6036,Z2348,Z2348⟩,⟨Z3384,Z6929,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z4671,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R u1 Z1668 1),(R Z5299 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2556 u117 117),Z6404,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3615,(R Z7128 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z853 65),(R Z4867 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z5636,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨Z2839,Z6688,Z2839,Z2839⟩,⟨Z3821,Z7272,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4095,Z7622,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5058 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2202,(R Z5821 u109 109),Z2202,Z2202⟩,⟨(R u126 Z3199 126),Z6857,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4482 u100 100) u109 109),(R Z7760 u28 28),(R u71 Z364 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5173 u20 20) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2402,Z6128,Z2402,Z2402⟩,⟨Z3437,Z6976,Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z4750 u76 76),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u38 Z1717 38),(R Z5449 u100 100),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨Z2629,Z6464,Z2629,Z2629⟩,⟨Z3663,Z7155,Z3663,Z3663⟩⟩,⟨⟨(R Z915 u90 90),(R Z4889 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1981 7),(R (R (R Z5672 u100 100) u107 107) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2908 120),Z6740,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3862,Z7347,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3915,Z7506,(R u65 Z20 65)⟩,⟨Z1046,Z4927,Z1046,Z1046⟩,⟨Z2024,(R (R Z5698 u100 100) u117 117),Z2024,Z2024⟩,⟨(R u121 Z2956 121),Z6774,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4158 u20 20) u84 84) u109 109),(R Z7689 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5098 u20 20) u84 84) u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2254,Z5956,Z2254,Z2254⟩,⟨(R Z3260 u128 128),Z6887,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4592 u107 107) u109 109),Z7808,(R u65 Z431 65)⟩,⟨(R u29 Z1565 29),Z5241,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2454,Z6216,Z2454,Z2454⟩,⟨Z3524,Z7018,Z3524,Z3524⟩⟩,⟨⟨(R u80 Z693 80),(R Z4782 u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1782,Z5501,Z1782,Z1782⟩,⟨(R u116 Z2694 116),(R Z6552 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3733,Z7220,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4014 u76 76) u107 107),Z7548,(R u1 Z36 1)⟩,⟨Z1103,(R Z4995 u100 100),Z1103,Z1103⟩,⟨(R u57 Z2100 57),Z5768,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3022 57),Z6813,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4188 u20 20) u84 84),Z7718,(R u7 Z305 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z5131 u20 20) u84 84) u100 100),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6002,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3341,(R Z6907 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4628 u109 109),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u80 Z1635 80),(R (R Z5277 u107 107) u109 109),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u80 Z2495 80),Z6284,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3579,(R Z7085 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R (R Z4843 u76 76) u100 100),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1829,Z5615,Z1829,Z1829⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6636,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3780,(R Z7250 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R Z7591 u28 28),(R u65 Z69 65)⟩,⟨Z1123,(R Z5029 u109 109),Z1123,Z1123⟩,⟨Z2175,(R Z5800 u107 107),Z2175,Z2175⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6841 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4334 u107 107),(R Z7745 u28 28),(R u71 Z332 71)⟩,⟨Z1381,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1381,Z1381⟩,⟨(R u62 Z2358 62),Z6056,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3390,(R Z6949 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z555,Z4707,Z555,Z555⟩,⟨(R u1 Z1678 1),(R Z5308 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6416,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3620,(R Z7132 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z864,(R (R Z4871 u76 76) u107 107),Z864,Z864⟩,⟨(R u38 Z1926 38),(R Z5643 u117 117),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R Z2850 u56 56),Z6717,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3830,Z7279,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4119,Z7639,(R Z162 u20 20)⟩,⟨(R u7 Z1149 7),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2210,(R Z5826 u109 109),Z2210,Z2210⟩,⟨(R u126 Z3209 126),Z6862,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4494 u100 100),Z7776,(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5178 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2408,Z6146,Z2408,Z2408⟩,⟨Z3447,(R Z6982 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z657,(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100),Z657,Z657⟩,⟨(R u38 Z1729 38),Z5466,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2634 u52 52),Z6480,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3689,Z7160,Z3689,Z3689⟩⟩,⟨⟨(R Z940 u20 20),(R Z4897 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1990 7),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6744,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨Z3868,(R Z7356 u28 28),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,Z7370,(R u1 Z5 1)⟩,⟨Z961,(R (R (R Z4909 u20 20) u84 84) u100 100),Z961,Z961⟩,⟨(R u7 Z1997 7),(R (R Z5682 u100 100) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),Z6756,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4124 u20 20) u84 84),(R Z7648 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,(R (R Z5834 u109 109) u117 117),Z2243,Z2243⟩,⟨Z3231,Z6868,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z392 1),(R Z4510 u100 100),Z7784,(R u1 Z392 1)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R Z5185 u20 20) u84 84),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2417,Z6172,Z2417,Z2417⟩,⟨Z3458,(R Z6994 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5479 u107 107),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u116 Z2644 116),Z6508,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3710,Z7181,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7523 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4956,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2055 u56 56),(R Z5707 u100 100),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2961 121),Z6799,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4164 u20 20) u84 84),(R Z7694 u28 28),(R u38 Z267 38)⟩,⟨Z1222,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1222,Z1222⟩,⟨Z2259,Z5968,Z2259,Z2259⟩,⟨Z3320,Z6892,Z3320,Z3320⟩⟩,⟨⟨(R u26 Z454 26),(R Z4600 u107 107),Z7819,(R u26 Z454 26)⟩,⟨Z1588,(R (R Z5249 u100 100) u107 107),Z1588,Z1588⟩,⟨(R (R Z2478 u16 16) u64 64),Z6240,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3546,Z7027,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4826 u76 76) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5589 u100 100) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2723,Z6578,Z2723,Z2723⟩,⟨Z3741,Z7231,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4020 u76 76) u109 109),Z7557,(R u1 Z41 1)⟩,⟨Z1108,(R Z5012 u107 107),Z1108,Z1108⟩,⟨Z2149,Z5777,Z2149,Z2149⟩,⟨(R u57 Z3033 57),Z6822,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4220 u107 107),(R Z7733 u28 28),(R u7 Z315 7)⟩,⟨(R (R Z1365 u25 25) u28 28),(R (R (R Z5137 u20 20) u84 84) u100 100),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨Z2310,Z6014,Z2310,Z2310⟩,⟨Z3357,Z6918,Z3357,Z3357⟩⟩,⟨⟨Z503,(R Z4645 u109 109),Z503,Z503⟩,⟨(R u80 Z1644 80),(R Z5286 u109 109),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u57 Z2512 57),(R Z6364 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3595,Z7101,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4859 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R Z5624 u107 107),Z1871,Z1871⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6654,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3789,Z7258,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4083,Z7599,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1128,(R Z5035 u109 109),Z1128,Z1128⟩,⟨Z2186,(R Z5809 u107 107),Z2186,Z2186⟩,⟨(R u116 Z3117 116),(R Z6847 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4356 u117 117),(R Z7751 u28 28),(R u7 Z338 7)⟩,⟨Z1389,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1389,Z1389⟩,⟨(R u62 Z2367 62),Z6080,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3422,Z6958,Z3422,Z3422⟩⟩,⟨⟨(R u29 Z602 29),(R (R Z4739 u76 76) u100 100),(R u29 Z602 29),(R u29 Z602 29)⟩,⟨(R u65 Z1695 65),Z5437,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2590 116),Z6432,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3647,Z7145,Z3647,Z3647⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4877 u76 76) u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 Z1937 38),(R (R Z5664 u100 100) u109 109),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 Z2859 120),Z6724,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3840,Z7314,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,Z7384,(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R (R Z4914 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2013 71),(R Z5687 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2949 121),Z6760,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4137 u20 20) u84 84),Z7661,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1174 71),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2247,Z5845,Z2247,Z2247⟩,⟨(R (R Z3235 u61 61) u64 64),Z6874,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4560 u109 109),Z7797,(R u65 Z418 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5192 u20 20) u84 84),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2427,(R Z6196 u28 28),Z2427,Z2427⟩,⟨Z3501,(R Z6998 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z683,(R (R (R Z4767 u20 20) u76 76) u84 84),Z683,Z683⟩,⟨Z1766,(R Z5483 u109 109),Z1766,Z1766⟩,⟨(R u116 Z2648 116),Z6524,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3716,Z7204,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3984 u76 76),(R Z7527 u28 28),(R u65 Z29 65)⟩,⟨Z1082,(R Z4983 u109 109),Z1082,Z1082⟩,⟨Z2083,(R (R Z5757 u107 107) u117 117),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6803,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z294,(R (R Z4172 u20 20) u84 84),Z7705,Z294⟩,⟨(R Z1229 u84 84),(R (R Z5122 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2264,Z5984,Z2264,Z2264⟩,⟨Z3325,Z6896,Z3325,Z3325⟩⟩,⟨⟨Z473,(R Z4614 u107 107),Z7827,Z473⟩,⟨(R (R Z1603 u79 79) u93 93),(R Z5253 u100 100),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨Z2482,(R Z6256 u28 28),Z2482,Z2482⟩,⟨Z3564,(R Z7043 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z725 7),(R Z4832 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1817 u107 107),(R (R Z5594 u100 100) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2735,Z6600,Z2735,Z2735⟩,⟨Z3759,(R Z7238 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4030 u76 76),(R Z7568 u28 28),(R u65 Z62 65)⟩,⟨Z1113,(R Z5017 u117 117),Z1113,Z1113⟩,⟨(R Z2160 u58 58),(R Z5785 u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3048 121),Z6831,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4236,(R Z7737 u28 28),(R u71 Z319 71)⟩,⟨Z1373,(R (R Z5151 u20 20) u84 84),Z1373,Z1373⟩,⟨(R Z2319 u61 61),Z6028,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3375,Z6923,Z3375,Z3375⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4651,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1659,(R Z5294 u117 117),Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z6384,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,Z7121,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z843 65),(R Z4863 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,(R Z5630 u109 109),Z1888,Z1888⟩,⟨Z2836,Z6672,Z2836,Z2836⟩,⟨Z3806,Z7266,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4088 u107 107),Z7614,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),Z5045,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,(R Z5816 u107 107),Z2196,Z2196⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6852,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4443,(R Z7756 u28 28),(R u71 Z361 71)⟩,⟨Z1393,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1393,Z1393⟩,⟨(R u126 Z2393 126),Z6104,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,(R Z6972 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u29 Z615 29),(R Z4746 u76 76),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u65 Z1703 65),(R (R Z5446 u100 100) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z6452,Z2611,Z2611⟩,⟨Z3654,Z7152,Z3654,Z3654⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4884 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1949 38),(R (R Z5668 u100 100) u117 117),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z2877 u117 117),Z6731,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3859,Z7336,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,Z7495,(R u1 Z17 1)⟩,⟨(R u29 Z1032 29),(R (R Z4919 u20 20) u84 84),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u71 Z2021 71),(R (R Z5694 u100 100) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),Z6771,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4152 u20 20) u84 84),Z7674,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1203 u20 20),(R (R Z5095 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2251,(R Z5859 u117 117),Z2251,Z2251⟩,⟨Z3257,Z6880,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z427 65),Z4587,Z7802,(R u65 Z427 65)⟩,⟨Z1560,Z5221,Z1560,Z1560⟩,⟨(R (R Z2451 u79 79) u109 109),Z6208,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3517,Z7012,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z690 80),(R Z4778 u76 76),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1773,Z5493,Z1773,Z1773⟩,⟨Z2658,(R Z6546 u28 28),Z2658,Z2658⟩,⟨Z3724,Z7210,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4010 u76 76),Z7540,(R u65 Z33 65)⟩,⟨Z1092,(R Z4992 u100 100),Z1092,Z1092⟩,⟨(R u57 Z2095 57),(R (R Z5764 u109 109) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),Z6810,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4183 u20 20) u84 84),Z7713,(R Z298 u102 102)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R Z5128 u20 20) u84 84) u100 100),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5996,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3333,Z6903,Z3333,Z3333⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4623 u109 109),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5268 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2489 80),Z6270,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3570,Z7049,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1823,Z5610,Z1823,Z1823⟩,⟨(R Z2744 u61 61),Z6628,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3775,Z7244,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4049 u20 20) u84 84),(R Z7588 u28 28),(R u65 Z66 65)⟩,⟨Z1118,(R Z5024 u107 107),Z1118,Z1118⟩,⟨Z2164,(R (R Z5794 u107 107) u109 109),Z2164,Z2164⟩,⟨(R Z3069 u107 107),Z6835,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z326 71),Z4252,(R Z7742 u28 28),(R u71 Z326 71)⟩,⟨Z1377,(R (R Z5156 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u62 Z2351 62),Z6040,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,Z6931,Z3385,Z3385⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4672,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R u1 Z1669 1),Z5301,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2560,Z6408,Z2560,Z2560⟩,⟨Z3616,(R Z7129 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z5638,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨Z2842,Z6700,Z2842,Z2842⟩,⟨Z3823,Z7273,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,(R Z4108 u117 117),Z7623,Z141⟩,⟨(R u7 Z1145 7),(R (R Z5060 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2206,(R Z5822 u109 109),Z2206,Z2206⟩,⟨(R u126 Z3204 126),Z6858,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4483 u100 100) u109 109),(R Z7763 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5174 u20 20) u84 84) u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2403,(R Z6132 u28 28),Z2403,Z2403⟩,⟨Z3441,Z6978,Z3441,Z3441⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4751 u20 20) u76 76) u84 84),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u38 Z1723 38),(R (R Z5450 u100 100) u117 117),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2631,Z6468,Z2631,Z2631⟩,⟨Z3670,Z7157,Z3670,Z3670⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4890 u76 76) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R (R Z5673 u100 100) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6741,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3863,Z7349,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3939 u107 107),Z7508,(R u65 Z21 65)⟩,⟨(R Z1070 u93 93),(R Z4929 u109 109),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2030,(R Z5700 u100 100),Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z6775,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4159 u20 20) u84 84) u109 109),(R Z7690 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5100 u20 20) u84 84),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2255,Z5958,Z2255,Z2255⟩,⟨(R Z3261 u128 128),Z6888,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z440,(R Z4594 u107 107),Z7809,Z440⟩,⟨(R u29 Z1566 29),Z5242,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2456,Z6218,Z2456,Z2456⟩,⟨Z3525,Z7022,Z3525,Z3525⟩⟩,⟨⟨Z695,(R Z4800 u76 76),Z695,Z695⟩,⟨Z1787,Z5502,Z1787,Z1787⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6560 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3735,Z7221,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4015 u76 76) u107 107),Z7549,(R u1 Z37 1)⟩,⟨Z1104,(R Z4996 u100 100),Z1104,Z1104⟩,⟨(R u121 Z2117 121),(R Z5770 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),Z6814,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4196,Z7719,(R u7 Z308 7)⟩,⟨Z1341,(R (R (R Z5132 u20 20) u84 84) u100 100),Z1341,Z1341⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6004,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3351,Z6910,Z3351,Z3351⟩⟩,⟨⟨Z493,(R Z4630 u109 109),Z493,Z493⟩,⟨Z1637,(R (R Z5281 u107 107) u117 117),Z1637,Z1637⟩,⟨(R u80 Z2498 80),Z6292,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3589,Z7088,Z3589,Z3589⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R Z4844 u76 76) u100 100),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1831,(R (R Z5617 u107 107) u109 109),Z1831,Z1831⟩,⟨(R u62 Z2781 62),Z6638,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3782,(R Z7251 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4064,(R Z7592 u28 28),(R u65 Z70 65)⟩,⟨Z1124,(R Z5030 u109 109),Z1124,Z1124⟩,⟨Z2177,(R Z5802 u107 107),Z2177,Z2177⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6842 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4336 u107 107),(R Z7747 u28 28),(R (R u71 Z333 71) u79 79)⟩,⟨Z1384,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1384,Z1384⟩,⟨(R u62 Z2360 62),Z6060,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3412,Z6952,Z3412,Z3412⟩⟩,⟨⟨Z561,(R Z4715 u117 117),Z561,Z561⟩,⟨Z1680,(R Z5309 u117 117),Z1680,Z1680⟩,⟨(R (R Z2584 u52 52) u58 58),Z6420,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3627,(R Z7133 u28 28),Z3627,Z3627⟩⟩,⟨⟨(R u26 Z869 26),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u38 Z1927 38),Z5645,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2851,Z6719,Z2851,Z2851⟩,⟨Z3833,Z7283,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z163,Z4120,(R Z7643 u28 28),Z163⟩,⟨(R u71 Z1158 71),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2212,(R (R Z5828 u109 109) u117 117),Z2212,Z2212⟩,⟨(R (R u126 Z3210 126) u128 128),Z6863,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4498 u100 100) u117 117),Z7777,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u29 Z1461 29),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2411,Z6148,Z2411,Z2411⟩,⟨Z3449,Z6986,Z3449,Z3449⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z4758 u20 20) u76 76) u84 84),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1746,Z5468,Z1746,Z1746⟩,⟨(R Z2637 u52 52),Z6484,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3691,Z7163,Z3691,Z3691⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z4900 u76 76) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1992 7),(R (R Z5678 u100 100) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6745,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3873,(R Z7357 u28 28),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,Z7378,(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R (R Z4911 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2007 71),(R (R (R Z5683 u100 100) u109 109) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),Z6757,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4130 u20 20) u84 84),(R Z7649 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1169 71),(R (R Z5071 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2244,(R Z5837 u109 109),Z2244,Z2244⟩,⟨(R (R Z3232 u61 61) u64 64),Z6869,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4554 u107 107),Z7787,(R u1 Z396 1)⟩,⟨(R u126 Z1541 126),(R (R Z5186 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2423,Z6184,Z2423,Z2423⟩,⟨Z3489,(R Z6995 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1762 u100 100),(R Z5480 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2645 116),Z6510,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3712,Z7182,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z7524 u28 28),(R u65 Z26 65)⟩,⟨Z1076,Z4961,Z1076,Z1076⟩,⟨(R u120 Z2064 120),(R (R Z5753 u107 107) u109 109),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2962 121),Z6800,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z268,(R (R Z4167 u20 20) u84 84),(R Z7696 u28 28),Z268⟩,⟨(R u120 Z1223 120),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2260,Z5976,Z2260,Z2260⟩,⟨Z3321,Z6893,Z3321,Z3321⟩⟩,⟨⟨(R u26 Z456 26),(R Z4602 u107 107),Z7823,(R u26 Z456 26)⟩,⟨Z1597,(R (R Z5250 u100 100) u109 109),Z1597,Z1597⟩,⟨(R (R Z2479 u16 16) u64 64),Z6244,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3547,Z7033,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4829 u76 76) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1814 u100 100),(R (R Z5590 u100 100) u109 109),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2729,Z6580,Z2729,Z2729⟩,⟨Z3754,Z7232,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4022 u76 76),Z7558,(R u1 Z42 1)⟩,⟨Z1109,(R Z5013 u109 109),Z1109,Z1109⟩,⟨Z2151,Z5778,Z2151,Z2151⟩,⟨(R u57 Z3034 57),Z6823,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4223 u109 109),(R Z7734 u28 28),(R u7 Z316 7)⟩,⟨Z1368,(R (R (R Z5148 u20 20) u84 84) u107 107),Z1368,Z1368⟩,⟨Z2313,Z6016,Z2313,Z2313⟩,⟨Z3359,Z6920,Z3359,Z3359⟩⟩,⟨⟨Z514,(R Z4646 u109 109),Z514,Z514⟩,⟨(R u80 Z1646 80),(R Z5287 u109 109),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u57 Z2518 57),Z6368,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,Z7112,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4860 u76 76) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1876 38),(R Z5626 u109 109),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6656,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3801,Z7259,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4084,Z7601,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,Z5036,Z1129,Z1129⟩,⟨Z2187,(R Z5810 u107 107),Z2187,Z2187⟩,⟨(R Z3120 u128 128),Z6849,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4366,(R Z7753 u28 28),(R u7 Z340 7)⟩,⟨Z1390,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1390,Z1390⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6084,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3424,(R Z6961 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z606,(R Z4741 u76 76),Z606,Z606⟩,⟨(R u65 Z1698 65),Z5441,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2598 116),Z6436,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3649,Z7146,Z3649,Z3649⟩⟩,⟨⟨Z897,(R (R Z4878 u76 76) u109 109),Z897,Z897⟩,⟨(R u38 Z1939 38),(R Z5665 u100 100),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u120 Z2860 120),Z6725,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3841,(R Z7322 u28 28),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,Z7385,(R u1 Z14 1)⟩,⟨Z969,(R (R Z4915 u20 20) u84 84),Z969,Z969⟩,⟨(R u71 Z2016 71),(R Z5691 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2950 121),Z6761,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z194,(R (R Z4139 u20 20) u84 84),Z7667,Z194⟩,⟨(R u71 Z1175 71),(R (R Z5092 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2248,(R Z5848 u117 117),Z2248,Z2248⟩,⟨Z3254,Z6875,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z421 65),Z4564,Z7798,(R u65 Z421 65)⟩,⟨Z1553,(R Z5210 u100 100),Z1553,Z1553⟩,⟨Z2435,Z6200,Z2435,Z2435⟩,⟨Z3503,(R Z7000 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z686,(R (R Z4772 u76 76) u100 100),Z686,Z686⟩,⟨Z1767,(R (R Z5484 u109 109) u117 117),Z1767,Z1767⟩,⟨(R u116 Z2649 116),Z6532,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3718,(R Z7205 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3992 u76 76),(R Z7528 u28 28),(R u65 Z30 65)⟩,⟨Z1086,Z4985,Z1086,Z1086⟩,⟨(R u57 Z2086 57),(R Z5759 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6805,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4174 u20 20) u84 84) u117 117),Z7706,(R Z295 u102 102)⟩,⟨(R u121 Z1276 121),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2266,Z5988,Z2266,Z2266⟩,⟨Z3326,Z6897,Z3326,Z3326⟩⟩,⟨⟨Z484,(R Z4615 u107 107),Z7829,Z484⟩,⟨(R Z1604 u79 79),(R (R Z5254 u100 100) u117 117),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u80 Z2484 80),Z6260,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3566,Z7046,Z3566,Z3566⟩⟩,⟨⟨(R u80 Z798 80),(R Z4836 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1819,(R Z5596 u100 100),Z1819,Z1819⟩,⟨(R Z2740 u61 61),Z6602,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3760,Z7241,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4042 u76 76),Z7572,(R u65 Z63 65)⟩,⟨Z1114,Z5019,Z1114,Z1114⟩,⟨(R Z2161 u58 58),Z5788,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z3055 121),Z6832,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4240 u117 117),(R Z7738 u28 28),(R u71 Z321 71)⟩,⟨Z1374,(R (R Z5152 u20 20) u84 84),Z1374,Z1374⟩,⟨(R Z2320 u61 61),Z6030,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3378,Z6925,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4660 u117 117),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u1 Z1663 1),Z5296,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6392,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,Z7122,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4864 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R Z5631 u109 109),Z1897,Z1897⟩,⟨Z2837,Z6674,Z2837,Z2837⟩,⟨Z3809,Z7267,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4091 u109 109),Z7618,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5047 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,(R Z5817 u109 109),Z2198,Z2198⟩,⟨(R u126 Z3197 126),Z6853,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4478 u100 100) u107 107),(R Z7758 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1427,(R (R (R Z5171 u20 20) u84 84) u109 109),Z1427,Z1427⟩,⟨(R (R Z2396 u102 102) u109 109),Z6120,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3430,Z6973,Z3430,Z3430⟩⟩,⟨⟨(R u29 Z618 29),(R (R Z4747 u76 76) u117 117),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u65 Z1704 65),(R Z5447 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z6456 u28 28),Z2613,Z2613⟩,⟨Z3656,Z7153,Z3656,Z3656⟩⟩,⟨⟨(R Z913 u84 84),(R Z4887 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1950 38),(R Z5670 u100 100),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6735,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3860,Z7337,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3895 u76 76),(R Z7502 u28 28),(R u1 Z18 1)⟩,⟨(R u29 Z1038 29),(R (R Z4920 u20 20) u84 84),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u71 Z2022 71),(R Z5696 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2954 121),Z6772,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7675,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5096 u20 20) u84 84),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2252,Z5868,Z2252,Z2252⟩,⟨(R Z3258 u128 128),Z6884,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4590 u107 107) u109 109),Z7803,(R u65 Z428 65)⟩,⟨Z1563,(R Z5235 u100 100),Z1563,Z1563⟩,⟨(R (R Z2452 u79 79) u107 107),Z6210,(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3519,Z7016,Z3519,Z3519⟩⟩,⟨⟨(R u80 Z691 80),(R Z4779 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1777,Z5498,Z1777,Z1777⟩,⟨Z2665,(R Z6548 u28 28),Z2665,Z2665⟩,⟨Z3725,Z7211,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4011 u76 76),Z7546,(R u65 Z34 65)⟩,⟨(R Z1098 u30 30),(R (R Z4993 u100 100) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2097 57),(R Z5766 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3020 57),Z6811,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4184 u20 20) u84 84),Z7714,(R u7 Z302 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5998,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3337,Z6905,Z3337,Z3337⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4624 u109 109),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5273 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2491,Z6272,Z2491,Z2491⟩,⟨Z3572,Z7055,Z3572,Z3572⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R (R (R Z4841 u76 76) u100 100) u109 109),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1825,Z5611,Z1825,Z1825⟩,⟨Z2772,Z6632,Z2772,Z2772⟩,⟨Z3776,(R Z7248 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4051 u20 20) u84 84),(R Z7589 u28 28),(R u65 Z67 65)⟩,⟨Z1119,(R (R Z5025 u107 107) u117 117),Z1119,Z1119⟩,⟨Z2171,(R (R Z5795 u107 107) u109 109),Z2171,Z2171⟩,⟨Z3071,(R Z6839 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),(R Z4322 u100 100),(R Z7743 u28 28),(R u71 Z328 71)⟩,⟨Z1378,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),Z1378,Z1378⟩,⟨(R u62 Z2354 62),Z6048,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,Z6946,Z3386,Z3386⟩⟩,⟨⟨Z548,Z4687,Z548,Z548⟩,⟨(R u1 Z1672 1),Z5305,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2570,(R Z6410 u28 28),Z2570,Z2570⟩,⟨Z3618,(R Z7130 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4869 u76 76) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5639 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R Z2848 u56 56),Z6708,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3824,Z7274,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z156,Z4115,(R Z7633 u28 28),Z156⟩,⟨(R u7 Z1146 7),(R (R (R Z5061 u20 20) u84 84) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,(R Z5823 u109 109),Z2207,Z2207⟩,⟨(R u126 Z3207 126),Z6859,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4486 u100 100),(R Z7765 u28 28),(R u71 Z366 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5176 u20 20) u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2404,Z6136,Z2404,Z2404⟩,⟨Z3443,Z6979,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z4753 u20 20) u76 76) u84 84),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u38 Z1724 38),(R Z5452 u100 100),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2632,Z6472,Z2632,Z2632⟩,⟨Z3675,Z7158,Z3675,Z3675⟩⟩,⟨⟨Z917,(R Z4893 u76 76),Z917,Z917⟩,⟨(R u7 Z1986 7),(R (R Z5674 u100 100) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6742,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3864,(R Z7354 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3974 u76 76),(R Z7512 u28 28),(R u65 Z22 65)⟩,⟨(R Z1072 u117 117),(R Z4933 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u38 Z2031 38),(R Z5701 u100 100),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u121 Z2958 121),Z6794,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4160 u20 20) u84 84) u109 109),(R Z7691 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1210,(R (R Z5101 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2256,Z5960,Z2256,Z2256⟩,⟨Z3317,Z6889,Z3317,Z3317⟩⟩,⟨⟨(R u26 Z443 26),(R Z4595 u107 107),Z7812,(R u26 Z443 26)⟩,⟨(R u29 Z1568 29),(R Z5243 u117 117),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2459,Z6220,Z2459,Z2459⟩,⟨Z3531,Z7023,Z3531,Z3531⟩⟩,⟨⟨Z696,(R (R Z4801 u76 76) u100 100),Z696,Z696⟩,⟨Z1788,(R Z5504 u117 117),Z1788,Z1788⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6568 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3737,Z7222,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4016 u76 76) u107 107),Z7551,(R u1 Z38 1)⟩,⟨Z1105,(R (R Z4998 u100 100) u117 117),Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z5772,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3030 57),Z6815,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4216,Z7720,(R u7 Z309 7)⟩,⟨Z1358,(R (R (R Z5133 u20 20) u84 84) u100 100),Z1358,Z1358⟩,⟨(R (R Z2294 u76 76) u100 100),Z6006,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3352,Z6911,Z3352,Z3352⟩⟩,⟨⟨Z497,(R (R Z4636 u109 109) u117 117),Z497,Z497⟩,⟨(R u80 Z1638 80),(R Z5283 u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2501 u128 128),Z6352,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3591,Z7089,Z3591,Z3591⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1833,(R Z5619 u107 107),Z1833,Z1833⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6642,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3783,(R Z7252 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4071,(R Z7593 u28 28),(R u65 Z71 65)⟩,⟨Z1125,(R Z5031 u109 109),Z1125,Z1125⟩,⟨Z2180,(R (R Z5803 u107 107) u117 117),Z2180,Z2180⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6843 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R Z4340 u109 109),(R Z7748 u28 28),Z334⟩,⟨Z1386,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1386,Z1386⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6064 u28 28),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3413,Z6953,Z3413,Z3413⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4716 u117 117),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u65 Z1689 65),Z5312,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2585 u58 58),Z6424,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3642,(R Z7134 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z4874 u76 76) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u38 Z1928 38),(R Z5648 u117 117),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u120 Z2856 120),Z6720,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3835,Z7287,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4121 u20 20) u84 84),(R Z7644 u28 28),(R Z164 u20 20)⟩,⟨(R u71 Z1161 71),(R (R Z5066 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2213,(R Z5830 u109 109),Z2213,Z2213⟩,⟨Z3211,Z6864,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4500 u100 100) u117 117),Z7778,(R u71 Z370 71)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R Z5181 u20 20) u84 84),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2412,Z6152,Z2412,Z2412⟩,⟨Z3451,Z6987,Z3451,Z3451⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1758,(R (R Z5473 u107 107) u109 109),Z1758,Z1758⟩,⟨(R u116 Z2640 116),Z6492,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3696,Z7164,Z3696,Z3696⟩⟩,⟨⟨Z943,(R (R Z4904 u20 20) u84 84),Z943,Z943⟩,⟨(R u7 Z1993 7),(R (R Z5679 u100 100) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2920 120),Z6747,(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z3874,(R Z7358 u28 28),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,Z7379,(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2010 71),(R (R Z5685 u100 100) u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z6758,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4131 u20 20) u84 84),Z7654,(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1171 71),(R (R Z5072 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2245,(R Z5839 u117 117),Z2245,Z2245⟩,⟨(R (R Z3233 u61 61) u64 64),Z6870,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4556 u107 107),Z7791,(R u1 Z398 1)⟩,⟨(R u126 Z1542 126),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2425,Z6188,Z2425,Z2425⟩,⟨Z3498,(R Z6996 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u80 Z681 80),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5481 u109 109),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u116 Z2646 116),Z6512,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3713,Z7184,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3982 u76 76),(R Z7525 u28 28),(R u65 Z27 65)⟩,⟨Z1077,(R Z4979 u100 100),Z1077,Z1077⟩,⟨(R u120 Z2076 120),(R Z5754 u107 107),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2963 121),Z6801,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z287,(R (R Z4170 u20 20) u84 84),Z7699,Z287⟩,⟨(R u120 Z1224 120),(R (R Z5120 u20 20) u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2261,Z5978,Z2261,Z2261⟩,⟨Z3322,Z6894,Z3322,Z3322⟩⟩,⟨⟨(R u26 Z459 26),(R Z4603 u107 107),Z7824,(R u26 Z459 26)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5251 u100 100),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6248,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3550,Z7037,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4830 u76 76) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5591 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2731,Z6584,Z2731,Z2731⟩,⟨Z3756,Z7234,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4026 u76 76),Z7561,(R u1 Z43 1)⟩,⟨Z1110,Z5015,Z1110,Z1110⟩,⟨(R Z2157 u58 58),(R Z5779 u117 117),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z3045 121),Z6825,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4224 u109 109),(R Z7735 u28 28),(R u7 Z317 7)⟩,⟨Z1369,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1369,Z1369⟩,⟨(R Z2316 u61 61),Z6018,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3372,Z6921,Z3372,Z3372⟩⟩,⟨⟨Z515,(R Z4647 u109 109),Z515,Z515⟩,⟨(R u80 Z1649 80),(R (R Z5288 u109 109) u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2521 57),Z6376,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3609,Z7114,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z827 1),(R Z4861 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u38 Z1879 38),(R Z5627 u109 109),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u126 Z2816 126),Z6660,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3803,Z7261,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4086 u107 107),Z7605,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),Z5040,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2188,(R (R Z5812 u107 107) u117 117),Z2188,Z2188⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6850,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4422 u100 100),(R Z7754 u28 28),(R u7 Z341 7)⟩,⟨Z1391,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1391,Z1391⟩,⟨(R u126 Z2386 126),Z6092,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,Z6965,Z3425,Z3425⟩⟩,⟨⟨(R u29 Z609 29),(R (R Z4742 u76 76) u107 107),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u65 Z1700 65),(R Z5444 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2599 116),Z6440,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3651,Z7147,Z3651,Z3651⟩⟩,⟨⟨Z909,(R (R (R Z4879 u76 76) u109 109) u117 117),Z909,Z909⟩,⟨(R u38 Z1945 38),(R Z5666 u100 100),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2868,Z6726,Z2868,Z2868⟩,⟨Z3854,Z7326,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,Z7387,(R u1 Z15 1)⟩,⟨Z1023,(R (R Z4916 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R Z5692 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z6767,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4142 u20 20) u84 84) u100 100),Z7668,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1177,(R (R (R Z5093 u20 20) u84 84) u107 107),Z1177,Z1177⟩,⟨Z2249,Z5852,Z2249,Z2249⟩,⟨Z3255,Z6877,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z422 65),Z4567,Z7799,(R u65 Z422 65)⟩,⟨(R u29 Z1554 29),(R Z5214 u109 109),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2449 u79 79) u107 107) u109 109),Z6202,(R (R (R Z2449 u79 79) u107 107) u109 109),(R (R (R Z2449 u79 79) u107 107) u109 109)⟩,⟨Z3505,Z7003,Z3505,Z3505⟩⟩,⟨⟨Z687,(R Z4774 u76 76),Z687,Z687⟩,⟨Z1770,(R Z5487 u109 109),Z1770,Z1770⟩,⟨Z2651,(R Z6536 u28 28),Z2651,Z2651⟩,⟨Z3719,Z7208,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4002 u76 76) u100 100),(R Z7530 u28 28),(R u65 Z31 65)⟩,⟨Z1088,(R Z4987 u117 117),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R Z5760 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6807,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4176 u20 20) u84 84) u117 117),Z7708,(R Z296 u102 102)⟩,⟨(R u121 Z1277 121),(R (R Z5125 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2267,(R Z5990 u28 28),Z2267,Z2267⟩,⟨Z3327,Z6898,Z3327,Z3327⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4619 u107 107),Z7833,(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1605 u79 79) u93 93),(R Z5256 u100 100),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2485,Z6264,Z2485,Z2485⟩,⟨Z3568,Z7047,Z3568,Z3568⟩⟩,⟨⟨(R u80 Z799 80),(R Z4837 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1820,(R Z5597 u100 100),Z1820,Z1820⟩,⟨(R Z2741 u61 61),Z6614,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3762,Z7242,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4043 u76 76),(R Z7578 u28 28),(R u65 Z64 65)⟩,⟨Z1115,Z5020,Z1115,Z1115⟩,⟨(R Z2162 u58 58),(R (R Z5790 u107 107) u109 109),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z3057 121),Z6833,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4248,(R Z7740 u28 28),(R u71 Z322 71)⟩,⟨Z1375,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1375,Z1375⟩,⟨(R Z2321 u61 61),Z6032,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3382,Z6926,Z3382,Z3382⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4667,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u1 Z1666 1),Z5297,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6400,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,Z7124,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z851 65),(R Z4866 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1919 u102 102) u109 109),Z5632,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨Z2838,Z6680,Z2838,Z2838⟩,⟨Z3818,Z7268,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4092 u109 109),Z7619,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5053 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2200,(R (R Z5819 u109 109) u117 117),Z2200,Z2200⟩,⟨(R u126 Z3198 126),Z6856,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4480 u100 100) u107 107),(R Z7759 u28 28),(R u71 Z363 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5172 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2401,Z6124,Z2401,Z2401⟩,⟨Z3433,Z6975,Z3433,Z3433⟩⟩,⟨⟨Z621,(R Z4749 u76 76),Z621,Z621⟩,⟨Z1712,(R Z5448 u100 100),Z1712,Z1712⟩,⟨Z2626,Z6460,Z2626,Z2626⟩,⟨Z3658,Z7154,Z3658,Z3658⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4888 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1977,(R Z5671 u100 100),Z1977,Z1977⟩,⟨(R u120 Z2907 120),(R Z6738 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨Z3861,Z7338,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3903 u20 20) u84 84),Z7505,(R u65 Z19 65)⟩,⟨(R u29 Z1041 29),(R Z4925 u100 100),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u71 Z2023 71),(R Z5697 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z6773,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4155 u20 20) u84 84) u107 107),Z7677,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1206 u56 56),(R (R Z5097 u20 20) u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2253,(R Z5871 u117 117),Z2253,Z2253⟩,⟨(R Z3259 u128 128),Z6885,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4591 u107 107) u109 109),Z7804,(R u65 Z430 65)⟩,⟨(R u29 Z1564 29),(R Z5239 u109 109),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2453 u79 79) u107 107) u109 109),Z6212,(R (R (R Z2453 u79 79) u107 107) u109 109),(R (R (R Z2453 u79 79) u107 107) u109 109)⟩,⟨Z3521,Z7017,Z3521,Z3521⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4780 u76 76) u117 117),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1779,(R Z5499 u117 117),Z1779,Z1779⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6550 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3729,(R Z7217 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z35,(R Z4012 u76 76),Z7547,Z35⟩,⟨(R Z1101 u30 30),(R (R Z4994 u100 100) u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2099 57),(R Z5767 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3021 57),Z6812,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4187 u20 20) u84 84),Z7715,(R u7 Z304 7)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R (R Z5130 u20 20) u84 84) u100 100) u109 109),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6000,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3339,Z6906,Z3339,Z3339⟩⟩,⟨⟨(R Z491 u90 90),(R Z4627 u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5275,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2493 80),Z6276,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3575,Z7062,Z3575,Z3575⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R (R Z4842 u76 76) u100 100),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1827,(R Z5613 u117 117),Z1827,Z1827⟩,⟨(R u62 Z2777 62),Z6634,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3778,(R Z7249 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4052 u20 20) u84 84),(R Z7590 u28 28),(R u65 Z68 65)⟩,⟨Z1121,(R Z5028 u107 107),Z1121,Z1121⟩,⟨Z2173,(R (R Z5798 u107 107) u117 117),Z2173,Z2173⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6840 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4332,(R Z7744 u28 28),(R u71 Z329 71)⟩,⟨Z1379,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1379,Z1379⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6052,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3388,Z6947,Z3388,Z3388⟩⟩,⟨⟨Z550,Z4706,Z550,Z550⟩,⟨(R u1 Z1677 1),Z5306,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6412 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3619,(R Z7131 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z859,(R (R Z4870 u76 76) u107 107),Z859,Z859⟩,⟨(R u38 Z1925 38),Z5642,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2849 u56 56),Z6713,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3825,Z7278,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z159,Z4116,Z7637,Z159⟩,⟨(R u7 Z1148 7),(R (R Z5063 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2208,(R (R Z5824 u109 109) u117 117),Z2208,Z2208⟩,⟨(R u126 Z3208 126),Z6860,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4490 u100 100),Z7770,(R u71 Z367 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5177 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2407,Z6144,Z2407,Z2407⟩,⟨Z3446,Z6981,Z3446,Z3446⟩⟩,⟨⟨Z652,(R (R (R Z4755 u20 20) u76 76) u84 84),Z652,Z652⟩,⟨Z1726,(R Z5453 u100 100),Z1726,Z1726⟩,⟨Z2633,Z6476,Z2633,Z2633⟩,⟨Z3677,Z7159,Z3677,Z3677⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z4894 u76 76) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1987 7),(R (R Z5675 u100 100) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2914 120),Z6743,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3866,(R Z7355 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3975 u76 76),Z7516,(R u65 Z23 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4935,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u38 Z2041 38),(R (R Z5703 u100 100) u117 117),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u121 Z2959 121),Z6795,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z247,(R (R Z4162 u20 20) u84 84),(R Z7692 u28 28),Z247⟩,⟨(R u120 Z1212 120),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2257,Z5962,Z2257,Z2257⟩,⟨Z3318,Z6890,Z3318,Z3318⟩⟩,⟨⟨(R u26 Z452 26),(R Z4596 u107 107),Z7814,(R u26 Z452 26)⟩,⟨Z1578,Z5245,Z1578,Z1578⟩,⟨(R Z2475 u64 64),Z6224,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3534,Z7024,Z3534,Z3534⟩⟩,⟨⟨Z703,(R (R Z4804 u76 76) u107 107),Z703,Z703⟩,⟨Z1790,Z5508,Z1790,Z1790⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6572,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3738,Z7227,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4018 u76 76) u109 109),Z7552,(R u1 Z39 1)⟩,⟨Z1106,(R Z5000 u100 100),Z1106,Z1106⟩,⟨(R (R Z2131 u107 107) u109 109),Z5773,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u57 Z3031 57),Z6818,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4218 u107 107),Z7722,(R u7 Z310 7)⟩,⟨(R (R Z1363 u25 25) u28 28),(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2297,Z6008,Z2297,Z2297⟩,⟨Z3353,Z6912,Z3353,Z3353⟩⟩,⟨⟨Z499,(R Z4643 u109 109),Z499,Z499⟩,⟨(R u80 Z1640 80),(R Z5284 u107 107),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2507,Z6356,Z2507,Z2507⟩,⟨Z3593,(R Z7097 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z811,(R (R Z4847 u76 76) u100 100),Z811,Z811⟩,⟨Z1836,(R (R Z5621 u107 107) u117 117),Z1836,Z1836⟩,⟨(R u62 Z2790 62),Z6644,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3784,(R Z7253 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z87,(R Z4074 u100 100),(R Z7594 u28 28),Z87⟩,⟨Z1126,(R (R Z5032 u109 109) u117 117),Z1126,Z1126⟩,⟨Z2183,(R Z5806 u107 107),Z2183,Z2183⟩,⟨(R u116 Z3105 116),(R Z6844 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4344,(R Z7749 u28 28),(R u7 Z335 7)⟩,⟨Z1387,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1387,Z1387⟩,⟨(R u62 Z2364 62),Z6068,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3415,Z6954,Z3415,Z3415⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R (R Z4733 u20 20) u76 76) u84 84),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u65 Z1692 65),(R Z5431 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6426,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3644,Z7138,Z3644,Z3644⟩⟩,⟨⟨(R u26 Z881 26),(R (R Z4875 u76 76) u107 107),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u38 Z1930 38),Z5652,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u120 Z2857 120),(R Z6721 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3837,Z7308,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4122 u20 20) u84 84),(R Z7646 u28 28),(R Z165 u20 20)⟩,⟨(R u71 Z1163 71),(R (R Z5067 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2214,(R Z5831 u109 109),Z2214,Z2214⟩,⟨Z3228,Z6865,Z3228,Z3228⟩⟩,⟨⟨Z387,(R Z4506 u100 100),Z7782,Z387⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R Z5182 u20 20) u84 84),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2413,Z6160,Z2413,Z2413⟩,⟨Z3454,Z6988,Z3454,Z3454⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5474 u107 107),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u116 Z2642 116),(R Z6496 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3707,Z7167,Z3707,Z3707⟩⟩,⟨⟨Z956,(R (R Z4906 u20 20) u84 84),Z956,Z956⟩,⟨(R u7 Z1995 7),(R (R Z5680 u100 100) u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6751,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3875,(R Z7359 u28 28),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38652 ok38652)
