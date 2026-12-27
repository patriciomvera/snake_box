import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s41145 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359063) (lf 7969849206241004863510) (lf 90117)) (node (lf 8265006124671624773776) (lf 12214255640) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127007486189767) (lf 123151745466420) (lf 127007486189767) (lf 127007486189767)) (node (lf 991335) (lf 1130494776941264932) (lf 991335) (lf 991335))) (node (node (lf 221195) (lf 119852807421963) (lf 8781505954281794551846) (lf 221195)) (node (lf 26941055082509) (lf 112160655638556) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 119852807929914) (lf 114912724082885) (lf 114912724082885)) (node (lf 974947) (lf 765688905285599240) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 981879282806915083) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 14630469684) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564237461) (lf 8412724223781565628506) (lf 14564237461) (lf 14564237461)) (node (lf 17249018049) (lf 118759604551688) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 981896874993221643) (lf 1286173) (lf 1286173)) (node (lf 106115691421857) (lf 126458467762266) (lf 106115691421857) (lf 106115691421857)) (node (lf 12913153246644708950046) (lf 1130500272888872972) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3211559) (lf 5903651739295679725588) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335429) (lf 3441003) (lf 7305676349792728727578) (lf 1335429)) (node (lf 12013887651) (lf 123151745187864) (lf 12013887651) (lf 12013887651)) (node (lf 4899528713) (lf 918834384642457654) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 1130512369261789222) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093893) (lf 864776894657298443) (lf 891817192172601406) (lf 112710479093893)) (node (lf 130303739076749) (lf 7084369465202851627036) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 900825487046672448) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 720658405899026440) (lf 991349) (lf 991349))) (node (node (lf 29138736029715) (lf 136347495333899) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076626847213796245654) (lf 12214681654) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 1117015861346893920) (lf 53332287348809) (lf 53332287348809)) (node (lf 3547567) (lf 5682263784414951669772) (lf 3547567) (lf 3547567))) (node (node (lf 103914386186381) (lf 125351037157387) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602263833815416992) (lf 16643981418) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140752589619360) (lf 138001058529300) (lf 140752589619360) (lf 140752589619360)) (node (lf 3309873) (lf 7969732111551181389844) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 7969786161343779700768) (lf 2483101701)) (node (lf 125355869642884) (lf 918844280247222296) (lf 125355869642884) (lf 125355869642884)) (node (lf 972891882211819716) (lf 8412634131997808754742) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7449960551) (lf 1130512369932877872) (lf 7449960551) (lf 7449960551))) (node (node (lf 647215) (lf 12214919222) (lf 1071975470918910040) (lf 647215)) (node (lf 7449600047) (lf 1026906483659030556) (lf 7449600047) (lf 7449600047)) (node (lf 1071971074416656582) (lf 1008916274136924232) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2039929) (lf 909811792090447880) (lf 2039929) (lf 2039929))) (node (node (lf 100065692762246) (lf 119855827861562) (lf 100065692762246) (lf 100065692762246)) (node (lf 11585104749883086422042) (lf 123158187999296) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136904298930377) (lf 138001997799494) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244303) (lf 6493929530858903093260) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 119853881704459) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 8412580083304722071596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497681093) (lf 1130511268676403222) (lf 130307497681093) (lf 130307497681093)) (node (lf 3162431) (lf 6272586621870053474326) (lf 3162431) (lf 3162431)))) (node (node (node (lf 188423) (lf 85770966892568) (lf 7305676355290286866468) (lf 188423)) (node (lf 58827831877675) (lf 136347495612440) (lf 58827831877675) (lf 58827831877675)) (node (lf 927853687049044106) (lf 1035927976967716918) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958094) (lf 1130512371275055172) (lf 1958094) (lf 1958094))) (node (node (lf 5435957261) (lf 15033171979) (lf 5435957261) (lf 5435957261)) (node (lf 100067571941522) (lf 11543199788) (lf 100067571941522) (lf 100067571941522)) (node (lf 8265082710607389065360) (lf 1035940071595622476) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007709) (lf 972867685371379720) (lf 1007709) (lf 1007709))) (node (node (lf 50029725442067) (lf 105560230330379) (lf 50029725442067) (lf 50029725442067)) (node (lf 96114251527134608588390430) (lf 119860458373196) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510321755) (lf 138001863180296) (lf 6510321755) (lf 6510321755)) (node (lf 3277083) (lf 7010555458514021908492) (lf 3277083) (lf 3277083))) (node (node (lf 53328528777233) (lf 125353654567012) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369609413) (lf 1026915280154820652) (lf 15369609413) (lf 15369609413)) (node (lf 131407143526599) (lf 1130514567479771162) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211591) (lf 7305658333195195957270) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286727) (lf 3359067) (lf 7674737329858134196246) (lf 286727)) (node (lf 2617548835) (lf 704536) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177416278150) (lf 1008926169741606964) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 991305) (lf 1130507971080994852) (lf 991305) (lf 991305))) (node (node (lf 1269899) (lf 125353386082328) (lf 7305703380186586021930) (lf 1269899)) (node (lf 97318390292645) (lf 125354795368476) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 8456421434) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 675621309442588680) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5570256915) (lf 100064618266676) (lf 5570256915) (lf 5570256915)) (node (lf 101717107859607) (lf 868404) (lf 101717107859607) (lf 101717107859607)) (node (lf 14094467220) (lf 1008926171754922074) (lf 14094467220) (lf 14094467220)) (node (lf 3187075) (lf 972881979022753800) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 1026932871938015243) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744817) (lf 125359358771296) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321745) (lf 1130512367516958732) (lf 6510321745) (lf 6510321745)) (node (lf 3162411) (lf 7305604288900155785236) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335431) (lf 3285391) (lf 882806692369694746) (lf 1335431)) (node (lf 55528894275619) (lf 1026920777309929496) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973286981) (lf 100062672142390) (lf 5973286981) (lf 5973286981)) (node (lf 7315742765) (lf 1130500274902138922) (lf 7315742765) (lf 7315742765))) (node (node (lf 7526974222789667537028) (lf 85771235803164) (lf 891820490707484740) (lf 7526974222789667537028)) (node (lf 8707709976289488486540) (lf 819740902544556060) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214727) (lf 8412724209487914467392) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 101165136265224) (lf 8523817079) (lf 8523817079))) (node (node (lf 10537312389) (lf 100064886734902) (lf 10537312389) (lf 10537312389)) (node (lf 12886417590) (lf 13422362682) (lf 12886417590) (lf 12886417590)) (node (lf 48934106505241) (lf 1117019159479009382) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227913) (lf 6272559594774731063308) (lf 3227913) (lf 3227913))) (node (node (lf 103914386137229) (lf 7114244107) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033746499) (lf 1026915279751774252) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 1130514567077117972) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 7969759133148945661972) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 972878685319921696) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 1117002666804314136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118761216090308) (lf 1035927976699150390) (lf 118761216090308) (lf 118761216090308)) (node (lf 7449927759) (lf 138001461477438) (lf 7449927759) (lf 7449927759))) (node (node (lf 1302673) (lf 1138746) (lf 7969930293024530235454) (lf 1302673)) (node (lf 11215908654132681342992) (lf 8412724189696705167388) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750395977) (lf 9150593976835685220424) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303956054201) (lf 101165807435784) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 13745439023113) (lf 126450682773515) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565801250972) (lf 136352327729216) (lf 105565801250972) (lf 105565801250972)) (node (lf 6241869851) (lf 137998104625160) (lf 6241869851) (lf 6241869851)) (node (lf 3195157) (lf 7305604284502109274124) (lf 3195157) (lf 3195157))) (node (node (lf 516127) (lf 119855828156506) (lf 516127) (lf 516127)) (node (lf 97926681079912863791333380) (lf 8043681230626878980140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909249589412) (lf 972859991139221526) (lf 125909249589412) (lf 125909249589412)) (node (lf 3309887) (lf 6051252714582900473878) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1368199) (lf 1138712) (lf 7969786163542802956324) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 119855223881752) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 981890277923356730) (lf 1679437) (lf 1679437)) (node (lf 7449976913) (lf 1130517868967493702) (lf 7449976913) (lf 7449976913))) (node (node (lf 3288604689) (lf 15436144742) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461588500) (lf 119858310889516) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1008921229187940496) (lf 1026940568519524438) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056429) (lf 792726996127137800) (lf 2056429) (lf 2056429))) (node (node (lf 85231410240267290920763402) (lf 109960223178824) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12886466742) (lf 13691076684) (lf 12886466742) (lf 12886466742)) (node (lf 6510321693) (lf 138003205521416) (lf 6510321693) (lf 6510321693)) (node (lf 3440925) (lf 936849886958714892) (lf 3440925) (lf 3440925))) (node (node (lf 87046200935750735069642768) (lf 126452897923174) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412634141899923931268) (lf 109955995090996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941351) (lf 1130493677161185312) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342663) (lf 828759098526138390) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548875) (lf 3277151) (lf 8781623039076013375510) (lf 548875)) (node (lf 6644129827) (lf 15435874328) (lf 6644129827) (lf 6644129827)) (node (lf 48933166964805) (lf 1117015860944044084) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076801099) (lf 1130517866685792292) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 42334217805837) (lf 9060728856) (lf 855785096081817648) (lf 42334217805837)) (node (lf 95119232770189) (lf 8043555121041219354652) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 119855223881786) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 101165002031112) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 112159514787892) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 105565330604086) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106488855) (lf 1035947769519194202) (lf 48934106488855) (lf 48934106488855)) (node (lf 3285391) (lf 972885277557686280) (lf 3285391) (lf 3285391))) (node (node (lf 10478164982626875818004) (lf 1117004867103031372) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115557105825) (lf 15033417824) (lf 106115557105825) (lf 106115557105825)) (node (lf 6510223393) (lf 1130534357749841932) (lf 6510223393) (lf 6510223393)) (node (lf 3375405) (lf 6493974571253223391252) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597579) (lf 3359091) (lf 7674728324857902694426) (lf 1597579)) (node (lf 10773348923200854310916) (lf 112155286781976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852041) (lf 7527136373262611120182) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693645) (lf 1130512369530224682) (lf 7315693645) (lf 7315693645))) (node (node (lf 253969) (lf 1026906486276390940) (lf 909835988728627270) (lf 253969)) (node (lf 3288719399) (lf 864776897476165660) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 1035933475868033088) (lf 7449731143) (lf 7449731143)) (node (lf 8523800663) (lf 909809593067159560) (lf 8523800663) (lf 8523800663))) (node (node (lf 47832447000599) (lf 1008906381418037302) (lf 47832447000599) (lf 47832447000599)) (node (lf 16644571321) (lf 15301640250) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769369) (lf 16845283336) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178765) (lf 7231790286609372577804) (lf 3178765) (lf 3178765))) (node (node (lf 846763051944411276) (lf 8456421387) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13356277955) (lf 8412535047308448284716) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 720658412006014998) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 891813891221798932) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 8781505950983259668512) (lf 11074117765)) (node (lf 127005875298467) (lf 1008918473160097816) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979607107) (lf 8412697182392592056374) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076833839) (lf 138003206307928) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302663) (lf 13422878792) (lf 7969930296323065118788) (lf 1302663)) (node (lf 11879678096) (lf 9150611967044938924060) (lf 11879678096) (lf 11879678096)) (node (lf 101553310987325458780586000) (lf 1026932871938097228) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905708208312) (lf 909815090625380360) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 48929945346057) (lf 136347495383051) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356211759) (lf 119860189937736) (lf 35738356211759) (lf 35738356211759)) (node (lf 6107521051) (lf 137999044263944) (lf 6107521051) (lf 6107521051)) (node (lf 3227927) (lf 7969714092754625363980) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 1026943867054456843) (lf 10671579287) (lf 10671579287)) (node (lf 13490495683) (lf 918828889097732140) (lf 13490495683) (lf 13490495683)) (node (lf 7449927751) (lf 1130493676758532122) (lf 7449927751) (lf 7449927751)) (node (lf 3440961) (lf 7305631311597431685142) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852274697) (lf 9328607256) (lf 855785095410728998) (lf 40133852274697)) (node (lf 11544125578) (lf 123153758814232) (lf 11544125578) (lf 11544125578)) (node (lf 44535388921869) (lf 918844280247222330) (lf 44535388921869) (lf 44535388921869)) (node (lf 893009) (lf 1130534361910591562) (lf 893009) (lf 893009))) (node (node (lf 11879456909) (lf 16644137080) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 11543593004) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794259) (lf 119855223881814) (lf 1794259) (lf 1794259)) (node (lf 1941693) (lf 855780690384781320) (lf 1941693) (lf 1941693))) (node (node (lf 87421711769747) (lf 1008916276754251848) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581121) (lf 15033172054) (lf 1581121) (lf 1581121)) (node (lf 8523620443) (lf 1130484879725854732) (lf 8523620443) (lf 8523620443)) (node (lf 3178785) (lf 5903633724897170210836) (lf 3178785) (lf 3178785))) (node (node (lf 123705863954589) (lf 136348502573176) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630151028807) (lf 109956934729780) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108016365720846502) (lf 138001058627616) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260747) (lf 855785094336987158) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 7305649328194964455450) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1026915279751708696) (lf 15235063971) (lf 15235063971)) (node (lf 5436416071) (lf 125352782102580) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133265261609034) (lf 1130500274633703462) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 81000834017453136398098442) (lf 85771235524636) (lf 1071957878195994672) (lf 81000834017453136398098442)) (node (lf 130304007577765) (lf 918820090991247388) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697804) (lf 126452293746746) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859795) (lf 936830091722391560) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 119856096297012) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 119858981978166) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839052823) (lf 9150612004428334268512) (lf 5839052823) (lf 5839052823)) (node (lf 3350935) (lf 936859778536783880) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 119856096297046) (lf 88521223397517) (lf 88521223397517)) (node (lf 7121298999747529801888) (lf 15301853284) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345441441) (lf 1130493676355878932) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178801) (lf 7674566191972782178324) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7453223284083444187168) (lf 7158066364012550996100)) (node (lf 125355869642914) (lf 8456192024) (lf 125355869642914) (lf 125355869642914)) (node (lf 119310502125765) (lf 9150449851752004452406) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676909) (lf 1130534359763107882) (lf 15906676909) (lf 15906676909))) (node (node (lf 385035) (lf 11543085067) (lf 936859785516154954) (lf 385035)) (node (lf 4228243499) (lf 8265042150715703230492) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 8265060189303468556360) (lf 16040730831) (lf 16040730831)) (node (lf 7986667575) (lf 765696601867108360) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279781031942) (lf 109955995090955) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 32439015923739) (lf 1032250) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900407449987383320) (lf 137999850315814) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3293453) (lf 7969660049559096819724) (lf 3293453) (lf 3293453))) (node (node (lf 2214846487) (lf 1026940568519524363) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 94565114003500) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 1130496975025029142) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 1071957876316946452) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 7674737335355692335136) (lf 13221798021)) (node (lf 126456052375686) (lf 119852807929880) (lf 126456052375686) (lf 126456052375686)) (node (lf 99740291233317385788735498) (lf 9150593966940080570422) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110621361574202983892762670) (lf 1130514569895690302) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1187857) (lf 1106006) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 85770363551772) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556937) (lf 9150593979034708475980) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007723) (lf 792723697592205320) (lf 1007723) (lf 1007723))) (node (node (lf 48930482233353) (lf 900825487919087680) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823216705591) (lf 13422641224) (lf 69823216705591) (lf 69823216705591)) (node (lf 137453652033738) (lf 138000118136840) (lf 137453652033738) (lf 137453652033738)) (node (lf 3408153) (lf 7305676342096147333132) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 123154363039840) (lf 1318945) (lf 1318945)) (node (lf 13758963909) (lf 94566456410156) (lf 13758963909) (lf 13758963909)) (node (lf 56631493189671) (lf 138001058578458) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195205) (lf 6493992586751244533782) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205143286557491204) (lf 109960491499544) (lf 936849888703545382) (lf 9740205143286557491204)) (node (lf 26941055131685) (lf 10469408796) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 981896874993221690) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974965) (lf 666609712007053320) (lf 974965) (lf 974965))) (node (node (lf 14027202705) (lf 94561892663307) (lf 14027202705) (lf 14027202705)) (node (lf 65424633159703) (lf 475188) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698569875) (lf 125351439925334) (lf 14698569875) (lf 14698569875)) (node (lf 8523800639) (lf 107764488110088) (lf 8523800639) (lf 8523800639))) (node (node (lf 8043492070650799079562) (lf 109958276907019) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028256) (lf 16643981398) (lf 175926223028256) (lf 175926223028256)) (node (lf 6107619407) (lf 1130493675819008012) (lf 6107619407) (lf 6107619407)) (node (lf 3178789) (lf 7010438369321756573716) (lf 3178789) (lf 3178789))) (node (node (lf 123708011454621) (lf 1026906483658555416) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 1008918473160097844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 1130514567882424352) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178833) (lf 936849887629803542) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 7305793441184017317910) (lf 155653)) (node (lf 1008911880453079184) (lf 475160) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 927851487757353094) (lf 125351037157428) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 843849) (lf 1130496975964553252) (lf 843849) (lf 843849))) (node (node (lf 352267) (lf 119856096296984) (lf 7674737338654227218470) (lf 352267)) (node (lf 11068532859376786292772) (lf 10469687324) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323595) (lf 123151745466426) (lf 130306155323595) (lf 130306155323595)) (node (lf 974899) (lf 792710503452475400) (lf 974899) (lf 974899))) (node (node (lf 5570207763) (lf 1026915282369413164) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 15033172020) (lf 101717107957911) (lf 101717107957911)) (node (lf 14497235140) (lf 8486511200076538052698) (lf 14497235140) (lf 14497235140)) (node (lf 17248821441) (lf 130854232637448) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888236565) (lf 981896878281670732) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 14630600794) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913288357932333383710) (lf 138001058463756) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 3227943) (lf 6051225691885624573972) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597573) (lf 3457387) (lf 7453250302382673575962) (lf 1597573)) (node (lf 15235113123) (lf 125351036878872) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 100061329965110) (lf 48933703852101) (lf 48933703852101)) (node (lf 893035) (lf 1130514568285077542) (lf 893035) (lf 893035))) (node (node (lf 112711552835717) (lf 900805696709787676) (lf 936853188446388286) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 7527091322972686172188) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465223) (lf 9150503900445091135552) (lf 5436465223) (lf 5436465223)) (node (lf 958565) (lf 738672804676943880) (lf 958565) (lf 958565))) (node (node (lf 29139004497941) (lf 9060728884) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 136351656640566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 1035953267077333092) (lf 66526963769431) (lf 66526963769431)) (node (lf 3383707) (lf 5903624713299868942348) (lf 3383707) (lf 3383707))) (node (node (lf 88521223348365) (lf 125353654517846) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 1032298) (lf 1597507) (lf 1597507)) (node (lf 140752589553824) (lf 1130507970007253012) (lf 140752589553824) (lf 140752589553824)) (node (lf 3375413) (lf 828753600833699860) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 882806692772347936) (lf 4630585349)) (node (lf 1368103) (lf 109956934729752) (lf 1368103) (lf 1368103)) (node (lf 114362699792580) (lf 8486421108292781178934) (lf 114362699792580) (lf 114362699792580)) (node (lf 8523735147) (lf 1130514568956166192) (lf 8523735147) (lf 8523735147))) (node (node (lf 81605370723245044590002182) (lf 12214255627) (lf 7674737351848366751806) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1116978477548617756) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1117002666804428872) (lf 1712209) (lf 1712209)) (node (lf 1693419988264583256) (lf 936833390257324040) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 100066162565254) (lf 119852807700491) (lf 100066162565254) (lf 100066162565254)) (node (lf 12953559213) (lf 125357211287616) (lf 12953559213) (lf 12953559213)) (node (lf 136354476007624) (lf 138002266234954) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260687) (lf 7969669056758351577100) (lf 3260687) (lf 3260687))) (node (node (lf 253979) (lf 119856096428122) (lf 253979) (lf 253979)) (node (lf 1613893) (lf 864785693569187884) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 1130512368188047382) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211583) (lf 7305604289999667413014) (lf 3211583) (lf 3211583)))) (node (node (node (lf 319495) (lf 85771235328024) (lf 7969759141945038684196) (lf 319495)) (node (lf 58827831894059) (lf 8456421400) (lf 58827831894059) (lf 58827831894059)) (node (lf 981897982156300426) (lf 1035927978309894198) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040902862) (lf 1130517868833275972) (lf 16040902862) (lf 16040902862))) (node (node (lf 2214731785) (lf 15033524320) (lf 2214731785) (lf 2214731785)) (node (lf 1387172460461703204) (lf 109962706092076) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 941365585509941392) (lf 1117004865827848268) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 893021) (lf 101166210138120) (lf 893021) (lf 893021))) (node (node (lf 50031738724379) (lf 1116998270033264704) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251522628260181950494) (lf 123158993305676) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6241869901) (lf 138001997414408) (lf 6241869901) (lf 6241869901)) (node (lf 3293467) (lf 7305703363693911605260) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293661) (lf 125353386295396) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758931077) (lf 1116987273641803820) (lf 13758931077) (lf 13758931077)) (node (lf 131407143526567) (lf 1130517866014703642) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227975) (lf 7969741119849947774998) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548871) (lf 3490139) (lf 7969885235038023893014) (lf 548871)) (node (lf 2885984291) (lf 14630469656) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 1026940568519524404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030211084363) (lf 1130511269615927332) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1400971) (lf 125353654517784) (lf 7969786166841337839658) (lf 1400971)) (node (lf 103915728511147) (lf 126454307012636) (lf 103915728511147) (lf 103915728511147)) (node (lf 130305886871693) (lf 1008926169741606970) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056439) (lf 720657306387382280) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 100064886702132) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 16643981364) (lf 135802102669479) (lf 135802102669479)) (node (lf 14497120404) (lf 1026940568922259546) (lf 14497120404) (lf 14497120404)) (node (lf 3195139) (lf 891820483057057800) (lf 3195139) (lf 3195139))) (node (node (lf 51129237069837) (lf 1026932874555457612) (lf 51129237069837) (lf 51129237069837)) (node (lf 141300197744801) (lf 126458870415456) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510321697) (lf 1130514566540247052) (lf 6510321697) (lf 6510321697)) (node (lf 3195179) (lf 7969687075554907602964) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597575) (lf 3309935) (lf 891813891624452122) (lf 1597575)) (node (lf 55528894341157) (lf 100064014286872) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 1116992771199549494) (lf 48933166948361) (lf 48933166948361)) (node (lf 893029) (lf 138001058709546) (lf 893029) (lf 893029))) (node (node (lf 7527046280383705464964) (lf 981870486713761803) (lf 909834889216999492) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 900805692213379100) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 647243) (lf 1008911876761583680) (lf 647243) (lf 647243)) (node (lf 8121147479) (lf 855766396733407240) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 864791188308672523) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261814) (lf 704570) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882073) (lf 126452293779558) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260681) (lf 6493920523659648335884) (lf 3260681) (lf 3260681))) (node (node (lf 720662262378037388) (lf 136348502523990) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6644359235) (lf 1116987273641361452) (lf 6644359235) (lf 6644359235)) (node (lf 7181492323) (lf 1130517865612050452) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 7010555462912068419604) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 1071957877122252832) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 109959619084312) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 1116992771199778870) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 138001998348358) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695889) (lf 12886007872) (lf 7674737355146901635140) (lf 1695889)) (node (lf 106114751766673) (lf 1008892085552283676) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448841) (lf 1035937872572366920) (lf 5436448841) (lf 5436448841)) (node (lf 140754200477912) (lf 855771894291628040) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 48929945346069) (lf 7114014731) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 12885934144) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 137998641561608) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227925) (lf 7969687071156861091852) (lf 3227925) (lf 3227925))) (node (node (lf 10805829787) (lf 119855223881739) (lf 10805829787) (lf 10805829787)) (node (lf 11953940559313576148996) (lf 8265042159511796252716) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1062975421309026468) (lf 1130522263792844822) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3350935) (lf 6493974572352735019030) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 94567060045848) (lf 7674728330355460833316) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 1026943867054456856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 1035933474257109050) (lf 44535388921925) (lf 44535388921925)) (node (lf 909393) (lf 1130534361642156102) (lf 909393) (lf 909393))) (node (node (lf 5436088337) (lf 15435874315) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 123156845821996) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 1035947767908483158) (lf 1728595) (lf 1728595)) (node (lf 2056381) (lf 891806189405683720) (lf 2056381) (lf 2056381))) (node (node (lf 85232590831888008332066826) (lf 109960491614280) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12886466718) (lf 136353133035596) (lf 12886466718) (lf 12886466718)) (node (lf 6241755165) (lf 138004682096648) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 7969885229540465754124) (lf 3473693) (lf 3473693))) (node (node (lf 87046201075363972919820304) (lf 126452293746699) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 136347495383092) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1130494776672829472) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162443) (lf 7010555464011580047382) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 6051252716781923729434) (lf 286739)) (node (lf 11208532131) (lf 16643981336) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 123153758814260) (lf 4899528773) (lf 4899528773)) (node (lf 61030076801067) (lf 972867687720615972) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 80999653353768227677749252) (lf 8455913483) (lf 882806693846089776) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 9150359765465805717532) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886822541) (lf 123153758814266) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056419) (lf 855765297221763080) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 9060401204) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 109963377180726) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839151175) (lf 119855224012890) (lf 5839151175) (lf 5839151175)) (node (lf 3293443) (lf 909835981346619400) (lf 3293443) (lf 3293443))) (node (node (lf 10478164982626875817996) (lf 112159246762060) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115288670369) (lf 126459138850916) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944727638820388896) (lf 1130485979774369812) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440941) (lf 828750302298767380) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335443) (lf 3391859) (lf 7453376403172240179226) (lf 1335443)) (node (lf 125905692565667) (lf 119852807700504) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416009) (lf 8043645207327418089526) (lf 5436416009) (lf 5436416009)) (node (lf 7315693613) (lf 1130514568553513002) (lf 7315693613) (lf 7315693613))) (node (node (lf 385041) (lf 1035913685531148316) (lf 936857586492899398) (lf 385041)) (node (lf 4228259887) (lf 9150449837458353291292) (lf 4228259887) (lf 4228259887)) (node (lf 909391) (lf 105561572851776) (lf 909391) (lf 909391)) (node (lf 8523800631) (lf 936831191234035720) (lf 8523800631) (lf 8523800631))) (node (node (lf 84022336846697872777953286) (lf 100064618856502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576115755) (lf 15435874362) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426767385) (lf 137998776573974) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 7305577262904345001996) (lf 3195149) (lf 3195149))) (node (node (lf 846764701413179532) (lf 1008926169741606923) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13624713411) (lf 819749698637578284) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 1130491477466808342) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 909828289731313684) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 7305793446681575456800) (lf 13221601413)) (node (lf 100066766635142) (lf 1026932871938015256) (lf 100066766635142) (lf 100066766635142)) (node (lf 99739700883462732043010058) (lf 981884782781349942) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324271) (lf 138004682702958) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1695879) (lf 13422911560) (lf 7969903275824812474438) (lf 1695879)) (node (lf 105564995944592) (lf 1035913683316555804) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912858317001) (lf 1117004865827684428) (lf 114912858317001) (lf 114912858317001)) (node (lf 140754200232120) (lf 936836688792256520) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 18143619751945) (lf 9060728890) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823350956087) (lf 123158724870216) (lf 69823350956087) (lf 69823350956087)) (node (lf 50033349713947) (lf 137999446966280) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 7305649320498383061004) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 1026943869671735392) (lf 12819095707) (lf 12819095707)) (node (lf 13758931139) (lf 9150503889449974857772) (lf 13758931139) (lf 13758931139)) (node (lf 7449927719) (lf 1130494776270176282) (lf 7449927719) (lf 7449927719)) (node (lf 3522881) (lf 7674566193072293806102) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9739988966106397196292) (lf 105562176487448) (lf 882806693175001126) (lf 9739988966106397196292)) (node (lf 94569476931722) (lf 125351439925272) (lf 94569476931722) (lf 94569476931722)) (node (lf 42336231399437) (lf 981894675969933370) (lf 42336231399437) (lf 42336231399437)) (node (lf 892977) (lf 1130522267685158992) (lf 892977) (lf 892977))) (node (node (lf 14026940557) (lf 1032203) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 136350985551916) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728707) (lf 1026943867054456918) (lf 1728707) (lf 1728707)) (node (lf 140754267504828) (lf 891809487940616200) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 120407194837147) (lf 1026930675263766600) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356162593) (lf 15301640278) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510305311) (lf 1130485979237498892) (lf 6510305311) (lf 6510305311)) (node (lf 3211553) (lf 6272568606372032331796) (lf 3211553) (lf 3211553))) (node (node (lf 123708011454623) (lf 136347898544139) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630687899719) (lf 981894675969933364) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071983720075411622) (lf 1130507970812559392) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342667) (lf 882806692101259286) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 828753601236353050) (lf 1106053)) (node (lf 11476983971) (lf 1116987273641295896) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 136347495776308) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609002) (lf 138001058676774) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 95118293082253) (lf 819740903416971292) (lf 7305766433879904206896) (lf 95118293082253)) (node (lf 103915728511117) (lf 1008892084880834588) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062962225558880396) (lf 136347495776314) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859763) (lf 972858889278226440) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 123154631229492) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 123157516910646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986667543) (lf 1026943868799320160) (lf 7986667543) (lf 7986667543)) (node (lf 3416479) (lf 972888576092618760) (lf 3416479) (lf 3416479))) (node (node (lf 103914654638235) (lf 123154362794070) (lf 103914654638235) (lf 103914654638235)) (node (lf 9445602264933595545760) (lf 15435907174) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345375905) (lf 1130494775867523092) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211569) (lf 7969714097152671875092) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3424633) (lf 7969732118148251156512) (lf 1089541)) (node (lf 1026915284114751620) (lf 1026926274868150296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013063) (lf 864791192469504054) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906480301) (lf 138001058758704) (lf 15906480301) (lf 15906480301))) (node (node (lf 253959) (lf 11543863340) (lf 972888582535184458) (lf 253959)) (node (lf 7449468971) (lf 900805695837372444) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 918844282260521032) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 101165404733448) (lf 16712130791) (lf 16712130791))) (node (node (lf 100615985488019) (lf 112159514787898) (lf 100615985488019) (lf 100615985488019)) (node (lf 11585104751532957909034) (lf 109964048269376) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101272265) (lf 138000118751274) (lf 15101272265) (lf 15101272265)) (node (lf 3326221) (lf 8781316788803793485836) (lf 3326221) (lf 3326221))) (node (node (lf 4228128799) (lf 1026940571136852058) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 1116987273641410604) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 1130500273559961622) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 7969849205141493235732) (lf 3473723) (lf 3473723)))) (node (node (node (lf 882795696851353733) (lf 3473791) (lf 7969885240535582031904) (lf 882795696851353733)) (node (lf 1035927981061849222) (lf 123151745466392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 1008906380545622070) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040902862) (lf 1130517868430622782) (lf 16040902862) (lf 16040902862))) (node (node (lf 1140957193) (lf 1138774) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 1116978477951549468) (lf 3959873587) (lf 3959873587)) (node (lf 114912724066449) (lf 1008918475173527628) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007707) (lf 882795691481792520) (lf 1007707) (lf 1007707))) (node (node (lf 10330573015638421454868) (lf 105558888153099) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 69823216705583) (lf 136352864600136) (lf 69823216705583) (lf 69823216705583)) (node (lf 137453652033690) (lf 138000520839176) (lf 137453652033690) (lf 137453652033690)) (node (lf 3162395) (lf 7453250294686092181516) (lf 3162395) (lf 3162395))) (node (node (lf 35736342749209) (lf 123153758814219) (lf 35736342749209) (lf 35736342749209)) (node (lf 125907840344261) (lf 981879283881033772) (lf 125907840344261) (lf 125907840344261)) (node (lf 65428391780423) (lf 1130507970409906202) (lf 65428391780423) (lf 65428391780423)) (node (lf 3227973) (lf 7231862349700968775702) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740205143287027277830) (lf 112159514787864) (lf 972878685722574886) (lf 9740205143287027277830)) (node (lf 26941055131661) (lf 10469457948) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344237589254090412032012) (lf 1008918473160097850) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 958563) (lf 675616911396012040) (lf 958563) (lf 958563))) (node (node (lf 936845490254913676) (lf 900814492802809900) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11437512784544503578662) (lf 13422362676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564352197) (lf 125352782102614) (lf 14564352197) (lf 14564352197)) (node (lf 8523735103) (lf 108863999754248) (lf 8523735103) (lf 8523735103))) (node (node (lf 981871590655615114) (lf 109960223506504) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 175926222913568) (lf 1032278) (lf 175926222913568) (lf 175926222913568)) (node (lf 8523571287) (lf 1130494775330652172) (lf 8523571287) (lf 8523571287)) (node (lf 3195173) (lf 7305586274501646270484) (lf 3195173) (lf 3195173))) (node (node (lf 864779649745649808) (lf 85769020735512) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217821735768226848774) (lf 1026932871938015284) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 843877) (lf 1130517866417356832) (lf 843877) (lf 843877)) (node (lf 3211601) (lf 972878684648833046) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 7674728322658879438870) (lf 286725)) (node (lf 1008911880453062800) (lf 12885426200) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8486430125394151096454) (lf 136347495612468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 991333) (lf 1130500274499485732) (lf 991333) (lf 991333))) (node (node (lf 614411) (lf 123154362794008) (lf 7969885243834116915238) (lf 614411)) (node (lf 11068532859376786292748) (lf 119857237147676) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724082829) (lf 7114244154) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007667) (lf 101164465094664) (lf 1007667) (lf 1007667))) (node (node (lf 1812127763) (lf 94567328989228) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 15301640244) (lf 105015777091751) (lf 105015777091751)) (node (lf 14497235092) (lf 1008926170412744794) (lf 14497235092) (lf 14497235092)) (node (lf 141303889002688) (lf 891817184522125320) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 18143888236557) (lf 1008918476045942860) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 136354072559706) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913288354633530064926) (lf 1130507969470382092) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3260711) (lf 6125012668180596998164) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138823) (lf 3506539) (lf 7674611231267590848538) (lf 1138823)) (node (lf 8338730055520019054755) (lf 100059450884120) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 981884780365168694) (lf 5436416069) (lf 5436416069)) (node (lf 7315742821) (lf 1130517866820010022) (lf 7315742821) (lf 7315742821))) (node (node (lf 112711552966797) (lf 918820095219302428) (lf 972881985465417790) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 8264961085922410414108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 663631) (lf 981890278997311552) (lf 663631) (lf 663631)) (node (lf 958517) (lf 747680004065902600) (lf 958517) (lf 958517))) (node (node (lf 10182728842672787832836) (lf 8456142859) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 12214845494) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348761) (lf 1117018059967381604) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 6051198665889813790732) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638229) (lf 126450683002891) (lf 103914654638229) (lf 103914654638229)) (node (lf 4765294659) (lf 16644030584) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214162190496) (lf 1130511268542185492) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3391797) (lf 6494019607249497178132) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 909828290536620064) (lf 1409392645)) (node (lf 56628540203047) (lf 981894675969933336) (lf 56628540203047) (lf 56628540203047)) (node (lf 118760746303684) (lf 918834387998048310) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449960527) (lf 1130517867491098672) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187979) (lf 12214951990) (lf 7969885257028256448574) (lf 1187979)) (node (lf 4362477615) (lf 8412697168098940895260) (lf 4362477615) (lf 4362477615)) (node (lf 5436465225) (lf 981894678385999944) (lf 5436465225) (lf 5436465225)) (node (lf 141303956299961) (lf 738678302235164680) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 819742003734659206) (lf 119856096297018) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559197) (lf 126456722931776) (lf 12953559197) (lf 12953559197)) (node (lf 1794139) (lf 138002668888144) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 6051225687487578062860) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 1117012562409111563) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 864785694911365164) (lf 55530505183301) (lf 55530505183301)) (node (lf 129757741859012) (lf 1130514567211335702) (lf 129757741859012) (lf 129757741859012)) (node (lf 3244351) (lf 7453178242589612261398) (lf 3244351) (lf 3244351)))) (node (node (node (lf 581639) (lf 1105944) (lf 828759099465662500) (lf 581639)) (node (lf 90067113590792198824411146) (lf 1008926169741606936) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981896882577490058) (lf 1116992771602710582) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16040902862) (lf 1130534361507938372) (lf 16040902862) (lf 16040902862))) (node (node (lf 3288473609) (lf 15301927012) (lf 3288473609) (lf 3288473609)) (node (lf 1387172460461703188) (lf 112161729380396) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008921229322190992) (lf 1117004866230616140) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1711434936395595868) (lf 882796790993436680) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 50031738740763) (lf 105561572507659) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372703) (lf 125358016593996) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241869853) (lf 138002265882632) (lf 6241869853) (lf 6241869853)) (node (lf 3326235) (lf 7453277316283856453644) (lf 3326235) (lf 3326235))) (node (node (lf 53330676293657) (lf 125352782102539) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840311429) (lf 94566456573996) (lf 125907840311429) (lf 125907840311429)) (node (lf 127008828350631) (lf 1130522264061280282) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260743) (lf 6494019608349008805910) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3162463) (lf 7969903249436533407766) (lf 155659)) (node (lf 2886000675) (lf 15033171992) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 119855223881780) (lf 1646665) (lf 1646665)) (node (lf 61030211084331) (lf 1130512369127571492) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1663115) (lf 126452897726488) (lf 8781505956480817807402) (lf 1663115)) (node (lf 97318390292621) (lf 136349911810076) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 1035947767908483130) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 747678904554258440) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 3892740107) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 1032244) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401671) (lf 1026940570264436826) (lf 5973401671) (lf 5973401671)) (node (lf 3219847) (lf 909834881834975240) (lf 3219847) (lf 3219847))) (node (node (lf 18143888187405) (lf 112157300195339) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171377) (lf 15033253984) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510288977) (lf 936825696159399948) (lf 6510288977) (lf 6510288977)) (node (lf 3260715) (lf 6051252713483388846100) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204363) (lf 3457393) (lf 936849887898239002) (lf 1204363)) (node (lf 55528894275589) (lf 105557411708952) (lf 55528894275589) (lf 55528894275589)) (node (lf 4899512329) (lf 100064014319670) (lf 4899512329) (lf 4899512329)) (node (lf 893005) (lf 1130507971483648042) (lf 893005) (lf 893005))) (node (node (lf 7527046286980976582794) (lf 981870490002604060) (lf 936856486981271620) (lf 7527046286980976582794)) (node (lf 8707709976289488437388) (lf 1116978477548388380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731147) (lf 9150593972437638709312) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 882787994900283400) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 900819990092513334) (lf 1237015) (lf 1237015)) (node (lf 16644513974) (lf 14630469690) (lf 16644513974) (lf 16644513974)) (node (lf 66526963769417) (lf 1117019159881777254) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 828743704692031500) (lf 3293449) (lf 3293449))) (node (node (lf 846764701413228692) (lf 136348770959446) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5570650179) (lf 819749694074175532) (lf 5570650179) (lf 5570650179)) (node (lf 7181459523) (lf 1130534358286712852) (lf 7181459523) (lf 7181459523)) (node (lf 3522869) (lf 7969786154746709934100) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 7305766425083811184672) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 112155958018072) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829174317131) (lf 100064014549046) (lf 58829174317131) (lf 58829174317131)) (node (lf 8523735119) (lf 138002266783818) (lf 8523735119) (lf 8523735119))) (node (node (lf 1302667) (lf 12885426187) (lf 7969885260326791331908) (lf 1302667)) (node (lf 105564995944592) (lf 9150593952646429409308) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510223437) (lf 1035937873914544200) (lf 6510223437) (lf 6510223437)) (node (lf 140754200477880) (lf 882793492458504200) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 18143619768329) (lf 9329000506) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244535) (lf 112163608428616) (lf 35738356244535) (lf 35738356244535)) (node (lf 6107586635) (lf 82471626653704) (lf 6107586635) (lf 6107586635)) (node (lf 3162391) (lf 6051252709085342334988) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 119856096591962) (lf 10805829783) (lf 10805829783)) (node (lf 11953940561512800755716) (lf 900814490588217388) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 129757741613220) (lf 1130534358420930582) (lf 129757741613220) (lf 129757741613220)) (node (lf 3375425) (lf 828750302432985110) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13745036271621) (lf 9328558104) (lf 828755801064947750) (lf 13745036271621)) (node (lf 94569476931722) (lf 123152416636952) (lf 94569476931722) (lf 94569476931722)) (node (lf 51132727140427) (lf 1116998268757737530) (lf 51132727140427) (lf 51132727140427)) (node (lf 909361) (lf 1130517869235929162) (lf 909361) (lf 909361))) (node (node (lf 5436219409) (lf 1138794) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680295) (lf 125355869110316) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107619411) (lf 119853881704534) (lf 6107619411) (lf 6107619411)) (node (lf 2105581) (lf 972870983906312200) (lf 2105581) (lf 2105581))) (node (node (lf 85232590957989897477251082) (lf 981894675969933323) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935550622) (lf 13691240524) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510305367) (lf 666609718516678668) (lf 6510305367) (lf 6510305367)) (node (lf 3490077) (lf 8781559983183671934988) (lf 3490077) (lf 3490077))) (node (node (lf 87046201075363972919787536) (lf 136347495776267) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 47833655337027) (lf 900825483422728244) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805189808295) (lf 1130496975696117792) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195211) (lf 7305703369191469744150) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548883) (lf 3342687) (lf 7305631313796454940698) (lf 548883)) (node (lf 11476967587) (lf 1032216) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 125351439925300) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 1130534359360454692) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 9329164312) (lf 936849889374634032) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 864776894657495068) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027697860) (lf 125352782102586) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056403) (lf 891794094777597960) (lf 2056403) (lf 2056403))) (node (node (lf 12013723795) (lf 5771788299) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 112162400469046) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839151127) (lf 1117012562812010586) (lf 5839151127) (lf 5839151127)) (node (lf 3318163) (lf 936857579513495560) (lf 3318163) (lf 3318163))) (node (node (lf 10478164980977407000588) (lf 112158642372619) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197695665) (lf 15301689444) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345441489) (lf 1130488178797658132) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457325) (lf 7010483405318030360596) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3252619) (lf 7674737332057157451802) (lf 1597587)) (node (lf 125905692565637) (lf 123151745237016) (lf 125905692565637) (lf 125905692565637)) (node (lf 5973286921) (lf 8265006136212335362102) (lf 5973286921) (lf 5973286921)) (node (lf 7315497005) (lf 1130517867088445482) (lf 7315497005) (lf 7315497005))) (node (node (lf 647185) (lf 85769020735499) (lf 972886383511928902) (lf 647185)) (node (lf 7449485359) (lf 7527172387765978988572) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 1116998269160849472) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 972859988789870600) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517438318590189256710) (lf 100064014286859) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576115739) (lf 868410) (lf 34638576115739) (lf 34638576115739)) (node (lf 12691792317210438467608) (lf 137999045009434) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3244301) (lf 7453151215494289850380) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 1008926172627337306) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 864785690750566444) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 1130493676490096662) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 936849887495585812) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 7674728328156437577760) (lf 11074183301)) (node (lf 126455045701766) (lf 1035940071326973976) (lf 126455045701766) (lf 126455045701766)) (node (lf 99740291179273090748661770) (lf 8412724203990356328502) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291535) (lf 1130511271360757822) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695903) (lf 13690830859) (lf 7969930297422576746566) (lf 1695903)) (node (lf 12886352016) (lf 1035913684658733084) (lf 12886352016) (lf 12886352016)) (node (lf 123709085573325) (lf 981896877409255500) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056315) (lf 972865486348091400) (lf 2056315) (lf 2056315))) (node (node (lf 48930482233365) (lf 8456192011) (lf 48930482233365) (lf 48930482233365)) (node (lf 69823350956079) (lf 125357748158536) (lf 69823350956079) (lf 69823350956079)) (node (lf 104576584816600607743361050) (lf 137999715434504) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293463) (lf 7969732107153134878732) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 123152416636939) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311491) (lf 981879282807259180) (lf 125907840311491) (lf 125907840311491)) (node (lf 6912794663) (lf 1130496975293464602) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 7969714098252183502870) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760533807327459983364) (lf 109960223064088) (lf 891813892429758502) (lf 79791760533807327459983364)) (node (lf 11476942986) (lf 136347898544152) (lf 11476942986) (lf 11476942986)) (node (lf 44535388872717) (lf 1008916274136809530) (lf 44535388872717) (lf 44535388872717)) (node (lf 663601) (lf 1130534362313244752) (lf 663601) (lf 663601))) (node (node (lf 11879587985) (lf 1138814) (lf 11879587985) (lf 11879587985)) (node (lf 65425170161703) (lf 11543756844) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728659) (lf 1035951066443415638) (lf 1728659) (lf 1728659)) (node (lf 8523800687) (lf 972874282441244680) (lf 8523800687) (lf 8523800687))) (node (node (lf 120407060603027) (lf 1026930675532202056) (lf 120407060603027) (lf 120407060603027)) (node (lf 1441187619047604256) (lf 15435874390) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510272591) (lf 1130488178260787212) (lf 6510272591) (lf 6510272591)) (node (lf 3244321) (lf 6493929535256949604372) (lf 3244321) (lf 3244321))) (node (node (lf 106113677893777) (lf 10469212184) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687883331) (lf 1008916274136809524) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108012517094375590) (lf 1130511269347491872) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457357) (lf 891813891356016662) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 7305658335394219212826) (lf 1138821)) (node (lf 12013854883) (lf 109955995041816) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 136347898544180) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133265261412394) (lf 1130507971215212582) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112711552868493) (lf 85765799510027) (lf 7674737344151785357360) (lf 112711552868493)) (node (lf 130304007577741) (lf 1026906483658752028) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027648652) (lf 8456585274) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1728691) (lf 1071938082556772360) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 126450682724363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 125356540198966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511405016791359471638) (lf 1035951068054077536) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3449251) (lf 972891874627551240) (lf 3449251) (lf 3449251))) (node (node (lf 86322065875085) (lf 123151745466379) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595480224) (lf 136354877866086) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140752589619408) (lf 1130496974890811412) (lf 140752589619408) (lf 140752589619408)) (node (lf 3244337) (lf 6272631656766815633428) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3449251) (lf 828753601639006240) (lf 872488965)) (node (lf 125355399856260) (lf 105560230330392) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311039013061) (lf 900819989488533558) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307430383788) (lf 1130507971886301232) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 385055) (lf 425995) (lf 972891881070067792) (lf 385055)) (node (lf 4228243495) (lf 8412634117704157593628) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 9150503904843137646664) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 882790193923571720) (lf 16712130743) (lf 16712130743))) (node (node (lf 819742003734659206) (lf 9060401210) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104751532957909018) (lf 12885606464) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711950553) (lf 138000521404464) (lf 16711950553) (lf 16711950553)) (node (lf 3162383) (lf 6051207673089068548108) (lf 3162383) (lf 3162383))) (node (node (lf 270367) (lf 1035947767908483083) (lf 270367) (lf 270367)) (node (lf 15235342531) (lf 94566456180780) (lf 15235342531) (lf 15235342531)) (node (lf 6778560549) (lf 138001058545686) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 7674737328758622568468) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3539327) (lf 7969930276531855818784) (lf 1105927)) (node (lf 1400875) (lf 125351037157400) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 1026920777712959542) (lf 120410282221763) (lf 120410282221763)) (node (lf 1958118) (lf 1130522266477199422) (lf 1958118) (lf 1958118))) (node (node (lf 2214731789) (lf 14630871130) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 11543150636) (lf 12282388643) (lf 12282388643)) (node (lf 123709085524113) (lf 1026932872340865100) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007675) (lf 891802890870751240) (lf 1007675) (lf 1007675))) (node (node (lf 1269787) (lf 981890277923356683) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 13422805064) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 137453651968154) (lf 16845832200) (lf 137453651968154) (lf 137453651968154)) (node (lf 3195163) (lf 7969759128750899150860) (lf 3195163) (lf 3195163))) (node (node (lf 35736342732825) (lf 123154631475296) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369576645) (lf 8412724198492798189612) (lf 15369576645) (lf 15369576645)) (node (lf 61029808136231) (lf 1130511268944838682) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342661) (lf 7969732112650693017622) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1138699) (lf 9060401176) (lf 1071957877524906022) (lf 1138699)) (node (lf 59926672416811) (lf 105563585773596) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114947084) (lf 1117004865827602490) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958547) (lf 693631310173929480) (lf 958547) (lf 958547))) (node (node (lf 1204243) (lf 94563771711499) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 13690830900) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564352149) (lf 126452293746774) (lf 14564352149) (lf 14564352149)) (node (lf 14093884496544902529086) (lf 111063023042568) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 981870491076804746) (lf 112159246434380) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691421881) (lf 123159932829786) (lf 106115691421881) (lf 106115691421881)) (node (lf 8523538511) (lf 1130496974353940492) (lf 8523538511) (lf 8523538511)) (node (lf 3227941) (lf 7674521155976508391444) (lf 3227941) (lf 3227941))) (node (node (lf 1008894837821505680) (lf 11543085080) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217821735768159698950) (lf 1117004865827602484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121016421) (lf 1130522264463933472) (lf 8121016421) (lf 8121016421)) (node (lf 3244369) (lf 1071957876451164182) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548869) (lf 3342681) (lf 7969876227838769135638) (lf 548869)) (node (lf 1335331) (lf 13422362648) (lf 1335331) (lf 1335331)) (node (lf 1035937878814244998) (lf 8456421428) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 827465) (lf 138001058660388) (lf 827465) (lf 827465))) (node (node (lf 1155211) (lf 123154631229464) (lf 7969930279830390702118) (lf 1155211)) (node (lf 11068532857727317475340) (lf 123155772080156) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886871749) (lf 136347495612474) (lf 130305886871749) (lf 130305886871749)) (node (lf 811059) (lf 891789696731021320) (lf 811059) (lf 811059))) (node (node (lf 3422773267) (lf 94566456066059) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091735) (lf 15435874356) (lf 105015777091735) (lf 105015777091735)) (node (lf 118761350267028) (lf 9150593986731289870426) (lf 118761350267028) (lf 118761350267028)) (node (lf 3162371) (lf 936853181466918920) (lf 3162371) (lf 3162371))) (node (node (lf 51129505521691) (lf 1026932871938015239) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115691323553) (lf 14630764634) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 1130511268005314572) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 828747003763834900) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3539307) (lf 7969759136447480545306) (lf 1204359)) (node (lf 1351717) (lf 864791188308672536) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 1035927976698921014) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742797) (lf 1130534359494672422) (lf 7315742797) (lf 7315742797))) (node (node (lf 6346382602072256233604) (lf 85767678558219) (lf 1071961177267748926) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 8412535038512355262492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449747535) (lf 981890280339488832) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 792716001010696200) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 100064618299446) (lf 10537312403) (lf 10537312403)) (node (lf 136902151184567) (lf 12885426234) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882121) (lf 125352782151780) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 6124985642184786214924) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638221) (lf 126453166162006) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033730115) (lf 900814488306352172) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 1130512368053829652) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 828755799856988180) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 936849888300892192) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 1008916274136809496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118761216090310) (lf 1026920777310191670) (lf 118761216090310) (lf 118761216090310)) (node (lf 8523735143) (lf 1130534360165761072) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187975) (lf 475147) (lf 8781541996272953114686) (lf 1187975)) (node (lf 4362477613) (lf 981870489130188828) (lf 4362477613) (lf 4362477613)) (node (lf 6510223439) (lf 1008916274808094792) (lf 6510223439) (lf 6510223439)) (node (lf 136905775325369) (lf 792721498568917000) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143619768341) (lf 125353654517818) (lf 18143619768341) (lf 18143619768341)) (node (lf 12684992669) (lf 12885770304) (lf 12684992669) (lf 12684992669)) (node (lf 6241869899) (lf 138004682154094) (lf 6241869899) (lf 6241869899)) (node (lf 3326223) (lf 6272586616372495335436) (lf 3326223) (lf 3326223))) (node (node (lf 253975) (lf 1117012563684425818) (lf 253975) (lf 253975)) (node (lf 11953832472922519257092) (lf 900814489246040108) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 129757741858980) (lf 1130517865746268182) (lf 129757741858980) (lf 129757741858980)) (node (lf 3277119) (lf 7969687076654419230742) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1237127) (lf 196619) (lf 7305703376888051138596) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 1026940568519524376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982089117834) (lf 900825483422728250) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 909421) (lf 1130514570432561222) (lf 909421) (lf 909421))) (node (node (lf 5435957257) (lf 15301959780) (lf 5435957257) (lf 5435957257)) (node (lf 11363716796102272647188) (lf 11543429164) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1008921229322158224) (lf 1008926169741606998) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105595) (lf 891803990382395400) (lf 2105595) (lf 2105595))) (node (node (lf 50031738707987) (lf 918844284475113544) (lf 50031738707987) (lf 50031738707987)) (node (lf 105565935550622) (lf 126457528238156) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510321741) (lf 138002668584968) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 7969786150348663422988) (lf 3375389) (lf 3375389))) (node (node (lf 87045020344130017658339344) (lf 126450951569419) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369543813) (lf 1116987274044571692) (lf 15369543813) (lf 15369543813)) (node (lf 135805726941383) (lf 1130534358689366042) (lf 135805726941383) (lf 135805726941383)) (node (lf 3293511) (lf 7969759134248457289750) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286731) (lf 3211615) (lf 7969930271034297679894) (lf 286731)) (node (lf 3422904355) (lf 15301640216) (lf 3422904355) (lf 3422904355)) (node (lf 44535120453701) (lf 1026943867054456884) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930564976683) (lf 1130514568150859812) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1155085) (lf 136348502523928) (lf 7969885246033140170794) (lf 1155085)) (node (lf 130304007577771) (lf 10470015004) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 119853881704506) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 792714901499052040) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 105557411659787) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 12214288438) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401623) (lf 1035947768177016922) (lf 5973401623) (lf 5973401623)) (node (lf 3252619) (lf 936856480001851400) (lf 3252619) (lf 3252619))) (node (node (lf 10477894764999764770828) (lf 112159515033676) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115557171361) (lf 136354475212896) (lf 106115557171361) (lf 106115557171361)) (node (lf 6510288929) (lf 1130517865075179532) (lf 6510288929) (lf 6510288929)) (node (lf 3309867) (lf 6272613642368306118676) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3482023) (lf 7305793443383040573466) (lf 1335435)) (node (lf 10773132750418740527108) (lf 109955995090968) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5973352521) (lf 7379562420672666271798) (lf 5973352521) (lf 5973352521)) (node (lf 892973) (lf 1130511270018580522) (lf 892973) (lf 892973))) (node (node (lf 7527046286980775231620) (lf 1008892087766876188) (lf 972885284000301124) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 8412580074508629049372) (lf 3288719403) (lf 3288719403)) (node (lf 647239) (lf 8486529200181396406336) (lf 647239) (lf 647239)) (node (lf 8523800679) (lf 891795194289242120) (lf 8523800679) (lf 8523800679))) (node (node (lf 47830836387863) (lf 981884783653765174) (lf 47830836387863) (lf 47830836387863)) (node (lf 136352328261814) (lf 15033172026) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287234073) (lf 136347898544234) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326217) (lf 7010429357724455305228) (lf 3326217) (lf 3326217))) (node (node (lf 846764701413228684) (lf 9060728918) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 6644392003) (lf 7084369473998944649260) (lf 6644392003) (lf 6644392003)) (node (lf 7181459491) (lf 1130488178931875862) (lf 7181459491) (lf 7181459491)) (node (lf 3359031) (lf 855785094202769428) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 7969849211738563002400) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 981896874993221656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 8265123229802647207990) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 138002669437008) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695883) (lf 12886040640) (lf 7674755369545411149892) (lf 1695883)) (node (lf 12886352044) (lf 1026906484061798428) (lf 12886352044) (lf 12886352044)) (node (lf 6510223433) (lf 109959619362888) (lf 6510223433) (lf 6510223433)) (node (lf 1153058410315055288) (lf 891800691847462920) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 48930482233367) (lf 136348502523962) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823350956091) (lf 13422477384) (lf 69823350956091) (lf 69823350956091)) (node (lf 6107586587) (lf 137998775795720) (lf 6107586587) (lf 6107586587)) (node (lf 3211543) (lf 7305631306099873546252) (lf 3211543) (lf 3211543))) (node (node (lf 12819112095) (lf 1026943867054456839) (lf 12819112095) (lf 12819112095)) (node (lf 112713432342723) (lf 900814491930394668) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 1130491477735243802) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 7010483406417541988374) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133852209157) (lf 100064618266648) (lf 828759099599880230) (lf 40133852209157)) (node (lf 94569476931722) (lf 1117015860944044056) (lf 94569476931722) (lf 94569476931722)) (node (lf 59928820162635) (lf 105561572507706) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449747505) (lf 1130522267282505802) (lf 7449747505) (lf 7449747505))) (node (node (lf 10805715085) (lf 16644104312) (lf 10805715085) (lf 10805715085)) (node (lf 34638307680279) (lf 126455380754476) (lf 34638307680279) (lf 34638307680279)) (node (lf 5839151171) (lf 1117012562409111638) (lf 5839151171) (lf 5839151171)) (node (lf 2105533) (lf 101166881308680) (lf 2105533) (lf 2105533))) (node (node (lf 85232590957989897410068490) (lf 981894679258415176) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819284126) (lf 14630469718) (lf 12819284126) (lf 12819284126)) (node (lf 6510305359) (lf 666609718919331852) (lf 6510305359) (lf 6510305359)) (node (lf 3522845) (lf 5682272796012252938260) (lf 3522845) (lf 3522845))) (node (node (lf 106113677910173) (lf 8456585227) (lf 106113677910173) (lf 106113677910173)) (node (lf 47834058006599) (lf 918844280247222324) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720846534) (lf 1130500274231050272) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244363) (lf 7969786155846221561878) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 7969714100451206758426) (lf 548899)) (node (lf 12013838499) (lf 94561892663320) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 1117018059967332404) (lf 48933703852103) (lf 48933703852103)) (node (lf 58830516477995) (lf 1130496976098770982) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000834017446539126980612) (lf 10470121500) (lf 972878686393663536) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 900805692213329948) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 126450951569466) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056371) (lf 909808493555515400) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 119852807651339) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 12214517814) (lf 135802505322647) (lf 135802505322647)) (node (lf 7986667591) (lf 1026943867457142880) (lf 7986667591) (lf 7986667591)) (node (lf 3326211) (lf 972886377069330440) (lf 3326211) (lf 3326211))) (node (node (lf 88521223397525) (lf 119855827861590) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197630113) (lf 136354743648356) (lf 141300197630113) (lf 141300197630113)) (node (lf 123709622460577) (lf 1130491477332590612) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522861) (lf 7305631310497920057364) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597603) (lf 3375481) (lf 7231862355198526914592) (lf 1597603)) (node (lf 94569074278532) (lf 136347495383064) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614661) (lf 8486367065097252634678) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676941) (lf 1130522265135022122) (lf 15906676941) (lf 15906676941))) (node (node (lf 253963) (lf 85770362912779) (lf 1071965575314260038) (lf 253963)) (node (lf 3154468903) (lf 8043681221830785957916) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 8043699260418551283784) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 720660604922314760) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279848181766) (lf 105557411708939) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576050203) (lf 16643981370) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900403601495359512) (lf 137999447662624) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3260685) (lf 7674512144379207122956) (lf 3260685) (lf 3260685))) (node (node (lf 2214846491) (lf 1026940568519524359) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 900814488306401324) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 1130494776001740822) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 972878684514615316) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 7453376406470775062560) (lf 13221666949)) (node (lf 1035927981061849222) (lf 1117004865827602456) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385855918090) (lf 8486511180285328752694) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438291503) (lf 1130512370872401982) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 927828394321723526) (lf 13691347020) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 3691421747) (lf 1116978477548781596) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573321) (lf 8412724216084984234060) (lf 123709085573321) (lf 123709085573321)) (node (lf 1040507) (lf 765702099425329160) (lf 1040507) (lf 1040507))) (node (node (lf 48929945329673) (lf 9329164346) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638576148527) (lf 126457259802696) (lf 34638576148527) (lf 34638576148527)) (node (lf 120410684874907) (lf 137999849668616) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 828753600296828940) (lf 3326231) (lf 3326231))) (node (node (lf 855771900802187414) (lf 123154631311456) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15369543875) (lf 1116987273641639980) (lf 15369543875) (lf 15369543875)) (node (lf 61029808365639) (lf 1130500273828397082) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178821) (lf 6272631657866327261206) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205138888510980100) (lf 109955994812427) (lf 909828290939273254) (lf 9740205138888510980100)) (node (lf 1417261) (lf 94568469331996) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 109959619084346) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657385143260282928) (lf 1130534362850115672) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 14027071633) (lf 94561490010123) (lf 14027071633) (lf 14027071633)) (node (lf 65425170161687) (lf 12214255668) (lf 65425170161687) (lf 65425170161687)) (node (lf 14698569923) (lf 1117015860944044118) (lf 14698569923) (lf 14698569923)) (node (lf 69826975227967) (lf 104465953177608) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 711654513434574986) (lf 1035937874518523976) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926223028272) (lf 868438) (lf 175926223028272) (lf 175926223028272)) (node (lf 8523620439) (lf 1130491476795719692) (lf 8523620439) (lf 8523620439)) (node (lf 3277089) (lf 828744804740546580) (lf 3277089) (lf 3277089))) (node (node (lf 123705863938193) (lf 85765396856856) (lf 123705863938193) (lf 123705863938193)) (node (lf 98530627489893313900199942) (lf 109959619084340) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720617126) (lf 1130512368859136032) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490125) (lf 909828289865531414) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 7231889373497756303386) (lf 1204357)) (node (lf 15235080355) (lf 5771788312) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 900819985864540214) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288167125515646877738) (lf 1130511269750145062) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 95118293049477) (lf 85771235573788) (lf 7969885249331675054128) (lf 95118293049477)) (node (lf 103915460010125) (lf 1116978477548339228) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 136347898544186) (lf 1695823) (lf 1695823)) (node (lf 1126035161941164210) (lf 693636807732150280) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1220629) (lf 136348502523956) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 126456051843126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1117015860944126048) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 5534689831825006821388) (lf 3482023) (lf 3482023))) (node (node (lf 103914386186389) (lf 125353386082390) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933327044768) (lf 15436071014) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123709555343520) (lf 1130500273425743892) (lf 123709555343520) (lf 123709555343520)) (node (lf 3260721) (lf 6493992585651732906004) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 7010555469509138186272) (lf 1409359877)) (node (lf 1026915284114751620) (lf 105561572507672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972891882211819716) (lf 8265060179407863906358) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1957999) (lf 1130511270421233712) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 1138740) (lf 1071971072872398928) (lf 647199)) (node (lf 7449468967) (lf 9150503880653881835548) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 918844283602698312) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 891797393312530440) (lf 16577781943) (lf 16577781943))) (node (node (lf 86871553228934) (lf 5771837451) (lf 86871553228934) (lf 86871553228934)) (node (lf 11585104751532957843482) (lf 119859653066816) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711885001) (lf 138001460928574) (lf 16711885001) (lf 16711885001)) (node (lf 3211535) (lf 6272568601973985820684) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 1035947770391609434) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 8043645201829859950636) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 1130507970141470742) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522875) (lf 7969885233938512265236) (lf 3522875) (lf 3522875)))) (node (node (node (lf 73735) (lf 9060401163) (lf 828753601907441700) (lf 73735)) (node (lf 58827026571307) (lf 7114244120) (lf 58827026571307) (lf 58827026571307)) (node (lf 8043708269824413548682) (lf 1026920779055136822) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040902862) (lf 1130534361105285182) (lf 16040902862) (lf 16040902862))) (node (node (lf 3288473613) (lf 15033491552) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 100067101294636) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322191048) (lf 9150611993433217990732) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056411) (lf 936838887815544840) (lf 2056411) (lf 2056411))) (node (node (lf 32437539397651) (lf 1026926277485690944) (lf 32437539397651) (lf 32437539397651)) (node (lf 96114251527134608856825886) (lf 13690912844) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1126020317460381850) (lf 138001460477960) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244315) (lf 828759097855049740) (lf 3244315) (lf 3244315))) (node (node (lf 53328528777241) (lf 125351439925259) (lf 53328528777241) (lf 53328528777241)) (node (lf 13490495621) (lf 9150593961442522431532) (lf 13490495621) (lf 13490495621)) (node (lf 65427854647335) (lf 1130512368456482842) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162439) (lf 828753600967917590) (lf 3162439) (lf 3162439)))) (node (node (node (lf 106507) (lf 9328836632) (lf 7305766428382346068006) (lf 106507)) (node (lf 24741897609229) (lf 109961632350236) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114897932) (lf 112158642372666) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007735) (lf 738667307118723080) (lf 1007735) (lf 1007735))) (node (node (lf 1543675923) (lf 981879282806915079) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 704564) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14161584277) (lf 136347898544214) (lf 14161584277) (lf 14161584277)) (node (lf 17249018081) (lf 114361557975048) (lf 17249018081) (lf 17249018081))) (node (node (lf 981871590588432522) (lf 112159514869836) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691421873) (lf 125358956118106) (lf 106115691421873) (lf 106115691421873)) (node (lf 8523538463) (lf 792710508083281932) (lf 8523538463) (lf 8523538463)) (node (lf 3162407) (lf 7969669061156398088212) (lf 3162407) (lf 3162407))) (node (node (lf 1008911880453079196) (lf 426008) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127007083520195) (lf 119852807929908) (lf 127007083520195) (lf 127007083520195)) (node (lf 6913040457) (lf 1130534359092019232) (lf 6913040457) (lf 6913040457)) (node (lf 3342673) (lf 7305766419586253045782) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p41145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x391c04182af229606d40ea81cf1b9a37fc8b3806101d2030c3a0870f0f064534713917122ea45b61b882eb06d1452e8d79193052e391c1488e39055e020c13b9185030246946f3914b06de0dac18a83711b9a01840df8d6b01ca45ea8a5d185030246dc729914b1bfe0e140fd514ba35e464c14b8e471ad603941488e391c4e08340319185030246946f38051236e021c05482af010609dc8bb914b06d20dc4164916d0f3239d4384848f090a1c1c3c48e651ce2099402183a702be00628c4d1890efd45360348213229a094a8ccc1bf026546161b59199230946560cc91a4a29746bc8c982971c8e0a4471c820d055e0bac8ca914aa2370b2488d8246a37b210c3bf519983b246bc8c982971c8e0a4471c86eb0dce0dac1d091991ad546be8d780cd238546be6c89193237646b46ff80dd00fe1bac8de8e39235e470c06881d503a637346f381af030a47140a68d6aa38b0414030916722ee466c06182b71c4e094c17581330e9a1d3c384870d0ee21d740f4816b02d215c41318ad8a387464c8e191baa35f464c8dd91af2387460c1b551af9b22464c8dd91ad1bfe00cc8cb8de7030a46f471c86eb0dd20aac1098e27056e018c01b80dd22ee01fc36f80d503aa119c6e68e7122ce04142a891aea38321143ae51bd9b22464c8dd91ad1bfe03748bb807f04ee1b7c14482751c2a00cc01b8047232e379c0c280930e621c243ad91bd06d603540ea84671b9a39c408291bf8aa205aa8ded193230646ee37586e905520ab48dcc08b237146de8c986eb0dd20314064836b059646dc15482ad2373085413a51b7a32603241b582cb1c8e0dc48af80cb018a09dc37586e70dbe027407980ef08c639d46ff83a11ad639c48bb830500be021471382b122d946d623486df224a12242428e6b1cca39d41d2840f236146ce42187dea363128c03281c301861cf43a087090e1e1fe43f184d10ada0fda8d7c16b01861d74388c8450e7d002e0b5875d0ec21c34388873f0fe2030c0058452a35b073c1c3836aa327464c72951ab8ec220a43f851a98ee207a28cdc10500c2466a8d3c36b01ae0dc424f81e7018645bc3b851a58dbe468e044817aa2d745ac0c280871b21458e34b868b00ce01a41909162a327467c8c98e4707060dac8d0c0c90599467e0e7838506d5464e8c08e3915d209e470a827b1b22014404382af0dbe37fc8bb8d6b2332060405380c922be05ec1758307060a379c6e68e27020a08348c9519980be03a48bb82af010646640ea81d31b9a379c8b3814d233b0414061919b8e7a1cfc3a087090e1a1c3c3b8875d0ea207a40b5856d02694666157808306de0dac183830506e23734713814d041a0fc28cbc1d322a10fc6074917700c6079c3b887750e121c3c39e877f0e52030c124807b00e6173c1f884c5008639ac73a91011cc9465603182470efe1c2439280e522ee464c0a6800300e5464e031814d0266091c8c8c753231f20a43c2518d826601cc8c5c74d2313210c3925187908a1d228c2cdff070a394a8c1c3831ca546060458270a2ff1214231517d8e2a1e1a8bdd16722e145ce3c380c30e2a1d12120c6df22e508e611c8021048145e61c28368a2ef06d436f81b70372379c6e6808922e502ee05e80bb22eb0834123514ba29637328b9c11302fd45c616480c30f3245be421873ca2db1b7c07682c90f321c2439e80c30942128c8b2516b8302060c0c28dad1b2245a602780a6a2cf1b7c25784ab22cb39ac8928e70a2c703441b75161a2b63852574c6df15ea2ba42bd8ae6a2bf03241b7515d80d2456e1098252905b01a410982548e3f1c7c416515987420daa8abc06b0762101a42ac023006e08da391c8550e46211e42386e4a2ab1a548a9c3dd0a05454636f914f811205fa8a6c3051ca5452e1838e52a26b1a4c34585f08f6703541b547218e421eca10fd1350f69087610e821f0d3d452629f86caa28f058c0c847a590961e928a2c4f122870f64281514185860dda89fc4f10a0944f635e8701064e1b3a89dc217007144e628f85048f9b1c8c3e6513783ca0de23d7c7cd0f4f215c3d7471d8f4e0de438e87d0a26b215c3d1513385ca086637282190f4d1b0e35086c2a26304c417e48099012215c3b3512f83f21692400c857100144b63b4912b907a1e9a894c63707c21252274c53d0dfe1b2a26fc4df019613a2893c6b306a60bea137c08b042a09ba883c3b9220d449604684bb0772119a891c10b0255447e88f8f1d08323c5a890c6ff0da5447e217841d1e29447609580330479446e3bf88430f311f0642187c0a2330d0c3795117819603540fe511580d6100a889c7e5222320a43a94219907a213210bc21704321a7a887c06b0976100a406c6bb0da10816421880c83ff081406481fea21b1504369510b81ea44261c982d4a20f023425d845e8b37166c37951058aa23592881c7030de543fe04683b321fd440625b806b086e0ec420250ff890212d422f50fd8dca0ddc424884b0f9d43ee1a386f2a1f30d1437950f790ae211a136c21b04d943d63728795105e213a879c69521e318ec37950ef8d3a1a3c0e881d3063d43b62f590daa1d7135c26e80d6a1d320dc873c85710a9439635086ab0a561b0a871c11b02f1438635086ad0d85437e27984f50071437636e82db069a0cea86dc21b04b54366316856708f1435e26584cf19b1) (ReplayFast.packedGroup 6 0x2040418dd31c2e074c8fb524f8c2a388a926c66d2295492e0a681e6a493388c8928e20a48f018406191e7027148fe07e8105247d4916171821f0679490e42b87b4a48303dc2cb8202a47f465c6e9523d81aa0dba91dc6df011a44942318d89090a39a291cc0e901ca354a91bc647196548d60dc81bf1b9d48ce2878ceca46306040b5522f84f235e2916c03f00e548ae34b868b039e467c190836ea453388c2ee8e66a44f2114399522585d645d2911c6df1ba637842ee91251bbd43de34486e521ee20c2910c647243f1904689521d81e6486e02880a6a43321143c551e3a3c61e0a90bc06323fd48560db81852427030c04a92118e7a210c3984c979932190c64b517f896a45fa38cc4ad0962399a38ac7e901861c643a347098efe1e1c38487150e4a1f9c8f0520f8e1e48363a080c2a417030c39e87410e121c3c39287e323c3478403b520981860fe43a09207906a1f8a902c78710261f9a901c06300ca3882900c20704e947fe1068248a2ff021c36f917ea3fb068c0fd51fb875214641fe51f98bba0fe28fbd15123eb00cc13a51f380c6091c8ba820704ea38a28f8d1951bdd47be36f84ad0962474672191251c811e2630a83a90aa21162120c08904811c36041827b01be002217dc2fb237646048a5870d0f1238aa8acc751026538ee07e8105232e37523c4d14b05f61c3437586e701061e2471d83a106d20dac1758315036a074c8ac4e3b8f12452c17d870d2376073c1b5836f05d60c5471d8d82a39301cc00181329c7736f413d82bb010601a471d81bf020a018406f827b0576020c8e491d101ae127c06187410e1e1d4409c866f1c9e12dc28c8e4aa3a303dc3378e4ea393023448286151c9938ee1b88dd922a2469400f8033030208dc70380df008e2a4604982c90e6623fe422879a8f13452c17d870d1c751c6e04684b501ad1c368dd918100d21bac36f8305233e0da41b7825306e2033406a81b503a600dc1038213035e119c3c4870d1bde375c6c08e051c52390c0c2855104fe2a42386c06111fe1c6c386827904f635e238dc0610e3523fe37581af0dbe35f47018dd51bda38cc14081850aa22a423c4c1d5019a460447f8db885f701a417d82132392452c37586e70f1206d40ea81d3039e0e841b482eb23a147b68f380c29b33366406151eb906a1d428e8c0872396474471d51e98a3236f25a3cb470c862d2a8f3c75123c720d43a051d1a3be45666de8d5d00c20ad40728df11bb247440a681051b331d0c88881328f13456417d8087239601a48a586eb0dce0dac1b780d706e20e8418a91951b3209dc3c447a18e2a1e823c4d1e30f1147963378de2a3c7070c0e38dae8f131e2471d51e1800e0fe23c4d1df093e084c03486930d16002407691e11c6a12dc3c451e181da1b7c8f09125096e39b48ed8de2a3c3084c03486930d161e262f7825480130ad436f82c922e21e64004806100ca1c246dc8dc30f12449413386151b89477e04080831ba9477607680e51acd36661098051046d0bee04391cb00d2452c37586e705f60dac1b78371060a0c548ac83a101ae46546cc8e2b1b7a38ec6ec82bb037e020424f806122e203946ae4d999c76366470351cf810e068c8b44d9984f238aa5edc8430e990bee17d86eb0dd2021c8e582a5229603240da81d503a6073c5ed80830576473c7028db51ba237a407484b31b3246740a68d549b33021c0c08183014e013c6cc51cfa296021c8e582fb17b60aec04181cf03aa06d48e78def1b7612cc8ec8d5aa3b718542a88b82a33b01848ce51d980c20104071814d23af01cc8eac0c322df45bc39251cfa296021c8e582fb17b6082c0e781d303aa06d406a86eb0dd20a9403482792392473a8e9c519027147466de80610966030a8e7c0870dbe19bc6de8e4f00c21c348bf8e4ca39b01a48e4c30504a52f6e0348253060a38aa3b0c8290ec11c3615d80830dbe12b430a8bdb04ce1e2c386873f018603a42a88dce91ff00cc8cb80370dbe03540ea84671b7636d46d78dc504f218542a88bda85f71bac374808723960a948a582fb060a094447f91c9232638aa8acc6eb0dce03240779158a3932e6c8d7c6471745382e7058d55082a38328c9c2611672193c59948ff95e22bd43278aee85f700cc8cb803700421bac374808723960a9412186df06960da48af836f06e202ac05380d5036a07540e784690302119c17d8dbb1b7236cc6da8daf1b8a0ad404180e90966154413c88ff22e10bee03091930e36185417d8b208e370aec0418e431c1e37e413c80e9096645c217dc6df0daa185459a8b8317460b6c35982fb0f621c6c3db85510679464e6f68e291baa38cc07482b50102041425985510015452e37586e9232646bc043914b22ee472415291cb843609d28e4d1772386394a8e3c5cf07f947161b881e6a3870e0c8c1c30506d145de8a58e151c4e0824031919304ee460c05880bd036a45dc6ff91ad1c8e0dbc1b591b785d60dc488d51839c4e46dc72391c3232646bc1468e39056e020c031916701861d04387878322ea0bac8c151c3a36e391c8d68dff01c635aa8c1d18306d146de8a58e151c4e08248d78087232609dc37586e905860a9413a8033232e379c0409167230a03a46ff919f1ca546161588063018645c43a083710e1e0da43c1914d85d6091a8a5d1af232609dc14882971c72)) (q (ReplayFast.packedGroup 6 0xdcc9538dbaa593173c12a51e181aa017c33285eb0b9e370c21091e0a54f06d406486fb24030d84495c37105a9090e0e581d3048206d402f930f259236cc6df80e3057a4c54121931901861d0441a8783019a45d412392011b71090e12081d3259236fc15e81cb1b66038c98786970d16090c192929300be1bac373839d1b760dcc49592a6a593072c98492c9265b038c91c8deea64b03348ba8247240237b28c6c05f2392204c3c38247002600148c65309a6124b228e4c05f0e5a1d548e45309a64a0af498781cb036a017c07180db1aee49fc97b8d971bda052407f9175232204ca964d325057a4c3c0da80d500be4b2441487430f0a091c126800f26114cae2599166a5934c94987824103a61a5c3458243064a4cac99392c91649478e8f1824ca593072c06a92c8a6574c3c12081d30d2e1a2c12183250dbe2c62992d30f0482074c34b868b04860c940e581b5019a017c36f92811be6038c0a680730e4a1ca43958843106a20a43a68775264e04cc09b8c5301fa15dc99253298dbe314c1a78c24a64f1ddc3a981b5019a017c36f814d026604dc07e856d264b05f40c081e8a6471bec1b0532181860d8498fc743263720a43e35313836a033402f86df029a04cc0f380fd26254c3e98792930396074c120805f0dd61b9c6d98dbf01c60af498d839d261a0dcc953893706b22592953c241039636cc0e98dbf06e64c540da917104ee4a1c6dc8261254e31ba98dc241262a074c6df82bd039636cc0719293036a0354066805f0dbe4c64061873d10861cc498d8d73007a4c7c9628d93021a05f40c08095012611a413b8463250e37146dc861525494c7e120931b1ae600f498a81d31b7e0af40e58db301c606d402f931923ad4c761b8827705994c6e120931503a636fc15e81cb1b66038c0da805f2632030c39e88430e4a49fc6c9803f02a601ca98cc08300fe36e498bd2f71ae54c5636f84ab095e37148928dc2a61f072c0e980cd00be1b7c17992811be6038c0a680730e4a1c9c42188450e7a1d34399930f01720ac415b8e3d1c5a4a1c97b827504ee36140198093262706040be530f83a6072c6f9814d01c606d402f86df261e368c07f81350a32395c8928e59010a4c4625580c2a61f074c0e58df301c606d406a80cd00be1b7c93f810d1b0a05f403f8181018612ac25284af24ce3962986ce3d05e636ea8e2c1b501921bac37482ab1bd2471416651b9a3d61d7a388c01901861c443854e059c0a46e4714530b8df619846f353098186173c259866322cd4c169828de6a5cf0854973530780ce0502982c3371c714c0e2338e42a5fb019c08592fc8fb720d43ed5301842a0aa297fc06725fb073409f52fb8f961fa297cc38305a94bde043828d04e1448e0d19122a5eb484406152f38e7e030a978c0e301b637ac9418d7aa5df040407f8dd3048236da976ce29066e38f2975c08b23954ade95b837aa5d306040c292bb1b054b9e045828904e54b160a492c4a39b084c8e64dfda55637f2937c05524dd4b8e02f80db25c536860a48da0a5cb038c06d8def1bd24aec6bb52e3812601d4970d2550e694b7e0828132a5bb0cdc13252db8ada346a96cc1d306d54b5e3308e46a5ab020c13252d3a2a204340d952d181121bac36f801f00aa01440be817f039606ca967c34f06ed4b361ee85c4a59703c416a52c98df64b1e3308dfe8f6f212c3db527d80be038c0dc81e7026647ac3ba417b8dd6022436f817b22a204340d9808f048249f46c992c582a636ca961c0c905a94b0607a82d4a57f1f2c39d52bd80d612dc3c7c3b108051ce63c788130e714aee04380f1052e486a95cd1ad1bad4ade41d87d0a56b10546ee52a784824a9a959c6fb1b994ac6372883910962122957c3e10b954ab620d916f818645bc03a52aba55636cc0ac8d4ea55705440a78d529bfb372c6fe814d1ad14aa6033810b02814a9e06a86fb254b19846e652a387060da2950c1cf235a465c8ca8033003e46ec11b529fa49a386241dc83d10754a763a280c2a537376c1208dbea53346b48dd52979b7a4a561208dd8a5271b7c5c18ba30af62dda948c6a505b20b925f2c4671cb12f0e13a8e2c97732ee45f2834f17854a3e0319175048e48046ea528d870637623e6c3770f6b1f343da528ba3fe196e2e7865aa5130b641715287811209c2942c1d306dd4a0e0e5919484830744120527f81121b7c93f528181121b7c01e803f1b0a368c93fc10d033a05f28e7c0ef239d49f60a681491b2e46546b8527b8972198293ccdd50c2a3782882d1051aa149de266844f1cd949d625c80d6a3a70abc1588e169c7701847188e3b038e474a924c4af09564922183c1d5060e0dba939c661249949c60869196a4df084c11b5169819203348b4526da4da49bc6b881831ae949be0c681851b2949b66cb8dcf031235da91ac6a5246949ae0658660a4b303543305245893e198291ac2d9248948be91a8daf036e36ca8d7d259245e35f28c2c6df1c664494718470f80c60ad406187410e1e1e0c10691ff230a173c8c991aea4d3022c138827504ee081c8c252678dbe118c91d8469007a0252932c20d0bba093a931d1e322e9498641a8782a4bf36e46ce8d5924bb0524099525b81ca037c6a45259850209ec70152578eea495641a8728a4a7019c0a152518dbe35948928d62a45b018c91651f780fa) (q (ReplayFast.packedGroup 6 0x39525e1c0cd040e08345e1532783b204b412181d6a613123c054435186e205340718243036a017c1a892c51ba6020496f874d0ea6210c41487250e86492406193091c024c4e0208072a613038c06480cd00be01cc01d803d1af64aec0538e190522474a977c03d25dd4b1612181b501924bc496282d51bad4b160da92f1258a0534071805f25be1d3442187252586360401e8072a5e3053407182b123194bbe0c28092a5a338e49738e14a58b05340da805f258a4b7c3a68753108620a4392878525a147860da80d51c0a083415b80c3049e47bc2e791bf8cca391a1a8c1d904861bac0d78351258a020437581d9048606bc02f814d036a4b1496f8751106a1d7c0828181237e4782968c14d01c606d406a805f231a01cc15882b7057e00140208e0504964bdc2e786651c714b160a680e3048606d48c682b1056e375c97b8dd4a3c3053412181b500be1b7c8f088290ea64b7c09b8de1224a14646ef51e1829a038c3958d970f0a1d0c37581d9048606bc07181b501aa033402f86df00864784892846322fe12240528e611cc609c42518e2f056e030a8f0c005029a038c0da80d500be463412582bd057e173c72c866522ed365e02f807286a31bac0ec8243035e06040a680e3036a0354066805f0dbe374c040810525be1d343a88843106a1c943af816b0aa2388c892846322fe12247108e251c3e106c0218074848706d406a80cd0dbe1a5c345824103a6072c12191e106a2365c19292f11c3a37ac99d93091c2e4a1c13a8277006600dc0be84670302388c04292c506e64ca470c932725ee20a46bd873701254b160a6933b25e2079c93e877725de20a46cd873724fe024c6bd4d97a3c2072c06a92eb238a471c6cb51c58dce020c03f80851bda35f4719918522fe14642d18e350b2226726cbd2eb06a247840e581d3036a017c6cb8e2d1bda038c0a692c501861d048e2883500064562962d2eb01aa0b043308e38a38b47840e592eb1bda053407181d31c5a0d440da80c9019a017c36f873d0e82210c41a87310ee21d44099931301fa0dc41b9817d1c520604166934304ee024a6cbd1e10396074c12081b5019a017c36f932d238a4b140a68df32682365c15c803d021a030c0be873d0302210c398809304ee09fc9688de8a38b4cb41a891e103a606d402f91c500064a0409982b923d94716996835123c2074c0da80d501a2033402f86df238a05f4019803501fa119c099875310521d0c3f280c305720aec12a8e591cbe173c2f591fb1cad4cb606d932ea38b072c8e2932d03a647149a4818106a2478494981cb036a017c061873d0e821d0c9a18843106a20a499f87710ea21f1c13d8261026e37bc71e81e90aee0d8a9a4c2b9055e38f28e2c18103a606d406a805f238a4cbc9a180c305720aec9a3c6611cbd4d162c8851919054d0e1a891e1039606d402f86df0e7a1d043a18843106a20a43b88751026604dc07f9341264e07a42bb8a68a68335dc93f8d96a65f4a4c0e580d501c6039c6fd8d7722fe4cbc6fc51c583024bac94981cb036a017c04780db267e09dc12f827f01861cf44218771238a4b4610992d1046d4cfe06d835123c2074c0da80d501a2017c04992e30e6a1ccc2068835108a1d4439f81370186146415c82bb1cae397c2f584089c1b17ac3324351a3c2090c0e581d3036a0354066805f0dbe38349788e1d1bd60534924933b2612385c943827504ee00cc01b817d08ce0604711808506a2211439980931af64bdc70c8373056645c21a8c73f0ee6030c1a881e6a613090c92481d31c3a4bc494981b501aa017c04182b901861d0441a87e32612388c30a933d8cc2389a99dc03d007e35ec93f8d9aa673017c021842d00e94c26121924923c20354066805f0dbe44942338e2107460ecc28c83f7082a387a924c6df2491383606a8e0d238f12cc33091669c1b47840e581d300be38343ef88430e4a471c0209309267237ca984d1c7008238343ef88430e4a4bac8f081cb00be4c246f6933981c605340395337858238e2984d1c71c1a1f8c41a87412526072c0da80d500be020c15c80c301c64c24997c615258d471e70687e3106a1d0417581cb03a606d402f9331266a38246f480830572038c0614e0d85d64784068932f238e456c705c0d5019a017c36f8e0f224a119c70683a30766146470583f6a66b4bac9988e02a38f4cbc984425b81aa034406686df1cb244942338e57006e0e8c28c91c704b54c2697582eb23c2072c0e981b501aa034406686df04a600dc2338df91cb238cc0419308a6671464644532fa5d60bac8f092930396074c0da8085265e18547168ded05824cc48ec8e02a66303448ad532f85d64784068805f265e4cc42e791fb22c217ac8ad8e0ca2c30bac0689160a6630354068825b0cca084c70a532f810a4bac8f081cb03a606d406a932f0cca0214975805f0b9e47ec2f58e571bee4c24718532f9cbe37fc71c9309857247628f0c2432526072c0e98241036a017c6db8db31b7e4bac07193151b72020c15c80c30e7a1d0442188350e4a1f8c98482eb2632371430a91e11b994c6606a80d1019a017c36f912508ce370c01b83a30766096c6e085cf261f10541fc530984824c540e98dbf048636dc9758db90572072c6d980e3036a017c04180c30e8620a43e38741106a1f8c39e88430e4a47846e686fb06c2) (ReplayFast.packedGroup 6 0x11641a8c635002a0eb41d790f7030e05aa17cc0d5019a017c36f912508c6119c6e1846907460ecc2ee8dc1008610541fc87df10861f5c1e342f1819a081c10682751b7101b634b868b025a0fc4178806d06960bcc19287130e9a0d4406d834b025a090c0eb810505e60af406a80cd00be0be419b8aa1049a091c2e782070412199413a8e051c0638e46be86fb257607bc61d4aa1836a1b7c3c38783102620d43aa87c502720d842bb857b0c9207cc627435185e61c4c0828081057a0d2c0968243036a017c0eb83510412091c3c38783102620d43a287550f8a030c09c857d06c11d361f882f100da04b434b868b06960c9402f82bd05e6039492c87130102090c0da80cd05f21d3437d84b326411d8e98f80c28e9b45ec982827704e11c4e15e8243036a0354066928f0f0620d43e2930b06c10d4617c83371c0a0d441c986491876058c2b88aa103e230d21a8ce2b25ce381a17cc6df0e9a3092036c24300da376c1a88df307e204b434b868b064a0bc462d8e4905f21c4c92c8e5e8e27090c6ed8081178604b40da805f0dbe0afc259870d261a1c4c124878710261d143f380c30ec6036c72c8d850aa24bdc65287298c2a38b2389c6df0bba395c8928e590aa22cfa386c2bf00be03940618741106a1e0c1248641246d0be61218ddb010206d406480cd00be07bc1c9930d01ca0ac492c8e5f096645c413b82711c5a1c3413c8d8524363822036c12d06a20fc4121922b1b9e01b41218dcf010206d406a8df1070637bc07292c71bde12cc934870f1bd90bc61a8812d04861ca41788ddb2456373a178c12d06a21ca41b883f101aa1a5c345806d064a30cc5e18105010206d406a80d100be1b7c1788e5b01ce1294061873d0e7e1d044218845106a1c94385875d0fda1e0c12485cf0cca397c2ee8e57224a39642a8816b03020be41d1800706eb1014206807685f30324066805f0032114c01d803d08d202a46c242f19be6316c17c82f11786041402f871304921e1c40987e70ec63964255855106e91d8e06a80cd0dbe44942338e570746146425783fc8e2703542e786650ba6397a1bacd3f010206d402f86d50e8a1c4c3b180c302d603940c0932d06ea00643e783ad075e20ce42588330d11316e5e18105010206d402f86df18b6091c3c388130e8a1d5496f813902a2146472e8e57224a396425585510186314c07385771cb6165c6274c5b81aa30ce15f934680db0fc41a8812d01aa48ac1b482eb00da0afc963406d80be04146198df90aa212ac040812d036a035406893250f0e204c3a287130eaa1d8c06192df027205ac91c80e700da37f428c81811bf637dc972843b0412100c1d18018986706d406a80cd0dbe44942338df7006e146413a81391bda1d4c15b918f22e91ca61f8812d0d2e1a2c1a583250e5130b61a78b0e926b083419b879d84ee0992394c2f326520af41a5812d0486075c3ce8935069e1ca249ac243036a033402f8935189a143c28c85791bca377c61680c30e8220d43c1928e985b090c06a80c901ce378c611c597155310ec273479d869604b412181d726521d341a78163155207c462d856d18991d3661687298af6308a1f8c351025a090c06a80cd0dbe1a5c3458dd31bd648ac1928e1d07e21c1c2a88e23224a119c71080370a3209d470b833718460d4c64447078dbe4ca41a6835319210fc606a83f12679192636f8c33194e0d6463443f186a237ac096922b1c3a1a5c34583250486374c37d83f11c2e0cdc6168a39026232221f8c3511bd604b49158e1d0df60b0492482431ba602040da80d5019a017c36f827504e200dc13b84671c4615446538e1b07263864072917086a30d4499383f10c921c1c17592a31c351c1e3248351264e0fc4924923f23ee090c6e9814d01c606d406a805f25be49f43a98185105235ec3a192f70186385c15d933c8c934c9c1a883f101aa49cc70c43f1829a038c02f87070f3a1d343ba8777106a20a439487510f061d0c3cf8073029a06d402f8003026a053407180d501a2017c03d840d07e2381415b91ff0a32173c2048e4087e300f400280010076038c0da80d500be0ac472880c304920604324866107e11d36383814d01c606d402f81ed03ce06046ca874d0ea6210c41487250f321d0c3c2807300760004002803d008639442c88e3e9ca306d406a80c9019a0ac416480c3049209dc32480a70cc2364271fc0c9019a360471f93091c8936560da80e3029a079c0c081ed0f3a090c02f919b1ba2394409a80fd01fe365402a812a8f3b1c1c0a680e3048606d4066805f26261c943948843106a1d343ba879d03da466c6eb82b1059209dc13c82711ba9466e0da8105026a394636f856d0aee2e1a383d1e105d605340718243036a0354068805f2546376404081052336381c020820926261c943948843106a1c1c3a68775003204d40f683a30a32143c2c88e4b1ca2393c21d8402a337090c6ec8081029a038c0da80d5019a017c97392e91c56079c8cd82b70eee030c41484a5095612bc39b92671c99478612181b525e247846eb8dd907064b128f0c1b525e20534071805f0102041496f927d0e9a1d4c0c08185108620a496287250e861e1498991e107064d02989c05f26254d066c192bb1c0d4cfe19b835ca65f49543ce435186e20d441758369264d4cb606480cd007600f40218d852612)))) (q (q (ReplayFast.packedGroup 6 0xa9413c8bbc85ef01b498c8dc485df0bdc17790f698b7035406686df0d261ba43518d43192a4cc4231846707aa172a627d1df036a1b546f68dd51a7612cc0e680c31b721cfc3a08743020a1bec422883510521d743a888110a36461428c8139069a322228dc6fb020a1544308860b02de05ac2c18585066a15a428d851521ed2f962a8918484fb4bac8ef81b50dbe1b540a0cdf31bb634fc72f8e2d039a05046df80c3020a1cfc422875d0f161fb412d86150aa211641d6816b08ae344c00b816f075e15ac37a8267067209f487b425b836a05040618741106a1f8c36f8e5904b644941758e57168f146492347c580da4bac716824323be0354066805f0dbe0104105801904ce0e8c30a8be48c9b01b406a866105f619341b9866d1cbd193603680d50cc20bec37386eb03b20e745a392eb0e1a090c3748c4f0c9a379c71c8713054a084c03692eb04864c146f381b501a2017c1298e5305d60c241ae8dcd0f8a0534082883522b11936121806d25d6477c0da805f0c99313e121806d25d6477c0da805f1cbe19368b886450c9a32ca5a3c0d50cc20b1c6278b471cbd313e1638b27058e0354330824300da4bac5a393049877053493e4c35829a4b7a38cc7191cd612a47384c338e7a030a554d17f1cb11c4e1b9833717691c369a482b31c5901b606a866100d90d468ef8dd5041a0fc217cc3371915050636f84ab095e39648928e5680db01b40ea814105eb0bd415f82c11c390bd671382bd1cbd050617c806d039a075412181b5019a017c0a08e271bce37fc72f91670102030c39e88430e4a1de417a8e3904ea09c4103821504ee385402083f100ee17fc11842f58486379c04081b500be459c061873f108a1e2c3ae80d50192033436f8337041a099413b916b02d205b400a80030aa239c4892846308ce39ac23483b3242a39946c8841522fe46c473a414185f201b40e681d5036a017c37586df0dce12cc0a0839d05ea1c4c04080c30e8220d43f183510e1a37ac70e8e231c321bec5544bc386e6329a386c70d0dce1bac0ea81cd073a033436f820704122f0c13a8e050df637b47198aa986e61544653470d896606d402f808101861d0441a87830dce1bac0ea81cd073a0fc412385dd05d630cc37d8aa90e1a37e42a887069867173c06a80d1019a395c7168275006e102a554c6fb0e1a0dcc55487068e1b020425986df194e1c34554c5511c851c4e37386eb00da07540e6839d0966090c0da80cd1ba6376c6e78dd71baa1bec1b9827512ca081c38642f58dce1bac03681d5039a05041ce84b3048606d404182f51ba6376c6e78dd7041a0dcc386414189660be412181b501aa033402f86df02824a4c6e9871323be375493c80c30c2a449423387412446377c1d183b3106a37743f1930e8e27090c0da80d501a2033402f827525ee00dc1038d7500fe00f406183f10e7a173c2ee88431bbe0dd63928374828312cc17c806d039a06d406880cd00be02040618741106a1e0c17a87131bd637b413a8033264a0bac0a0471389660be40da805f0102030c3a088350fc60bd41a887431052204439e88430e4a1cc403681d5019a1c4c61986fb15521544719827125ee09dc9778d8a986702040668e2d04e24bdc13b92ef1b092aa617c806d039a06d406a80c90b06161c2c78591186638c471b8aa91c6930ce12186eb0dbe4bdc97381af158e077c0c293131af11c4e25982f9036a017c04080c30e8220d43f182f506a21d0c41488110e7e21143f6806d03aa1b7c349868b0daa0fac2fc87131a72387471186fb0aa20ea422c8c910b0a160c68885ab0c160cd428b85130b1643da389c4b3036a017c04080c30e8220d43c180cd0bba1c4c3a6c275040e0922389c6df1c5a38cc37d85511a210d4606a80cd00be1b7c2258467006e0e8c1d982751c5e385c389918485eb12cc17c81b500be0204061874310521f1c3a088350f061f8c39f88450fda1e2c3ae873d10861cc403681cd03aa035406686df0d261a2c17a912508c6119c2fc846907460d441d984c322fe1d3461a8c331b1206149334c358102387c6bd8043030a0252619c05f154317748ff474d80be37ac6fb8df50e2717749874351819a035436f806d03aa073425981b500be0204061873f108a1d743c587ed0e8620a43e382f508ce0e8c8928741106a1f8c1a88deb1bf637dc20d91f886a301b40e686e70b46033436f80d503aa12cc0da805f0102030c39f88450eba1e2c3f6874310521f1c17a846308d2449439e88430ff21cc41a886fb066e0d7c64c8c9303c6164493385dd1c490d4672d8e570b22106c26842f5810212cc0da86df0daa0bc417a8e1d178634fc72c85510c2a323c1338d1308ae116419c86f506a10bd636f86d50df60cdc6488363193a15442a785490c2618347118d4305db0bd417690f685e31b7c1788df285f301b40e681d504861b7c07180e501b6039c6e78df31bfe37bc6bb8dfb25ee45fc6f682f19bf20cdc30a8551191d01b60368243036a033402f8daf1b6e0204178931505f236e413a803724b2373415f871307e2039406d93171b751c4e06a80d10b9e17742058dc287e345cc12442f980da0354952806d1b6e0adc98a82f1048636bc0408d33036a017c36f86d505f237142a886151a26323c37a86fb067236fc9158db301c6030c39f88450eba1e2c3f6826708ae) (q (ReplayFast.packedGroup 6 0x90c03692eb23be12bc0da805f24b231bc0618da50dee1d0c41487c70e8220d43f18009019203440ff8e1f06e2173c1af857b07f5466e71c82f71b7138fe34b868b22b6380e885831e9b4b12bc92c806d0486035406880cd0dbe35e4233864d0766377237bc58b048601b497591df095e06d402f925918de030c3a1882910221bdc71c8e351bda369437d85910b051bde37b824300da4bac8ef84af036a017c92c8c6f01861cfc422878b0eba0024064833702d2004c132827705a136962c5824300da4bac8ef84af036a017c92c8c6f01861cf442187f901aa033436f8e351bda106c2a885911c661344659c46908c51bde121806d25d6477c25781b500be496463780c30e7e21143c5875d0012032406880cd030232cc37b926d1bd20cdc703816f002604041328da504ee014c0534de99bda060c6ce46f7996606042c5824300da4bac8ef84af036a017c92c8c6f01861d0c41487c70e7e21143c5875d001203240668e03066e1bdc0b78de9002a004c6fa826504ee029c71f841b1b1d380e0c0858b048601b497591df095e06d402f925918de030c39e88430ff21c9400480c9019a38d46f6841b030a35f495d804f0152380c234804109a2077c03a4cb38b161b9c2d18cb2a31f11a426842ef8c1a184c177517b829204d23cecdb91ae636d48b4820b0f39458602f814d026937a60c28ded1bd2082c13f826499674964121858b02c606041a581d71966060c0c291611b5636b42c886fb192545860858df50255456606a80c9019a1b7c23180a90aa2362a6fac06d25d6496463784af0012090c8ef81b50192034402b804f1afa381c6c34cb380da4bac92c8c6f069612bc004824323be06d406a80c901a2033436f8dff1bda381c1788df5194f0ecc23346f780da4bac63781b50192034410991608b17090c03692eb23be12bc0da805f24b231bc06187431052204439f88450fda1d7436f86d50dee35e48ac8e391a7638cc1d48c951bda329c65986fb0aa211642c18c9102d61614308860b0b160cd408491738a2e43da659c73d10861c94004806d25d6017c0c0818325763674701804f008232cc7179167882a01da8acd2590dee35e4121806d25d6477c25781b500be31bc061873f108a1e2c19b916704ca09dc8ac5167a4b21bdc6bc8337048601b497591df095e06d402f8c6f01861d0c41487c700120324068820725d631bc8b0c25305d624ac1ae51598012394606482d09c7f090c03692eb23be12bc0da805f24b231bc061874310521f1c3a088350fc6002406480d107f2173c70fc259059a0bac1b8835c9c0f017c061874310521f1c3a088350fc61cfc422878b082a0e941fc85cf04aa096410382eb04ca4c741ae4dfd86e20b326f2c6df192232242a88d958a3237126bcc06d25d6090c69ed29324f2379a699c61508b132ce06480cd2611329e03692eb1bda090c6ea86eb1afa32960d78ac7830a1b7c37d8551158d32560da81cd1b72146437d85510b0931be15c93368def12bc92c824300da4bac8ef81b501aa0344066805f0dbe118c233848122fe11a437b8e391c5e0b0432680c28def12bc92c824300da4bac8ef81b501a2017c15c80c30c9a39946ee8d870df60cdc01e86f7242a07346fa46f7a6663702326c741106a1f8c1d1803700be105496483f88aa70bac129454b88ce38ca22ad1c31b79084692a87fc841f017c0a68210801301b412181b501aa017c0048dd7041e38f40e781d505f637bc6dd86651c1a053408285cf1c82108425782118a3204d488983fa841f002406a820f23de4b5a107c06d25d6002471482b90486375c19b8d3d23be06d406a805f0dbe1b54061873f108a1d743c587ed0c9a39048928e43189e38347238615193a323c135826908aa1bdc2a585530422083c634c63521ed313e15c8337002a005c0b7845104d51936121806d25d6477c0048e29057206d402f80c30e8220d43f180d5019a1b7c210864d07f20e8c1d493028c9b03542e785d1237d0d8601b825285ef146437d8c8880130354330800884fb10840a0c05f24150026326824300da4bac8ef81b500be1b7c36a82fb0e1a050413e806d25d60bec386864d04861bac37382f7096600246e78ded073a0cdc37d8c6e801301b417d92eb0e1a09f417b86fb048601b497591df05f61c340da805f01861d0c41487c7039a09f41af80091b720cdc6d74009848601b497591df05f61c340da805f01861d0c41487c704fa0d84175835f0e7a210c3cc8725039a0bdc37586e900124cd49988041054a0b2403991af0292473c6ce4009848601b497591df036a4a4c130800885ef090c03692eb23be06d402f8e39260a459c061873d0e86210c41487990f8e0d748b08279059109f603692eb05f61c34326824323be06d406a80cd00be1b7c13e82f71bce37fc98281cd1b9a04148b380c30e7e1d0442288350eba1f8c0b785511ce244942338e6b07460ecc28c83f7082a399217bc05f048601b432682fb25d61c3413e91df036a035406686df2526313c30686150c2612cc0618741106a1f8c37d82f71b9e37840e6912508ce36bc6ef8c5b87460ecc28c92b507ed0bde19b86df19221934121806d25d6477c0da805f0daa030c39f87410e86211441a88290eba1f8c3e3836305d6316c63481cd05ee04140b4856505de13b46444c69a5d61bac37493311bd2) (ReplayFast.packedGroup 6 0xd8492c80d502be1e748a582bb0012470c7154361a4b201b4004815f0f8a058412192eb23be06d402f80c306c2470c0ea914b1bfa37d46f886df224a090c03692eb23be06d402f80c30e7e21143f6873d10861c940b08dbd029a382c6998e4c9c170354068805f0746001c201840d00e937f60af8e4a9beb01b49758e2a86c31d0c41488110e7e21143f6878b0eba477c0da80d501921b7c1b0816d02d600546fa83371cae397c8928d331cb137d63a1882910221cfc42287ed1c5a38c48c28ded1c72114c37d84690b06161c2c8858f1c6a38dc21d84e086c306d406480cd0dbe06041b087471b82395c6f991250306061472c8da31b0a1854027845708d202a26e0c6df1b4b0cdc37d8c908e8f37fc72f916b066e09dc0b7801304c90d8636f8e2d1bda38e437d858303be29a2177c747018505860af824300da4bac8ef81b501aa0344066805f0dbe05840e681cf0b161e745f287c5066e030c39f8743108a20a43ae87c724b20d848928c951b0e0bbc082816885df0cdc36a85650aa2350c2a786fb193a0bbc1b14d878aa2371264ac5510f110d869758be5066e1b7c73585510df6399c1b1846705d60d823cec79d05720aec72b8e0d1cbd1e769758e2d1c6238346374269881a100a0ebcc6f1b8105860b0806d25d6057c5f282430f3a075c64a914b05761f148ef81b50dbe15446c391251bf209a46e24d8782be090c03692eb23be06d46fb8dc304d305348ce416182c60604121806d25d6477c004815f0f8a06d402f8be50f3a075c64a914b0576030c3a088350ea21f8c39f88450f161b7c2a88161224a37e46e28183030a36a46c592bb22d209dc13441618aa205840b181b501aa1b9c6fb8dc31cce45840c2923b0ada15ec26185a319253256004806d0486075c8e1815f01aa3834725479d80da057c3e292eb17ca090c8ef81b500be07542c583370572030c3ce873f108a1d743c5925902d2004c1328277048601b497591df036a017c061874310521f1c0af8009019215443c486fb1bfa0d7a3e2c0d5238d1e7603692eb02be2f940ea858b0572090c8ef81b500be030c3a188290f8e49642c582b9066e1b7c2a887890df60d7c3ce8df7224a0bc23cec1dd14711e2636f91648b171b7c72b91250aa239620afc24300da4bac8ef81b500be4964257815f1bce37546d282bb0185115630a8e5882bf1b7c22a815f0b16323c648878924b2090c0eb86432295162e22a8789095e4964121806d25d6477c0da805f03ae452c2c580c30576361c37bc1051b71162e2c584551929162e22a8789095e49640b08d870f3911563c4858b24b201b497586df039e38b472f86f71b7e146472c86150aa233b20afc15f0f1212bc92c824300da4bac8ef81b500be37d422a80c30dbe075c3e2914a88ab1e242c58009048601b497591df036a1cfc422875d02d6041422a8dbe9beb057c3c484af24b2090c03692eb23be06d402f8167192a361c0614dc19c5a0aec72f4d8780da4bac12181b501aa033402f86df03ae452c15d8ded1b7214642a891611c661d4c233882907460ecc3f283f7082a38ba64ac741106a1d4439e88430ee21e24004806d048606d402f81d7238637c464a814d03ce45b496f4c958f1212bc03680d501a2033436f85511b8a119c32683b31b811e262c584af24b2090c03692eb23be06d402f81d51c5a397c15d80c30e7e21143f686f70f12396237bc24300da4bac8ef84af036a017c2c592591cbe38b415d80c301aa034406686df04b7119c32683b31ca9057e2c59259048601b497591df00be1b7c0b1815f0dee07340e78dbf1c5a397c28c82bb19da185412d46f7a4b21bdc8a581d500da4bac36f879d0f8b0aec6dc851919da194c678479d8dee0754004806d238612bc12192eb23be06d402f80c30e8220d43a88df11b7a14648b046f78302162c25792590012090c03692eb23be06d402f8e2d1cbe37cc15d8183030a030c6d18d850e7e4aec8b488451c1209dc385878b0f89162e25792590012090c03692eb23be06d4068805f069631bc061873f0e821d0c422883510521d743c587e31022162c6d286f7039a329c3ce8c9502d2466c0098101020a09946c982771c7e473c6da827f1ae532560e6806d25d6090c06a80cd00be1b7c9828337192a38d46dc8e330836146423383a307ed329e8ef86df194e32440b781052565329e98283371b721bec28c85848f3b0604121806d25d6477c25781b500be496463780c31b4a1bdc0e6858b0e8620a43e38741106a1f8c39f88450f160024068816323361e746538d871bea382c13b826504d2082c6da4e0b81aa032406686df0dd2029c056802300a6119c24a4df59b220bdc6b94d87a5d631bc95d915b1b220bac37d8362994f06246d682f71b251e7606880c9036a01b412192eb23be0024257925918de017c0618da50dee07348cd8e070b161d0441a87e30e7e21143c5834b01aa033436f86e91c7e387c6fa879d22b209a413b91691b0e329c24c4269848601b497591df04ca09a41058e150c2a382a70fc0d100da002492c834b04864bac8ef84af036a017c63780c31b4a1bdc0e68e3f01921bac374808f0556387c0f982cc9c3f1bac068806d001249641a5824325d6477c25781b500be31bc0618da50dee073471f86e9011e0aac064919b1c0e162c70f841f083639cc2808e629c3f))) (q (ReplayFast.packedGroup 6 0xbea3e2c74310521f1c25b8e6701a639c415d81c3066e1bec1b187c51c1f0bac0a14de581960b526a1c0250aa239c499581c30102350c6f283749a87039406d8e4325ee362a2c5c5511cda039c0128e710a92153c99581c30102002402f858b06ea38cc15d80c30e7e1d043a18845106a20a43c587510f061f1c17680691a8639641b782fb05d6361e18a91ad1b0e30d46fc4d439cda39c419b86fb12ae035c6a180f50cde390a6a1ce6d0dce168c6fc8c938b22324a176c2bb0012388c1768e5906de0bac72e42ed9c46083415d8d430386020436a83370df6099413583630c52184c176437580be022c8e582751c4600a401b8207042a0afc70780c300821cf41f888430b9e0dd4914458b8aa239b407380251ce24cac0e180810012017c06584c107d6379471982bb01861d043a1883510521e0c3e38e1f0b160dbc1758e5d1c460c147264e5d80be45d270fc5511ce20aec73681c3066e1bec1af83710cde0b547214de581a6033c01285511ce24cac0e180810012017c8e582751c4600cc10382bf01861d0441a8783048e0bac09e836f1b0e0bcc72c4d7981ca12a413e4c838942017c1d48c82992b017c641c41b07f131fe2e7865c98d3039406d8d808a97039425785d504f905a6231846708d20e8c634406d80da030a012d27b0cc200940b4854b0aa2070c04080090dce127c25f84bd1cce39646bc8e6d06de361c6f280e705d6041428c8571248e320c15785a314f746b4721454b8aa2070c330808102ba1bac067849f097a39647368e3301ce472c71192691c864bdc8d68d8b1bf206bc0c28a7a82d349ec0b442f1811609d40148e5c82d3398c17882b91c3e15440e180250102017c6c38e6d020a039c25280c30e7a1cfc3a08843108a20d43fc875d0f161f8c0b486611cda129407380cf01a6032c25f8e670836325463f826485e315440e180810dbe152c178808d097a00ac2334e1fa4f6387a389ce431c660d2c37586e70dd203dc0798df9073a362c154827b0e25397637586e9011609c413a80d7042a397270fc067004a0bc415c8e630cc202042a88e6d01ce070c02f84a501861d0441a87e30e7e21143c5875d0e7a210c3fc80670012033c06584bf1cce106c64a826518fe05a407e813e992b017c1038017041a0fe49648e2298ff0604374827718fe029c0568053092931fe73684a50dd212646c5809118fe15c426842f18aa2070c040854b1c7e461464a82f08a9739b471984a50116472c13a8243040e387a107c02b01ad0096731802482cf09e457441659bda461471a8db9095e106c1074025804a1544737816702c600246c38e5906de0dac1758371187637e48cf8e4c804b154436f833702ca00a4012802b01a609d42a54e6f80ce05942a88d791cc712f43304d799cb20c1c72641658aa2059404083371af22f9404591cb04ea081c71f8e671c3e12dc3304e5d81e60ab271fc08b04ea00dc36f84bd08cd387e02f8e671cda388c25f80e7094a0af433285cf07e135e619b816505e249ec64ac4af0aa2020400486df0dd2090c04684bd08c6119c1d9849d08ab03bc06b424380be38cc736808b2396039c12142f1a4f612bc2a8808100121b7c37482f1011a12f4231846708d200dc1d183b3093a023c22a8c6904ea0582634c08101ce106c8d844558566035c13a80f11c510bc602f8df91c6639b4071808b2396090e13a841b1c46085415e8e0f02bf030c020806d8e82495403b400981aa090c00480db01ce01b46ba8de322fe19846bc406d80da0bc400480db01ce0354634923b02be073c36f8c95191e324470f86fb08a9387e17886df192a324406a800901ce19840af81cd1b9a39d4640850f0aee39dc2cb8c8a992b01b406a800901ce31a433082f101b648ec0af81cf039a1b7c19b8dbf1cbe396430a8c952466397264ac15f039e035400480e718d201b419b8e5b1c3e395a036c0d500da00240738c690cc20bc40af81cf039a4bac06886df1c5a38c46dc8e391c6a1bec678850f1c6e10ec6628403076210b471742f18012036c07380d518d248ec0af81cf039a01b4975858b17ca0bc419b8661192a154437d8e3f1cde143c6444e3f98d2057c06a800901b6039c91d85511cda399c70fc0c9184537d62cb84e698d3057c0e781cd0012039c06d806d25d61b7c92c8c691aee37d419b8c8119221bec6fec5191b9937d636f8dbf1cbe396c6c2851922fe11546764d778dbe38b46dc8e390a321bec6784c69a4b2057c0e681cf0012039c06d806d25d6058417886f7066e31a42a887c498d30bdc554cd9122fe39d23e2ce710df6379237bce5b1b0a154455442f19b0e35cc8bf8dc682c335f471a855122fe38ca0afc00901ca038c0368def02be470c6f8415f8012038c06d8d7701ce37ec8bf806d25d637b492c82f11bfd0026036824301aa1b7c0af80091bbe44947068d788013057c121806d25d6477c0da80d500be058400481cd039e1e743e280c30e7e1d0c42288290eba1e2c3f688111c3e3834634816b1bfa1bda634c6df1c3e449436a8e3f1c1637d4082816f066e0ce469f8e590c2a34cc22b8d13002e0eb41d7856b0dea31a41334e0b9b9a382c72f4e3f8dbe1b5469d8e2d230a36e471c86fb0a36344a70fcdc31c62395c705c105066e05ba6fec16b02da041419b8dbe9beb36fc6e28361989e34ca004c06d25d6) (q (ReplayFast.packedGroup 6 0x82413a8247005200cc17582f3027a37322edc2f32319175e2eb8e67094249ec73445d78952128c93d8e6c86bf0acc15e8e1885db017c7108e3101161d32121d27b048505a6082816185e6491a012c02500120bb40b0864d02d20d7c07180db01ce1bdc53d82fa86bf058401282ed0c9a05a46c382bb011a4cac0e1808100be1b7c061873d10861cc41af82fb1c7a19bc72d8ad50ded0eae13d8aa086bf0094995808103860584176864d02d2361c15d805f01861d0441a87e30e7a210c3fc8009060e0d7c1d58009060e1b7c89286e71ce63274649854f8c82152620d808d00be1b7c659435f80120c1c04081c3057615242a7816306720d7c1d5ce5b2386393a1afc05f01861cf442187710dbe44940048c8500be030c39e88430ee21fe43a088350fc60d7c20d83ab0bb6175c34586d50dce19043348ccf21ee1a8469f8d2f238614fc36743ab8836017c061873d10861dc43fc8741106a1f8c1af8745102620ac36a870f07560fec1b88d3f0ada07ac8d68d3686bf002418385711ce6396c1b58a7b06e207aa0b4c1c301020cdc0b480db01ce350c5544169857209741af81691a871bec59c4cb3992a0fec1d1856d1913463c2324169a6560ae402f80c30e8220d43f1873d10861fe439886df224a39ac7238c8902d22ce2644c08d0dbe2aa473a8ad584f612d4550ccb31a550d7e995805f01861d0c41487c715421bec1b1835f05d60dc403486eb0dd20b54078915b05560b3a550c009060e4cac02f80c30e8620a43e38741106a1f8c39e88430ff201a436f91251cd639d40b4836306be0bac1b8870f0b9e0962387c05f01861d0441a87e3011a1b7c64a83a31bca119a326c2ed0012193438780e301ca036c07386f715aa29ee18391ad1bf51c3e0b080250c9a1b7c17691252656070c0408a7b0e1e4cac04081c31b0e0aec02f80c30e8220d43c18aa1253e3872387cd871cae38843878e4094f700949958081038605843268d870576017c0618741106a1e0c3f1873d10861fe434586df05da449434985f900120c1c6448e7314f6350a649ce57235a37dc2d18c9294f702040e182bb00be030c2a4854f02c60ce47378a7a9ce71b7c892800902d2395c1b583831c9532266448e689cdf1cf44218771001239bc642ce57190a46b42c88df694f7002470e8a7b06d539be3a2881310561d0441a87830fc60aec004805f0daa08342ee83ab049e34fc72fc2eb06dd0c1e04686df060d322615d800900be389472d820d0bba0dbc175824e990b395c1b591ad06e207ac6fb464d804a1a2c36f82ed224a1a4c2fc81610386020419b864d0df6350a5f2c3b315a703c424e464d8c9a036c0738aa88c9b389c10682b90dbe4494046932b00be030c39e873f0e82210c42288350e4a1fe43c587e304ca1934723858b04f60ecc6c8848908c9193636f91251cd602349958009167205a473a8307896a03e4107c20f08cd05a602f841b011a1b7c2bd857107ee13441d1846908c9058617680252656070c040800902d2361c18392eb17ca38b41b7836b05f60584175831506e246b46dc8ded020a146461d924702c632143298c88860f0c1c01281691b0e0bb400481610c9a0bd415a82bf06d6386453dc3831c35193636f808d04ea00dc232846908ce12d413882770d16449434985f92656070c040805f01861cf442187311a5629ec24480a50c9a190c3238c9702c62b4a6c3d14b1cbd0c1e0b486df05da4494012932b0386020402f8e391c2e38b415f8161241e1d44004836f05d638ec6dc83071c552b56634917f1c891936374849d014a361c56a458b80be39ac732804322cd05a6176808d004a4cac0e1808100be1b7c0b0858b00d24bac5f28c6f018605a487f84b51c5e19342334169a5d631bc04685490a9e1b7c71a8713019605a2389d2eb1c6a4cac04081c300be31bc061874310521f1c71c86fb0e262b6470fd2eb18de24ac1af4713a5d638d499580810386017c63780c30e8a204c415874310521f1c3a088350fc638e437d8d3b0daa0cd41d585cf0e262b663378e288e2701a412c82eb24010eae32c862307550586046800901b2039406d80e702c209d401480d7096a391497b8d8e8b1700941a582f50d161b7c17691250d2617e4046932b0386020402f80c30e7a210c398858b0df61c4c1388275006e119c23284b515b2361e0b18d43993a190464c4d2b807a025a56cc46904ee017c061873d10861cc434586930bf2026453d80a515ab2b643208ad494f7363c6bd8d89083617740a047138df60094995808103860d2c17a805f01861d0441a87e30e7a210c398868b0dbe0bb489286930bf202342a4854f0daa2f9469d8e170bba34ac64c8163066a188c1d58e3502c212d401e8cb301290eae02f841b192a0fec1d591728b17023404086df1c7209c413a8277006e08542328e1508d246d402080971b210bb62c580250aa239c42a4854f2656070c040800900be350c71982bb1c3e1c4c72c836f05d6255c061873f0e821d0c422883510521e2c3a887830f8e361c176495781c6039453d8df88e2738cc19b86fb12ae254c06b80f90e25387e01285511ce2350c71982bb2656070c040805f0196387c06180e301ca37e472182d50726393270fc0250aa239c46a18e330576162c0e1800900be1d0441a87510f061f1472c836f05d639747118d879b0e) (ReplayFast.packedGroup 6 0x30c39e88430e621c943bc8e2f1b1212dc73a86fb19220cdc71a8ad525ce09d4138803d1c220084019820704ee4c4c1178093024606040958daa9c5f009436f86930d160fac2fc8e2f1ca7389c37d85d11a2138be01286df1c5e38de2ee919a9c5f0704040805f01861cfc42287ed0f161d7401280090dbe1b546a38e750c9a12d43e28337189e323c648816d02de114c30786170df237ae2b58109020e43da662c0d30382083c01280810012017c34b868b097a12e425f8e6d1c4a39a415e80c30e7e1d0442288350eba1f8c63f91fb1b8e45ac885831d0285329e42287ec8807022c06b4269811a118a121c05f0836329a107c0250102017c36f820f048612942018e57038601ac8928e590cc20bd46c380c30e7a1cfc42188450e4a1fb43f483a304d24672201c243041e009433082f5238e1b7c89280810382017c0618025198a100c6f5833719221bec0e08081004a1cfc422875d066e05bc07e806b001204fc7054deb8e8620a4408873f108a1fb40e08025010237ac3264403881a01ac1d18402998b1b7c39f88450eba070401280812362331419b8c9102da060437d800905f2463c7294cc58dbe44943a1882910221cfc42287ed03820094040864d0df6160c662858d1c5e0dd426684529c5f461471b8453087211ac717518f81ea463a8e3c6df0d261a2c73585f90df6487c68851b580be030c39e88430e4a01dc00283f08487083c012808100be1b7c36a80cf093e090c69f8e570386449425f8e5905ea361c061873d0e7e210c42287310eba1e2c3f687e9000e005400b83ad075e05bc8da8e2d06721854689826708ae1bd431a91bf88da43da8dad2f704e2361413b8471012d1fa669984531c5a11c497b8d848487127c10780250102017c36f81c104860bd4061873f0e86211441487ed1022362489291bf1a721fa46d28deb89861b7c37486fb0b0613242298cd5230a4bdc24c47e9841e017c0128243093e02040e082f501863624004873f108a1d743a1882910221b7c89287e9237e10343a088350f06034c1d18017080e173c1244d398e7e21143c5875d038202043c4864d189e46d23f4c1c1093e020436f86d51a72388c71386fb1a26160c2c385910a3637ac3f48db6a37f1b7c01291b1236a1bec6898cc50802190468851b58e7e21143f6875d0382127c06580cf004a02043c4864d08a60cdc234846b08e205b47328d910302014c05445858df616128d8c73d10861c948cec05f000e01da8c7c39303f5398668486431a09362601286df1cd624d637d8b868487070424f80cf010212f425f8e671c420af4061873d0e7e210c42287310eba1e2c3f6824308a6001c6278e3125ee09c46c48277012d090e15e80cb019e0204234846b08e239846c492f700a638c449a80aa841f009436f86930d160fac12186610bf2083c1face1d1a1e361a107c2430cc20bd420d84a30102002402f86df0382030c3a088350fc6329c8c780f507ea023410743f58e8220d43f1873f108a1fb434583eb0d2617e4251802501020fd464a919d245217742298d3308e2385c97b8d7aa33b1d0441a87e30946009434583eb0d2617e41fa8c950baa389a1fac6df07520fd4738919b8df634428c7c05f0946106c1f586610e8220d43f18ca70e7e21143f6875d0e7a210c39281c10d161a4c2fc80250dbe0be48c7808d08ce0e8c9108c94a31f130c37385a30836128c1f580250102463c64a92290c82116217cc4c30dce168c01286df1bfe19342c882f8a31f0094040805f0dbe001c00a83a907ea01d40b58df903be340a653c3eb07ee0fec1d183a91ce648a4738424387d6009436f86930d16090c70e81c3194e45ce6c3916d8bf2343e2ee8d110c86343a653c4a3004a020402f84bd1cb20ea4653916998fe320a653c7e10fc6211441a87ed0e82114c0618471056e32266c292f71c59090e20d84a307d6130c040800900be070412182f50982030c39e873f108621143fc875d22da329c8b480d3019e1b7c09f87e9006a161c644516981a600940049168994f02040e0805f01861d0c41488110e7e21143ae80cf004a05746538dfd04ea146410386691b6d45b63a088350fc61cfc422875d0e7a210c3fc87250382032c067841b09460094040800900be1b7c1fb83fb0746001c00a846500ea05bc0b58469066e0604268864d0b0e077c2ee81fd1bd5090e0e080d3019e128c040800900be090c8b680c305720af470b851904ea36dc019813e8fd3032c06986970d16050c10183930639090e25e81c1019e106c251808100be45cc06182b9057a090c70b83a925ee09c41fb8d7b04ee1fa423892bf1a5545ce02f873f0e82211441a875d0fc6459c1fb516d897a128c39f8741108a20d43ae87e322ce31fc64a516b81a645a609f8de98382033c040803301fa042c13a816f02d60cdc6f45167838200940408015075205bc19b8242a2cb19846c3515b8186479c09a515982ba06dc9178df31cef0c541b74e738dbe39be04684669a87458c06b4d378cde3902659c66f1c79324e6fc8c3b1b89321615a82bf1c312b6603480d695ab363c97b8e3495a738e497b8d909553109c2684aa1811a1b7c23383b30056118c374830715a6035a0b4c1c1010205a23a6c0cb05a11bde56c8e348cd3017c2ee83f08c9b1d0441a87831c72022c8e58e2706960bd4004805f25a2))))) (q (q (q (ReplayFast.packedGroup 6 0x30c39f88450fda0ebc040805f03164bac12d82f90cc2075c0618069004a002436f8335075b0cdc64889450df6035c07c8e7485f3096c0c592eb004a0204004805f05f2075c061873f108a1fb41d683af9c5a396c6c383070fd239621d6c08100be030c39f88450fda1e2c3ae80cb04b6062c034802500121b7c36a8335066e323c6488e0702de05b437d86f91cca00540098109020e351c73a90ff04ca1f143148617198a114a19ac7431052204439f88450fda096c0c592eb004a020400486df0daa193471a8d3b0df616141838c911a26160c28b85131c660cd4308860b0752114c2b390f685f3020436f86d5097a12e47368e5b1a8a38d41d482b9066e030c6478c910e7e183c30b86f9108a1d743f6816f1b0605b212dc1c304b6062c004836f062a0bac8e191ad06960ebc97589bf22c9096e040805f075e062c12d879d01861cfc42287ed25d6009436f86d508da0be41d6425b875e062c9758069004a020402f86df08da075c061873f108a1fb417c8e2d1b0e1fa472c808d04b50be61d7818b25d601a4012815d00121b7c17c80f501ae25144e686fb26090be63a188291022062c97580250dbe0be437d8c910b060cdc2c88dec88db19841d7c18b25d600241d7834b235a0dbc8e1915905d60c5423686f5137e452a673cdc3186a37da4dfc08100be38ac15d80c30e8220d43a88dbd25be05346f846f5897e392a236c3af031600241b78315069646b48ac91c325d61bd4236914a8fd30ea4699464f87ee00541d481391b8911b620d80250102017c23682bb01861d0441a87e323d21b7c32746f5875e062c004836f062a130c8d686e70b460d2c8ac92eb004a020402f86df08da1bd4061871304c6344c682857719d91c4e36f8c91191615dc64046f5897a0ebc0c5800906de0c541a591ad22b2017c3a088350ea211bc6fc8dc5029a041428c813488df1d0441a87e322d111b626186e70b461b7c6f68db90b22146467343af83861c4c0c592eb137e075c012808100be1b7c36a80c30e7e21143f68d39075b34fc7168e571b0e449472c86150fd2323c6898457075a0ebc19c86f508da11bc87b4d3983164bac4df81d70102017c06187431052204439f88450eba1c4c06580250012146c69c4c73991e190c648451ba5d601a404086df0daa1bec6488d130b060cdc2c38591230a34ec28d8ded1b7204fc0fe80fd24611c4e0c580090e2607040df8da51b7d1c4e0c592eb137e075c20d89bf03160094040800900be030c3a088350fc61c4c6c38c731b4b36947244c738dbe36fc28c864f99da0fec3278cf08e27020402f80c309860fac260841b0196033c0c58069004a1b7c38983371922381c63986fb1cca0ecc1ec84648e271d0c41488110986062c012864d0df616142c185130b121c4a6d2c0690612094c0198144937f062c97580250102017c36f86d5097a12fc0e189bf1cae35047188e67066e0ae46478c910186183c30b86f90e7e21143ae878b0fda05b40b78c4f1b0737ac22949bf8102017c6c180c3137e369415c8e489b4b062c97589bf1c55360e25e820e937f12f4065818b25d6020402f89bf041e030c8848df3057237b24dfc4c303164bac012808100be1b9c0ec85a3041e030c2c886df19163424682826306b638b2107cc7f0e8220d43f1873f108a1d746418c9522ce39620c5c747031600241b5838322c6009436f820f1b0626fc71280f9060e198406b8e232296022c4e186151c2d26fe0c58025041e360c330914b00120dac1c191630dbe26fc7258e4f224a03e472680d70116270c30a8e2a937f360c107818b00120dac1c19163004a1b7c349868b07d619848a585f90bba393c4df80f901ad360e107818b069636948b2420f8386083c0c5800906d60e0c6c18e4b096e393a107c18b041e452c6d2ce2f098646b437385a31b4938be004836b070646b46f84da5804a1b7c2c88e609b07083c0c5914b00120dac1c18e1b0012062c1b782eb0102017c15f85dd1949083e004818b06d60e0c25c820f1c9d32968f180c2841f062c0e184bf00120dac1c18e4b031600241b58383041e386a3bcc2b722e9083e0c584bd00120dac1c18081041e0adc63f8e4d0752320c004836b0706009404087e1108a1fb422984711c564bdc6c1420f80120dbc175805f01861d0441a87e30f0631fc64a8017049d062e107818b1cb603e401280090dbe1de43308d87194a395c03591251b13396439480d6998b15ac87b47298dbe022c39489c2994b361c70e8c8d8dbe1a4c34583eb22d91de6107818b1cb6387401286df0d261a2c25b84b922e6395a0c5c18b0e8f4914995418b841e009400486df0ef219840c58e251c4e1bec07c89c906eb273406b418b8382020402f820f0ef2198417a80c3004a1b7c0c583eb0e8e369436f912507d607040408c8d06ea4612646c06b004a002436f86fb139a035c0ae86eb01f203c407a8ad5194a37ea3a3c1c10102017c061873f108a1fb43c5875d004a1b7c73a864d0f1203e419b820d189e114c4a2816d04ca11a4048818104ee02b46c8418b85ea083c01286df0d261a2c2fc91c71a1e1cfc422878b0eba070401280810dbe1b546a38e750c9a03e419b820d191e32440b6816f04ca323437c87470202042408382770c52176487b8dad0316473c6c847798382083c012808100be1b7c0678cc505ea) (q (ReplayFast.packedGroup 6 0x70423780250fbe4bac107446f8316041c93d8e44841f083c7144107894a041a0afc33705e63092084c6df23a1041e0c5810702120bec8bb866f02be062c083810905f645dc69b86f70102017c70c846f0a37070c061446f8012017c3a088350f0611bc714808b04ea0dbc103914c88df1b7c8928e43004a0bb630a8b8282130424337810705da4bac0eb808100be00940af81090f8a0704061873f108a1fb43c5875d0e7a210c392815d08dd0bb60e1810702121f14084866f0c9e022c08382f50102017c061873d10861c940af810905da01ac28d87891c4e1d1c03b840d084e1e3c73247478102017c061873f108a1fb43ae80250076001c0018005007a114c0b586f51b2211a40c08277015d193e08382f50c9e042228dc109020e1d1c97581d70f8a0704040805f01861d0c41488110e7e21143f6878b0eba1cf4421872525d6032c083815f004a0574004851b08dd1d1e0e1810702120bd43e28107019e193c13a8271040e09dc37a866f1c4d1bd6040805f01861d0441a8783004a45c412382eb0e0d193e040805f01861cfc42287ed0f161d7439e88430e4a041c0af802502ba19bc237c7891c724c14627864f0996114a176c66f1cd504260c58107004a38f4723846f0316022c8e58e1905820704012808100be1b7c13a82070df6487c1f8410782be0024083836f0212198418286f48213062c1d6866100120dbc175808100be12fc71082b1038649a406192631c61041e0af818b004a020402f86df0daa1d1c17692eb0cc21c3425e84bf038635047338e571c62030c19b873f191e3244422860f0c2e1be43ae878b0fda313c0b784530212041c8df42ed82be1984040805f097e070c7108e57057a030c3a088350f0631fc710805f23fe0bb23a3c18b075b3904121c4bf0cc1057e0c580250dbe1a4c34583eb0e8e057c17d91770bf219bc6878e1882bf070c3a3815f25d600940c583ac82bf062c3a3815f004a020402f82f50486030c0e08cb31b0d090e17a841b0e7a1d0442188350e4a1f8c3c182430fbe19bc6fe80670012017c7138dfd00ee001470782468fbf0fac34586930bf21b7c71e8e191c6e391a3a3c15f0cc1083e040805f03164d24061873f108a1d7412e802500121b7c976894102de03f4082874682bf062c012815f25d6083c17d846f0fbe07043e247df804a062c0af92eb041e0bec1d6c46f03ae106c040805f01861cf439f8843108a1c943ae83ad0c9e0cdc3e2c66f1b0d193e012808100be05bc001807688df1b7c9768c731c8d0eb6714866f1c71083e0e184bd02be4bac20d818b004a002402f86df041e0dbc1758315075a11bc157858b19da098c640446f8836020402f80c30e8220d43f187510c9e11bc6ca458b8a3236ea1d6c3eb1c6636e41d48e3b0a321d5c97d83f6841f12f40c5808100be0eb425e815f25d6062c040805f1c5a38a4159820e82bf070c0c5815f0dee0204004805f0186162c3a088350f061f141b7917705d6499494f47c58316057c37b858b083609740c586f7004a1f1470e8dc11c4d1f16040805f01861cfc422875d0e7a210c392802502ba46d403b85dd0006361c982816e8f3b38f46e08e468def0bd464291768b171ba4375818b019e130c0af86f704e209d410a82ad006e0fac040805f01861cf442187250f3a13041f586df08ca1224337858a8def1bdc71c479d9c32381472382090cd1057e0e1815e85f3033c13a8271040e09dc88d415f83160be412e815f0ca7474c15b8e1882bf0be4004815f06de0bac25e808100be030c3a088350f0611bc72e8e2288df020402f846f01850be60af84bd019e106c0c5808100be0be413a8033042a194c3ce82b11c46380402080770e4a210c3ef91688f3b034c0c5800900be390c70283a9008201dc39288430fbe0fdc28c8747827e36ea329c0cf083600241b5837105f209c413b805f01861d0441a878322e200241b782eb019e47cc70c42f99c52385c15882f886eb0cdc596415f897a033c20d818b0102017c329837504ea08543a38e1d1c7a3824158815e8e8f062c040805f06be083a329c4bd0316020402f83ada692083e10780c286eb062c0408e291c5a385c15982f998fe46d20c5c7470315096e24f84a3094e12843c48e0d1542399a0c5c1c304b6062c9758069004a02040ae800900be1bac36f82f906ea46b41b5836f06e20bac18a86530cc2452c3ce82bb01861d0441a8751075a03e418380d7010e270c0d78615115a37e40c28d8a8f3b002471a8ded1b7203e40a6810501ae49f404381851af9194e040805f075e182c15d80c30e8220d43a883ad096e339a1d6c05f1bf630d46e3437585f2096c0c592eb00d20094004864d0cc2194c1d683748ca7396c6c380f9060e36221d6c6df07590dd636f8e391c5a38d437d80f906e919361d7860b1b82184672d84b71cad182e19a8e75096e39aa1d7ce35096e38c219ac4b9097e39a217cc02500120be41b782eb066a19841d7433585f2062c004836f062a0bac8d6825b25d6009419a83afa2960ebc305446d88da030a305c2f9031600241b7831504b64bac012808100be371c6dc83070576371406187e908db329c39f43af81021b7c082851919da33c43299246866b020436f86e70972168c71a8dc70e26041428c8ced04c6491a17cc25b03164bac01280810012017c17c866103ae) (ReplayFast.packedGroup 6 0x72425e849f019e49ec19a80090dbe11bc71182ed1bc20af404182f088df072424f80cf00121b7c237817f006609d437a82b90e530af470b46f5a4f6193e19a820e88df004c0e4849f24f60cd46e982bd041d096e93d83350026002437586df04b6376c72d8089234a05fc013810d06c2004c94d8ddb0dbe0224004817f021a368c0a492812526017c24f84bd097e39642378e568c2302248d2817f004e04341b0c61101ad096e93d833504b6198219ac0130012038c06d80e71bf6363c8ca8de284b7004c0e484bf097a127c06980cf04b60ae4041927b0012017c36f80c30e8220d43a883350c920d846f1824102fe371c07e810d0c9b14648bd8daa8c93004c004805f0dbe377c120817f1b8600cc07e810d1b4e0524228c55302650d86009800900be1b7c1078de1048205fc6e280fd021a14648bd8da8866b096c04182b90392127c02f80c30e7e211438584bf097a033c93d845106c20cd473644518106004c949800900be1b7c6ef8e211cce05fc106845101fa043400c803f1b4d0d8600981c9097a127c06780090dbe083c6f08e2305e309040bf8dc501fa0bcc5a3425ba4f6004c00486eb0dbe0d8417892eb1c6a375412d8089234a05fc086851b15b2184607880f50365146e0098dd5048236e436f8089001205fc0868d9d029200fc949805f097a12fc17682f908df11441fac41b0a3201d41fb83aba3661c921bac01300121b7c6ed8e2d04cb022413242f18cc20d8406784bd097e0bc417c82ed03920af419a436181b6039c56a4335810a127c009805f01861d0441a87e3041e378c63f824123f6371a17cc01300121b7c6ef82651c610bc600980090dbe374c1328e1685db004c00486df1bc238cc132d1f502fd083e63f802580be021438a8c828027002436f80250026036407180e501ce083c1328c691bde3914043917f12ae09f48a5846f05e2390213ec4b9233e350a132c20f0026038c717420f80260394012820f04fa1e7413e8009004a004c07280db01ce083c13286df060e0be46c382ed1cb10be636f802506ea09f6012801301ca083c36f827d1c7a24d4723427d804a004c06d820f0dbe2b4c49a8c8884cb391472d8e751b822b52107d27b0026039c06d80e5004a1b7c7228e5b06ea2b52083c7070c91004e009932b248a004e0128013020e452c36f8b870c862e0a0c5c05f05f1041e009810700120dbc107818b055e099493d82eb0102389418a86611b8e0cd408281bf168d0996107818b055e0024009836f05d6020402f91750f0e204c3a2851a8317083c083801324f602b6004836f05d60dac1b8805f1c6a022c8e5918104ea389413b82070562446a009c20f020e062c012808100be1b7c0e1836125d61c34061873f108a1d743c587ed04fa0fd413280131cb6361c72b91251cb21ca430a8d3308ae005400b846902d6099c0c0827704f6361407980ac80271c340e18081002509961fa827d020e070c040805f041e062c1b092eb0e1a030c39f88450fda1cf44218731004a1b7c1328e5b1b0e1fa472c808d22fe12d41d58d8484cb0fd413e81070386020402f820f03160d84975870d01861cfc422878b0eba0094009c6df066e25140b7816d002604040c0826504ee09ec13c86111b8236b46c88e1500aa1e3a308c6df1922323c3218e7487eb09f4107836125d619b471c427d820e070c040805f041e062c1b092eb0e1a030c39f88450f161d741fa86111cb612e43328e0d0b9e09f472b4611820e009404086df066e25140b7816d002604040c0826504ee09ec13c927b1b56363c708866100aa032c05343f5a5d638d425c86651c1a173c13e8e3086c3041c0e1820f004a020402f86df0dea0bd4061873f0e82211441a875d0f161fb43c183f506c2184472d8e571c3a361c8928e5923fe34cc2e783a722023952308c025020e097432682f50386020436f8337191e05bc009826504f648ec308924f1c4d18460e18081004a0cdc0b780fd0dbe2504648800900be45d48ff82eb0c8e04f4705436187ea041c0e1808100be1bd417a80c30e7a210c39283611cb6395c308806b226a440472a804315410d8637a802506c2193c7134361820e070c040805f0dea0bd410780250fbe0d844df4aa180ee103420449bf87ea1bd410781070316009400486eb0dbe1b9c71c8e310c9a01ac37d89cd01ae03dc1ce8bc31bd91f7e36f8e351cea48843e2c08b01861cf44218799194a0fc417582070e0e09cc13b82c886c3022c1b0820e8f1f03cc05343f58d161bd434983eb0bf2009436f83f5004a1bd4345869307d617e436f8e530dea070c17a80810a96083a1b0c27506c209c237ac1c30dea1e3c0c59349041e0094040805f0dbe030c39f88450eba1e2c3e28e1d066e25140b7816d00260604132827704f609e46bd921d1c011f163a088350f0612e402f928a8f1f041c01286df06ea396a37ad27b0de91d1e23484e28deb083c0838e251c6a396c15e808b04ea09c40e08361840e09dc37a420f820e062c01280090dbe391410783611c8e11bc720810905e312dc17882ed1c5111be17d8e19191a391a1b0c20f0696041c0c58e450c7e12e48b2420f83160094040805f1c7a07042378e470582030c39f88450eba1e2c3f6820f02121d1c97583611c511d1e71e8e47004a193e37d86df1a261a4c34586410be23442107c18b1c7a))) (q (ReplayFast.packedGroup 6 0x30c39e88430e4a0ebc1078e231b8a096c6d443af866a38946e38dab04b70524916420f893e00941af81c90972193a0b2c013039212e419a84bf093e375c6f08de31bbe0acc107402580264a4c004805f0dbe096c0128ddb2536361c044817f250200d40868da30292059404182bb0c2a396489284671cae127c25a83351cb6106c0e3916e82cb0dd4012c25b00121b7c3748165004a4bac1ad846f060e130c046846308ce2f9456c402582ca004c00486df004a0ebc046912508ce377c01a817e875f096c17a816500120d6c1d7460b8dbe0224004817f021a03f4120929300be021425686151c2e36746dc814905e604cc3a988290e86030c07180db1bda46546be451783921b7c044800902fe043407e824100be38e42a7808326561d4c41487430a2e030a1d7c0132526017c6f38dd31bc20c1c04284ad25ce4bdc6e88d750392082406d864107e10096345825b0d260fac2fc82f502ca004c004805f0dbe0724012844b011a119c01a83a3076645446ee8de72446105425886fb07f227ac3f188350e82030c06d833522fe35d2012c25b02ca0024012835b075d162636f8089001205fc07e8241039237346fe8e2705e6491c28bc0e301b6145a1d7c68b0d260fac2fc80130012378c6f38dd3060e03e437d85dd011627a406b402584b6072417a816500120d6c07383eb0e32004c6f38dd31bc21774012435b8dd61b7c3084307802634f20b2c25b2526002436f816503920d6c9758c6f060e182c1d786150b12399c25b8e6c860f034c12d92eb08de090436f80cf001205fc01980fd234a060424f86970d16094c175831f0c1a0c1c19a8dc71c6a146404192468c1b032c949910b05aa0dc42c2860d0c2a324a306cdcd187637fa2c2cdb9187637b2237c013252600246f18de7060e49e21adc01302ca0724067825b2526002436f82f506b6182c237824102fe00cc07e810d04ea0ebc30a85850b1344941838e688b0b161419a84b71ccd11be6f184b71bbd0d6e345825b0d260fac2fc8165002600241ad83071cea378c71285dd04821bec6e3851919f90d6e0e4825b05ea033c94980090dbe1a5c345835b048205fc192803301fa043413a858501c6036c1b085170c2a37e48ca8d8a86c31a2c34983eb0bf211bc1b0435b893e033c00992931bce374c6f09279010a4bdc13a8d75040e036c3344165819e096c00486df02ca07242c492eb18de0d6c120817f021a4bac63781c901ce127c02f860d0106030c39e88430e4a19ac073805f1b9a36b401f8149086601d2306c66b1c7116260b281c904b60bd4073849f019e002402f86df06b609040bf803301fa043413a8585089644948c28e211b86369c04182f3029236622c2c49f2526017c260808301861d0441a87510a9e18547118dc502c236a22a7c05f1b9a36b40b08e268983127c067805f05da385c6dc808505e6030c8f3925e86b7039c24f80cf00264a4c02f86df1bbe379c89292791bc24b9c97b8271010a37446ba8277018601042389211012d0bc620d80e7093e033c02f802505da37146d48083007e05248b741658d2e1a2c12d835b0482026406986df019e00240bf803304aa094c18f85cf04ea31bc20d80e7093e017c0e481651aee020c061873d0e82210c41a87250fc60fe4003910b02f601d20b2c4c307d613040e480cf0dbe00241ad817f006609d463780e7093e017c17880cf0dbe00241ad817f006609d463780e7093e0724012824107d6130c26080fd1c7205946dc86fb072614644d8870e8a9307146e68dc507eb18546dc416185e6497204cc2410d2e1a2c19283eb0d2617e406786df001205fc019827518de03f401a91a50302106c07384c3093e4a4c02f81c90982119423481611aee020c061873d10861cc43fc84d10b0e1644389826101320fd432085179bfe46546c843f58dbe34442bb8cea82c331bc20d80e72526017c1fa846f0106030c39e8741108620d43fc87e309a2153c2b68dcd02c2389a237ce390bba385a1fac3eb0d161a4c2fc8c6f01ce017c1b082f181060bc21b0ce391c2e36e437d82f318c50d6e073849f0196004c949805f0daa34d46f382c106b64bac8ef8dd524f2184c30681c901861bec39e87410e86210c41a88290ff21f8c3e388110a9e387c2c185850666162428b851321ed0d6e0098de707d61b7c349868b0bf2374c2ee919b05f3004c6f38dd30bba0fac34586930bf20b0407384c3093e017c0e484c10df627ac178c0c30e7a1d0442188350ff21f8c2a4425b8026002437586df24f60cd412d8ddb1cb602248d2817f004e04341b080132536376c36f8089001205fc0868da302924a0402f849f097a12fc72c8e5707520fd212dc66104b649ec19a801300121b7c067849f097a072417c82f11bc639b4120817f010a371c07e851919e232041ad846e85f3004c0e484bf093e034c067927b066a002402f86df05f2377c04182b9048205fc0618dc301fa04343a08da7106a05243a881330c920bcc71042f18026072425e849f019e096c93d833500121b7c17882ed1bc2020c15c824102fe371407e851919e23204237c359248d0bc617892eb0392127c06980cf24f60cd4004805f0dbe11bc120817f006603f408682550b9e320c01287e5057220a46dc8d9d0ea61bd628c917a88df0bc497580130392127c93d83351baa0ae410742f18026) (q (ReplayFast.packedGroup 6 0x94004836f060a004c94b420f8dbe0224004817f01fa00cc8d28181004a0dbc18a82eb06d60dc4975806900be46b41ad817b0b0a032c24f8083234e030c1078db285ef009404c82f580120bc61b783050026376204cc0250d2e1a2c04c81d70482096c96c928507060c820ebc0e501c6009400992b91b9d026601280090dbe1a5c345809906d60dbc1b882eb03ae022412091a502fe48ac1908181006603f41c182750ca616120ebc02500120dac0098dd305624a346eb40998132009494981d70c8a452a0ebd24501330264084c6df011200240bf80fd006646940c08241004a017c1b5836f245609d41b882eb02f6161404180c30e7a1d0442188350ee21d440f381331b65026603980250696004c6eb8de11ba6026424f84ad22c902660098de1010a0094004805f018649a43a08dd5106a1e0c912836e80e7009400980090d2e1a2c1b5836f07064a5419040258026002402f86df004a01cc6ed8e3d25360224120817f04b600cc01a80fd021a026472c912508ce395c24f84bd096a0dd413a81d71b0e020c0e382f90185026600980732536376c36f8089001205fc0868da3029203f40138033004a096c9498085013238749758e2d075e18546c38109038e059602f820f0185042624f84a91c1a395a04cc01300e64a6c0e3802500e638f4009929b1bb61b7c044800902fe04346d1814904b648b439288430e7a0ac4042805f262101ce0128073013201a497583af1cc6072436f9125011a112c009800902ca1e240848ddf02fe00d423384b50cde39a20b2c6df011a002402f82f102ca46940bf825b006a03f4086846708ca127c25a82f505ee0be4061808300fe36e46be919523890be602f8741106a1d44337864d1b8d0bde02f8e391b9a36b473a8083007e052495642f583024a4c6dd858b1b3e38a47238e450df60bdc01f81490106106c13092e317b202946c041658026017c6eb8daf23be379c07284b101861d0441a87e302ca316c73942f1801209040b28e73006a04fa0b2c0131bce375c25a91e481330724012835f0dbe01cc892808d0896004c00480990212377c71080e5048205fc086846281330094039835f02c21b7c04680090d2e1a2c0b2824102fe0c9401a8467013212d46e38e251cea0bcc37d8519189905961af81610896004c02f8de71bae374c91184b101ca0d440b28e730766377420a91b50e12003c12441658026379c258844b2446374c36f91250d161a4c2fc84b50a8e378c17c89bc82c31b7c89280130012017c25e8e3f1ce600d41d991511bba375c6ef8dd31baa010c20a80e500ee1c94421877f251501ce949816502c24bac18382410a9205940b092eb060e1b7c044800902fe043407e8033004a096c1208c6f00be01cc6e28da91c66052404182f12656030a178c069041f017c3a088350ea21142039c16502c24bac18386df011200240bf810d01fa00cc012825b048231bc02f808526224a4c975836100d2017c3a088350ea201cc30a855324bd01ce39e88430e4a017c6d6803f00e505860e4802502ca083c17a82f10dbe0224004817f021a096c120846f02ca0bd4012820f05e2090434b868b064a0fd42559287010a1b7c044800902fe043407e825b0482017c061873d0e82210c41a87250ea2153c0b08517267636dc6cd8073829201ca28bc08500be030c3a088350f061cf4421873104ee4a4c8b886410e0e0fc4126844f000a082417980971b6a0a446b9416180be36ec6cf81611c310fd6305851685e3004c6f383071bae37846ef8dd3010a12b40e480e500264a4c02f82f11b5e0bcc3208ca485e3022c8fa800900d604fa107c165004a4a4c10792eb060e090412d854918de0c1c36f8089001205fc08680fd04820fac38c929300be0bc404280c30e8220d43a8836107ea18546fe917b1b590fd602f86f51b390d861fa8dcc85e3017c7198dc51b52020c0a4851922b5083e0e4816505ea009430680890482096c36f800902fe03f408683eb0e32017c30880c30e8220d43a882f102ca009417a860d0482184436f8089001205fc07e86970d160c9412d83eb0e32083c1b0928704ee1622308c68b07d61a4c2fc80851ce237149148519134916261f5868b0d2617e402f858922e2177464b834d19490d86721930d1b76162c0429246841f1834120825b07d61c6402f820f06c2145c041820d24520fc2306c3eb0d161a4c2fc80131bce374c2ee854d8df62e7a2a3c08b00be09d410381c907e105960b2866088c7370c2318da6898315342a390f688df388c6e28da908c70bcc0a4918c84b7002407180e523e231a2107c3a9095202141af86df011200240bf810d01fa090402f80c30e7a1cfc3a08843108a20d4392870b0ea21e0c107825b05e336dc37a8d9a84b71b7c044800902fe043407e824100be083400c803f1b260bcc8ba420f8dbe0224004817f021a09046ce8db904b6385a0b2c0250012017c36f80cf01a6127c25c84bf066a07240b2824102fe00cc07e810d04ea0ebc1078e671b86369c042814901861cf43a08843106a1c943a8922d0266154c710420f804a033c36f800902ca05fc0198275075e043412081c90972034c10782550b9e0bc21d7d3490e1a38a2178c2f11c6a39b472280831af1083e06786df001200940b2817f006609d408680fd0482072425c8335093e017c1af84c10106) (ReplayFast.packedGroup 6 0x246ad92391a9e354c03081c506e600946a580ff028e12ac061873d0e82210c41a87710ea207b4099813505d615b40834025801235646ad8d310dd61b7c36a86e924fe3524154827b17722efc5e28bb50c1e185c012417f8026090434b868b064a1b9c37580ad073a0ca205cc0ff028e04ca056c0ad00d2004c12080890dbe1a5c34580b9039605fc0198e0304a502e605d9293015a4bac00980091aca356405c86151ad5098e1b89322817300246a981bb010a4bac03480890dbe097c93d82630b9e199412a80d5006605fa056c01301121b7c05681cb02fe00cc13a8013015a090434b868b064a00246af81cb232a4a4c12080b902bf00246ae40b98726041c00486e91aae35946a78d5905e6113c30a80b91ad649ec24c40ad8176004c12086970d160c940564143821a00e205cc15f186102b694982410112002436f8d571aca354c6a78063057a02140dd82f3015a35ac25686151ab24a1c97392f704ee35546a480dd008e042422780b8815b0214031800924f6359c05684a101861d0441a878318fe093c103820d04ea3562009c143002602ea0ebc5410d9504f603481cd061204f2009c1d7002509f600491048027004c975809884e3073406b4263801235640568d671ac60ae4250806507521064904425f897e3832009c143002602ea0afc15f069e3112009c01304b6002488286fb0dbe2e1a12dc0091ad5083e0048d648027496437486eb0026083c045827104ea0854156825b01de00a41af81c10102491406b84b9097e480c0c580091aae44148ee8c7f0f89096e009820f011609c413b924506be0704040818b0012355c6a9923900c60dcc8b8420f8132075e0049105066e1b7c596418b8012356a0bdc7430185004e0048d510012357c0048d650d2e1a2c009832502f6002436f8d571a9e35ac88282f30171004e0bd8013039a00243758d6b220a354c6e08d5925ee06bc5638d4882f74964009415f8dbe30a4612844f1841004e009814380123542009c013017700246af4013810202ec009808b04ea00a4138827725ee4b9c0e0815f02c200240a18d6482c303e425b80d6828700246b584ad1aae018c0a1415f81761a2c34985f900121b7c6ab8d6b1ac6441471b40bb8012354433084bf0012357c04080bb24f6004c045827104ee4bdc97392030bae00246b281438012355c6b38d551a920af4023847101c2042697a80968027004c05dc1c30392376a05cc6fb18a5004e00480131aa1009637c83330981004e00980990d2e1a2c19280090dbe355c6a78d5f220a057a009c099002634f400486df1abe35946b583370c2a44146474013802603d403386970d16050c884831c802749ec01280b91bc6373c07580130cc102e6330927b0132009400980b9017639b40758df881770cdc37385a30aa21c4a05cce5b01d637ca056c0091aa603ac6b3409980123562039c0d7005a04fa012c02505720adc70e40258e5238b2009c4bf2406127c8ef80c30e7e1d043a18845106a20a43ae87830f8e004c6f28009004a0bac6a880091abe019c004813d220a37a2012c371097e480c039933f004a374a039c4bf24063874012c20d18fe093a009c73f108a1d747168e331baa15448b54009804a004c004836f060a0dac97586eb0dce01cc05683a1232a46ec04c8ae9254246ba04cc013004a02b4004836f062a02640e38dba815b01cc01291ad017101ce01282f50027009405d80ad011a01cc04c80b1017a009400980090dbe374c6eb81091baa0dac1b7827506e20bac01b818b08cd042603980131ba61b7c05691251bbe112c04c80bf016202f4012929300be1a4c3458e63229617e4911919315de47fc8dd870922fe106c6f140ad815a009405dc241245602e61208099038e06f46d940ad80e6026405880bd004a004c004805f1ba6375c056808b230209d413b836b06de081c8db40ad8026378404c802500120c1c6ea836f05d602ec3c386610cba204c25c84bf0b9e1f9c6f18c831bbd02660128099017202b40848e6305f504260128099017202b4004836f062a0bac1b5837125d6023436f91ad021246940bf820f06b6060407e84bd0b0a0aec8a541098012026401280b905e202b205cc0250012038c07381d714f6096a056c099011a002436f8073015a05fc01a8467093e12f437b8108815b026403986df224a0094009805f0d261a2c6e98ddf1bae0ac40b0914b0bf212c42ee835111d649a204cc0252526002436f809925d60dac1b7837105d60c54056833512ae075c04491a502fe096c0c080fd235a49ec2c28615229502b6012809900120dbc18a830506d64bac03486eb0dbe1b9c17680c105ee02248d29271030205ec17d83a1232a07d406b827d04c602e41578d9d015a146c0a48a0a817302e49498d9f1c5236041d68e45007e052412f841b25c5098e6dd82af1b7105ee36f82f7011200240bf80fd234a0604012927106de0bac1b5837125261bac37391ad02f616140d982bb04c6097c8a58a33142e49ec05285a3146249dc51a42f7804a004c94983071baa0abc1318dd7235a49ec3308de31b9e36bc37384bf0b464d146ef42ed804a0264004836f060a0dac034805f0dd61b7c37382f7011246940bf927101fa083c1d081f501ae127c17c80c30106021417642f9804a00241b7830505d6017c3a088350ea20be46d0813285f3)))) (q (q (ReplayFast.packedGroup 6 0x133423e4c6f810201fc0f1819298d316a430f4c5b80c61f9c903917d241a003c1244455810e1152629c01f046d313e1d884392229311602980a886c70cdc1b14c3580aa08f2619c3a9084230c61fc8c29875601da612c0610a321de48898138984306340494be580860394216807697b3037c2398049012d2f5606f8473009204225e1c043082a0fe45dfc3ab00e9197e25c865e977307440898176968f18ec24d477381261dcc0f44b2d838a0bcc0994ad5821a072c0cb817695a703840248475012d2b1e0bb91a302361562554c0f5061a47f2550c1cd070e080a548c5990de50c0e21d93070606208a53dc1d5027d28d607c82d0946700d4087811105ea17862f085e70d3d0c368e7829d137d0c0e181830d077b0ef41dd869e9417473c0d1829d141528c68c48248942f014c28542f985e60be48c8824694170a6c2cd89bf03fd27a616a89bf872e0e4437949bd896e10123f5c29d0fd5269621d911492af15b40f44941a312091a418c831049524d607c82d491ff1d6c475c0330255215e1c686f290a70bac9294851807a109c23a8075109f4b8404a484d8ac21842138c06704e1212e15d920c909303d42714845874a0fda421c1d500ce49d241ec13f006a445241ac1e9012a1dce9138772906348141fd482f83aa1e52133c27f04cd20ae16c833a905311d404a4823896e44521a8c0ef06a1207e064836a903b0a8414f86f290370ec488a4819806e0fa240bc74505de1c9497d8077000e0fda40ac5190271204e3a291a88fab1f540f44811826a46e40b5480b87620bd2403c029046d2016379863704711ffe10b823e8ff3495403b47f7807e0fd23fac60d0f451fce1d283f88fdb12dc17a47eb892202aa153c4bf01ad0a8e15386f105451f563ea87748fd30fd403a47e383aa494a3efcbdb0b151f76079848f0155099e023820b01261ce413347d98e6a1f563a481248fa719241dbc74106f10ed61db83b50d3d1f2e02882a1092602aa3e4c1c30e891f1e6cb918b0b151f1615887bf81be011c140878a8f5b03dc270479d88f21e5e38986448f2b042c09f435f829a162a1a8c4e706be138a191c04f03460d4218dc31b0d220c8a3c7c24d240a0fe20b2c06902c9002e042800a8f1701fc548410980fe04221f8c06307e11e260318ca48f0f02146bc454b8562152a384c0650e111e0e0dc91d88eff020c96e477d81ce2aa23bdc0850fd105a615e81688ef312ac8fd477780aa447205cc1b90171058603581608edf06e48b0476d894632523b1c07f1a551d7636e92348eb7015411b407780be01da03cc05f00f101d602f807480f7017c03d461d8db2187230fc6d90c3d186e36c861a8c331b6430c45bf8d4616fa123c063048d025e03f809684cf020c133416b810205aa0b7c08102dd0fe603283f8812701fc04943f780ca0fda1fec06507f90fee03283fa82db02040b6424b80c6092a127c063049d09260318248849b018c126413980c204e209ac061026904de0308136826701840994453810a114a22bc08508ad025603f80948ea7133486c42e78d4a0b9a172c6a505c90ba635282e885c71a94171426b810609aa22cc08508b10cee36e833a8aab1b6c2aa43418dba0d0219fc6dd067d0cf636e833c8dfb1b5c37e4751907a206a30bc84b0c2d1d2e41a877c8e9320d43a54745908630ca3a1c8430fd51d063ea87d28e7f1f543df473d8faa1eb2399c7d50f2d1ca63ea876e8e33206440b47179032202a389c8190fed1c3e40c876c8e1b20bc411470b905e1fd2383c82f1039183642b860c8df3215c40f46f78f96205237ac7cb100d1b963e587fe8dab1f2c3ee4689902620aa334c8291021199641488048ca720a43bb460b908a182a327c8450fb11936422877a8c93214c372464590a21b9230bc8490dc9184e42786e48c232134372460d90621a2200cc7170031182e38580188baf018c3bc458b820a01848cc45898d4a4a222c2c6bb2291117e046845e815f021c05740ab810e02aa2bcc06921d9094e034825288c302342304465811a119212bc06904ad0956034825484b301a412c4275811609d2136c08b04d909ce04582728ab71b7c2ad455d8dbe15722acc6df0ab110160358404828b019c0a240a9810e02a2053c087014d04fe033813e8abf02248714179811205e20bbc08902ed05f6044817c8aa71b7c2af440780d6101a204c06b0811153e22580c28a93002492845478772443a28dc06921b5145e0048d68898300246b3446f8012358a233c0091ac1118e0048d5488a300246a7440b801235221fac727108a1d2409243af8c6e1bca1d6c15903d10e7e2d983c08733123c2714375905e1e521b0c0e524590d7e248859a86a303bc04380a9014e07ec1a8863b06860a921adc1cd24a50d4607780870152029c0fe81fb0c760a7c8814335856603a41b982c8866723fc3c543078c76125217cc1c100c60bcc96f42f78af615e43b1836285eb01ac20542f190261f22176c39f0dde0e620bfc57717a9041e3e587f28187057c009838325860daa056c8430eb50096013803304a5004e0af80ad002600240128d651abe02140e591a5032e06048ca82410012356c6a7925b1a92352c1598061038a011406180930e66211439f93108187002413b827b250e3562012c0091abe00246b280ad02fe4bac1d786e70dd60e7400980850482) (q (ReplayFast.packedGroup 6 0x193c3934f5180ce3d42871c41b084e42a286dc6bd064e383a460c43300d6019c4608eaea1b3426c03580670836402c0a6905aa137133c4424bc3874a2f0a848c70705c542361d283c692e30e947f4487590ea25c44cd852f12d125c6292852912e121d644288750a4221f27f4c7270c9e0f1a7c2c6bb0d953df60a8887c9ee73c040a78ea89ea3093c7a88e9100ce3dbe0a38ea89ea3019c764824f849e05340a98f76849f3e4c0a48fcc8273093c8c881389ceb3acc0a38e989ce305247fc4e6d84060d140fe4e6b81a601ac03486bb1cd319842fb4e6786ee39863a0885c9ac30d1c6b0488d829a054c7be4889911a39844444e65818e0b52460c8d902622302730c06b00d239762d885f49cb7034c06384e69cb31cac3f2841b07ee001c03a4e5785620fc2384c70904911ebe3d783789cab1a6434e82249ca7074409f4ac1874a10441fb47f99582148c564450789a21fe43fe4031804600ac018803721be141a727c4bf0809393606a80cb0405392e2448e498766117a723c101031205aa722c2b501be4832721c21d04a539062a8816e9c7b01840e3929c9c77031c06283b300ae00e271cc2b7049d38de02b83e90a02111a71ac19d1ab538ce0cf8d5a9c63325c2d14e2f8df21e8a039c06700e520260348255005e035a0c9c809032511e631a84789c5b1c0c88c47ed888a1fb42244e2b8a7e450a201c1cf080538a62d885c488ff18d404886130e1611fa713c6ed093a16542814e25824e06ca3cbc5670f2e1d4a711c3470c7602941544e2180a602ba70fc6a5043138767719073082a41d270cd06d20ee185483e48c59192058c066836f019e231447a835911da198432190a69c2f18e470ac5b12599384635d8e0f8e021b32706c3dd088928c651880769c173fa483782f32121277629e86ce939b38144ee89b50aee27324eec56d0af62772443c8830ada221a704c08d01121a3c2a94e038c0a26ea6ffc4d90b490bf631a82fc9bef0b944c7c73d10821b0a482c627120924c62b58565130524be31c86f29253021c04582a9054618e46fb490b8a76140a383c7070f5122be16b812305c922a616b82e4913f021c04481b090c70d14043808910c5226e7c681851e4906560ca8648843308642c4489990721e942c4416382c60cb2431c1f9035d0bf6314898e82c71c040b183451c020e140fc82fd117e02341a28e01070a004c0fc8701010e022470286f30362047c31082d70d4a0b9439e88dd0db619242b088e285fb24a448589310d4a0b6417e82e50e7a1b7404680131c0a1bcc49786211c050bf60438089023e06c20b1c163112e21a409188be82c700b400e812b1bfe022c04481631136227c431889905b60b943d187a711520b6c17e4871915215b445741639c0a00b400e812b005e094c6ff88c51c12058c4384e0991922314016801d025637fc043808b0112382409888da9c13382470583851ef10bf635c81311c120bf2705cf6f1e3e06147b84e099ee60cdc7b74e078d7244c20b1c2db011221b444182e502c61e8c7b78f8524860bcc19e49c7938e381604680890ab9380e2b086489c03021c04481ae9bff033401681449bfb00f46cb4dfb8e1a1eea6fcc2a9018a0b52619c4a9186537de00e802f047937ce309871f0ced37c6311862d131d37be311862f1209373e36e8dce93c318ac31189e09bd71ab46f54ded8c5a19126f5c2fd0d861c844204de989ce12626f2c2d92265378e01e807525c21d8a6eec1891ea11c5638a83f69bb7086c12a4dd9a672375e8c581329ba3014c0554dcf8c52098442392430675373637382218442088c34f4dc79a8e0d1c0544dc5819213926e1c0f909c9370607a8dbf87260b326dec08509561d126ddc2bd039248326dbc151026d36d6078828d015536ce0e981769b5f1abc37e4dad81ea36ae0e780d6890f121c3794da98ab643fa6d3c4bf081136961c983852135368e2d485be9b431a8495890e09b3f0b1c87e4bbf977e0fda6cecf3902a23c7a6cdc0f701de3cda6cac4a3083630a41fd4d93807a11c404a4d918aa2114a6c7c431084e401a6c4c7190c89361e02681248fd310ac3f44d8581fe04147904d838c161c9a6c0c06122b535ee02c80389af31afc34f4333855e0b2419992d49aef12c42e883f89aeb074408981449a9f12ec6a74d73837247b409b4d6b83a60d9a6b4c29d1acf03c40554d65a2561f426b1c2610c8642326b0c0a50365357e58586051609357638086f29ab704340bb4d598c861bf26abc3d90a1527ae34c85c493cf1c3469a491d93d6021404189e71a6a209c39f891c9aab13c42814d538a7a44fa6a8c0f309c9353e1dc8404832b1ca40ca4d4b8d161b2a6a4c48109bd351e07980aa9a8b07642d04d438c4a321269ac6231a6925262788508923b24744a4433f869e0cfa6a0c6950a1134fe1f085088c3b18a442386f90c3934f61ee850a9a770b5c1a982fc9a73184c386861e9a6f1ee489592909a6b190c30e491d8102020c48e4d338e1e1912698c5b5007134ae35486c29a0b20e43614cf18c5a11f2676c1290a11339e2da85b3007131be2b48c6e996713c42ac4ca589e2156a64bc1f703e2035a64ac2c70509324e29d915299231c343094c8f8c9219fc3614c8d908e0b649218340923b2474644c2d9068131ce042807f18e53216042808318d131fe95886c298e7) (ReplayFast.packedGroup 6 0x165c460c50f1e2d22162e288758d3214223bcc06b00123bec03580671d5e103406880c710ea3c5c2a18e5b1e2a1de47678203064e230484d4779828e16444424009881a034c063800909ce1de46b98a9180d63e2478584251e2900266b9877900120344035806700ba00a474e8e851d322aa42378f0b1d9e3abc74a85971522071c78a8323094a3a1c02480e108ea442c77982b1021209dc13d8eeb84e63baa554c4131d9a165c7c443239552473c14a83229d333a146b98779001201ac77d8ef91d92103c2cb8efe9d0b3a746b987790012103403581bd1d32057c7488efb1df212bc20783a51dfe3e5c7de8e851e263ec27dec73b01a6031c02e802700fe037402482ef057a138c77b8469012a06040c28db31d753e5e0358efb00ce3aa428c84af01a64bec1fe85cf0bba198c7814e999d3a35cc3bc800900d63e5c7858e991d293ec62ca8f930de53a66035846f081a109478a85951d323a1c7c986f31e2746748ad4e9980d6109478a859508de06f420680dd00923c4c74c86f29e27034c063806b00ba00a427184690c76120c1398f131dd612ac15b810904f60b447794f9780121de46b9853d20ba3b927c9c0d3018e12442714f89883245aa7bdc0d301a2019c01580270dbe114473991510a3209f44cb4ee580ce104c7564e999d32466274ecd730ef201ac0348ee708263b926b9c42d1ae53a6629e91669523464c54840978502025a74bc5971cb535ce210877900d635cc746c433219535ce20680d3018e139c03587790842002403390030b2e414c0a68864906b146443e4779801220d43bc8421081a140406980c700ce3a2488785191d32138429e8d728ef30024280877891b3019c0de81c71d411de641a800911b23e247c98421038e12bc069806900ba3a647468f7b0902123c2cb85d51d2e39e4745877901ba481c90682bf0cc23a727c9c06708423a227c4c8d9106a10342108f8890af0e5442b4f8981a6031c8b64f7b80fe021473c84891d2d236620c883580d620d446c8fbd00d610cc74a48d98a020022430c64706a636ba41ac8d9001210348b9850100d611bc8c485950de6165c06880c700ce009c00d8e951ef63e5c0a688351b8e14f4430916702ed20d60358e9500ce3dec0a680e3038e161c06884690902123c799803d1f263e24563818110693e4e0a680e322b12f5639e82e891b32364206800901a6031c03580670a023ec47bb851917aa37d47c94bd580ce3ddc748814d10f92366004806b0a023a447d8841b1f6921ce4398efb085642a2439c41f08223be2435c6ab0d850026004886b00d6447a435c42100d645d2004d0870842421c0358069001210d48424009a10e01ac0338009071b10d48054009871a421c035800906a310d484f4009838e421c8b98009081a034c063806b00ba00a4158886b02a205347df905b2192166c8c490cd06a245fc2718b471ed6434c255827317aa09ec847486b8562421c07281c722de45cc8c685db05d62364004840d00d63efc86290c923221684379838510e6034c06384e30c7621aa8c8c0d10e060db28c2c0e505621d146c087250006365a8b7d08700d6019c8b790b51efa3fea8b7c06b00ce107c7fa88d98a1e2362843d17300d6421c78b80671efa3ad2843d087219210348b79189083a01ac033846f1d5e1bcc28786ff1ae545be0359163883a10a478550d9a33e004a864c6ef23261682843c06b00ce3a547448f7d8a322362424c50f10f90e364248f7d210e0e347324f7d8dde1bc48c2840d01a6031c27385a1137e24d2424d185081a034c063806b00ce21248438f7d1df63aa478084111df2139c8c4859b22dd3df68439185081a034c063806b00ce139c86490b51fea143c7be50c9a10e10340338415083e3fec85785192312166c8b1887ca10f01ac8c89087083e106c85e5087a16a10c4859484990920e54732505d8a3235ce30489aa933710b421a90cc9093103442485a11cca103472d838321b235cc43a80671daa3c7475a85910a32266a6b9c4af00d2019c02e841b083e4174843900f2192038c0a6851910be35ca86cc40d1cb601ac8d3887521b243528d3c06b00ce3b3c78b858f1d5e143c4cd4849a30a1bcc06980d1018e0e4c101859d109218ec16951a5841a0fc28cec02700360d1c095519b856e485a8c4c0d3018e4622435c2c710d54666013801b025546560e285daa327009c00d81a5025546460358efb1e02105c77f516fa2de3b228c7c1771d7d1e6e326879aa2b7031c00d915aa3131234271416782ce02628c2c0d3005639cc061517f81a6031c24184e2931f263c948517b90721e94454517785e6430a8bac433086a4352430c06b1f123e5c0d588611e6545ce2068e5aa2b306148ac4861830a21828b7c14f0a2221f28b6c4e71d3145ae2098f0ea2d316c42e35167868a0cc22fbc2bd0bb517ce2fb868d0be5459606880c70405410e2808ff39fe6053482151639ff605348245161882a42b28adc1a9014d456601e80950e6a453692a8d969e9f063488e4f499e9240540c48f4e9e9306340c18f48a2972f6c0994fd180d6019c7e881491f2d452614d82cc9ae70bcc15e8d72a26b18ec052849ca26320e43d282e2a23b1f6404a511ba1c63bea88cc06b08323bea887c06b08323a52618c017000a30c2882c06b00ce10647575103808601d41e4c3c921db))) (q (ReplayFast.packedGroup 6 0x188430986d713dd0a1e115828691730a1429d853d12f218244f647938a76167230ec1f90b450a163108733050a0214041861d190a34d4483863913c9187631086d90d4a3242142c6d90d4a0214041861d010a01fc04190f5050a19bc309870b08f91cce3528621010a020c3998637131a1b646488d3513291cce39986a50c42277c36c8c91010a020c69a89e48e671ccc45c863b11a91cce310808300fe08ac143879322561ccc35282e30d0a19226eec033003e08f26e3c3930401092e618824a9b7f1a6c2fa4da9a31601d2384cc310e1136961068e38999b188c316862b19b91d7e3af8ddd202d236630388d89997332c6668641199d332e32386431995362635f85b10bdd2aa63008b569523447c210917494f32d5446cc609172d08ee10a823a821303842538108911f15948a348578d3e0ed4262c5b9007111ee1d3846b08a50e660e680ef23f90e3653b8a89045629e21b0c053014d06860fe8e2d03f503b62b3847a80570b5c87b40098012223c015842100ce107475a4009805610844478067001200ac8b984191d6500a60c68856801300ac21083610b2e019c4478451005600242068ea111b22a4441a81a1005203b473d41a1895e019c063801b071a371c0d08ead08d2121474f83a51d6204040c1855108a646ac0b540ed80ce223c228836100562a4441a859711b23a8400480d1004e011406e84131d5a03b413b8347184205dc39884fb1d3e02b46d48e470aa23ac2076c88f00ce01a4752802b0baa12bc2288399018e1314751886501da3a9a548c40d23123b923a5c7350e9608c21b0c88f06c2019c8828eb281a7034c33048c1833202a2447cf7d005522262ad8e6e90cb082472b485f9b12164a424c1b901d2360241ac5950de500a6040807f010603440138029106a39f47408273068e05da41ac081010a031c00d81a11b8e1214760477985d635aa3afc18d03063d2a37bc68f0d3a0c921ccc00907321bdc3af814902963c023afc6f70056019c754841f1ff51bde004811f07323d44015840d00ce1bdc754841b1d2e39c237bc3990012052408f8f51081a3a5c88c8efe8733019c1b08ea9106a00aa1c6c0d3018e0e621b0c42100550d4624084e28173071c02ec519026900ae1a8802b00d6017405c840d01a6031c2198df521650d46015800900ce01ac02e8ff50292212485a405d817200ac03586f70ef20d443bc875f001200ac1c6811f00d645d4432843502920394035806900ba421486982b106c2217c3924865a27e43fa42fc1c71b790e36035806707191de62068009005602e474b877890af0a040494807838e04ca3bcc6f701a201ac03487790292201c1c284332106427415880e5038e46341758366900f1de403580690866420c84e90c3056203948ca477980d6019c3bc475f817200ac035840d13363a5c3af47f7858e0dea3afc42d1d191bde1c98e648baf069c37940b9801200ac05c811f1fa2219205cc02b00d6019c05c85d70ebe1bdc0dc87798866402237bc02b0012054c035806900ce1de48419009213a1bdc1b04779805600240a980e3007e01ac0348067099e07a43ba92550e921fdc1b087791fc11fde03580671fda1de607f81248ebf00ac21985d7017200ac004806b00d2019c8599083201203fc7328371070645dc61d46f781fe054c3fb45d781720024068806b004e06040c185d702ee40d22ebc433005506860688027034205da05cc1bd081a034c06384e7005600240a980e3007e02e48a68774898b006c40340ed90ae0b3205cc587005600240a980e301a201ac01381e9030202e40bb8f4881730604063801b0152123c24280b900d611bc063801b0152123c08f840d1f62142a05cc0c70302006c053818302a6038c01f80d100d601a4033805d004e0a4c14f817720664064810902f203a3f0c1d3931301fe1314393402b80d611bc004840d018e019c77d8eaf01fe00ac2eb8f1701da3b3c0a381b9026a47ac3ba87790dee3c5405c80dd01d23a1c7798fb11f26215c8a440b98b0e01ac0338eaf0372051c23781e9017206347d88e868def161c03580671d5e06e407f8147026a47ac3ba87570dee034401380eb03d206040c18ebf02f215142528580898b020c106860a81db01ac2eb8f1700ce3abc07f840d10be03b472d8f1481db459403580671d5e0e1478281c500d23b9c1c98ef305620bcc3af80ed098a491c0b4807f1d7e0664743485f80d6175c78b80671d5e14f407f875f03f20cc23afc06900d63b9c0338eaf01a2031c0fd81fd07260e142cb81c71de63c1478a82b101da0bcc252885f248d175e03580671d5e052c43e402b80d6019c757802b11810df63a4875e805701ac4478f150ef200240338eaf1df611bc206802b003622240988147025e3b3c2cc853d06fa1bcc2eb863b0c720fa454845d7894a01a40358ee7018e2aa42eb82b1057a3bcc6d282d28baf36fc034806b1dce0174014920d24c2175c7754dbf80d600a40418eea9553031c03580ed1b7e3bca1bec38f066102e603580671d5e06e407f80691dce034402e8aa903d21dd48f580b9165a0bac782837d06cd2aa6068806b004e06040c1918e911f1de403580671d5e00245548ecf028e3a74444c06b1df6182444786c70c06181c4444e9d80d6019c4608eae9d331b2c742c68f0a0935ce02280dd1e9d2aa603580671d5e) (q (ReplayFast.packedGroup 6 0x1af48ee410f821e044434f4c4b8d52312a8efc6bb0be9477616f831c9ccb0d3c73251d980ce03441b5831aa3a713e42ad51d189061bca8e5c70303f216828e3c3d909b2142c2ce86ed093a068c2cf51c389e60f4c28151bf81920db28dcc1970b4146de0988ffaa3631afc2f84c4b8d621acc6254e619cc21bf21dbc353076e3b023fdcca70ff546be35d81d78dfe075a6ffc6ff0a8237fa8d5ca6b0a5633ca8d4c523234f14c452e519d99d215c467d4fe185ae46747dc4e418d4239026d1c22b1fc2368a8cec51f0a0a047c88244c58b6e13128cccd0719b634828cac3d30a1142468488da2a32715b467f519183ca1f4a8c7c4a10e2140be3a1873090671ab44194d1b9a0240bc68d517f82f619a42c0517b96c6158c5be517784562bd28bac15d035945ce266885e9af30b1c6bc516f8c2e45b63e787f694d329a4531c56d14c545ae2b8857714b139f673e85a90c352f863118be0a2cf1b6c36c8d0a95c7181c5714d659aca0b923acc7a50eb13bae2698eea854f01ac153479d889e1e728b2c1e5143143a636190e90df9456e06a84e0a2b3045c983514d81ee080c06a84e49c8b1a847225149896a09a28a3d1870fc137ce1638df2a267323c02981b0a2632bac1638b40a23f1b5c36c8d2ea2330b5c8824de98b6217226bcc1e506f5344e36c8fb8991f06b40d880ef015531fe2d88d7898271b646894685991e1cf417186850d0631fa606c11f03b206ca604c087011a03140678de8980f04fc18d4c018a86140a5ffc5030dda27aa510ca2117fe30342b68c0697ff15dc2b88bfe94433024600857b1825287e50f8a210a56300250fc5310a46287a887c60915f54436098900c8a5b14c4291852d1485330606280cd04063802293c5270a5614cc6604527948e149c52d510b81963742882c6a52265297e52f844f1499293e2b38561149d43de0d681b101de080a647c841191d3dee7bd849aa1eb03cc27350e187c2434e1d9846097c7188c5f14bd18c462f42864c68f09f61b2a733ce670df9431612890a98bea17c484ec4bf22293ac631b8eb09a233b041a98e6682ff15c40bf4cfd9a2215b467e509b8c6e0f84714508f8c86186434086fc9a271b5c36d8d129f731ab47dc50878c2e1f3c1bd4be38c5e2f8a608c3b308c92f46316862f17a12f86317862b17c119fe608867f0d0a37da842c04f014d420e1f0905d8c6e17120c8c1df03211da635287690e5244ac324868505c9395e2b48e569e9f15c47a7505b84562baa738c12303ba1c72684c6bf0b721a7a66dc57b0ae233da66acc0b0ac2303a608c6a1182116fe2df85610ace33523a8c2d71bed1cce3508c7e8b7f336c2b18d0885cf44ac3a882e70e6616fa608cfb90c221a0c73847078e0e368a399c3c30e652ea65fd809117512fe66088569153d2af65fc85670ad22af266bc11f227d2fe666b856b15912a6654c8bf90ad62a6a54cc5670ad22a6281ac4f12067016402a8508a0330d4c87e4d0585864062419c2d710663412817c57b19e534c607780a68d6f0b5c35b860c8d0f1a1c30c43e58b9a171c1f28d308e0f1c1c174501d8d7e0c827cbcf9721c140660ec837aa02f078c0ee8a20a0130b5c1714bd597aa1922166c0f90599400e25e80d69feb01440544fe18e0e0b9a7e8c4b50b391c761a9871c9f87130c2ce4fbd896a11827dcc6a518fd3ec61dc84bb08c10ede1db885c9f2f0b5c8984f93896a139a7c4c1e303ba29aa7bec6d710bd3dee73784b5093928ee51d8aae9ea303541b649fb83c627ea0a1c08d0a0614141d981429e9f15dc6744f4b87c633b27a4c3431ab93c4e086812a9c831aac7204ef3806609d2759c0d51d6532260ae8c889dd7136c06b4ee78dfe1bca772d2b70d8531a63128c689d831acc1a986fc9d7f047c0ae81b09bcb1b743528de48447088c10a85c69d6709d401b8e6e9d630f6c7144ead83a2044c0bc4ea581ee139a38ec71d11513a7e35d85ee9043208489582e899eb15ec67a4e9d9aca0dea74bc1cb0739087e644821f0b113a361f98fbe9d0f45ec8704e7d8e1a216c37e4e7b846a172a73bcfaf0df63ee2738d12b05c939963238dae9cb7072c06b4e59869e1d7251dc1df147534e63518d389caf078c0c849f783ca27da729c43b0be534e636c86251a71323636e8c8c9a7316a469c4e458dae1aa463f4d258c563492720c52318fd305631586231829141e073850688ff15ac23f477381ba1dca3c5c0df0f1500a607480289c7f039c72c43238dd20c8a6f3c07f1c8936ee0318dba875b038c1d64d9581ce3652612c1c718490d8e15c836285f30af417c4a33897e28ca6e3c0f51b8d2a8607a8aa0812f011c04b499b8842266a6f0c1c31c8120a60708828984301146104c738c5a31ca428c0e110a11dfe15c877e8ef712a43bd447b894211ea6d1c6251b45377e0ea8e769bab044c72947eb81e61faa3b1c0db0ec5374e37f910c9173020436f80851bc244946ef80831baa4bac6e98e3f1bce1a4c34588b89c8f1b7c0be80352346035473781d3002538e60358f7b08dd241631a8904992315842b38980990b09a423084f1076614224f7c5dd0e1123560408083191122f63768792917317742fc891c8e67047c2844285917a0a1439986ed0c42021403f88b90e16235245ccc7308fa22e44ea49798dae1b6c4e548b9898622e42ce48d58d4a) (ReplayFast.packedGroup 6 0x82c020827905921e6c11752a380be0394157817aa5431bc40d74c35842630d23eac0ff03721f5294fcd070766004a94dc0570a054a5e1ac82db06754a5631b85cca3d30434088855aa1bb022c910508fa14217548384cb1857a0932635c45d078130de34791e88f1f175415e878e93df32c46358359186d216e25889ee8793010c1d3847307921c8e06d80768cf71b64311885b0e1a1864847867b0e45216e42d86130cf21bf27cdc4b708111f3686e834d0f993e2e79c8f8b030a3e6a949cef5172e17ec5ce4f73972e2c2c1158af29deb18143008b929dc3010403a479f83d6194c3cf4ea79ee605640a68ffa9d473a8c0ac814d1fdd3a8e7708ea6927b3a8c0ac893c9dc3053c77a4ea39dc2053c751528f84b20954185821ca51b00f4049528b820a04d2944c10f02554a1e082816aa50b0d140d74221844209ca92fc48124bd4a062a28178a4ff4cbc164527d896a138a93cc3e9006a04aa93bc5110a6949ce21b92bca4e30ea425483f8a4db00f403a52698192035427152678a7a1682932c5111485497e25a90d2a437007c92f4e8f85b60cf24b4c96924363a3a931cb6701222bba11fc05900720f5c11f4f47810602047a34333841609e4199525f806a0fa28b8c083055e09e48b8525da0ea0bcc850473b8daa1cea92dc6ff0b49494610d8252a49f43dc0e681aca49312ec1dc82f4a48b316c1fc80118022005c1f84659896619627e8cfd10ab120ce3528832a47f147c7cb423f80b208fa91dc6990ab5203e2c0816b2382203a91cd0df0a0515f62be817aa46f01647ae4d51890a354291ac55120352da6311862d16d1006697d801880db017c03652178116021c15188ba9eeb00fc080818301c62b060b5921700e927260e3850f240526ae2578ac0933f12a41d483f6932f04040db816a875b163c0de83ac932702a401184608fd300fc3f4498f837e04d21c5c38b07021bca40ac1c7102925f607984b5090a02a4011845e92d3054c0a68f7492a748e43e7493d829a3f72491d07b05e64292489c0e500ed237e355898e90d7047c4a4475391be1d4c4e489230ea6237c004857712f6265c278886a8ea7248c3a9851f1226254c08f89af0d52263c49e49538ea6248c0048969135e1aa436b88df0a3e265c278850907b20f744be899f0ace18c439949238ea6237c4d5853f246d1d4e3a9913f132d1d4e46f875312461a94004897b132e13c46aa8cb322860f0c225895313261b743cbc62d0f2d1d4e4cb88df023e15dc48984f10aee15642258d55078624f416c800905ca48d43d491430e161d4c4be50a7a14e177485052398f6e37da4f1c2d713c537de16c833c93c714c46fb486b8a4621ac41c87a52472047c28483d907ba264c4f189530ace18c436e8e40a4734a444a949c98aee248a4cbc8df139215dc2b88996a46f002491ac9690aee25ea4d5c9f10aee26aa919c51920e9360e6c18076a46301ac0348067245f1afc907869b0649477e2d8806b00d2477a916c63910ea172a915c22104e948a62f5825480530114014436383820d8a5a3c0a5168d1876381861ca44b18dc957409781be025a610c0dd184131ce2b38c72a11718e48454c7b8dae31ea015c6a50055488e16092a69b3301846cc49e981e627a271fc427008601d25dfc14d1c7e106c888876f002a000c5df4e9d9d3a4a42165c2cb01ad488607b9274a25b223c89692909bef048c6fb4d659aca47fa671c6230c5a338a7dbcfb71e0205247fd4e67869e399a90fc087011a126a8fcc99b23f23c4290ec5b307ae171290dc153028e3a9a4b5d1ad002514ce295853312d521ee43d85631105485e8e08726a42b17a434f5211868a07e40d94a25869e2892907c6bf0be9482e27884f5229d48062328012a11716d411985c68447088c13a4f6f8396453a7b3d201196938be2b38afc993b2c042278afc85070984141424f849e3b247b78e90881738bc30d409983160264205446385b2118a645c3e1093931ee36e86d9193931e663c8c8b0ac631ea63cc5610ace31e240fc1cf103e080a7aec08d24153d567aa908b1ece09fc8344f559eaa09e41408f5c9eab3d5413d9062975b0d4c1a78bac88c70d3c19e41678316059c23151d382ea474a8adc6f325a606ba574c0c922b502668c08ae904f60262414c0491051314e0198c52a4170ecc01c520988ca16cc1d985caa40b465c7cd8e9b029a3dfa901c0ff0269465e76a8eb502a63f5276ac14702923b525f5cbeb1755059e8c081669ce700dc01986df229e465c06a8d079ce6004a53dc32114f60c72600c4f1180133be66d8cef0aee341a69dc171035a073408e46b38d6634ea900cc9f069a31928ffc34f06f147f622e8494a3f70cdc50151f988263c5a860d0a50df643028f3c1730ab53eee8f38fbaa3ef1a3c85451e58d7e47cc34f49d9a3ca276260fc34f183d30b601f8074964f2c9459c834d169514b65938c2d1621149e2968526a3eb0c8460dc1170d3d2fae5f58261183547ce16e91f2a3b301a48ec47dd80a61f728f9c2df00712c9e1a98359164d47c600488d0a1d31aa4874518580c646124eccc6d06b230e24e4c9d9139215b44d751efa1be00e40938504a3db029424c51e98d3a0c72646c6a51919478e76091e30df9479e8f3900094730d3451c51e782923c228b5d16b14ca15ec52d51e586a6478e1a78c2aa3c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25be0ac807a92cf3cb48e68f2492bf3ca414482ce92b306040bb495781060ae4906494d894a366a4a3c3b51af52516796893b86123c7a495c92b03d924c678f8dd51e4124a63378f2a9237366c73c88e7008223ea48cc1451e3d24461c98f2c920b19bc79d49038cea3caa47dc0e700ed23b63358f3a91cf106c73c48e386123cb246ed25111af0c1479648d381064692467cd6b1e4122fe2408f3090e3174c43888bb8002003c51845db9e3e36742ed48b39bb63ca23cfcd371bed0cd619a837303761e7a458c2970fb9026e1a3809b036522b64568f1108364342456c40f082a3c72452c9ef19320d3463148a393de0d4c1a78c26913f227c5d78bb506b22f1244fcbad17660d345de48958d0e28e451f46878d0e28aa447d0491d9205447e6488b93b23d9a443c15102ae05647b8488381c6492a43fc87f04fe09e47a0487f9e7a09ec7ec487b9fe63be243cc0db1bc521c615f91b490db06fc88887610ca604d44ab816a907712fc17a47d189661e0a3afc01507ed1a1e5128a268cff19fc34381e503be29f2343cb4103ba2a1a33fca0d140a078c4fa462786a6307a299c6d91c810dee2b3917285fb13342c9401d803a22fa154c63705f908663af8f8a805f021c0449284803b00bc15486090c0214cc31386871c0a08641bd8e050d0e00b400e812b0fa219fc41d812310f20e04443887e9077228c1c088708cff1a1c1bd867e8fa322b44418769824619fa343c08701121f44343883b0aca15a43b4875e8fa3021c04492a11c0a0bf43e8886912ce158c4b7486987ba27ac485483b810e00b400e808902561a1c2b285691f161da670289b50a7625ba343c8a311663ac445285631c0a22b2313c53305521824302802f111625d44f086870c4e19fa343c0870112047c09181ab1161189e7028769010e02242b2856311621a1c95083d9243d14ce15486010c121814017862711ce147c06780c5010e00b400e80891c0a14cc09592a11c020bf437787d110f6169429584e307ba38a44d3462785521824302802d003a381410c812b0a66222c29589a28a67147c69e853310f10dee3108df105fb0f8490f4219805e021c04481ab1ac6047c44a8def220a0b64464402f805e0aa4302860911ce234c31b8e7e805f22fc10c8e0503b20aa406680c5005e07ec313811f113e0d1c44a82fd0c0a182441d837b12be0e044ac483b823e240c1c088fa86f70b1c1bd47699c060aa2343c2a90c0a262a313ce050c4e237446b844f11d9189e70288dd11ae1b6c017856311da189c15481d90d0e2664467468785521a843368613220a1c34343402f843207e43b4802f003a00b409582a90702182443c812311450e0629d8d3c805f0074016821903f204ac043808b005e0e041c78393125208dc76b8fa51f3a3ca414088ba87030074016821903f204ac702883b07020e1c4948868907702347d9808b1f4e02247c38faf066e251449d844f12991da610c81f91c0a076415486051be2222c45889bb1262048c3b4888f128d086670281d905521a843e88895043218146f8888b13a6262c2989172843303340628203107622fc702889503fa0d143e88087011618e41558227055237c410c483b85fa38143e882a9019a03140fe820303b220ec43688e2912b1b6c36e894490db21b44418571112921b61a2801d011214c433f811f191d20ee3e886a1123621b448c89110a621b6c8b947d18fa226142b089828fa3158c2b389b484331a8410c88c886f70dec4cc87d1107624124ccc6a1210d25fe3608330912f14ec2824869803a00b40958087117e225c46b88691176048c0488f2c920b21ec482856321ca25fa482d0e513310bf617e890515c9240e15486051205367e3778cc09acb021c04586ed0dde0aaa4e3c27f04f63e7a4e1c563138d23d631d90fa91e31a4434d85ee91b718bc6cf478b807a1e2a462c2d91ac90aa615488f09137226c7c1455d9e9a404c0c48f8c8553231496f88c50552232436e86bd019a0314016801d117e1a9416c855d023e04ac1728e0509d2330439e88dd11c6080c37886ef068e158436588bb0c923a0c31988e68abb21a446780cd018a021c044855d112e06ac27482028abb0334062808b011206040ee812303f63e047c783371f290aa64628329019a23141b682a90d9a382447a88dd0af6236a154c0cf018a0234043808b01121bb437786ff0cc20b542ae82a9119e23d446489c31175231686d88c4a5bf03341b54ed98c7238b2741c087005e02240d58d630eb614042e64e818c6e302473fc3db243d358e1a38e0093af3a044eb8e7f04f23a0a4ebc27b04fe3b624e1c34f0116358c4eb857113854b7633085f29b7f1a446df52d79e4a16f47985217830a07a2774c3531ded3b5e476921704c22322740ce811dae0a0477452d5819e19821f2c63707c94b4e29f8d56a5a300dc01a82e090eb0f8443a9224a59b13dc2ac4e7b8c720f9c73d52c9855603c405452c78b6a08cc91252c5a43a3dea95fc6d90c461cca730c34f1cc247fa95cc5690c2d4ade1a7895323fd416e82d8b88a56b46cc401527d890a03cc93e43ab875601e2959c58709c94ac62478c449c7f039c71f52af81e6111a534d16b14d229c2956c2d904c20d028fac31d064207548fa813e9033008440c52a7809e00e409380aea54b18e42e3479b87c2140a117c0e5055e) (ReplayFast.packedGroup 6 0x81e0b48f33036a10e4798804300da02144ec4169826e3c9c0b48f1f03aa3cbc15e80171e6e073479180eb1cf2106c25187090bba3cec06a865a82d3146400b8f3702d23c8c07584a3177e39e20b4c0171e6e128c09b8f270396073c73c8f211e5e039c28c816880bb1d5c37a8534802f39e409b8f2700ba038c79181cd0396073c78f8f211e5e0bcc00b82f105f21d54888800522fa1cac2c585cf1961005e09b8f27040e01740718f23039a3c7c0e78f2f002e3ccc06a80c9184629f200bc2f30baa108428c878f002e20c202ec207026e3c9c0da824d1e6617542109245057a3cbc5d9805d0607462c03d424d826e3c9c10381b51ae222fc79a8085147e1f341268a7d1e762ecc7978bb51e3e427401a83031e592ed615e82f30f12173c6d34bb3839e0754791814d1e3d1f3651f88bf1e6a021410380d5131e3ce43e69339175b313c79847cd810a04dc7938063036a035406487250e5649545ed80ad1b7a194c6dd82b705623cbc0e781d503a605947918f1f1e42139c6c285510b0e05bc3e681ec931f04dc7938435131d28fe45f8f35010a04dc7938207081a10ec79c8a7d131f01ec392925517b636ec79781d503a63c7c790850f1b0a263a45fc1371e4e081c2a3840d087610dc53e8f3100f6010c393864f13de0adc45f8f2893df29f409b8f2700c606d48eb80811e4207440e989ee90e30afc43848bf886e3cc42068fb108d209d410a92d70799081e06a80c909563cd4103840d085a22fa103c0b5095e3ccc103872509563cd403d878514f927be2ed8f2e840f46f406081371e4e27bc2e7919b04923ca4103827493df12ac4ecd2491e691f460728e7880bb06d40ea81d31e3e361402e478381ca4c4a2c5cd9700f2039c21684211e6e3cc48808f3285e307340e58f1f0b163c820b2c1cf03aa074c79187831e3d04de09b89d91e5904de78f81371e7639e4178824d0fa20592201c8d71e5d0bc609b8f3b1e3e06d473c824d02ca038c2018f39175e36dc888872b086a01ea09bcf1f13de094c09b922905d63ccc73c814d1e463cb40e581cf1e42361479782f1102927be4f78e791e3e05342018bad1e7127be109821b1e52032479181cb039e3c847978f2d066e44244f74a318866039c252806c93df3ca47928f2b054609e457042f18e9e1d5c90c92fb05e2081c109821b1e4a3ca43bf827704f2370479542f184aa48a42e78f33095e10844dd41659e46073c79781cb1e4227bc129813705d63cec2c584b305821d540b282f101ca28c24f7cf23039e3cbc0e58f21043647ec79444039cf2038c0a68a3f1e7604dc1098f250082365c3928bdb080606d40e989ef1b0a04d251fce79029a038c0da8a3f0fa22ecc00080030082366479282b505763cac9738f28976705343e880e3036a2ecc6cb800d1bad2ece126805f036a038c3e887c723ae3c8416081d31e5d2ebe2878f38826f09549148f3304a60bac2e781b51cf2108425788e31e3e14644dd9113026d2eb673c81b504263c940208bad1e5e073c0ea81d31e463c7c6c280e30a1e365c8c58134975b086c7948bad1e46072c8fd8f20975b086c79482b91cf2084c0418f250082017c0da80e323ae12bc12f8f3294fb3ce46ce8159039a3c8a4d1c3bb0a1109364d18f23039a36741268f2c934705647968f39049b28fc1268f2713463c7c4ecc30913b128fe25884a7095a3ccc79b8f350f0b10ec2a3424d8ba60afc0da824d1e3e073479180e310e21034210842d08663ccc79892bd1e6d093615f81b5029a3c8c0e581cf1e423cbc04082f3049a1e243c280e5263628c69118f2a9347053479189a31e5926ee28c83fa9347032433689ba8fa30bac129925104263ca479280830576100c3e88e788f070d7c79044038806496479d4403934639e420184b314620bac8ae8f250f0628e692880831e5128c679780e3036a4724178922282cb041404081b502c9100e06a80c901a239e405982bb05820ad47948f2f1e56086c20181d503a63c8c78f8f21029a4b9c79280410f8e28ae1758252944f01ac512c01d01ad0eae2e8842107560fea4fac0e700d91f460e787d11e4527be4fa85eb13dd27d601b883b13df1464799498585763cec1578f2b0462261246ec01d13de3cbc4fa88dd1e5127be15982c113dd27d615782bb13df3cac79d80f909722b62125c4210baa092a4f0d2511e5127661298033260d274e07a82709377442479549b58cd63cda4d1c66d1e5526663368f3a917f22fc2714139801a003c09c464d9e3e0c5479742319cf2082c11385eb1e66173c06c80cb0082108403b8c330e4a1c9c79a89990c9a3cac13c823125ae19d41d98f37090211824ccc0f91e6e266425184a71e6617ac79d499981ea3c8c07c8f3701b2032402085cf010635c44cc8f331b2a268c15c82bb1e5e3cec2f185e9136a146478f49b5862a05144d3c1151835268e02f87830e8a3c7c0db81bb1e423cbc18a8d74933303e479b8041086623ec2e78725237a266479385eb11d9266610582b70491261607c8f37133239e407c8f3701ea3c8c4c28f27134e3ccc4d18254934f03d47918e7901f23cdc06c8519177d268e01b80cb05e9266625084a313173cd49248f32930b020c15b84a50f0524660a689189307146448c451ba366235c2bc851b1e66173c21083fa92eb103406c8f371b3610ec7918e791e72)) (q (ReplayFast.packedGroup 6 0x3f4013802d002e036410380d71e6e12d46128f34823712dc79b40b58232046c1784063804a3c7c0e380251e3e083405a8f271e5a0bcc79782eb002e018c79580bf87060db2031ce7900c60bbc2e78231006a1f444cc84bf222a103445d91b4816b078410640639cf2127c0128f1f004e00b400b8063029a3c8c4a680d680c702fc05a849f006a018a05fc0bf026b129479b40bf806a127c07e80bf004a3c7c3928bdb026a445421d8bae85df00d417a820d05d6009478f80350066127c25b84bf04ae3cdc79d8f27038e081c203840d10e239e2106c20d096e3cdc122c4bf11d9083601a9115004a103417791110e5639e417c8f27041a3cac1228d9d0872100e5f28f30848b1f4403d420d8066005c106824485f339e417791110e561d548be840d04620fc417c8f2b016a091217cc40d04620be403b43f192260be6002824685df009478f801705de02fc0dc81bf1e463c8408c811b05f2366c51342f9848a3cac01a8d7105ea178448242ef85de3cbc0128f1f01fa009c01681331cf236740a6843b1e463cdc6d6890285df009478f80fd038a04cc73c8d9d08763cdc2528903048b009478f823101fa009c016801701ae058406c80f51e6e39e4791814d037204cc6cc911100021cac122420d85f248a479d41e1806628aa031c07b081a4452012c02d004e005c03180d7004a3c8c6cd83f11e76274c494402587e23cec259802482f705ec79a402582263c840db82ef1e66083479a802502f7173c9244025804a3c9c0898f21010208c40168027002e018c06b80d903c205ec797416f82de0ce62a28e6e85df0fc479d802d004e005c03180d701b2078479780251e4e044c79082310bba12c419c8f23036e0bba19cc0d91b36239c42d8e78841b0ce479983f11e7612b40168027002e018c06b80d903c23cbc0128f2702263c84118803505ea173c106433987e23cec0128f270bba0ce21f8c0630cc10ce60168027002e018c06b80d903c23cbc0128f2702263c8411884a905de06dc7918d9b11ce1c2473c42ef81021e2417587e2841b02040e1817b9cbe1e22031cef31e52044c790811700c63ccc25d84bf0aa63cd48ed8f3a80c7129c79b80251e4e100c7798f29041a127c03181131e42020411880fd1ada35bc2028f3b097a3cd40e1855111ce0ea40bd920d05de0fc43b09207020e17642ef8de102d6267c22c84530672144c3078cc4880b127c0898f2104621012253c4031de63ca424f80cb03c23cbc0128f2702263c84118802d096e210c7998f3b080b17740e188d2880700940898117040e09ac79b84b50aa63c841038f37096a3cd42a884b71e7617cc79382071e6e12dc6878f3283c3044c79080fd006607842018761080a12f479a8de1066e0c62202c4030ec2078413581131e4200947938117022a00cc6b884050b9e17847998319038208c407e8035066e234c0b784a90a8a39bc79a44058cc60782201c035022a045c0f0872b02263c840e0808104620094793806304d605ec0168027002e127c06b8d71094a12bc79985e112ea393a135c027005a005c06c820701ae12e479b41e182263c840e080fd004e00b401980171e7609ac06c820701ae3cdc25b84b51e663cd437d855103c21fc43bd831984ea3ca20f0c2071e6e12d479a8551016a1d84334816b0b0606042c381e1222e3c8a135cf3b04d6044c7908081046207040128f2700c60c6494e917d0ba600947938033002e09d479488531b490c6625884ad131509ae2e78f3b02263c840e080251e4e018c118803304ea3ca41068337063209ac30a8f3511a600d4013802d002e127c25384b108c23cdc7998eeb10450c66040823101fa1e3490c876125e605bc25884ad0a8a3ccc8928f34804b238c01242f18bca17b434f4231880a00cc129840504623cec16084028463101407e8033046212e425f84bd1e6e3ccc79a865b04ae0bac47382f11e3e146440a9113133d0bc601984050cb6095c6b8811706320c54797922b05e1196e11885cf097a3cd425f8f33080a03f4019801704ea3ca415c8f2f06de377c17585e3984a3c7a118c405004e00b4019801701ae09d479482b91e5e095411889668b17178c90a44059e4e0adc7798f288607071c0e1893085f3129c25884ad1e6e3ccc79a808d02c10bc615c8f2884bf071492a8061040e255c79487252366003400a8745057a3c9c73c8ddb0b9e17ac3b68f32849b07140308207029a061c126872524aa46cc5ed8133001a00540b48f3b04be3ccc251876d12ae173c459424d840e09162198074830f071403082070002001c001804102663c943ab91eb105a4bec2e7876d1e6617ac79d8169894e0b049064165802e04fa09ec0e302b201d209bc13d1e59005e73c8137002e3cdc0b48f3301aa10c42138bad1e7104de00b8f37094a39e41228f23002e3cdc10381371e4e05940408001001a3c840e881d31e3e3cbc0a68da9165905961228f23002e3cdc1038165026e3c9c0da8d6d1ade46d415e82b10b223cbc0ea81d317663c7c7908d8500f61cac329886d03da061c33890fc848b005c79b820702ca04dc79381b50396073c73c8f211e5e020415e91b4840f039c73c41659cf2173c0b48f33036a03540b28207080a353c1d88f351e620214021806c82cb04dc79382bd048a3cbc5d9830302c9081e2e782071e7229f44c7800113dd) (q (ReplayFast.packedGroup 6 0x36473c805f02ca3c7c79781c5001e483493091eb0e8a1dc4392800d019604cc79880171e4e0bcc2fb878907e209142e7806f0282202c7994017801a39e400b804122ba3c9200bc00d02ca3c7c79781c51cf2017c08d80d9001e1d143928011002e475c48c8f23048e366a099ce790086046c06c8e790022005c1318d971b3604da007c00d02ca3c7c797800f1e4e0bcc461400f947200360b28f1f1e5e071408d80d9018e39e400882eb001e3c9c0a28083010a00347948f35043608c479892371e4a092c6cd8f23029a04ca125c01101063ca410d80851e6a046c06392371e4a003400082eb02ca3c7c0e280d9019639e40998d9d048e1c945ed8c4f102a3cca123ce79023603642198076826704cc8c5931284630514006800105d6059478f81c50236036473c82311e5603e407a8f371e46109c0a68dd700e908c60a280811e42003417581651e3e046c73c8011002e19d46cd8f2306e6256461d414585d6059478f81c50236036473c805f0e8a4834392877123d609140a2823108063caa122c1651e3e071408d8e790022005c79b8d9b01f23c8c795835f06e63c844ac88828463059478f81c51cf2046c06c80c7018a00446b88f2d06020c2c1068f25008210cc036420d8426251a0a2c11b1cf203d40a2400f82ca3c7c79781c50236036473c85f705d6059478f8f2f038a046c06c80cb1cf236740a68f231b3603d479582311e62313c799841b041a00040078941122508c60218263084e01b4392800f237a091a103c43112dd05ee2e783fa82370c0c1188f3704960914799811b040e3c9c1588e790fa209ac7988043084e01b445d808502f509ae15f8f290116092c1228f3300d6046c1038f27056239e43e8805f002e0ec4135920d010a3cd425d80d685df10342a3426b848a3ccc135911504623cdc1228f33023612fc48242bf84623cdc12582451e66046c1038f27056239e43e8805f0106234c90685cf24aa098c79883b104d6393c482426b9cf2046c1038f2704623cdc92a82631e620914799840d087209aa131c043084e23ea118c2451e6601ac118424d83723c8a125c2451e6601ac00b84a509563cdc38d8f34848b0c0c08d82071e4e0ac473c87d1048a173c25784a6848b046c1038f271cf2175448e854a841b017c3a2920d00da205c3929261000a01ec0988246840f01a400b82071e6e1c6c79a8245041a3cca122c2071e6e01a4118c017096e2892106c2071e6e01a408d8e79002e007406b84b91e76174415a83030f0d081e08d81618586240a08dc11b1e5505161268f228283106c47d413792323c8a08dce790022005c00e81410b9e051479382f9105a04dc792804102363ccc2e884211e7601dc25e87251e6a46cc4cf8f2d0a3224ec4c1411b9cf2091408d41458282007400b85d30baa3cec1538f32828305044748f2d02824be473c80691e4e01ac7998067041a3c7c00880171e5e48c415e8263038a129c2fb84a312323cb479b8f23072649020a0c24b1e76007400b8141057e3c9a0a0c16104963cec00e8e790022005c56c849f080a3ccc47882071e6e12d446e8f350282457479285d9028a08320a0ce79075207843f2931b010a108417582ef0282038c1068f23062a08c496042079cf2108400e80111ae2081c2ec8f2522ba084c35f89471e620ff402192fb0e5e23ea202c01d002e144a0b0c01d1cf2005c2028f2705f220b479281370bb23ccc0b082451e6d04de73c801101c6083409b8f228bb7087412a45d99cf21084020849f0022005c03b872523660fec4dd8945130510161258f3b003a005c15fc0d7057e007473c8017093e10142538f330a2705844da44a788421c22202ce7902ca0832125c01d1cf2005c0318f3701ae081c219849f097e12f47998f35190602143f3920725f645f4397840518660104792882d04963c9a202c017003a018c79b8e79097a3cd425f8f3319064bec39787e722fa481c042849f0866081c1258f270bd223ec73c80111ae2000c02180411e623c948ae8213128e0bac18985e2849739e400880171b76092c03d8f2f05d624641b683871e450ff6251840f0fe50bbe0e381c90c99091612282ef002e202217cc01715b20bbe12c80f51e4603e479b824d9e5a0bac18483051e3e0934797426b85621f44008801724aa498403d83f11b3a0bac0a242639e3e07142ed423184c63cba106c20d1e3e00743e88f2b040e3cdc00b81611e6610840718f2301b208c4101851910fa43ac52142318fa23cac07189111e4508360718f230fa23cac1038f37002e3674488924082cb00440b241e1884235da09cc1bd1b7902fe2578f3309563cd41dc849f134a3c8c73c814d1e72163c506406381f249d2008c0631e6612bc008402581064bac794401180223c9c01980bf004a08342e78254804b018c79980fd004a3c7c05f81c70a3208c41779246817f00440f08f268023009478f80bf05e6004479740bf80c63ccc1358f3b0bba009478f81c70a3208c407e820d0272491a008c0111e56005c17580be84d7004479580251e3e071c0318f330a3208c407e801704d60bbc92382f905d60bcc7918f2f06330e1c1b342f984d6009478f81c700c63ccc28c823101fa36040a68e7885df00cc041831880231f440128f1f038e018c79985190462175462d801107f902fe05f8f2c841b018c79980251e3e) (ReplayFast.packedGroup 6 0x2d223e4c0810f912446287873a920b032406a84e6920745dc58648ed938e0002473c3692145238e1e791fc91bb444c39d48d7807e038c0a98d9691a7020c157920c919f03e427345798a4e33242928a488a9715e42a548c1810601fc7ac48bf9cae15a469948bb8a4e2984661852f19ed22ce348869b0be122b66598461028a321244cc4bd1c91225627a812a911f1e6c34c92249107189c63b487f92a60de2438caab024628ba38ecd450e3921b674981511ef1216e0a78e8884c70394131485381b637f2418c1c1037e400208ec11d098920b6051812a902f18ac3118a72902b0af415c906c8c2b18546558acb03ba29b2408c2271cb120260c191fe8d531ab43548c4c8ff7312c35c8c648fe733bc68a40dd836e0372179c1b705e5092e021824a8fe3117496642838c520a0a3f4c08325451f9e29d91c68ee310ec3b847df839a490204cd1bb01311f4606d926c8e4700f439147cd896a35423e3c14b13911eb628689aa8f43060c4cb41878346061a0cac19703291e3e03f8f4684871a2c349865d048617d23c6c0f325611e263128e7c8d0b1a9434246338c5e37ca143c633050d1e1e0a58ed48ef70b7468447798762268a3b8c4b7094d1db62a392bd093103be0778c448ecb03bc460475980aa44ea06ec0dd242d1d5609580571aa91cee0df928a8e5b12ac235859108f61fec3be471b84f64a32384c053076612241f44351896a0d421c4c06701120744875437f86fe0e2437940bf817e22b420f841708223c3a05fc0bf0e1210ac2118f148e13432c2188f0a817f02fc86646f5a23642ca343c53d0cd31bfc2ce465b8252049c262464d87b6125230ac61503be0794558461593f628f217ec56705f9183e74785f782ba32922f6c53f228917a616d8e068bc714f428245df823e45d22eec547060d17666aa925f1965163e29591b6817f02fc86a45798c86191c694454b9a5a1904697451ba0963ff40a68f028a2712e427344dd834a0e3c0ff44a78b2e1eb215bc2b710fe3cfa202d2d10779100e098815a8643176c19043f1a07a3f7c0a68ee286bf14f4890431d80920f1c39d8094862b2264695430b8786047c6d14303a41606aa17cc1b903d10bce0a98f74857f0f6c94a417d8ab205f215bc08f10fe3f5c1408fe485170ef488a4289895e163c28683f7256a14d2135c34d06b23282131c3370665097e2de807921da0f2a126c4b508bd092e21583ad24ae04f2123c1010fd109162558d90846303546e24201818a0334100420d8c3637ec19d4207821a05e20cac10d039605e20c3c0ef02d7013c054415b8246056c3ac88a882cb05942fd860316a905965ab86071725058635290fc828b00d4011812a826f2f7c2668bd2826b023403490028267136424e411b9ff23ed40a48efe820f33ac2bb8d0281f73edc07d8f7702ae3aa207dc15102963a42060c68f0d3a0c7a05fc8ad084e3c5a05bc63b09c5026e034820c80df3a9c447403b8c72172a012c68f22a5005e08288108023141421e8508801f18ec8f6400d8d361a3418e40078d0e22541a98359145900161a2839c8007129407084710aa205ac3b28761020e1cdc22980070129000600182eb001a3c9c0b28f1f0002046c8ae8f25130a2782001c00d1e4e059478f8e79000a3c8c0a680010236036400880171e560abc15980031e523cbc799821b084201ec00787250fbe3c8200bc00d1e4e00040b28f1f0236005c79780251e5226144b34025802e3cbc0068f2702ca3c7c73c80051e46053408d80d90022086c0078f210f8e00ec0208f25051208da00bc11b01f23cdc0068f2702ca3c7c73c80051e46053400080c1017a036416081871e76365c392825f2295003e6d9809b04e5003679681651e3e39e40028f23029a046c06c800d1e4a010400082bd1e5e0ac47958383056e3ca400882cf05160ca417587c71e4206cc6d9400d80020af479782b11e560e0c15b895e800b000408d80f51e560acc79782af1e520ad479d82b11e4e03040b28f1f1cf2000c79980050e4a146428d4005823603d479580031e6600041598f2f05623c9c48d8966800700041598f2f055e3ca415a8f3b05623c9c46b85788003046c000894d0002000c08d80fb09563cd42578f3302ca3c7c2a384dd017d000e000811b01f204d2000c0011e4e00340b28f1f1cf2000c0a68f2d1e460c148bc400382ca3c7c001824d00023c9c012800f1e56046c0b08d9a80070004793802502ca3c7c08d80d91cf2017c8eb80030082366479282eb22b9000608d81651e3e39e4000814d1e46366c07a8902800300340b28f1f0236036473c805f1ada35bc00b8f2b00de0dc400087250e561cb405b86530f423c8c16481b9110607b431787450ad202040ca40018236036473c8d970606000400240b7870a3cb2037c0171e56003403780050236059478f81b91e4619d46cd4005802e3cac0b28f1f023603640658e7900be1d1490691d7230a1c94930800500f6092420683f30b9e1024799406f82ca3c7c08d80d91cf2020405b8f210ef2463200bc00d02ca3c7c08d80d91cf203d479181b9231a3cb41758383001e0204467400f82ca3c7c08d80f51e4606e407c8f3701b2032c73c805f0e8a475c392804300f6081c798841b1e72313c799400d82ca3c7c08d80d91cf23cbc0e2800d1e5603d4791814d002e17dc793400d8236)))) (q (q (ReplayFast.packedGroup 6 0x7470a921d165a1714854892707c2094453c830516ad2aa62d886bf1cba26664cc85f08de3182450345278b921a6428143218c022c1a02cc0590a4d095682e88850d1a1a6c34986990642042c09f81d504a9149e3008401973e2e2c2bb8b74862b18245544059821e016429383dd0892147c08780590a4e16c41ee86bf0886100418a86610be10c56293810f07ba016422183ff0b6217241138e150de21ba43108eb1003a0944524801f00a2015481a873917522a642df831518f12eb63118ba297531a147228b0c8a4f043c2d886bf003a149c31c908b0b8a48741f090a916ae1b7c182c4650609149e29386c10a86043c2d886bf003a171c42a8517215209449378b570a15171e2d886bf003a171c6f486e907ce0f5c8628a48945b00742e286e914592e9e854825116af16c41f38a4880b3043c02c86391c2a16c431c85c513a70f8426f4059821e2d542d880591d62139493589d31b1210ec21b85c924de34f25aac4b70972362202cc4df0c6e45a42d8905d00b208dc0138513a4d6144a596c01f07ce173656585cc95b32e9c5f7847f152d2b2e90e801d0b8a1a64349868d145909562da825500192ae65a7852316a5173600e85cd0b8e2ade1f3895e93d70f844f5879a956b15b468e4ab197522a72555c3d11259030606085da94fb117c01b827280e71afc18f813b00e529e636f84f10d3d29b60618098949324244b34a4387be11220a1ca2f02850c16009830502bd28fe1d8909c947b1a6432d850494733fe40a68efe945f4a6c2824a2d8eb21422515c4b70515043e302810e944f1a74493884187be33b2087cef516e621045cc810f0af62dfa087c6c1126227c435f86df0a7644fc3aa810d2476043a420cb990d8224c44f88841144b14ec8e548419686283c5b9852b16620d3c42049f193e22e224fdc251241d27c65b98577173127be093803886f718b41bd48419a5621043a0877f21d127867208b7293b349641b549d38d7e17c49078999880219821b2c36501ad265e4cc8997156d27266638567197519ce165834c8ccf19cc3338d108fab051c3ea4883814a06ba16dc2db06b2220c703460f86b2490c30748838f621edc307462798ea159c638434d8e0607e4002426b869a30bc1a6826b18cd0d36441834d0c4e30f24e3d0011e12053482749b5936a29fa4ddca0702622d3a4dacb1315f6281c2018b4e935f486c00449ab91762e9c5e484f11fc1064e0c9855491bf2e9c5e58bc7176e158446f8cd71791100e0ef85250805269e4848504934b47a43aa49998aca15ac65b49978ac62ad24c7c26118d1262e4c5856b0ad232e24c5cab90ace2ad24c2c0cb01aa07ea4c1d13f0a0a13d439c493d927a260c81d81511f91260e49e8ec48e731ce40d8497fa29e4a123d7c34d03ca1ebc2f4497b9ac2341443e497797ea159c5f748e5868e23924bacdd5249d25ce6ba924e8f874b44145400980121f0a4a0c009128113e600484f8823b002408e475980121d6232dc0090cb5131600484c480c70024031496f801236aa4b3c00923c9257e0048ce692b30024953423f801208fa4abc0092471254e00490dc85970024165494f80124882499c0091eb924b600491ee924f00248f943e580120f920a1c0090285215e004885688ab002422a491f8012325a06bc00901ad00e600480389213002486f48bf82ba22fa477c00901aa49a471848e98c763d22472c63b014a0aaa45dc6d90dae333a057c0af1c42013c284477f8cda0dda3a9c5791175131e26389f48e733dbc0d9406b830e068c09581112285011e023827f0416024c39c877e804f09448d8401b934e04fa004c06b11ca002438086cb0d761a3c3a98e39004e006c281850502560d1477381f924b64624012891f11d123963a9853d00d747c4477890900d611141ee860511c9193631b864c92473b1c7e58151208123464eb8f5502a20ada465c4e90a7a3a12069c54508bd01a604280811f89019e31c90fa80130024468875300ce01a42a088ee80d3232c035806901a617ca465c8e91196247e2fd88e4919747c40358e0c912342042ea90c680cf25fc033487d868e029431d82ac90df0d1c31c8ee686db14647f740d1816201d2033c06723e21d4c43e853b112203448ec886e818f06f40f44067a3e224b44658067018e247c4f8890901f63a9c08f88c5129d034646580d105d60d4c1b68952818f47c403380c700de242629d8752818f47c406880c700d2019c101853b12120bac1b6892712463fea493c0d112120bac1b688cb0a56019c4d78ee906a605447f8490981a2031c03391f1040614ec07d811f03b2232c8ec890912662314493495380ce254c7f88511214924b68ec892c92a701ac034806712ad24b64a980d106da232c004892c92af49747ff492d92ae01ac034892d12f625cc1a991df211e25da4abce6b001217ec4bb49539ba61d4a2afc4f10abd253634d86910d2e1a7472185f4910b18dc1f08884928f0f7429f8bff0d952516347853f22a5084e2da82130b8d226e82d8b028abb157444d49418112396a2aec55d031a060c7a2493b8af62f1a498c9310c0a29e2498c8d916b50bee17d80128cf7190c33d46a98d561aa2494c08300fe02147ad491b8a76142a3e1d0df0a110d8e0e08363066e1f0c8e0816c89f313e427b8038823b1a6408e49198cda4252489caf3058e) (q (ReplayFast.packedGroup 6 0xf742df89eb10e21fe2222c62317363ac45b4402584d622f42d8853b07ba0e040128e170a4e49bc4cc8444917b180413580590d8214ec19686671422163c5ba48ad8dda1bbc15247f99d0e3e5c08f82270a121a642e44769852e359a333d307255213d42824533a4a61f8c0e6839a88fb14cc1908533021e11f413586c11abe16c429d838122aa009452192888a67043c23e826b0d821fe4299810f04d614ec23e8a430ed218143338a1c8ed314ec354c3d9089114ce13580590d821804299929317362c7c1ee86d90c460b8a299c605021e09ac29d847d148601643338a0f0d522dcc3b4852b0a651da65538a2913c61da23fcd293117a21a2354cccd105a2f82333c53b070216c48aa8025251114ce63d8fb8821f043c58486230db209ac23e8a79132e2a645818e4115fd043e300847d04d601643338533132e183c0878a528ccf14cc13583dd0b6217241138eb11c2e2f44333852384d60f7402c8523163622b45c645238d0a148c2988a088a670164135860513c229cc4dd85330ff21aa2539c6050c462a2468b45338a6629cc52a851f228a459a539c7690a66344c5394a898c0a188c54b49e180b209ac30289bb199a2e545c486d913c1265e1ee8eb1132e44a2333c3dd00b23ac46f48667044e3e5c28f8d55150126ee4dd8abc94a70f744f5cb1f173622b636c82e28ea318dc4f546a9959e344c553447d88fa09ac45683db20ba16d415f86370d521d42456ca53115a2a0652e8a810ac62a1252ec56b0aca2d82529c6a917a211f44568c1304d60f7452982e315fe2c342bd8b0094a7016458b89c9963215ec59242e38d4219247dc82d70e7a147c56582e288fb1aa4135805917c231ec302847d09b2294c4ddc9bb153a15a460749bb94ba0f644dd8d57228a047c74389c90ff126ee52e851f13763a1c53581231591297662a8569154d294e52e8a5314ab3ee428f8a55223111f6302847d143b2a242b58b6488fb1aa43028c7b17c2130c35086450e2628745848bfb156211f422788ad1815287650e826b0a761a84354860517c231ec26180591546446408f8a8b12352a8e3508bb118be311c1e18d550af6314250ec6a90c0a31ec5f0805914392a2e1e18bc6943b22b450e8fb91546346a50ecc5f18aa15c462846a984d62a2c50e86a895171aa413584d9199a01643608c7b1abe18145448b65163a2dcc5cc856b1fc215ec2788b7e93c7311c2958a288eab04343aa46a984d629e402c86a91c2e0c8402c8601163e2e2c54589e3142129e6302862714f12a8e291919c94f3016453c826b07b2181455189bb17112a8e02c86a90c0a4afc68b8a979a4e15dc67c4a798c0a29e4529453398aa31742998c4694f3181455e8ccd00b231ec7dc8a5d98be31542bb8c4694ab047c6ab4a53981e300c2bb8c18943b18e443449c98ad2159468049bb8ac215a45628a9d154e26ae4a4811f1d0d20b61ec863b2286355c8a284f309ea20b47bd48ad996612d44564997a492110a4c5c3d9093925de34e86911c8622ca452cf4f1a35228e45188a4927733cc8728a6a8bfb17f452e4107820e15c467a48df8ace294a438c5310ace29523a9cfb124be11123a8cb2d046d199e33385690ad630fa378c1f30b45199e55185671549189e8d48b888c1f2a2c2b58b66862b1aac3568c4884d709ac18a45bf87c22aa2135c26b0c121b0400e85bf126216c431c908b165a4a9490e8227125a443c91f8bc48b7f18245db909b169a09ac5db85bf0c1216c4845801d1cf6242445d910f178a2cec7f08667175916fe02c860904d62edc31c85b1254a183c113910f0b7e2f12307c6c11c5a0cb40af45bf95723e5a135cbcd0c1201643608931213616fc307862704d61bc416b89bb1bd5183e3048bc50c122ef449d85bf0c1222ec3508a79176a2fdc1a988da8b7f16fc36089310c1e07e43818bcd068a443c5e4851f2395189e50e8bcb17ee2fc416d8be88b7f18243608931213621c43138bcd12ee272435687530a861b0c3a888df1072047c13087b7227e4a5c2df48718c122ef445d8bcd0d5a1ccc378c6090de214ac5a7460f8c121b04498909b135621c43078aba90e32fbc2b58a968c1f18243608931213626ac5e6899709e2262c381860f0a3e2fb489f8fd1145e438478985528c1f1b04498909b132e1ab43618751106e183c43849ab8c122ef445d898b0e062f3435686c112621ccc28f8ad917d924ee4d5893b179d2fb62d88de90a16140c937885523ed2b66350860911761b04498909b078629e47e18ad894f3182445d8bbd1fc213c453c498b979a1ab430486c11262426c4c58bbd11762ae43994bcd8c122f125e5cbef0ac62fca55dcabb0ad632fa5a6ca7f0ad62d325e4ce871f2e047c11381b31bd21f742d14bc795da2e545448bc716c92ec65d88c5d154e31045e3c6d908fd2f1602c8b12977f44bc3ee9210977b188c3178bcc976f1b044984ba78b62007490e8ba70b892ed63048bec97670f5482e4baf80a201540d94ba98b6239741d890a896af0f5c5ab4acb844e149a554c637110a4a540938aca945b1c0c87c430589f21562087c6230c5a338202cc10f00b20c1418a83dd0a76242c27987ec860b043c02c83050c7228b41c083dd1bd249bc5544a2d821e0c1431c85b10d7e171c42a85c318a628b4278860914f32d745a8857b169d0c1608785b10d7e) (ReplayFast.packedGroup 6 0x23a2567d2491965277635e89dc95970f8494a4ac984fe422255bcab70d092b163528b0494f71afc53d4abd971e2e942bb8b789577043401c4ab9a1de482a4eec6ff13b90b7e34e82dd05be28bc28289570255278e4f184de91db2c241158af081831af4060831a8003000447682811f492ac63ca81b295472a8c4fe4779828a1de2557c79512e9286e54981231435149e0a28526955747846034969825225a2554c6990d3a47d2553d1c3125a0f8c094850a8edb151c3b6849a80b70f8c02d4aa59a42159c6724aa3845627fa53dd01d021629ea54ec0cf2229255e5558956912b450c44a8d5695371bbc87b4a998f4a1edc2ef413387b204ca1b7c36f0735125e24b81a30a112a5e92c80631cc6003a545c68b0de5177e94885df1bed1e4e26c879295130d0c38190f3121527864f086a094a70b5c36b9104928f141451792790a051bc638186f0928b25144a3425587c20952039c2df00e5269670a8ba6832715940c945c794a6171a3e0c703177d01ae027806a84bf10b412f4799934a44fa1aec7990f820d7253cc2d705b22c3a539d15f0739299e1158aee94ab18e48b447f9868e1fe2182c9330609278602789e08d0b1a64342850892ff4824009402583f200944bf403b80761a149164a5387ba37a215ec1450579278613a89e0949f035423042098412284c5bc8525171d29069288fe28ed301443b4411d8d3604724cdc5a90b562e4a316c62f0c5a2f4a39cc739133644ca51dcad70ad2347a514c5a90c19288e3118d24943f2a4c2b48bde943b2b442b48d18911b223473a496987be252246fc9691f223b1c0a48fca917b22f446f414180820502500c8ed1f391b0e36184949337014c4cd49f983ca0774566414f93f205640a78eaa93f33b2c0a88fce856f0adc0a489d693ef055c77b49eb9aea32924f1cf93093513e670284f90ab5266e39c80ab0192453a2e8c5d30ba241fa1e0c69d0781041e083899a93c34b24152493ba1ae24ea4e8c62d0c56337a4e7c6ff0d9d26ee96d8d0c936f068c24d49ab872e4a12083c10719f9266e0838d1c8fe733bc8cc91930fe5266691582a2907f1d344674429907e10d4214842f1e1d265e8fc899b22c5262626784cb16c5261e8078d8f1d6921ce4398b52844b46041124959896e139a41fc83f084a10b478e493b997a13346644837942620dc59148df9482133452348bd899e132c52848738aee2d72434c8691dc521c683d81511fbd2026439880890d721ac2e985d5216d21ae83a85d120f921a683a841b20f120fe86884331e2120e601f803d0001205e07181ec8ff71fec21984251df11bd637a881722c23bfa1e0c69b078120de0988b789013202485748338262316240bd0e3081e3be2407c0f709c9202678084152169200688b8ea48ff73bfc21690ac8ff31b7c49747f18fe2249a3c0c46310124a42399d24909291c6e04580871bf11b8643a83e1258e08d400446dd8116021c15543f989da0fe2361d249088108ee02a823a8d83358435bd2c110f91aae1f091348a870f742a146a184ea0aaa342c129024e257a338c875244a04a409382a912bd189e89a8933001d0b8e80b82e28c174c1c92981151a750bfe17f8f89147632a2300c4070b5f0eec28145ad8d561fea2c7c0db0e350f9629883e48aeb1c0c89740278b72009a298c5b31765149e27991948a47017c8eb451d80be360a12fc04104bd0eae25883aa89df070c407447d8c6e4b12123c157048d0cd607483348007070c0014445810e25621fcc6a50d6d0c8636e8e1e862b49a492942ff955e27e40f28ac885c727dc54d40578046028c02b8f7a857b32cc23080d504d7356c65240a189fe1a7a02dc0a100b509261ac85e8804b07e4908810d2509006600c824904d60094300844500b20f7429d88691aaa149c57b8a010c6e2c5c58c8227162a14ac2b186848493009400c860100b211f42df82090492315c6218c61062a159c95f42498412009423e85bf04d60f743008445003201646f4822715ee2c6c58a85670d090826012826b07ba1804222801900b2147c50f85271aaa089c58c8b1b0ac2148a012c0190c0a016458e401998f6092401286010c0a09ac15e862704120f6400c8a6b14461584743886b14cd006613586050c02009412482bd04120f6435686270d8620dc400840d0d820b8c2b082ff0032047c7438d5e803304c42b086ad0a1225242758cd51a1626e44db88330a3a3e5c74385750b5e16b41fc804b0242006217fcc03135633a2104c6270412237c53542098d5a1b0c41b86a105c6159c6688cdd17f626244c3820885c71ab436188370d42303c4e789d11a2e33cc104c2d71f2e3a1c025812104110af6012860508fa092435682bd0d861ccc95f883f0ce233345f08c151a2e1c642c98347014a303474342bd84920094302826b143e0af452a91ab0a62205a15ec0250492181466686a10c2e20e449d8e41234d0926135853b004a181402c86670d82283c196858f16e508263d381311c0e0bfc10482bd04921e0430585ad09de1832087c5b707fe0f3c27b8c6a804b18041358445004a043c1ee8de9044e0b8c36c86e10a462c22171c26b021e0f747588601088a0094190851f143e3554171917b0a62293a190c26b0c021114012810f07ba37a41138eb11f2e36847178b02821f09ac3008445004a01645c5810f0642))) (q (ReplayFast.packedGroup 6 0xd8c3b0857c866b41c40ec827304ee0a3483782ed06e60cd459f856d1679045608a92fe86830fc408a813e83cf006450940f585e6406a078c87102920d0206cc4a120ed00a6014907901e2133406480cb005241e42c8903d08aa3d5c07a906f03ce0324065802920f2164481e84551eae3b8c06c87630e6a09be92a872281e303c47ab83db04de41da1edcee3007a00a483c84a501b2141c0149079019611a423a83da89634bf47ef44238a0241ca0a0cee30282417a1edd0d320e503c607883db20dd0f9633a906e87b700a41e4c67520f10cee6ea901a84df3b8c01e802920f2129406c84710a0d08ee02f8ee283cf09dc140823a81b300a483c80cb081a036483d8423082e41cc40d907481b300a483c80cb01b210946279072837319bc83740d990d200a60798f571dc60f6c4298ee301ee40f40798f5701f241bc014843520f612c47d180d924e610b483940d98a023872014c0f7207a06e439392271dc603dc81e80f31eae03e483780d900523e8a06cc0d90e4e489c1ed8ee301e63d5c07c906f03ce09bc234875307b6281a137c879012f025c13b823b84f609bc82f41e78e4e489c77180f31eae03e48379077067641d40f3843720e611cc5ec83c9012e09dc13d85bb20be08ec83641e7a0ee0cec0f390748677036483d8725236614344cf41e7a0ee036439586530e4e489c1ed8ee301ee40f40798f5701f241bc0f38587102e0b1c5ec927320e5079e83d833b20fa369c5a785e70da215e206cc1e701b241da0f3c0f920de03cc7ab80f7207a3b8c2588fa30f0a0f9206cc0f7207a06f406c80f920de03cc7ab8ee307b612c47d1872b0ca61c9402f80c9027213540f38181030a356c80d44d581f20b1483744b18e4e489c014c18d005230842c7905f04ee09be137906c87cb41d41ed80c90e4a1d7c3ca8fde87b73b8c07b903d01920efa19dc0f7207a06f40798f571dc612cc07c906f067641cc02f8de724aa2f921dfc3f102a60efa0dcc1b703720f5680d8dd51fbd0cee9399075096203e483782b51dc6017c0798f57007a01fc07b903d01b2032419d8de724aa148c46b83f1077f1e547d143418a023e8a19dc0f7037a40f2109c21304a5083632186e30676083439f868110ba35620d8c1b104ba3222161d2910f46490c16c834711ca21f412e82c306823a740ae81d91105096e42c81d91531088e2d486e30f121a0c10640c58d2600dc31c8531254a17141ed80c52576123c0c586750981031636f86930d1629b42259125090239bc2a484c1097a10642f78ccb04b500de01b8d61068e220c086808907ca00dc6b08347110604340448531046500de0628223006e00d401183d50c4e2d1c2cb83bf0a05088e06280a5068e18e435584d50b364a6468340c5818a393435b853104451ade00780f717b9088e7408223018a39348e98e6e8447031411986b6819f3acc8a840c58446023406280cf10c62f72111c531068e2b641118d61021a220a111c63903de088c71189bf072e0e4c1658a970d161a4c12d896b0d9a12ec2f7854a844718e41114bdd801e2d1c1ed84e695971c1447a475d889e19ea152c75d1bee089c3db82a50f9e45022efc1d90bbd20461a780a510221f3c3d287b725223afc6fb4811a3fe4b3c0ec82c3110621f40ae88108b9b0f8431b85cd18a62b2a5eac6d72031206624090ff06a2137c40c921b1c76354a500c0e31025222e00c888a93df0e9c2398245205e0252475c40d22ae101c7cd8035260e261a2c9c84113dd0ade0ef85690b25000615b80011401008601088ea9097020c4254baf975e108420c8ed2975f41642198ece8a9700642a5493381c6039c7e9454f92be417211bcbaf046d090e7288e9681872fa41218bdd004600d401b8bd50186153c49985490826119a5eacbd503152fa601b825297bb00dc349868b04a6090c12d85f119952f56336825a861714f46a9830b1aa92f4e2bb8b4e881718a4130840b25212f4620d8838940b28145a149838d1e13a40ff8bd10d961bbc4c14bd18d1e13a4726869d0d321a5429f828b179f19842f7409b89e61a3c34c8945215213d434e86950d96142c376809b22d11e063a0873d0e7e1e02119c235046600e2403c0ff100d2f3619486bd066120e641c80749797216c84f4bc981c601ea254c065010a12a4906449d8dda12725e3cb4303ca2e22002c70100091ce689f85050a1613d439c49bd8cb61422452cefd0aa23aea443c887114a33ea4cbc429137a265a5d9cbb3082610b47674bc5844e0c823e1c7c322292f063528bd485cf08ac16c85a902ba482c95682e70f712c9e29d8d56938f1284235877c93771d0c23d475f97b646cc28c84af0ebe02e2443c8a51375216e287850d1fd91e1e726866282ab4814443885b0f0e0554750485b910e216c745414f829e271a296c52d164d2efe8ac8504977b3ea477681491fcd2ede57382c716792ed681f8feb029a3bc25d9d05308423b32436c43308323c120a5cfbb10da055c0a58eaa97632c6c0988b70975b39347524b11962204c459e4ba79f323b4c0a48fd2939f1af44e7405b8252016a5c6cbc122ca2f725b4c675217d2aa63478aa896c712bc83a4a05858e2bb24fec9fd058e28125a6c3f301223daa56bc5b515ae242a596c53f22792b668458039046a0f922dac6390b6a08cc2e54ad78d3239ec4844ad18dbe) (q (ReplayFast.packedGroup 6 0x24140fe406d808e40f400190790b2e002c7ab8ee3007a036c014818100da139c26f84b7096a12e4234907520ee41f404a83a90e6a481c0f040b1a4e641d2036c00320f210f4839843b20ea0e942068181008e40f42cb800b1eae3b8c391800b1eae3b8c01e80db000641e401487250e4e46cc9138d77012a41f423484b909c900b609581110a05002e771800320f201b42429077092211a4023903d005a066480d81a31f4604040c08e1b0292055c7ef907b0fbe070c1c589bf20e241bc255855105660394005406d80da000c83c84df008e40f401681a31f463b8c0a48fdf02ae41ec00190790fbe1dc40e680870162018c1c3907d10d6394c2a690708163000c83c8047207a00b40d18fa31dc6055c83d877120ea10f483983a5081a05247ef8b630332406c0e6803f01020404043906f01ca1474618894f10d501b6023903d005a068c7d1800320f2165c137402d800641e4023903d00523b8c01681fd0b2e41ec438815705a23e8a016cee300be000c83c878d20e6011c81e8e1b036a072c0e781cd203641c47ef808102923e8c505818720de11a424280e5056641dc1d384ab08da0912001c06d0006011c81e817b05ee3b8c16e802900da011c81e817b05ee07ec12680b1017a1c0c1b88e1b000600b483a82770342207414e906f24fe050217bc02d20ea011c81e81cd1fbe14642618ee310d221c429d8b4e849b05ec0368003008e40f40f98ee3049a0b768e78d311f46007c0a4813f1fbd093670d8029008e40f4001806d02f607cc77180e70e060dc401690750946019440e81a120be0a5414e824c82f700b483a8047207a00a403681fd039a3f7c28c81cb203602040e79071036a445c0ff84a300ca000c2618e1b1dc621a407381491f460c34837866f056641f49068663240e05ea036c02d20ea128c03280030986011c81e80291c36068c0cc8fa320363b8c4348149007e3f7c0e6806d0406070c16e92531552142216ec3711dc6039c0408e1b05ba0e2c4df907120de0acc4fa42dd80a600a43e5849320be37446b48295049b41bc8b8906c80db000c023903d03463e8c771815720f6039c0cc901b034e00b483a84a300ca00a470d85990de6070c036907300a61f2c2498d6901560504837829524aa234c836406d8006011c81e81992036068c7d18ee30386161c0a48fdf039a00fc01684c310d204040409075074a039c251806d0a0e14742358c3108aa41dc078c4bd012f192c83e402d8006130c023903d1dc600b404b8fa3049a151c07842d1809e448a126c003008e40f404b8fa3239e068c0c38ee3005a00a412681cd07322a240fe424d8006011c81e80971f46061c8e7863b03463b8c0169073008600a470d8fdf038e06840e581cf203641c404083e5051a045640a8a3081e3473c1838186812f3b8c023903d02923f7c97f8035012e20ec0e24097808e40f477181491fbe073492981151c362aa42f081c4805b000c023903d0052386c1d8802d1f46055c83d8439213a0712016c1870346473c24981a1039a1404438400380063f7c04b907301e23b8a001c3e51eae03842618047207a073497e9253027e37547d182eb0066406c0c4800320ea01947718869005a2d3c0e1824d062e1354838424da35a47720e2c66b20f900b62068003008e40f47ab83e5039a04fc01684a524a600a402c81c520ee093443585f3173a374c5508aaa838b11c40e24003808e40f497e8fa31eae375480d8189039a04fc07e809720e6000c21c826f84de41ea001c547000641da137c1571dc5093625e8270842b41ec438815725fa3e8a0e2c03d11f61c9c91380e1012a141c0c0858703f9025e04b816d884e3b8a04bcf57012e011c81e8ee300be46b40b692c1008e40f41c8839704ee2b4c3989071094a386c0e28815051e1bca0e2d07101c201fc3a281c503820f520b6c02905a1025e771906f1eae05b423a8735012e1d8a0b6c26f1dc501de97f8fde808f3b8c0ec815302b20fc47d1907b0216011c03b9307027e375453d80d52036202c924840920e641dc21d85510e5a41e203bc1d902b241ec0a98fa307e2042c071907505ba406c17b80770a0232948398e1d00860e940958145009e3d5c0c289ef063a11d483b8469049a41e203bc1d5021614048398e1d260e0bac61b91e720ea0e94021818103aa41c406a901b16c606f4071805f03b201dc7ab81af066e27bc18e834702da41dc2348a7c80ef06040ea907120ea06f4071805f062205b419a804301c608543938076842b085482f83a50c9e16f41e54311a0ea010c0718c2910890bde0ec83be85bb07646ea83f0808f07640ac907b02a63e8c1f880e30d3a1a4417b8f57007a0d8c175831105ba41c4280907307b6011c83a8b63067606f4071818520e2017c1a084d584ea05b6836881502d9011e0858e1b027e3754066901b030a27bc83b83b90eb2417c13a804720d90f6e2809073007a103470e84270a8e41e44118dd520ee051480d818113dd0d8e0ec81531f464aa41f8434188460cde838803d00fe017c01488450fc2481c913920d01260acc13b82d120dd0bde0ec815920f6054c7d183f101c6017c1a092a903a2406c04081d520e2013c04381bd02160bac16e892702560e8c0c084f90a020cd48368815066e05b4640855120ee0ee483a8b631c3a1c520b6c33701020bdc19b808102da) (ReplayFast.packedGroup 6 0xc024907b08621f4439786e501b6002c2c384a509a101ee024907b002e000c3c690791dc6039c218807b002e1e3483c802902d6012483d800b0b0e039c21880948093108c0e2800b1dc607ec7ab803d01b6161c001804920f2165c81e81bd017a41dc25583a708e6036480d8149102e06140d087ee830b0dc483b801708a6151410381d320e20dcc8d0906e8293036c00181e081b306144f740bd81b202f42a34049817a03647718049094205220e2c1fb1eae0364771800304ee091483c81c5081a10e443c847520e507160e290770a8e03620e2c24520f23b8c25081c4848b09dc00580171dc607ec7ab803d01b2161c0018597087640f40de8773030a406c2a38823021a08561dd817c83f700a400580171dc6000c70d908502d618ec0fd905f0082085483c8597090a20d481e907705360a4c07181bd09560214837906d055e148a10ac00b0052005c0b5908501b2130c29d85010bb907ee0058029002e05ac842863b1dc6386c14f883520f212940e240d99dc641d406c907909460716024842281b3108c0058597207a06f477180e316c602f483a80650b0e000c20a804300ea1c9439592550ebe194c7ef8817105e21dc838920d06aa292a05ec53b0015012600b800b0b0e000c05e8e3f04221df200bc00b0b0e000c0c080171eae068c0ce903d203606dc024907301b241e407581e903531dd492a8e3f1dc503660249073002e3d5c0d1903d033a406c0db81a9001606042c380030052386c771804301c607a43ba925500ea10342158e1d20f612dc27184911069012600b8f57034640f40ce901b036e06a40278181001601249398ee320ea161c0018e1b01c607a43ba865324aa036482f8ee10f06107c837907b0fd620d206cc7dd11620a44837906d16c61fa2024cee3002e3d5c0d1903d033a406c0db800b0b0e000c0c0907901d607a43ba925500922f2204ac46909120364268404983f641e200bc00b0302161c00b90731dc6025481e81c520f201240fdc43103f5012606d80030fa2012439541c5812a40f4771801720e607140fdc50120f507160c0800324e641d420f87d10e56194c1d64095802e41cc0c0800b032e406c2588003037e02542cb907b12221d3c8e092870a8a154487f9076812b3b8c83c81bf007a000c21981870fa211a4238872520ee02b494385451132071200bc01701b63b8a00bc00b002e41ec04a8fdf0302161c0018ee310a241e42cb903d05f207863ba81a1a4aa4ce204ac01720f6002c0c0858700063b8c42890790b2e40f40de81e90eea49541ed87d0802f005c7ef81e11dc6406c0058587000610ac3e8872b0ca6037497e903c8093194c06340178a1e01240c0800303421f9439b87ad012a41d4234847320ee441c2a281e1203606fc00b41e18302065c81e824b1dc506860c0800b0b0e000c88886530e760be480d81972079061e3e880db109d05ee771800300f105b6075800300f701ec3fe41119dc6000c03dd25500f502f6014846908ea05ac7ab400b8006002c83c80bd20f604442178a47001641e405e858d20f5044605e907b001641e4001816d02f60f7408881870b1a29ac3028a6e830f2034567806c822302f483d800b20f2000c83a850d022105ee83d9079000641cc6aa843f220e41dc235858d14a105b605e800b0d5102f600590790a0213f483980bd08d23b8c0b680031c36010c71f87270c9e42341e383cd20ea0e8c1d39077011a492433585bd20fa417c51985e70eb105262a39076822329342668a5a817b1404839800b20f2000c05e840d022241d41d281491dc6010c7f48e3e82931404839802908ea3d5c0c3816b207a06040ce901b1dc606dc07580031c7e1cac329859103d1044629f840d0a0241cc0018ee3008638fc393864f022211ac7d890768223000c52b8605079902f60059079000622f2023ca5f14b1002e0058cb300d9002e0058029008d01b60018a68808f12d42724015a56a14da005c00b002a011c83a92730a06355434786cf00321fca023c01520f6000c023903d00da41cc20883a5051101b62409077008e40f400a907b083a0ea40018288808f00540058e1b008e0f6424686f320f6000c0148ee3083e39b40e58a4b194a45aa023d07b000641cc6aa819525fa406c7ef850f11ba1eb200ac4690006386c2808ee320e6010c00a804720ea387484686d50e5e1f4403a8f5701ca282c8374047887612dc7524015a0e63b8c01480472079002e2348029001640f4036907b002a0f642408ee320ee02f44ac9074817b000c20f83a90511005670d90730a061a3c34e811115524c1c7ef80bd002a3b8a0a0c5fd14c10056206907b08d2010c09e87250e4e2f6c32783c7002a143c3b740bda0f6000c70d8a2b20ea2024932406d805214047719073008f038c023806d12b23872036c0e3008e010c00180750e4e193c84683c720ea0e8c41140478086000c206843b00ea25c483a400b88d2000c005840d07b241cc97e8fdf008e10ec7719075008642343af87d6808f000c8a28a688017000c0058501090241ec83b84ff0ab2065480d855114ca29142908a5880171bb475284b5136e445a001c047207a3b8c10a800b1eae3b8c0019079008e40f4014859700da07f40e68fdf017a103421d843d20ea2d8c8398519074a0fdc97d872f0e4502f6023903d0052000c83c859700da))))) (q (q (q (ReplayFast.packedGroup 6 0x41b483e808b108502a6888872b0016235c7d14095812a3b8c21080b0812b0254054901b0112031c0e88ee3002a41dc25581bd00163e8c001802900be00fc07180750e4a1cac8d987430272194c0f480d7097212dc83e90750752267c938856d0ca21162063c00b1f46000c7ef8ee3007e038c03a87250ebe02c2054c01520ee002c7d1855105e63b8a04ac00b1f4606040c6878d1ead023e0c08095188901ee02f842b01c6475409e40498202406a022c00b1f460634022401f81c63b8a00ac00b1f460054047903d003e3d5c0c680450f0a007c7ab808f207a002c7d1818d008a0124839804d000601ec2348ee31c3a061a00fc01f090a41e4047903d0b221294075846901b213440b68ee2803f023c81e804920e6002c7d180030052031c83c80eb01e2035424f84bb097a41d4070907d037a16440f48181030602a480d8ee3003e38fc5e181790e4a151410286470b0503c6047903d018e41e40758003005206f42c880e103d20604054802308be0124005894881c301248398003035103660249073081a103c2a39074818f023c03d903c811f0054014808f1eae036425a8485018d03660249073011a000c01490791dc6017c0738e3f0e4a02b403b80d920ea12ec1dc82711fbe035c4a081b5039e406c6ec9071094a1f241ab816e81b3000c02490731dc638fc39291b324aa039c02f83fd01b23f7c06e81cd203602040e184a3011a00a490680f101ad036603b8003009241cc7718e3f0e4a2f6c05c407780163e8c07e80ff00ed023e024808f081a151c70e408f801601247d1808f203606247719073009a000c0c3846901b1023e024907300163e8c00180dd1fbe03fc04780e120ea2d8c05c85190eae4bec209884481c31e1400a408f81ba3f7c0058fa301fe01248398003005241e4047907509762502047c40f094602e428c875725f62112024c01500163e8c00180491eae052483a808f20f20114070818d031240f480d8ee310d220e439280dd0ebe3f7a06ec11325fd023e00a84b5087a0372024c01500163e8c00180290912014c05481811dc600fc047840d087a012483c408f80a600a424480a91ba2005470d870900ce023c83c84b50b2a1382047c0290912014c054800b1f463b8c01f8181002a052483a80030836012607380750e4e461c0bd4015830a406c0b58f5720f6112c0148ee3011e41e425a8485028241d420f801503024acc02440158a1a000c3c6801920e600543d641858896061483c808f9dc6039c0474185830a002c89f418582d63d5c24284b520f6000c4be8e4b220e117c0cc907320ea0e8c81e8411051105ae2258ee301b6023a0a0c00b090a0682047d07b20ee002c7d18ee3007e000c04790790862163425280750e4a1cac39791b30cca1b942688469028205ac83987ad034241d20a0c58d20ee000c25d814120e905ae83d808f20f216347718431094a000c0058fa3007e01d439786e509a211a489f8e4880873b8c83d90790862002c7d18003007e01d43928bdb0f8e3f7c07a8043088d03d60058fa3039a074407a903c811f41ec7718029096a023c27284b500163e8c01f8003005211a424284811eae41cc2158187031a062481e89412035023e005808f0902142a047c58720f6002c7d18ee3007e000c6cb87250e5646cc5ed82050cca1f1c7ef808f20e610ac3d6853920ea441c02c89ea811f161c83d8ee321fe1514046800b1f4600fc001802906a210dc83a8b630a1a0eac2c0907d0392210c838404580163e8c0b5907900163e8c0228003011e41ec0c281951dc60fd43e841a1a27e441a0cac41705de41d20c2d07901c2002c7d18045000641dc238911c811f41e4070800b1f4601140018ee3011e41dc3ec8d92811f3b8c0c2907901c2002c7d18045011e000c0a4907507ea2f420c2d07900163e8c022800320e620a439a874902f704940058fa302d703fc08083d4829310e42a340dd890201ec253903c81b3002c7d1901b03123b8c06d8003005241cc428824720f241ec25a80c78b2e139203dcee3096a002c7d1802901c601ec3958653018e06040c689931ead031e25a802909ca000c2c380c680f7038c0058fa3007e12d4001802900ea1034271405d8a8a43fa024c00b1f46040425780030a1a13bc2a290ff20e61eb48a38d8680870074014866b054e41f200bce3f0422271a005c00b009201747ef801725fa167a00bc0d920ea01ec83980491c3612dc00b85030d1e1a741458ee3081a010c0bd401781b241d425b8017222a036483a807b009216ba00bc029002e002c26c816b1eae1cac329805d1fbe161c00192fd207a03741c4901a80bb01ec839804920f601742158ee280bb052480d804920f6002c2c380030a1e0174488414980f601240a48d5503290526024907b0a1e01ec839800b0b0e000c81e8ee3027a1cac3328534827b010c09e40d980f641cc024907b0016161c001841101b23f7c93b875f1005036603d804920e60e9483d841100064bf4144903c80f701ec83a804920f63b8c20f80d920f23b8c00b878d1eae01ec83a80030fa21cac332804920f6002c2c380030283143429a40d980f641d4024907b082e128c0058587000614345a785351ba60f7440191b302820fea03dcee300f602f6939907880f701ec7ab800b017a11c483b808d0976130c014867520de035c37892c2817b) (q (ReplayFast.packedGroup 6 0x281c5ae80e1167629fc0728b131ce22bea072c0c701bd03860708b5d01be14f45e98b5281c3037c89e8b1315f629fc50388af0e7a03845a98a7f15f61a9406f88bb16b2188c32480d70aca2d42070c0df227a26d206fc01916b503661a28d5c81af02a465240d1930606ca063c6bd09d102f6352862f0c89013611585a90c520b641308589043e42443d487a3009a0dd43869243050e0a0c30d861f1056037c0c48473058212b40e0921281730f6426c853b0f2612748e7859e816f0b1c5a540b38b2e2eb2058c53115b102a66a9853d0ea9029e6438a37026230aa04bc019173902564198cf6811f1c344c7408b803214fc530853b14de15dc53a407b868a1ce2016c3dd070214ec02a802c80f3051c75740778b66172a03acaf715be08ac58e406d92062e62031caa3141d014e95491590a11012695491590c150116130820d1b9d010e43690c308423c1a014c04f021a067409540238bb21a1a00fc347014a06c44724017802e24c402c832b00b20b3c3028b43163a28143568a0f16e614ac84b8ee50a762f1a00bc2cf0472244c7b9833120c9005653c82e50f461e9c921833d161e280c7038b2a8017259c7214003805241cc0228023086e41e400a9077000611c47ab805308d2007c81e876520363b8c07380170aa2010a001c0031dc6008c206800b1f4600fc022802920e610dc83c80e700ea1cbc372801520ee128400b907b0b1a1342014c023081a002c7d18ee3007e000c014872700f100a60058fa300063b8c00a9077074e008c01f840d04be417c00f903d0052193c8c383c708d211cc7ab8ff5030206640248d86802f008c206800b1f463b8c01f8045003e40f400a9077010a000c014843b087241e483980e71c7e005c235801d074e440c39285bd0e86417c23d86750cd641bc83e92e7097e25bc83885730229008e011806d20f201dc03190731dc6007c81e8029085637d483d402380da41e40228077222a008c0058fa31dc6007c81e80030052386c03d8c2d0fa203947ab906f011627a203dcb4f002a41dc255807b00c641cc1d380030e4a1d0c229857b149501ee0369079008a00a404b406d802a41dc03190731dc6000c036407780c641cc7718045002a41dc00184b720f201b62138e3f002e2d3c392856d1375018e02283b100c644549399079213a455c771801f207a005483b80031c3601b46ea835b1552406c2a9855108662912036c04524e641e483e849f0b9e3f7c03b806d037101de0e38ee301ce41f402f801520ee02140058fa3000641b470c884b0576495471e92f3185a1a2465386590af6132c22b406d9fbe071c77180e720fa035402f801f207a005483b808500163e8c001806d0e4a49545ed8169100e41c4175831880db3f7c0e38ee301ce002c7d1803f00be007c81e8003185a46b483882c109961d3497b827702123d5a031c045017a3b8c2198b4e808b01b4031801f207a01140e6801520ee000c01492ff01ba045c0fe901b0aa6165c2a888690a762912031c01f207a011400a907700163e8c00181811dc600fc03692ff00ee037408b901b00c6165c83c8869038615440738ac080db007c81e8045039a002c70d925315521412031c55b00d901167ef9075002a41dc0058fa300063b8c01f806300f601144cf407b9dc6108483a4063a4663f7a022c7e525f6444439780d12405007e11d801f20f21644075801520ee12ac0de808500163e8c0018045241a204c8f581810306406c04a807b20e600540058fa317723f7c3e3907b189e0354563404580f641cc031808f1fbe011404a8a3f20fa0ad4054906e812b007c4349255003e41e4075800b1f46000c6168ee2808b007c0228f5700f641cc029808720f2164407581bd002a002c7d1800300521dd40f481ed0302060c16280a7203641bc146829702263ab41828e550ab1023e00f90790b2203ac0de80030052023c83780a920fa02548f58775125502560058fa301fe01ec839806300060252054c01f008a3d5c03d907300a600a470d82c1057641c48368db5051a124c1bf82d2812b02e451f9074811f007c1e4406380f6018c839407b802a41dc00f90790b22000c00b8ee280c7103400f80451eae41e42c880eb037a000c01481110eea1ff404781e8803f06f400a907700163e8c001809520e60134031807b003e103421d8ee320ea038c03a92550951022e24880b71a8d007e0058fa3012a41cc026801520ee000c00f901b0202060c2a8808b0249007e00f80a901623f7c2c3806300163e8c04a9073009a005483b84ab037a02140018ee300be2804906818124aa3ab403a85591c3a13dc41140b18152161c031800b1f460254839804d002a41dc25581bd010a000c07f87d51b02060428c9075104600d410a40a980c6005483b809520e60e9c0058fa3009a12ac0de80850052137c2738469096e41d4032801f241a1f6c70e83c680f741ec00a9077010a025483984ab037a018c03d8ee2812f12dc3a3408b86fa1e82031cee30166002c7d1809520e6013400a90770956000c0548097081a01d439280c720ea2f0c3af8fdf011602c4837801d00c621aa063c40d00163e8c014843b096e41ec3e3801d1fbe02c406b4097812a002c839809720ea268c4114097800602cc00a907709562f0c2e7865f012d02c600a907703a248d407a408b80520acc15782b520e2) (ReplayFast.packedGroup 6 0x132020c0210eb64aa409281311fba05140718585022e01045834117a552049409880210b0a095c7f18145020b17542e9900b1076404202fd13d0e02011c092807b2552001401081450eb6038c58e81050b0a017a082d13d000a1c04023812500f64aa401081450eb6038c58e80df0bfe3e1458f40e3823e3e144a2888f01be101c22280e3162a2b7c5a68b1e81c704c40bd92631e85036600282bc80f7001403d8799150901ee002804700eb15ec54740158cce3dfa002c7011d32047c03a913d008e0d140248125000a14a406f87010b0a149422890f90c4201ec5838b1f17160b5c0c181f9002a0364882407b808e047c09280050a52037c4a2852500f617ec5c440d99b6205646a6407b868a01ec3808075227a011c024845121f2188409280050a52037c4a28183002a17ec5828a53173101ee0238125000a14a406f8945227a01a62fd8b1c80bf17ec58f4005868a04940238701227a00147c289450092037c02f81310c062c7a02fceb511d61084805403f8d6a1ae458f4005807e00145b287010bf61b2c35d8b66809b05ec08b804194ce2e4a002d13d0cce01a403a804d068a06040b78125008e44f41b88fd5000a0d2c1c18fef01d2010403d8fdd00be3ad406c82951fce0ccc11785e915321ec203dc371227a05bc03a83831fde09dc0c0915d1fc63ad406c82b1054201ea02fcf431fde089c3e28a410545010603a82391fba011c020889b0aee01b2020c0751b9600fc31e8a2c800b01d40268005008228d411c8fdd0aea403c266889a8083013400280751faa372c0c08277008204147ee805f1d6a0364071829d051e3d0c7f3809304161d2a02fc075009a372c00281051fba010413b8fd5200206ec6e4814903020dc475a805f01c6036414e828f1e863f9c03f80930572099c39a87310e6e49543a286530e4611340f583c50f2d036603a8dcb01b10416380829921f1010675a8041007a3f7414b8f4280d344f403491cb163501d68e58047024a04c489e8bb100d344f40238577164901360b78149007e04940238701227a0dc40ec838507260d6c0fa81f9009a01a40988bb1162a2c8436c837a80d309dc0c08dcb20023fbc15980691fba3ad403a807b8f163d0a03ac2a10bad01a61598dcb030204943df8f43034606642eb82951d6a3f1c1318bbc809b0d6c0ec8181024a08e40268fdd20023fbc15987bf1e86068c6e8850a809b08e40a4813117622c5403a8e1306f500fe1a2816f024a011c380913d06e2012403d8d4b11ea357411c8105070a0e4c0fc803f00c204c457b8b1d11862c845878adf00ea16a402690690cda102a01fc239030204947ee90011fde226c15987bf1e86068c0cc84910926122c75a81391f8e261c8078069007e20c426341058e0201ec6a588f5029208e41a28d5d227a011c0248125232e04e463d9181030a1ae40988fdd1fce041456e8aed15e229e445485a90f4618342758e2b15c504161058fd502de049413c827f1fde3d0c1c184910052124c245814f1d6a261c7e39007057224cc0208104830b08e45908b0f15be01d41309062827308e47bf8fa1026201d203dc3450e02145c1d74047808e25145b987010b0a17ec5ba404782720d1438080df008e061c1d786950f35011e06f8139068a2bfc38080470c0e2dcc7c2892f16ea01ec5738b770c8216ac08f840b165504e63808f8516ea2bfc89e8b171506049409188a90f561c640c28b710272064630180de831b037c0c3c60716e504e68d78138830b06145a785850273251409c41858a5e133c15b4031880e455c018418383f237fa073ca9122ae10a2023c34502de44f436f80c301ce145c2328049070a083c955804682f704c41f9852911d6402c9548fbe82f3123426f416f8e021b4a0b6c779222905ae5e684e882d3327458441498d462b120a0c0c31a0d04f63028b9c82732dd42fd8b72820b06dc0408105201e3ad480684a113e904160db808100c205340828f1d1e360e9c8c741158c7602948e18f7a818f37dc0c19290815304540cc8984802b00540548b6d16c215ec5af40a9802a158c5c38a811706190c2b1853d0dfe472c2d08b3f03b20edc0638b18802b14f437f84f1015216ec00a89470b0a17ec3074015815204e465280c7024a13c48f38d531c6638d40cb8ab10dfe14f4037815d023e3f447028329027a050457c8b3514f20054185834b0ce62b820a0c2db06b21e7c57f413d82ba1b8c57b8b0f16420054173834b0ce62b7a054c1391aa6047c29e86ff024a3294054814116622dcc09e82db227a2c720a0cd530a7a35542788ca502e638d437f8e33032e456c0868a2f1c0a1b7c03383d712be170c49684e90d221aec35e8259044904f65828b431a8a231209cc53d1aa62db42b58a8f194a1bfc8dc412583ce04945078a150272049450786bb0bf6284209cc139141a15dc50441398c0e075c06f412583ce04944a280df0c06284435d84e8824b282450685771429045e58285ff160d04560e58454819f1b7c067411387ba2b5a088c5b913f504260df928682030aa437040ffa136095207ac6bf134903c63178c9481cb159c6f640e1824615a40c840df81ca2d745948b4f15f6038406f80f103b207e459d88c5023e354c2bd8b5081e3037c07886ff0b4103c629e80de81d701247f840e78dbe030c90040e181c203964398b4e81c3))) (q (ReplayFast.packedGroup 6 0x4e414c89be82733844707868d000a4a94097c53f02c9045e08b8b692131045e335891881e300142a08ed902c9009638188ef004903be08f801e81db4ae48b640e184b63982067cbfd153e02445d54085870a07fa041c8210c310206033885480ff4a8490f40238032008a03ec7b5259d008e041807d116e03844b2802313960204042807f136213b40c981dd1125020e01180ef104e1cfc07080810106033c4ae833f1285033e01180cf12f203bc412871701da1be404080850aca155433e8623108d03be0118085010634d4076c9c10af626a2067c02300fa22ac2bd88a68047008c4aa807d004622dc0118117019e276c6a9811f01d9033e01180cf18de1d9c92188d500462492067c0e112c9008e03e80850106008c06788b501de04ba067c081010a020c2b480cf18de1dac3b3870d248634d419f894a819f03840408083126e258431180ce804703c4011412f80fa03840408083113a0cfc45040f1810a020c69a88270e7e01f404080f1067e04bc44e40f181c203c2097c085010634d4413873f0e52020403f833f121a04940ee812e8047045c4ea853d004504be091818e820b14ec4ab407d80fa254403e812f020901f6070807d119a020404188c711e60cfc1a787b70f9e238489b886681db03b449240f1926e235448740cf991a243a03ec0e101020214041807d068e033c7738139052a052c811853d01e1052e1a380cf1dce0a5437f88f50102020c7d8814f182209a48a48465029603542ce8035033204fc2a09021203e3f04040808324fa40942078eb910ee054429e9026829f033c1a38ee7029607c41918d5282971bfc2d085a30a8249f209cc6ff019e23d4437808500fe020c09c878f12523ec44608dd51e7e14644ad89a1127e26c44d4834f0cf6190c11141398a7a04e4042807f068e033c773828f1eca1bfc2d0859d03e2254c3368f6c827304e437f80cf11ea1a1c8a48fbd09ee156a09cc6ff0272155c2f18ad524cd04e67598264819f021403f8083117204e46be80cf1b1504e645c8e73250609d445c8241010647146dc407d81c201f2078c6ff0332168203ec0f10a821bfc33485a109ae01f448f40f1810201fc0418139121e23dc48680f10f22490c19f8924827314f40a5813912721bfc3018f851239052e47e88f901da047c6a989010af6241a09cc07f010623543dd837501e22332070c0e1022e04c629e8004819f3bcc067412f8f761c3404189f3010a34d44f6410591aa2482070c105025e03844f98105025e03842b889c481c303842b68571136103b669b88d481c3220448b80050e020204041853f12da250c46a821f0f721eec3de822722561c2c386870f2522038408f88ab01da21d44e08d43137103b6042807f1302324426480ed050a0f0c6a090f8825f04144ce89b30af6276a082c117118e04140978081010a020c46a821f0f721eec113912b0e161c349488c73023e04c469a8d43132a21d44f24131844e2634568887511da277a082c08501062c0c4ed810513a904be49285771229045e042808313e624844f68951020b2354077c9e70f75038e16580d681b322345d340578c76015a06bd301055901ee819823c80eb330410040718ff6037a02fc039198204aa026cb0313fe0b8c0ef8a94808f441416c8b368083288c671803717c500fe50d8baa8063312c2d68cfe802b226c03181df071900160238701227a049400280150a4a14a406f89450b0a052401f8031228a1e4c581804d163500c60238125002a00c4380852901be161458389450bf62c12018d13d008e1c0409280150a52037c2c2803f128a0524002803105ae0104038812311521e8c02f8b9317022e6c36d84ed1451017e0238125002a14a406f89450e0216142fd8b7f172a266c02f407180ea2a1202fc6db07f1013616b8a8716fa2e2c5c4812311521b6c27685a70fe9010606c913e8063011c09280150a4a001489e8b1b01ae44f44e48046802b001409280470e0244f403d8015068600c49548145008203640268695125e1194038805f139204c46a2815a80e32bdc0b4910c809b00c43808005028a0084023913d25520494026858504ae01c457b8b07026204147f14071806201344a2870100f600541a1804101b22974023913d023e333460991191391017e03d8149006200543808343008203640928047227a017c58c8b1516361b6c0ef837a809b00c400a87010686010406c807b024a011c89e804d00be2c6c2b68b1880bf017c2018b7d0af62e4202fcb010ada2c0a026c5170e0200541a18041000a3b644a340418a2e43c2018d13d177e44fc00a834300f6001409280470e0200c409881551efe372c09190f1160201040c48f4301de142a020c1311f8e15b40e58b030abe178a018c7010082161489e8b1f0e02011c092807b15ee048c0188068808344f40b78047024a01ec57b8123002a3dfc097913f163209dc1b880df02aa3a6c0ec8385072601c4896814b1f5a0acc1ae82c8802b01ec09280470e0244f40208bbf002a2bdc091813900633e144a28b1f01be00c47464015a27a05bc023800500f601045df81250e0204c400a8f7f024605541c9838f1fde01347a18a171a6101366e5809105022bf44028fdc802b04940988add02460052020c07b000a04940238701227a047c9548021028a1d6c071805f02623f7402080df1f0a) (q (ReplayFast.packedGroup 6 0x2642142c01913590a0e00c896285030064643427f803233da13bc019180909c600c8c6c84df0064656426b80322ff2134c01919a5099e00c8ca284cb006466c426380322a32130c019157d097e00c8acc84b700645494257803230e212ac019171d093600c8ba4849700645ef424780322f9a122c0191969090600c8ce48477006464f422f803233fa112c0191a41088e00c8c7c843f00645dd421b803230aa10ac0191839084600c8ab2841f0064556420780322cda0e7c01915b5071e00c8b6a835300645eb41a580322eaa0c7c01915e5062e00c8a9e82ff0064585417380322d220a7c0191645051e00c8ac2818b006409980c5144504ce00c8ce2822b00645d0404180320102087d1d30389042e27881c4820f265c06f410191fe142207fc11f112d03be4a481c481c726f434f40d78ab2071205fcca5038902c62a38cb3110d0096381886301623b6401b87f901ae00940a780e3052e062c05f924c81c702c476c86932549035e0588863022502fe93d861c817349ec2f740b1a39614ec0988930814b00cc4d740a38bee071203ec07d08c5021e8558551205101fe25f87c280e73af42a88f0c80d702fc22080de80a31624948822701dd013e027853f000a0144194804f0a7e38ac34786d0809f006403587f3009e1bb43c9404f964e04cc027853b112a1f9c00c87f300d7451429d805980322af202bc01916f1014602b805900a201ac2f6801680d7014402b807300b2136c1ec806b002e149c969853f210a01fc7c286ed1ef501fe1ec806b00a2016402b80170a7e149c3f6406b80b201ac4a2833101fd01ae02b807300b20b3c26c84db0986005c11c92d31c5614fc08f8127025213cc534807f00d6069497e820300be073c37b821b11a2028c036817f113501fe02b807309b201641ec801725a638ac29f8a690252047c11c81c50986021c49e8dd500fe2424051c1c5110e288435185fb05d218ac08387a92256009c38f81a90c7e44c433b409da026154481c408780da15c444d4059965a01cc26c820f00e6015c0288239165a13641ec86df1c0a2524278809d0ef601640878086813b2cb40289292811f0c046df405187b20afc047903500a211f2047c2a900ae0f64629854e80af0f6403984d9011e015c29f843b0662057c565863b243e0cc407f9293022224d404e80a3090a24242ac80b8813b044419880ff04ea0a8c3bb89490171015e1ec8d57228a045402b408f87b218ec90f8343011e140c34a90f1013a029455380d7072a2ae44d5409d811e20b202bc0571129023e0398b2d09b2023c10780a5068618ec1ec921f09a625240a38969194a049c0b980e30071023e039808f07b22cb426c80b1013a008427e8101017302e43f94101868618ec26c85590f9a1a8204ec3d900e61364596809c8173181444340b18eee02764a4820e811f01cc26c8b2d0c760f6490f810101620434652820e80e70f64047863b00e61b0c103844280e701cc04783d9042a0c1a039c6bf1d62023c31d898b013a028c1ec921f060e44d436f894909e217b4471845b0fe21dec01c810b1bba02e419881c700e502e61a1836521e20c7c192839525d622b2047c3d904221b7c702894909e217b405c818f1d62043c3bd859300b331ec278894900b215642258be1023e3dcc10f8b3705d2011c3d48a1f1476023c50e421f9612305c5f58bf91a71063e10f83d9042213c44a482230c6e01dc0c7864d0052116c4444223842217b4949421f8b9a08e210ad1250885084610880b9041d084629f86a882ab08e4167893d02aa01b444d8577176d083e02c87f2841730140918ac2840f0f6421d8732838f13c40e3826a810f016c32d8a4880ff021c03f42058f2a04fc27a8508840307340d541fb896e05b20f8c76d096e43d20f6d0330ffd07ae0e080de83d31af436641c783a6156a0e2c1c5038e2cfa0f0c6f501bd07261eb83e7124d00ae36b86a5005507160e281c906e205aa082c8410209077e30380de803f007c16141038996037a015c02b0205071e0e381c980322e120e3c0050a7a07165b78b870aee2df205cc0b9164d070e3d187a521ce1f3c3bf86fc8383180c3048b9c827b17ec09e4187993e190c64d4185869e1f4a0a3c63b014a11741e7849a803f047c00f41038c2e192442c818680571a8c324873d0c2e21643d886af0b4e00ac76088a906a61acc3e98bd50206195c32a81470a2a0612070c6470d5e03820dec2c71ccd03861a780e11cc9053e06287030ff2019c1a68769029d06ee1a38810837303a40c441b59312037a03cc12500f2037a021c04301bd06c62e8889082d705ac1af41879d8212cc1a982d70e821cf4390837706f2402489380e9037a061a0d4c6db109901de1eb807680f303645d78433083201e474a41a180022b7456f8a7715ce100c575419589e60e7a0c9d259003503160628ed8831f18dc6454023804645fa0c4c0230e21061e0118864830b008c424418380461d120bdc24f142502de05b8af482df1afc5e7416987c624220adc81b01aa04fa0aacea31245053e31c80c512fd052e87884de803f007c3da897a81db18bc0f180ec827309ec140906081e3001429e83430e02436c29980f11c22100412c80030ba6049432e851a81e30014707868d0d16384409c80f1080217ec30189f101be18e42e2865d087a045a09cce0f0d16) (ReplayFast.packedGroup 6 0x2bba005c3dd0d76002c04c8ba88017007402e83d707ce0f7402686bb1752002c8ae8a548133007402e83e107ae436c0e48c7f05b6057c8c182eb0025002e2d8801d222a151c84e8ba90e9a0bec005405d89fe13ec04d404d8d7639742d8894d04261ba437690c90d3d0046034802b0d7613a41a88069005603cc86d804d01321aec274801d013a00449398111007224b411e81270a7e1b04052401180d2026402e80f3003a00ac35d84e9013a249c86d804d0fba08e416781670d3e088432d8a3d002202cc93980f5035603ec6ea88df03be2812079c02b00ba01a435d927301e612e474f85f30d26390a079c02b009a026402e80690d7613a400e80f70d2616e4262865b00220294234848f01f23a9446781b3068a35841399253002203f427483670a2607b407a889f01e6077c3368b8d20a103ee0ef8a1881f313140b88201023903de015806901731aec05c40f593ae0c4409c409d87a20f4c26f405d80d200ac35d869924e602e2026c02b00d21aec02e8437009a1a6405c404d80ba01a40158099087a10dc7c286e7000a1aec274804f04621e3400e83c30022047c3ca914d013a032c25a84b901ae3a7c2f984c5186a043416a899900990276034802b0d760174274804f0462026421e8f8500221e546e1880f023e1bbc37680050f1a0f0c095877724be043415680d7009b013404e815500c5013600a82ff009a1c1c30a405da4e600ac03486bb09d203e405f80f500ba03dc24681ff1c220e3c6ae40f781ee2ba40fe40f5a4be09f202ec05d0056026403486bb01ea03ec86d83e9129a0ed207dc05d01f21e3401580690d7613a407a800511d203ec27d850103da00542ae40f5805601a435d84e901e903ee01580690d7613a45438a830aee2a3a02ec0f9017e017415e831120ae154480a40f9805601a435d84e9120a0ba401580690d7613a4482855f1032035a07ac1df05fd03ce5da8f61207e35cc7d54099805601a435d84e907be0f8c26f402b80560f7c1f38930805700ac1ee809904120cb417b409987c20f740348b5509c603e4079809901ea170c2e3402ba4be0064351820909860f0c0ef804f0056071c126818f0dae11fc10c8262805700640ef843700d208241e8843d0512007407d892d004a0444018817f03be013c0e3824d02e600ac0a783530386158c1a088a881f701a400c81df086e10f400e81e7062a269c088830d01f50c5627f812b021a0b8c181c24d0af6015a10cca25002d08261a88931087a10dc18a804f09ca4abc40782310676042c27a84ff06064a04131820904310cee1a883c30676497c06b433b8032013c14d84c3022a013c19d81c70db61a8c3ce431580d212d425b84b9062a1afc2f78699051a035a18ac3510032077c25a831509fe035c28081e7009e071c08a844f065a0cfa07dc32d01f50c5603484b7097217cc1a8893104a616e42f7868f00210bde18a82f680d301a404b819100d20f749494355a37e3d44273435187ba274a034c06906aa00141a886a303be17ec315804f168a2e7c5b38b8b024a1b5c2b381e5030a2cca1a8c06906a20f744f8435180d20d421aac0690a7e0d4626f834b87c205921a0c11f03af042c2824069869610f41ee806903ae2c142fd8b0683af4a4c0eb86a70682232c08f81310dfe0d441aa87a311510d5609890e7173221845a14351995e1c7469143419196047c09885fb068101a61a583dd2526075c35e8068869707ac09884e911961a9c35e811f06960d32034c069163d0d360c88b1e869706441a0cb07168a2e7c1a088a882d704c40b5434186a6070a18ac35f003a165c28081e7049e057c0c8809724e60c3449883e116ae0c52186c03302224c1a17bc2f71e020c4493990b485ef0bdc18692731df50cfe85d8efd02b2054482292fd1fed0a3614682250ada08ba19dc5610ac6099219bc10b01ad037e1f680de866b0fbc06f43338832037a195c41501bd0c8e20d80de863b107c06f4319884e037a18bc43301bd0c4621080de861b107406f430b884a037a183c41301bd0c1621680de85f3133c06f42f7886a037a179c3f301bd0bbe29080de85d7151423242e98a8a468a173c545229d07162ad81c485c7154c0e242dd88ba071216dc6df03890b5e2b1875c85a300943e0419587ae0652005c00b0bb5090e0e9824285971a5c4bb42c981ea025a0dec57b04ed01160de834f0cf21a0c02242c3899a09aa13dc56704a909e60e082630ad6071a0e0c04f01be070446c413984f604e47ac82791ec504e609c8ac88383013c06f909b03810b0602781de857f2ecc06f40e781ce037a15eced10aa23ada15dc21700f5086e16c82d70435041e3f6810684f741847a9827b20cd0ae6581879f165d00ae0a78173005609320bac17503890ac608a82b104762cbc15bc57705010ac615882b3842a2c0c2bb82768563013c1a3862510220b6400f8225044e0c848488561078630040e240518f4a1edc028426f848a15dc137401980322e5a04ac0190129061e00c81868417006410540cf8032033a01fc019007d05ee00c817a8063006401840478032011a053c019014d0aa600c8aa4854f006449d429f803227e214ec0190c590a6e00c89d08533006441b42978032244a09bc019026d0a5600c89c2852700648f142918032447a147c01917c50a3600c8cda8513006451142878032)))) (q (q (ReplayFast.packedGroup 6 0x8c00e90c724d64964101904d03ca095201dc3ff087200ea018c24d01be0d3c00e81e700620da419780491cc23fc40f2809481c3093406f834f003a042c16d877b04360da419782991fe1025e04b824d01be02ac13c8347014e03840bf40a7821624c413c80f702f60b6c00c80f3020a029c3bd813c814f007405340ab821624c407580f9165e03fc05540f981d6095406f824d00321a8c07c834702e205fa07cc9310216242c1e8889701ee05f2055c0eb049a006435186d70c921cf4085893101ee2324597889712160f442fd809702fa24c4085890b07a214ec51782db147a05fc4b380aa81d7093415b80df049a1b5c1a781e701be0064351919081d3151c19b40c7858e051a041c22f069e0a02032c29104f20064351861700ca216409180c7047601f62bd828080cb007408c8b3c80970cc40f04023803a008c025826f1679012e07c80170046012c15880188097008c00c8d5f01f21a8c025801d002e0d1c137829b040e0934041817080a337943cf834f0551012e00c82690c620074011820701f2005c1a38d5f00321a8c59e822f04d209fc2b38170804709341038017003a03e46af83eb003203ac0f3818f004601440dd8f4b0f620a0c59e82490af60bcc12b810f012e13140c44023802e03e407581e7095e081c00e8d5f00ca00640118173069e012a011c587068e1a8c00e8b3d04d218c40b88563017e057495b807d01d2076c1628022831f0d1c351801d021615ec59e81bb0c5609a42b1817081d7081c00e804f01d6042c2bd8115167a09a41a782d681d7225c48583d1009e0fac0158e36814f222c1b4801d065e029c075418985b61afc4b3869f07a60b741e040df803a05ca02bce5902ba015c2bd80be8097051c3588065066a037c02586fd0af615fc15a80bf02ba396443f879f045208b40748188828f01f4090c57b0145012e42c885d0f4a1edc3a08589252220ac6fb91ff0452012c09082af036e06e207cc29101ee09e400c86a30536211c87380f902fe048c10380190d460a4432487810499031e324873f0c2244ac06387d28247051c0e7820f0d620d3c13940f9803a0a6c13c8291042209c40bf803f85b200fc88240c583ba45ba01fc12303cd009617c823c802f005c00ec17f022a0094181810b05b6016401f801d018a09e41a281f910c603e43bd8105046e0912062c62304c5009602c803f02fe0094062827904c5041e0cb80be81e72cbc2b38222805b09e401681fd051a092c19b809101e5020e13d81c6807703bc08582db0d7e090c0be402d848209a42bb8264803b00ec00e802d24920a5201dd293003a00b40f583dd0b6a013c31c8343051a0b6c077892f0106359401d89e081074a4c00e81eb07ba042c077804f0266152c08a85b5044e08d404181c501122aea041c11f012e16ac949817f032a112c04140fd81fa090200ed29303d60f7400e853b192613cc083401d831e4a4c0f583dd0a96007402782870b921a6434285b30a120a340be42ad89e6140a14ac28d066d0a1e04b81150b560a4411381eb009e0a7494983dd051a03bc08f817f038e2f042058567165d05f6085817c8497092c2bb81a884e7356408a42639bca081a12fc0970a9636ba0b8c34f0dae19240c2873d0e7e177a022c173049a063c321804480830104148817082fb05f40e2418982420622122c5c71261090e51380e283e70bf42b681f2847b0bbc42f40d789fa065c04d80d68467445c0b64231810e0c64452422b8a8e07c424a421b80661dec983421981362294191902b0aa242c20f8c1f109bd084e5ba857b1569082e18883331dfd08260ef89f084031a6c34885f1097e36fa0fec25f0aee051a0f9c10b2271072e0e5928082fb04340be8a4f1ab507b67fc90bd0387054477f41ad8aa23c620d5d0ad1dfe0cac859417b852a0a1a0b8c6a51bca192410f8b2f04e21d046bc416785862c0a0b0c277167a06a4163816082ab0234171414fa06e3b6c0a68fda827308ac0de412b8af606a208cc57b048903f626682248137026c85c402da52618e40f58343005a1b74089402d83d64a4c012802c81f708cc95240f981f2079c381832d06de0d1407d8bb922b2071207dc24f1ab602fa07cce5103e60cb417681d3017d03de027893081eb15ec13440f3889633c2055c21b05c90276081826a807f03cc055813103ce047c01f80f501f614142cb809d017e375408d810301ee03e413540fb813a042a07cc12304c103de69f893081eb04c40fc8345035a37540bd403f807e03ce38185a30262079c01587030b4602ac098811f0a121a54085809d24220d1487c8491035a49a4905409d813a082a055c131023e246c29d82d102fe079c10581230156073a01fc1f90262047c0f3820b007e225c085809d8af6027205ec643022900fe1c780f30262079c0fc809d0e0600fc0fc813103ce082c04e81310af60b6c76c8930807f079c09186d7023e082c13c803f017a1c4c2bd82db0216142406b83c30896121c130810308f103ce098817e8157225c2bd810a813b085409181ce81371544816404387ba455c00880e709f60264021869e813311bc19984c080870f74008819122ae00740e4809906d2228c021409987ba0044073869709f614048ab83e107ce1c041a290f900ce323c2e182210232090c173809921c2035a04cc19101961d34055805d81ea) (q (ReplayFast.packedGroup 6 0x188409890db0076147c31b88e900a608e402c81d900ca0e3444d806d0ad205247be40659dbe0c148354043802e436c0214049829e0c141838edc8087005c00980050a7e04c438084e71002233c539403b85b6391c061804b04fa12d419c4013802e001429f8131068a00ec86d804900861b1c00980d503de241402cc04b0f8601460178065008f0c141838f14805f0c5c18583331e15004e00b8047002600bc002853f068a010c36390db009200ec02c8065062e0ccc0288f0a80cb3c3c8029055029a049202cc017000a14fc01d8043008e004c01786c721b60c14183830b1e2a01462a3804b00fe10142038337009a0b2c90580e28097119c18584c0808f005c002853f21b600ec02380c308ce208c183846e808f005c38090f9000a14fc09884df00260d142418491066e4a1471282e68027005c02190db02c607d4002853f0d8e00ec098804b008e004c4a680510132038c34c85f51d3e04d4905804c80a32534028850901c6068c37489e280a3005c34c80b88027005c0258043070a001429f86c721b600ec2a3801300a20134202882280a300ec0cb920b0a1101360268051060a06b47614051a19e1544818404d862e0c2c0394047808e012e01d810701dd011e00b8131000a14fc0c882128087005c86d803b068a001429f87010d9a384434780470086012c1b7849724920782025c0170076001429f80471c22035420481e08087005c01d87010d9a1a3c2848129068a2a2c02181ef07360e840e98d69035d010e00b8701068a436c1b78017008e00ec38086cd0d1e14240028043020d011e00b800500761c04366868f0a120d1454590db0a7e04c426f890509060dbc19b8197010e0c144524043802e14fc0f08547032e08c406b403b802e0d1401d8d5d000a14fc86d80110132151c627923d002500ee00b80050a0213ec1a2853f0e021ba486d803b0d8e010c02386390b620ebc5d4804d22661a7c10e80b505c10006092800103be2bb2023c017000a14fc022c1310411010e00b800500761b1c0218017025e0012021c5c100850106105803f805a3bea01dc017000a14fc7089157026200ec0bc802d841600b201dcefb0022082a011c02314c629c2011c57b004500c62888b74805b0c5c859402b832e07fa011c57114b5007600b894509bd00662748017838209340bf801d0dae04cc0168271002e09e401f8210802f093400b8059003a00b459e82670af6006401581130206008a016c115003209340bf80170c7200b413c834700620d3c16c820d0076097413482a50ac6028a01dc24d0d620d3c08a8d5910b21edc090833c8063006400b80590056044c12682810446040c2bd80238216008c2828503145e049c1eb895f01f500b602c8133002e00640158113049a05fc35286d70c72185c42c802d0502061c2bd86b105260b6c0c882c8805b093400c813302fe1a9436b861710b2005c31c834f178a45a412f402b849a0234142857b066d008e0f3801700320b6c0338113068e18e400e88350b320cdc05f85471baa012c28080d88033006400e8271008a045200cc0170032042c0168c930046040c01582790062005c016829d00761b5c00c810b1926008c04e8261007e088a011c03b0dae00c4015827900462b9413586a50c661bec46d4023808e00ec36b8031053a00ac13c802301220104067404780761b5c015827904b6062c35280bd0c65008e01d86d700620a74015827900460694020c03f043d008e163803b0dae00c414e8019021600ac0578279003a008c6c682cd1afd00ee018829d005609e410a8247039e1a941488022805b00ac13c80310032042c00b829d005a059c09b80fd054e1a9436b83dd0c92140c3a0808b053e1fda016c2b300620a4414e802b04f21a94309870b005a00ac123822501da073a015c01d00ca00ac0cf819b03ce375403e402b803201940ae803102fe0a7400e802b008e00ec08f81e700a2010201dc0ef0366442c01d40478032005c0158065032e075c2a180ee8077005c87083368057019400c82db00561bcc01d8599032e075a01dc019021600c402b801700ca05d455b802b007601dc2e580470366374419b80cb08c1011e01d80170032042c02b806502ea2adc2e585011baa079c00e833100dd00ae00c810b00ca1bb4023850303ae2b5401585a4808f01946ea81e7003a05740bf803b008e07640fb8197033246041698001048e4adc10f404780620074032817f05220a7404181b3023e14040448297059e071c023909308ee3d7a044c01d0661020e6ea81e7003a067403ec331049d019600c80be80a3014407940578112055201dc227049a081c02b817e8063005c2df801905b6005c1f0810b1a7e00741a483af0062389c01480be806300743824019851e0062011c0c503cd0066126801900fa1b6c00e834f0af6058200cc12b04f2158c00b80190b7e088a00cc56304f2005c0de8057044e19c40638268802f093400b857b00460a2400b824d01ee006413481a9050209dc2b181390641008e0bf80230512005c032824d01be005c2bd808280470d1c0bf8017049a03dc011856301e9008e144801701be093400c86a302e201f200bc0f70536005c00e810b049a24c407b8023015609e40bd8841068e029c04b80e1020a255c08a8643006200ec04a89d9066242da04ac24d022a190c06f834f03ce) (ReplayFast.packedGroup 6 0x57c03e869d018e0a2a01bc90500c900d60018073006a01c48ab8041006b01a4010815f120a081403280a28063151c6278066804300c49298003009200d40108904806b00c4983803524a60354024911522b235d4444821905c500c6001807300a200c4068909b00a200dc0ef8b88806f014402482f9000e00dc09280b503ca3b24001812500a202d41278305208501260398002806f000c039803100a2034484d81df00d900c6001807300a20344028803103222e2a018c05105f2001c0648259013601240c88165069a00dc0188e0a8093000c028805900e6049412781450a0221ec01e82bf00923b22030c23900c6030c832405d800601cc26f88bd000d014601080028093208c18c800680632bbc163805080070124001803101aa494a018c0310006021c00592a90cc604948608e77015a27da018c7e30007018400180870cb9000e0438003019a000c06580d5006201740374031896e025a001c0d7010e000c018886b012900c67f890a7214200c485240d78092021c12c406f80de0492024c07d009103460da84df000d020688a811080f7020403d4047808e0342069c30105e1034678783112195033e3308026819b0bd440582ac800b001489840c9800a0d5200bc1e9002d031e00287b2818b001496c405f800a017a03ac00500e902ce00280b28153001405440c3800a27f2060c819002d02f600b8005130502e6002881e816f00148a640b5800a2eb2058c005259502be0028786815b001429640ab93ba005a053c005155d028e0608016813b001438d409b800a24d204cc00512e9025e3438016812b00144514093800a367a048c0051c9902360028cc081173a7c00b4089800a4b02043c80d002d0216365801681071bfc00b407f8d8a005a03ec6bd002d01de35d801680e714fc00b406d800a2d0a032c00506d50186002836880bb00141014059800a07fa02ac005059d014e0028b4080a300145a240498da2005a022c6c9002d010e27f8448807f0014194403d800a19fa01dc02d16e200ce2b8803a805b15ec019402b928a005a011c00516790056002802a800f005c00a80070d7a005c29f86d0800f0014016800711cd005600b8023101a008c01e8015216500f601190bd063a3bfa011c0170a7a008c074820b2165008e011802d807a00b408d81ed007e151c28081aa807f005c01681ed0a7a001401f9047005a046c0f680d703fd00b60028017007e411c0e68eff007a4bf409f8fb5006a055c85e853d1c9a4454016403f807a3bfc0ac8153147242f47da850103c2151c6ea809b017d00f600b8eff007a411c0ac803e807b005c0028043039a3bfc6ea92fd1f6a055c85e854103fe005c0028eff1f6a055c85e8541007a2a6c0f44043802e3bfc7fc8151007f14fc85e403d8086411c01f8045007a3da2022c00503fe068c0d389730235010e0a98a3925523ed201ec03d06b63fe201ec00503fe00f406d812d0236065c8168005258242540df81ff030201845d88b11058a0b1c0498731015a060c2b78108807f005c29e8017217a273c01f8fb52552070c7fc403f82ae3bfa014c005002e1aec15082bb09fa0342012d249066d007e376810b05b60aec6e682ab00520712005c0051696004c5c88b0d001631ec00f811f167204940f280b71d39007e002800b15ea2d2c58686a500262e4401d81d701de147c09281e5003e2db416083e11731007e2b3863522e5002e0028c7b17462dec5a58b0d0d4a004c5c88623003e2a3c2b481e3001600940278b6c803f001400b8b3918f62dec5a58b0d0d4a004c5c8803b05b6042c09281e50a4a1ebc1bd8b2516da1af400f8037057500ee5bd8013006715b45c8400b81ca1c640f1856d03e6002c05f40218a7a005a00ad1570c01004e0b580168017047c45f4005802a004400b803b000a00843638327002a14fc005930724a600cc06a8253103639a2005c01700760054002853f00421b1c19384fb002604c40058085222e08cc0a08e431cd1002e00b803b002a001429f85010262002c03c81df0161002e0058016807700540088017000a00ec1a187010a7e00548ab8099125e011201dc03b1ca2005c002853f002a13ec01086c7007603348ab803f0132012400980c906c208840c8805c807f005c002853f0262241201dc01700420c9c00292530a7e00548ab86c70a0213ec009813102c600ec0578043013200fc024812504420682024cc53042e08fa01fc01700420c9c00280150a7e455c929803b0086004c28081311b8e01e201dc017000a005429f834a804300540088017002a001429f8e110416455c01f4015802e001429f8013002a1a3c34686bb0d8e03c428480210eb617240b24015802e04c4002853f0026436c707803b06860e3c029805103f6137c00a9083252a221434c80550201005615f8239002a0124092405180b2014406a8547066e2b1c0264043802e001429f813109bd00ee00b8131000a14fc00990db00761c04021911700ca48f41ce814b107d019600b80050262004c021911701aa436c029853f00ca14246ad80510a8e019e026833680cb005c00281310026445c06a853f021613f42af804d0a8e00bc06c80228087005c00290db00a614fc009803b1aba010c032805900ce03bc28484f309ea034c0e5804c80cf051456a80bf01a60132032c017000a14fc009816d005e))) (q (ReplayFast.packedGroup 5 0x4407340099796216c1b64001801e00042cb80730169000600980590002066c004801701161a6401d81c4802f000c0098091001a000400492dd011e01640d384dd0dd602f42c54009801a004c00780b9012201dc0048017064a1984459401781220734039883c8013000c0098059000213740d386eb001a02f406940018006003400780130122011400086f30d26467c86c8d07077205ba000c003001a01dc374800100120c041de83b5002b110c00340098b6e003c009809100ee17d41ff8c4f07760ee42848015066d0006007801300b2023403b8001001201cc32d90a880130004007800d0026016404880b900e6026488a922e8003000c0068251001e004c02c808d005200e400d826d00420c2400b82391b8201cc00480a509260002014c01b002e08e4009805900b618f2010c25100260164093812900bd006e001800f002601641a38091002e01140398075007e006c37980890cc200a401382750546068c054809f01320474018816e802b00540264017801e01cc001800f007e004c04880170b620114059801b02de19846279115004e1724279807a8037000c025919f253d005e0098058801f000c01f8077010a020c0488059001e006c03b80850dde1bb404e8a3d0dce008428280170a05008603b869d051605ba00dc00f00ee021437786ed013a020c02c8a3d01221b9c02782df016e1a7c52180cf1211003e03b808501061bbc373807500b228f4006801b009e0b7c05b800f00861a7a00dc00d00fa021404180590126024400d8aa72386020200dc07d010a020c0488059012628f405a86ef0dce003c00a80bf002e01ac2a3804c802f000c03e80a11036023a007c50b0a0a44cc0cc80bc801b00fc0014007805e011a001c0210156000c0398209006a16c4003815f001a006a003c007009203440928021002e1bb402c8003049e140401e822b057d003606a8007120a05b40204007806e008401a80630092003c0038905002e1bbc0534007804201f4003805101aa04ec0e880bf00ba00342fc854702b608c202ec02102be01f4189828b008101460af805100361794020401b804201f400d4051804201f4032400f806a012401b8063001e000c0598050801f000c007851b049e140443d8305061619b4003809b1ddd003e010807d063e005c47886ed0a8e07c402e8499001e44a4058806080c7000c03180730a25018e010803700fa018c006831b02be064a031c03500c6000a032c00d0035018e2f58073008100de0018073006d01460448116806f00dc010815f006a000c00b80410dde01440318065203a0804062803080cb07540534063861e0bc2028c0210082) (q (ReplayFast.packedGroup 4 0x2fc0ae807d00322cbc1a782b9023e003a000c00d00160004074800500fa02140038501001202fa000c00b05b6003403e801901720002005c003012e002a008c003001700b45b840038066000a004cdd500f1000e0048003001602fc19b8dd50a8e00542808078801702fc2c3800f021a002c4828176801f0cdc6a480ee80170cdc05f82db0b0e00140cf91d109bd0026006800500fa0212001c00b0aee0022000c059000201f40858057017e000c06e8197064a03bc0e481648013161c05c800900460d3c59540098b0e00040488409017615dc2b88b750216000c05781b0800b0034002804f00221d440c6800b0012020c00286ed009e302400891c30a1614140b48699001e004c86240098af6042c04180050dda013c6048011238628bc49385030ea21b9c00980bf066e0434060885701cd001600d800b002e1bbc3738083002600442bb857b139a042c0eb80bf066e140c5178dd5021a0ecc0a1892710ae007c0128055000a002200dc00b024a020c5b880230dae006c31586a303ca2d7c2b381851655006e00b801b16e5005e37380830dda0044015921d003a005c84e80e7022201ac96a8b568037002c04185771711005e37380830dda0044015921d003a039c0138d891c522a745ab4003a51e000a009c07f000500460228002801f) (ReplayFast.packedGroup 1 0x14006807d000201cc0424001801a01f40008019002100060068001000601f400c8b9100a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41145 : (runProg 6 (evenMask 217) (s41145,get4 s41145 0) p41145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h20 h28 h30 h47 h52 h56 h64 h68 h76 h84 h87 h90 h93 h106 h107 h110 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s41145 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,Z7261,(R u1 Z4 1)⟩,⟨Z808,(R (R (R Z4753 u20 20) u76 76) u84 84),Z808,Z808⟩,⟨Z1797,(R (R Z5383 u90 90) u107 107),Z1797,Z1797⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6352,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4019 u76 76),Z7604,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R Z4910 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1951,(R (R Z5551 u93 93) u107 107),Z1951,Z1951⟩,⟨(R u57 Z2939 57),(R Z6719 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4223,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1369,Z1369⟩,⟨(R u106 Z2177 106),Z5817,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u126 Z3303 126),(R (R Z6844 u28 28) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z652,Z4523,Z652,Z652⟩,⟨Z1635,(R (R Z5167 u20 20) u84 84),Z1635,Z1635⟩,⟨(R u47 Z2423 47),Z6060,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3500,Z7053,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3805,Z7336,(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R Z4792 u76 76) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1828 52),(R Z5420 u93 93),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2772,Z6424,Z2772,Z2772⟩⟩,⟨⟨Z291,Z4071,(R Z7734 u28 28),Z291⟩,⟨Z1121,Z4953,Z1121,Z1121⟩,⟨(R u7 Z1981 7),(R Z5597 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6749 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z443,(R Z4307 u90 90),Z443,Z443⟩,⟨Z1391,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1391,Z1391⟩,⟨Z2247,(R Z5852 u127 127),Z2247,Z2247⟩,⟨Z3339,Z6885,Z3339,Z3339⟩⟩,⟨⟨Z686,(R Z4599 u107 107),Z686,Z686⟩,⟨Z1658,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1658,Z1658⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6132 u28 28),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3550,Z7091,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,Z7440,(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4838 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1866 u68 68),Z5458,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u56 Z2826 56),Z6508,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4130 u20 20) u84 84),(R Z7765 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z5023 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2024 u111 111),(R Z5673 u107 107),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3071,(R Z6773 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4390 u93 93),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1472 u30 30),(R (R Z5120 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2285,Z5926,Z2285,Z2285⟩,⟨Z3385,Z6906,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),(R Z4635 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,Z5241,Z1706,Z1706⟩,⟨Z2592,Z6204,Z2592,Z2592⟩,⟨Z3606,Z7176,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3974 u76 76),Z7505,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R (R Z4874 u76 76) u107 107),Z1032,Z1032⟩,⟨(R Z1920 u117 117),(R Z5499 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6604,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4163 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5059 u20 20) u84 84) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2078,(R Z5743 u117 117),Z2078,Z2078⟩,⟨(R u62 Z3182 62),(R Z6802 u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z606,(R Z4455 u117 117),Z606,Z606⟩,⟨Z1578,(R (R Z5140 u20 20) u84 84),Z1578,Z1578⟩,⟨(R u62 Z2351 62),(R Z6000 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3446,Z6983,Z3446,Z3446⟩⟩,⟨⟨Z773,(R Z4680 u117 117),Z773,Z773⟩,⟨(R u106 Z1755 106),(R Z5299 u117 117),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2651,Z6272,Z2651,Z2651⟩,⟨Z3644,Z7220,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3733,Z7273,(R u1 Z10 1)⟩,⟨(R u1 Z814 1),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1816 u107 107),(R Z5390 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6368,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4026 u76 76),Z7636,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R Z4915 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1957,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1957,Z1957⟩,⟨(R u57 Z2948 57),(R Z6731 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4254 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1375,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z1375,Z1375⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5822 u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3318,(R Z6852 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z657,Z4531,Z657,Z657⟩,⟨Z1641,(R (R Z5172 u20 20) u84 84),Z1641,Z1641⟩,⟨(R u47 Z2456 47),Z6076,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3517,Z7061,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R Z7354 u28 28),(R u65 Z26 65)⟩,⟨Z873,(R Z4807 u76 76),Z873,Z873⟩,⟨(R u52 Z1832 52),(R (R Z5427 u93 93) u117 117),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u62 Z2781 62),Z6452,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z295,(R Z4088 u107 107),(R Z7741 u28 28),Z295⟩,⟨Z1126,(R Z4965 u127 127),Z1126,Z1126⟩,⟨(R u7 Z1990 7),Z5632,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),(R (R Z6754 u28 28) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4316 u93 93),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5103 u20 20) u84 84) u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2251,(R Z5864 u117 117),Z2251,Z2251⟩,⟨Z3353,Z6889,Z3353,Z3353⟩⟩,⟨⟨Z695,(R (R Z4607 u107 107) u117 117),Z695,Z695⟩,⟨(R u1 Z1672 1),(R Z5202 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6148,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,Z7114,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R Z7449 u28 28),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R Z4847 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1870 u68 68) u116 116),(R Z5476 u107 107),(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨(R u56 Z2831 56),(R Z6536 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4136 u20 20) u84 84) u93 93),Z7787,(R u71 Z320 71)⟩,⟨(R Z1203 u20 20),Z5036,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2041,Z5691,Z2041,Z2041⟩,⟨Z3116,(R (R Z6783 u28 28) u68 68),Z3116,Z3116⟩⟩,⟨⟨Z548,(R Z4403 u93 93),Z548,Z548⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5125 u20 20) u84 84),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u47 Z2299 47),(R Z5956 u68 68),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3413,Z6925,Z3413,Z3413⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R Z4646 u127 127),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1735,Z5250,Z1735,Z1735⟩,⟨(R (R Z2610 u116 116) u122 122),Z6219,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3611,Z7188,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3980 u20 20) u76 76) u84 84),Z7518,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,(R (R Z4882 u76 76) u127 127),Z1047,Z1047⟩,⟨Z1924,(R Z5513 u93 93),Z1924,Z1924⟩,⟨(R u56 Z2881 56),Z6636,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4170 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5065 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2082 u120 120),(R Z5790 u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3197 126),(R Z6818 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z620,(R Z4478 u107 107),Z620,Z620⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z5144 u20 20) u84 84) u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u62 Z2364 62),(R Z6016 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3454,(R Z6996 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z780,(R Z4706 u127 127),Z780,Z780⟩,⟨Z1761,(R (R Z5328 u90 90) u93 93),Z1761,Z1761⟩,⟨Z2657,Z6296,Z2657,Z2657⟩,⟨Z3651,(R Z7238 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3754,Z7289,(R u1 Z14 1)⟩,⟨(R u1 Z830 1),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1820,(R Z5401 u90 90),Z1820,Z1820⟩,⟨Z2731,Z6384,Z2731,Z2731⟩⟩,⟨⟨Z267,(R (R Z4046 u76 76) u127 127),(R Z7688 u28 28),Z267⟩,⟨Z1108,Z4929,Z1108,Z1108⟩,⟨Z1966,(R (R Z5565 u93 93) u127 127),Z1966,Z1966⟩,⟨(R u121 Z2957 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4272 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,(R (R Z5089 u20 20) u84 84),Z1379,Z1379⟩,⟨Z2198,(R Z5831 u127 127),Z2198,Z2198⟩,⟨Z3324,(R Z6859 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R Z675 u30 30),Z4548,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1646,(R (R (R Z5177 u20 20) u84 84) u127 127),Z1646,Z1646⟩,⟨(R u47 Z2463 47),Z6100,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3527,Z7071,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,Z7372,(R u65 Z30 65)⟩,⟨(R Z887 u20 20),(R (R Z4815 u76 76) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1836,Z5432,Z1836,Z1836⟩,⟨(R u62 Z2789 62),Z6468,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4100,(R Z7748 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R Z4987 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z5646 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3030 57),(R Z6758 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z503,Z4344,Z503,Z503⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5109 u20 20) u84 84) u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2261,(R Z5874 u68 68),Z2261,Z2261⟩,⟨Z3372,Z6893,Z3372,Z3372⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4619 u107 107) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1689 65),Z5216,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z6175,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,(R Z7130 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,Z7460,(R u65 Z67 65)⟩,⟨Z958,(R Z4852 u76 76),Z958,Z958⟩,⟨Z1888,Z5482,Z1888,Z1888⟩,⟨Z2838,(R Z6556 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4142 u20 20) u84 84),Z7808,(R u71 Z327 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5045,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2052,(R Z5719 u107 107),Z2052,Z2052⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6787 u68 68),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z555,(R Z4415 u93 93),Z555,Z555⟩,⟨Z1558,(R (R Z5130 u20 20) u84 84),Z1558,Z1558⟩,⟨(R u47 Z2310 47),(R Z5968 u68 68),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3425,Z6942,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),Z4651,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1740 106),(R Z5264 u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u52 Z2619 52),Z6240,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3616,Z7195,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z159,(R (R Z3996 u76 76) u93 93),(R Z7588 u28 28),Z159⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z4888 u76 76) u127 127),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1928,(R Z5521 u93 93),Z1928,Z1928⟩,⟨(R u56 (R u52 Z2890 52) 56),Z6672,(R u56 (R u52 Z2890 52) 56),(R u56 (R u52 Z2890 52) 56)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4184 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1355,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1355,Z1355⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5795 u107 107) u127 127),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 Z3208 126),(R Z6830 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z626,Z4486,Z626,Z626⟩,⟨Z1606,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1606,Z1606⟩,⟨(R u47 Z2404 47),Z6032,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3469,Z7038,Z3469,Z3469⟩⟩,⟨⟨Z788,(R Z4730 u127 127),Z788,Z788⟩,⟨Z1771,(R (R Z5354 u90 90) u107 107),Z1771,Z1771⟩,⟨(R Z2661 u116 116),(R Z6312 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3666,(R Z7248 u28 28),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z7313,(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z4778 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1824 52),(R (R Z5407 u90 90) u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2740,Z6408,Z2740,Z2740⟩⟩,⟨⟨Z271,(R Z4060 u90 90),(R Z7696 u28 28),Z271⟩,⟨Z1115,(R Z4941 u90 90),Z1115,Z1115⟩,⟨(R Z1974 u110 110),(R (R Z5580 u93 93) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2961 121),(R Z6743 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4284 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1387,(R (R Z5094 u20 20) u84 84),Z1387,Z1387⟩,⟨(R u47 Z2207 47),Z5841,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3328,(R Z6869 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z680,(R Z4592 u107 107),Z680,Z680⟩,⟨Z1653,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1653,Z1653⟩,⟨Z2499,Z6116,Z2499,Z2499⟩,⟨Z3545,Z7077,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,Z7405,(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4825 u76 76) u93 93) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1846,Z5441,Z1846,Z1846⟩,⟨(R u126 Z2816 126),Z6492,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4123 u20 20) u84 84),(R Z7754 u28 28),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),Z4995,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z5656,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3034 57),(R Z6767 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z519,(R Z4375 u93 93),Z519,Z519⟩,⟨Z1464,(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),Z1464,Z1464⟩,⟨(R Z2268 u42 42),Z5902,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3378,Z6897,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z710 7),Z4627,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R (R Z5231 u93 93) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z6188,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,(R Z7136 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,Z7469,(R u65 Z71 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z4868 u76 76) u107 107),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1897,Z5492,Z1897,Z1897⟩,⟨Z2851,Z6580,Z2851,Z2851⟩⟩,⟨⟨Z334,(R (R (R Z4154 u20 20) u84 84) u107 107),Z334,Z334⟩,⟨(R u57 Z1242 57),(R (R Z5053 u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2067,Z5736,Z2067,Z2067⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6795 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z564,Z4424,Z564,Z564⟩,⟨Z1566,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1566,Z1566⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5984 u68 68),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3433,Z6975,Z3433,Z3433⟩⟩,⟨⟨Z758,(R Z4670 u127 127),Z758,Z758⟩,⟨(R u106 Z1749 106),(R (R Z5284 u107 107) u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2629,(R Z6256 u28 28),Z2629,Z2629⟩,⟨Z3633,Z7204,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4004 u76 76),(R Z7592 u28 28),(R Z165 u20 20)⟩,⟨Z1077,(R (R (R Z4905 u20 20) u84 84) u90 90),Z1077,Z1077⟩,⟨Z1945,(R Z5534 u93 93),Z1945,Z1945⟩,⟨(R u57 Z2933 57),(R Z6713 u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4199 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1361,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),Z1361,Z1361⟩,⟨(R u121 Z2128 121),(R (R Z5803 u107 107) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u47 Z3230 47),(R (R Z6840 u28 28) u68 68),(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩,⟨⟨Z647,(R Z4499 u117 117),Z647,Z647⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u47 Z2412 47),Z6048,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3488,Z7044,Z3488,Z3488⟩⟩,⟨⟨Z800,(R Z4745 u76 76),Z800,Z800⟩,⟨Z1788,(R Z5366 u90 90),Z1788,Z1788⟩,⟨Z2665,Z6328,Z2665,Z2665⟩,⟨Z3689,(R Z7252 u28 28),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,Z7265,(R u1 Z5 1)⟩,⟨(R Z809 u76 76),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1813 u107 107),(R (R Z5384 u90 90) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6356,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4020 u76 76),Z7613,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1953,(R (R Z5552 u93 93) u107 107),Z1953,Z1953⟩,⟨(R u57 Z2941 57),(R Z6720 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4232,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1370,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1370,Z1370⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z5818,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u126 Z3306 126),(R (R Z6847 u28 28) u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z653,Z4524,Z653,Z653⟩,⟨Z1637,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1637,Z1637⟩,⟨(R u47 Z2425 47),(R Z6064 u28 28),(R u47 Z2425 47),(R u47 Z2425 47)⟩,⟨Z3501,Z7054,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3806,Z7337,(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R (R Z4793 u76 76) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,(R (R Z5422 u93 93) u107 107),Z1829,Z1829⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6428,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z292,Z4076,(R Z7736 u28 28),Z292⟩,⟨Z1123,Z4955,Z1123,Z1123⟩,⟨(R u7 Z1984 7),Z5606,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6750 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z452,(R (R Z4310 u90 90) u127 127),Z452,Z452⟩,⟨Z1392,(R (R Z5100 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2248,(R Z5856 u127 127),Z2248,Z2248⟩,⟨Z3341,Z6886,Z3341,Z3341⟩⟩,⟨⟨Z689,(R Z4600 u107 107),Z689,Z689⟩,⟨Z1659,(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),Z1659,Z1659⟩,⟨(R (R Z2504 u110 110) u111 111),Z6136,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3563,(R Z7097 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R Z7445 u28 28),(R u1 Z39 1)⟩,⟨Z917,(R (R Z4840 u76 76) u107 107),Z917,Z917⟩,⟨(R (R Z1867 u68 68) u116 116),Z5459,(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨(R u56 Z2827 56),Z6512,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4131 u20 20) u84 84),Z7777,(R u7 Z317 7)⟩,⟨Z1182,(R Z5027 u107 107),Z1182,Z1182⟩,⟨Z2030,(R Z5678 u107 107),Z2030,Z2030⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6774 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4391 u93 93),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u126 Z1541 126),(R (R Z5121 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5930,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3386,Z6913,Z3386,Z3386⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R Z4636 u117 117),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1712,(R Z5243 u117 117),Z1712,Z1712⟩,⟨Z2605,Z6208,Z2605,Z2605⟩,⟨Z3608,Z7181,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3976 u76 76),Z7508,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R (R (R Z4875 u76 76) u107 107) u127 127),Z1038,Z1038⟩,⟨(R Z1921 u117 117),(R Z5502 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6612,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4164 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5061 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2079 u120 120),(R Z5748 u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 Z3191 62),(R (R Z6808 u28 28) u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z609,Z4464,Z609,Z609⟩,⟨Z1579,(R (R Z5141 u20 20) u84 84),Z1579,Z1579⟩,⟨(R u62 Z2356 62),(R Z6004 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3447,Z6985,Z3447,Z3447⟩⟩,⟨⟨Z774,(R Z4690 u127 127),Z774,Z774⟩,⟨(R u106 Z1756 106),(R Z5308 u117 117),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2652,Z6276,Z2652,Z2652⟩,⟨Z3645,Z7223,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3739,Z7274,(R u1 Z11 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1817 u107 107),(R Z5391 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2722,Z6372,Z2722,Z2722⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4028 u76 76),Z7639,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,(R (R Z4916 u20 20) u84 84),Z1104,Z1104⟩,⟨Z1960,(R Z5559 u93 93),Z1960,Z1960⟩,⟨(R u121 Z2954 121),(R Z6733 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4256 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1376,Z1376⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z5824 u117 117),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3319,(R Z6856 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z661,Z4532,Z661,Z661⟩,⟨Z1642,(R (R Z5173 u20 20) u84 84),Z1642,Z1642⟩,⟨(R u47 Z2458 47),Z6080,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3519,Z7064,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R Z7355 u28 28),(R u65 Z27 65)⟩,⟨Z882,(R (R Z4812 u76 76) u127 127),Z882,Z882⟩,⟨Z1833,(R Z5429 u93 93),Z1833,Z1833⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6456 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z296,Z4091,(R Z7742 u28 28),Z296⟩,⟨Z1127,(R Z4967 u93 93),Z1127,Z1127⟩,⟨(R u47 (R u7 Z1992 7) 47),(R Z5634 u117 117),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u57 Z3021 57),(R Z6755 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4319,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2252,(R (R Z5865 u117 117) u127 127),Z2252,Z2252⟩,⟨Z3355,Z6890,Z3355,Z3355⟩⟩,⟨⟨(R Z700 u110 110),(R Z4614 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1675 1),(R Z5206 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2518 57),Z6152,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,Z7119,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R Z7452 u28 28),(R u1 Z43 1)⟩,⟨(R Z941 u20 20),(R (R Z4848 u76 76) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1871,(R Z5479 u107 107),Z1871,Z1871⟩,⟨(R u56 Z2832 56),(R Z6544 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4138 u20 20) u84 84),Z7798,(R u71 Z322 71)⟩,⟨Z1222,(R Z5038 u117 117),Z1222,Z1222⟩,⟨(R u56 Z2042 56),(R Z5698 u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6784 u68 68),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z550,(R (R Z4407 u93 93) u117 117),Z550,Z550⟩,⟨Z1553,(R (R (R Z5126 u20 20) u84 84) u127 127),Z1553,Z1553⟩,⟨Z2304,(R Z5960 u68 68),Z2304,Z2304⟩,⟨Z3415,Z6928,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z733 71),(R Z4647 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1736 u42 42),Z5251,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2611 u122 122),Z6220,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3613,Z7191,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3982 u76 76),Z7541,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R Z4883 u76 76),Z1049,Z1049⟩,⟨Z1925,(R Z5516 u93 93),Z1925,Z1925⟩,⟨(R u56 (R u52 Z2884 52) 56),Z6652,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4171 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,(R (R Z5066 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2083,(R Z5791 u107 107),Z2083,Z2083⟩,⟨(R u126 Z3199 126),(R Z6822 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z621,(R Z4480 u107 107),Z621,Z621⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5146 u20 20) u84 84),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u62 Z2368 62),(R Z6028 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3455,Z7018,Z3455,Z3455⟩⟩,⟨⟨Z782,(R Z4707 u127 127),Z782,Z782⟩,⟨Z1765,(R (R Z5338 u90 90) u93 93),Z1765,Z1765⟩,⟨Z2658,Z6300,Z2658,Z2658⟩,⟨Z3661,Z7239,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,Z7293,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1821 52),(R (R Z5402 u90 90) u127 127),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2732,Z6387,Z2732,Z2732⟩⟩,⟨⟨Z268,(R (R Z4047 u76 76) u127 127),(R Z7689 u28 28),Z268⟩,⟨Z1110,Z4935,Z1110,Z1110⟩,⟨Z1969,(R (R Z5571 u93 93) u127 127),Z1969,Z1969⟩,⟨(R u121 Z2958 121),(R Z6739 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4278 u90 90) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,(R (R Z5090 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u47 Z2200 47),(R (R Z5834 u117 117) u127 127),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3325,(R Z6863 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R Z676 u30 30),(R Z4550 u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1649,(R (R Z5178 u20 20) u84 84),Z1649,Z1649⟩,⟨(R Z2480 u64 64),Z6104,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3530,(R Z7072 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,Z7377,(R u65 Z31 65)⟩,⟨Z897,(R (R Z4818 u76 76) u93 93),Z897,Z897⟩,⟨(R u52 Z1837 52),Z5435,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u62 Z2790 62),Z6472,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4104,(R Z7749 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),Z4989,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u47 (R u7 Z1997 7) 47),(R (R Z5649 u117 117) u127 127),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u57 Z3031 57),(R Z6759 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z514,(R Z4366 u127 127),Z514,Z514⟩,⟨Z1458,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1458,Z1458⟩,⟨Z2262,Z5886,Z2262,Z2262⟩,⟨Z3373,Z6894,Z3373,Z3373⟩⟩,⟨⟨(R Z704 u110 110),Z4623,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1692 65),(R Z5221 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z6176,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,(R Z7131 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,Z7461,(R u65 Z68 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z4853 u76 76),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1893,(R Z5487 u127 127),Z1893,Z1893⟩,⟨Z2840,(R Z6568 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4144 u20 20) u84 84),Z7819,(R u71 Z329 71)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5047 u117 117),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2057,(R Z5723 u107 107),Z2057,Z2057⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6788 u68 68),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z557,(R (R Z4418 u93 93) u127 127),Z557,Z557⟩,⟨Z1560,(R (R Z5131 u20 20) u84 84),Z1560,Z1560⟩,⟨Z2313,(R Z5972 u68 68),Z2313,Z2313⟩,⟨Z3427,Z6952,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),Z4652,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u106 Z1743 106),Z5266,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u52 Z2620 52),Z6244,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3619,Z7197,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3998 u76 76),(R Z7589 u28 28),(R Z162 u20 20)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4890 u76 76) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1931,(R Z5524 u93 93),Z1931,Z1931⟩,⟨(R u56 (R u52 Z2891 52) 56),Z6676,(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4187 u20 20) u84 84) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,(R (R Z5071 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5796 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z6832 u68 68),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z629,Z4490,Z629,Z629⟩,⟨Z1614,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1614,Z1614⟩,⟨(R u47 Z2405 47),Z6036,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3470,Z7041,Z3470,Z3470⟩⟩,⟨⟨Z794,(R Z4731 u127 127),Z794,Z794⟩,⟨Z1773,(R Z5355 u90 90),Z1773,Z1773⟩,⟨(R Z2662 u116 116),Z6316,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3670,(R Z7249 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R Z7322 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z4782 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R (R Z5413 u90 90) u117 117),Z1825,Z1825⟩,⟨Z2741,(R Z6412 u28 28),Z2741,Z2741⟩⟩,⟨⟨Z287,Z4064,Z7698,Z287⟩,⟨Z1116,(R Z4945 u90 90),Z1116,Z1116⟩,⟨(R Z1975 u110 110),(R (R Z5582 u93 93) u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2962 121),(R Z6744 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4288 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,(R (R Z5095 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u47 Z2208 47),(R Z5842 u127 127),(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨Z3331,(R Z6870 u68 68),Z3331,Z3331⟩⟩,⟨⟨Z681,(R Z4594 u107 107),Z681,Z681⟩,⟨Z1655,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1655,Z1655⟩,⟨Z2500,Z6120,Z2500,Z2500⟩,⟨Z3546,Z7078,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z7407,Z35⟩,⟨(R Z913 u84 84),(R Z4832 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1849,(R Z5442 u127 127),Z1849,Z1849⟩,⟨(R u126 Z2818 126),(R Z6496 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4124 u20 20) u84 84),(R Z7755 u28 28),(R u7 Z311 7)⟩,⟨(R u7 Z1145 7),(R Z5001 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),(R Z5659 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),(R (R Z6769 u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z531,(R Z4380 u93 93),Z531,Z531⟩,⟨(R Z1469 u30 30),(R (R Z5115 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u106 Z2279 106),Z5906,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3380,Z6900,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z713 7),Z4628,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R Z5233 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6192,Z2560,Z2560⟩,⟨Z3594,Z7141,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3884,Z7470,(R Z87 u68 68)⟩,⟨(R Z969 u87 87),(R (R Z4869 u76 76) u107 107),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1899,(R Z5493 u127 127),Z1899,Z1899⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6584,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4156 u20 20) u84 84) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R Z5056 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2069,(R Z5737 u127 127),Z2069,Z2069⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6798 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4435 u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1568,(R (R Z5136 u20 20) u84 84),Z1568,Z1568⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z5988 u68 68),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3441,Z6976,Z3441,Z3441⟩⟩,⟨⟨Z764,(R Z4671 u127 127),Z764,Z764⟩,⟨Z1750,(R Z5288 u117 117),Z1750,Z1750⟩,⟨Z2630,Z6260,Z2630,Z2630⟩,⟨Z3635,Z7207,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4008 u76 76),(R Z7593 u28 28),(R Z166 u20 20)⟩,⟨Z1079,(R (R (R Z4907 u20 20) u84 84) u93 93),Z1079,Z1079⟩,⟨Z1946,(R Z5535 u93 93),Z1946,Z1946⟩,⟨(R u57 Z2935 57),(R Z6714 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z386 u68 68),Z4208,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1363 u28 28),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u106 Z2164 106),(R (R Z5806 u107 107) u127 127),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u47 Z3231 47),(R (R Z6841 u28 28) u68 68),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4510 u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u47 Z2413 47),Z6052,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3489,Z7046,Z3489,Z3489⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4747 u76 76) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1790,(R Z5367 u90 90),Z1790,Z1790⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6332,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,⟨Z3690,(R Z7253 u28 28),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,Z7267,(R u1 Z6 1)⟩,⟨(R Z810 u76 76),(R (R (R Z4755 u20 20) u76 76) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1814,(R (R Z5388 u90 90) u107 107),Z1814,Z1814⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6360,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4022 u76 76),Z7614,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1100 u30 30),(R (R Z4913 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1954,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1954,Z1954⟩,⟨(R u57 Z2944 57),(R (R Z6721 u28 28) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4240 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1372,Z1372⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5819 u117 117),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6849 u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z654,Z4528,Z654,Z654⟩,⟨Z1638,(R (R Z5170 u20 20) u84 84),Z1638,Z1638⟩,⟨(R u47 Z2427 47),Z6068,(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨Z3503,Z7055,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3808,Z7338,(R u65 Z24 65)⟩,⟨Z859,(R (R Z4799 u76 76) u93 93),Z859,Z859⟩,⟨(R u52 Z1830 52),(R Z5423 u93 93),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u62 Z2777 62),Z6432,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z293,Z4080,(R Z7737 u28 28),Z293⟩,⟨Z1124,Z4959,Z1124,Z1124⟩,⟨(R u47 (R u7 Z1986 7) 47),(R Z5628 u117 117),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6751 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4311 u90 90) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1393,(R (R (R Z5101 u20 20) u84 84) u127 127),Z1393,Z1393⟩,⟨Z2249,(R Z5858 u117 117),Z2249,Z2249⟩,⟨Z3351,Z6887,Z3351,Z3351⟩⟩,⟨⟨Z690,(R Z4603 u107 107),Z690,Z690⟩,⟨(R u1 Z1663 1),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2506 u110 110),Z6140,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3564,Z7107,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R Z7447 u28 28),(R u1 Z40 1)⟩,⟨Z935,(R Z4841 u76 76),Z935,Z935⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5463 u127 127),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u56 Z2828 56),Z6516,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4132 u20 20) u84 84),Z7778,(R u71 Z318 71)⟩,⟨(R u56 Z1191 56),Z5030,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u56 Z2036 56),(R Z5686 u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3104,(R Z6779 u68 68),Z3104,Z3104⟩⟩,⟨⟨(R Z545 u107 107),(R Z4392 u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1542 126),(R (R Z5122 u20 20) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2295,Z5934,Z2295,Z2295⟩,⟨Z3388,Z6918,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),Z4643,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,(R Z5246 u127 127),Z1724,Z1724⟩,⟨(R (R Z2607 u116 116) u122 122),Z6212,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3609,Z7182,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7512 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z4876 u76 76),Z1044,Z1044⟩,⟨(R Z1922 u117 117),(R Z5508 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6628,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4166 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5062 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2080 u120 120),(R Z5752 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6810 u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z615,(R Z4467 u127 127),Z615,Z615⟩,⟨Z1585,(R (R Z5142 u20 20) u84 84),Z1585,Z1585⟩,⟨(R u62 Z2358 62),(R Z6008 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3449,Z6986,Z3449,Z3449⟩⟩,⟨⟨Z777,(R Z4691 u127 127),Z777,Z777⟩,⟨Z1757,(R (R Z5309 u117 117) u127 127),Z1757,Z1757⟩,⟨Z2655,Z6280,Z2655,Z2655⟩,⟨Z3647,Z7227,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3750,Z7279,(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R (R Z5396 u90 90) u127 127),Z1818,Z1818⟩,⟨Z2723,Z6376,Z2723,Z2723⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4030 u76 76),Z7659,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R (R Z4919 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1962,(R Z5561 u93 93),Z1962,Z1962⟩,⟨(R u121 Z2955 121),(R Z6735 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4259 u90 90) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1377,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z1377,Z1377⟩,⟨(R u47 Z2194 47),(R Z5827 u127 127),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3320,(R Z6857 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z663,(R Z4539 u117 117),Z663,Z663⟩,⟨Z1643,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1643,Z1643⟩,⟨(R u47 Z2459 47),Z6081,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3522,Z7068,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R Z7357 u28 28),(R u65 Z28 65)⟩,⟨Z884,(R (R Z4813 u76 76) u93 93),Z884,Z884⟩,⟨(R u52 Z1834 52),(R (R Z5430 u93 93) u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6460,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z297,Z4092,(R Z7743 u28 28),Z297⟩,⟨Z1128,(R Z4977 u93 93),Z1128,Z1128⟩,⟨(R u7 Z1993 7),Z5636,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R Z6756 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,Z4322,Z493,Z493⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5107 u20 20) u84 84) u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2259,(R Z5868 u127 127),Z2259,Z2259⟩,⟨Z3357,(R Z6891 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z701 u110 110),(R Z4616 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1677 1),(R Z5208 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2524 57),Z6168,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3570,Z7124,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,Z7454,(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R (R Z4850 u76 76) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1874,(R (R Z5480 u107 107) u127 127),Z1874,Z1874⟩,⟨(R u56 Z2833 56),(R Z6548 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4139 u20 20) u84 84),Z7799,(R u71 Z324 71)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5040,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u56 Z2044 56),(R Z5701 u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6785 u68 68),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z551,(R (R Z4408 u93 93) u117 117),Z551,Z551⟩,⟨Z1554,(R (R Z5127 u20 20) u84 84),Z1554,Z1554⟩,⟨(R u47 Z2306 47),(R Z5963 u68 68),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3422,Z6932,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),(R Z4648 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1738 u42 42),(R Z5254 u117 117),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6232,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3614,(R Z7192 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z152,(R (R Z3988 u76 76) u90 90),(R Z7568 u28 28),Z152⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z4885 u76 76) u117 117),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z1926,(R Z5519 u93 93),Z1926,Z1926⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6656,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1352,(R (R Z5067 u20 20) u84 84),Z1352,Z1352⟩,⟨(R u57 Z2095 57),(R (R Z5792 u107 107) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3201 126),(R Z6825 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z623,Z4483,Z623,Z623⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5147 u20 20) u84 84) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u47 Z2402 47),Z6029,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3456,Z7026,Z3456,Z3456⟩⟩,⟨⟨Z783,(R Z4715 u117 117),Z783,Z783⟩,⟨Z1767,(R Z5340 u90 90),Z1767,Z1767⟩,⟨Z2659,Z6304,Z2659,Z2659⟩,⟨Z3663,Z7241,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,Z7300,(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,(R (R Z5404 u90 90) u117 117),Z1822,Z1822⟩,⟨Z2735,Z6400,Z2735,Z2735⟩⟩,⟨⟨Z269,(R (R Z4048 u76 76) u127 127),(R Z7692 u28 28),Z269⟩,⟨Z1112,(R Z4939 u90 90),Z1112,Z1112⟩,⟨(R Z1971 u110 110),(R (R Z5576 u93 93) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2959 121),(R Z6741 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4279 u90 90) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R (R Z5091 u20 20) u84 84),Z1384,Z1384⟩,⟨(R u47 Z2202 47),(R Z5837 u127 127),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3326,(R Z6864 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R Z677 u30 30),(R Z4551 u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1650,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1650,Z1650⟩,⟨Z2497,Z6108,Z2497,Z2497⟩,⟨Z3531,Z7073,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7378,(R u65 Z32 65)⟩,⟨Z909,(R (R Z4819 u76 76) u93 93),Z909,Z909⟩,⟨(R u52 Z1838 52),Z5436,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u62 Z2792 62),Z6476,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4107 u117 117),(R Z7750 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z4991,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),(R Z5652 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),(R Z6760 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z515,(R Z4367 u127 127),Z515,Z515⟩,⟨Z1459,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z1459,Z1459⟩,⟨(R Z2264 u42 42),Z5890,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3375,Z6895,Z3375,Z3375⟩⟩,⟨⟨Z705,Z4624,Z705,Z705⟩,⟨(R u65 Z1694 65),(R Z5222 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z6180,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,(R Z7132 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,Z7463,(R u65 Z69 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z4854 u76 76),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1894,Z5488,Z1894,Z1894⟩,⟨Z2842,Z6572,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4147 u20 20) u84 84),Z7823,(R u71 Z331 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5050 u127 127),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2058,(R Z5731 u127 127),Z2058,Z2058⟩,⟨Z3124,(R Z6789 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z559,(R (R Z4419 u93 93) u127 127),Z559,Z559⟩,⟨Z1562,(R (R Z5132 u20 20) u84 84),Z1562,Z1562⟩,⟨Z2320,(R Z5976 u68 68),Z2320,Z2320⟩,⟨Z3428,Z6955,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),(R Z4659 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1744,(R Z5277 u107 107),Z1744,Z1744⟩,⟨(R u52 Z2623 52),Z6248,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3620,Z7198,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z163,(R Z4002 u76 76),(R Z7590 u28 28),Z163⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z4903 u76 76) u127 127),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1937,(R Z5525 u93 93),Z1937,Z1937⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6688,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4188 u20 20) u84 84) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1359,(R (R (R Z5072 u20 20) u84 84) u127 127),Z1359,Z1359⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5797 u107 107),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u47 Z3228 47),(R Z6835 u68 68),(R u47 Z3228 47),(R u47 Z3228 47)⟩⟩,⟨⟨Z632,Z4492,Z632,Z632⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u47 Z2406 47),Z6040,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3471,Z7042,Z3471,Z3471⟩⟩,⟨⟨Z798,(R (R (R Z4733 u20 20) u76 76) u84 84),Z798,Z798⟩,⟨Z1779,(R Z5356 u90 90),Z1779,Z1779⟩,⟨(R Z2663 u116 116),Z6320,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3675,(R Z7250 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,Z7325,(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R (R Z4787 u76 76) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u52 Z1826 52),(R (R Z5417 u90 90) u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2743,Z6416,Z2743,Z2743⟩⟩,⟨⟨Z289,(R Z4067 u93 93),Z7713,Z289⟩,⟨Z1118,(R Z4946 u90 90),Z1118,Z1118⟩,⟨(R Z1976 u110 110),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2963 121),(R Z6747 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,(R Z4295 u90 90),Z436,Z436⟩,⟨Z1389,(R (R Z5096 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2213,(R Z5846 u127 127),Z2213,Z2213⟩,⟨Z3333,(R Z6874 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z683,(R Z4595 u107 107),Z683,Z683⟩,⟨Z1656,(R (R Z5185 u20 20) u84 84),Z1656,Z1656⟩,⟨(R (R Z2501 u110 110) u111 111),Z6124,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3547,Z7083,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R Z7413 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4834 u76 76) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1855,(R Z5453 u127 127),Z1855,Z1855⟩,⟨(R (R Z2821 u117 117) u120 120),Z6500,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7759 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z5006,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z5661,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R Z6771 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4386 u93 93) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1470 u30 30),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u106 Z2280 106),Z5910,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3382,Z6903,Z3382,Z3382⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z4631,(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R u65 Z1701 65),(R (R Z5234 u93 93) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2576 52),(R Z6196 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3595,Z7153,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3886,Z7479,Z88⟩,⟨Z1023,(R (R Z4870 u76 76) u107 107),Z1023,Z1023⟩,⟨Z1902,(R Z5495 u117 117),Z1902,Z1902⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6588,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4160 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2074,(R Z5739 u117 117),Z2074,Z2074⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6799 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z599,Z4439,Z599,Z599⟩,⟨Z1574,(R (R (R Z5137 u20 20) u84 84) u127 127),Z1574,Z1574⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z5992 u28 28) u68 68),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3443,Z6978,Z3443,Z3443⟩⟩,⟨⟨Z770,(R Z4672 u127 127),Z770,Z770⟩,⟨(R u106 Z1752 106),Z5292,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2632,Z6264,Z2632,Z2632⟩,⟨Z3641,Z7211,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4014 u76 76) u107 107),(R Z7596 u28 28),Z194⟩,⟨Z1080,(R (R Z4908 u20 20) u84 84),Z1080,Z1080⟩,⟨Z1948,(R Z5540 u93 93),Z1948,Z1948⟩,⟨(R u57 Z2936 57),(R Z6715 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z387,(R Z4219 u107 107),Z387,Z387⟩,⟨(R Z1364 u28 28),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u106 Z2166 106),(R (R Z5810 u107 107) u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3233 u64 64),(R (R Z6842 u28 28) u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4518 u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1633,(R (R Z5165 u20 20) u84 84),Z1633,Z1633⟩,⟨(R u47 Z2418 47),Z6056,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3491,Z7048,Z3491,Z3491⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1791,(R Z5371 u90 90),Z1791,Z1791⟩,⟨(R u52 Z2668 52),Z6336,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3691,(R Z7256 u28 28),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3732,Z7268,(R u1 Z7 1)⟩,⟨Z811,(R (R (R Z4756 u20 20) u76 76) u84 84),Z811,Z811⟩,⟨(R Z1815 u107 107),(R (R (R Z5389 u90 90) u107 107) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 (R u52 Z2678 52) 56),(R Z6364 u28 28),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4024 u76 76),Z7623,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z4914 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1956,(R (R Z5557 u93 93) u107 107),Z1956,Z1956⟩,⟨(R u57 Z2946 57),(R Z6724 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4251 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1373,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1373,Z1373⟩,⟨(R (R u106 Z2186 106) u122 122),Z5821,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3317,(R Z6851 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z656,Z4529,Z656,Z656⟩,⟨Z1640,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1640,Z1640⟩,⟨Z2454,Z6072,Z2454,Z2454⟩,⟨Z3505,(R Z7058 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3809,Z7339,(R u65 Z25 65)⟩,⟨Z864,(R Z4800 u76 76),Z864,Z864⟩,⟨Z1831,(R Z5426 u93 93),Z1831,Z1831⟩,⟨(R u62 Z2780 62),Z6448,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z294,(R Z4087 u107 107),(R Z7740 u28 28),Z294⟩,⟨Z1125,Z4960,Z1125,Z1125⟩,⟨(R u7 Z1987 7),(R Z5631 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,(R Z6753 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u106 Z473 106),(R Z4314 u93 93),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1427,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1427,Z1427⟩,⟨Z2250,(R (R Z5859 u117 117) u127 127),Z2250,Z2250⟩,⟨Z3352,Z6888,Z3352,Z3352⟩⟩,⟨⟨Z692,(R Z4604 u107 107),Z692,Z692⟩,⟨(R u1 Z1666 1),(R Z5196 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z6144,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,(R Z7108 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R Z7448 u28 28),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R Z4842 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1869 u68 68) u116 116),(R Z5475 u107 107),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u56 Z2830 56),Z6532,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4135 u20 20) u84 84) u93 93),Z7781,(R u71 Z319 71)⟩,⟨(R u56 Z1197 56),(R Z5035 u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2038 56),(R Z5689 u117 117),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3107,(R Z6782 u68 68),Z3107,Z3107⟩⟩,⟨⟨Z547,(R Z4400 u93 93),Z547,Z547⟩,⟨(R u126 Z1546 126),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u47 Z2297 47),Z5950,(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨Z3390,Z6920,Z3390,Z3390⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),Z4644,(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R Z1734 u42 42),(R Z5249 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6216,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3610,Z7184,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3979 u20 20) u76 76) u84 84),Z7515,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R Z4877 u76 76),Z1046,Z1046⟩,⟨(R Z1923 u117 117),(R Z5509 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 (R u52 Z2879 52) 56),Z6632,(R u56 (R u52 Z2879 52) 56),(R u56 (R u52 Z2879 52) 56)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4168 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1312 u28 28),(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2081 u120 120),(R Z5789 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3195 126),(R Z6811 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z618,Z4472,Z618,Z618⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5143 u20 20) u84 84),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u62 Z2362 62),(R Z6012 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3451,Z6988,Z3451,Z3451⟩⟩,⟨⟨Z779,(R Z4695 u117 117),Z779,Z779⟩,⟨(R u106 Z1758 106),(R Z5312 u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2656,Z6292,Z2656,Z2656⟩,⟨Z3649,Z7234,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3752,Z7283,(R u1 Z13 1)⟩,⟨(R u1 Z828 1),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1819,(R Z5397 u90 90),Z1819,Z1819⟩,⟨Z2729,Z6380,Z2729,Z2729⟩⟩,⟨⟨Z247,(R Z4042 u76 76),Z7669,Z247⟩,⟨Z1106,(R (R (R Z4920 u20 20) u84 84) u127 127),Z1106,Z1106⟩,⟨Z1963,(R (R Z5562 u93 93) u117 117),Z1963,Z1963⟩,⟨(R u121 Z2956 121),(R Z6737 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4263 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1378,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1378,Z1378⟩,⟨(R u47 Z2196 47),(R Z5828 u117 117),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3322,(R Z6858 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R Z673 u30 30),(R Z4540 u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1644,(R (R Z5176 u20 20) u84 84),Z1644,Z1644⟩,⟨(R u47 Z2461 47),Z6084,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3524,Z7070,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,Z7370,(R u65 Z29 65)⟩,⟨(R Z885 u20 20),(R (R Z4814 u76 76) u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u52 Z1835 52),Z5431,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6464,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z298,Z4096,(R Z7744 u28 28),Z298⟩,⟨(R u7 Z1132 7),Z4985,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u47 (R u7 Z1995 7) 47),Z5638,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u57 Z3029 57),(R Z6757 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z500,Z4340,Z500,Z500⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5108 u20 20) u84 84) u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2260,(R (R Z5871 u117 117) u127 127),Z2260,Z2260⟩,⟨Z3359,Z6892,Z3359,Z3359⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4618 u107 107) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u1 Z1678 1),Z5209,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2525 57),Z6172,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3572,(R Z7128 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,Z7457,(R u65 Z66 65)⟩,⟨Z943,(R Z4851 u76 76),Z943,Z943⟩,⟨Z1879,Z5481,Z1879,Z1879⟩,⟨Z2836,(R Z6552 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4140 u20 20) u84 84),Z7803,(R u71 Z326 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5043 u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2047 56),(R (R Z5704 u117 117) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3120 u122 122),(R Z6786 u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z553,(R Z4414 u93 93),Z553,Z553⟩,⟨Z1557,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1557,Z1557⟩,⟨(R u47 Z2308 47),(R Z5964 u68 68),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3424,Z6939,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z739 71),Z4649,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1739,(R Z5257 u127 127),Z1739,Z1739⟩,⟨Z2613,Z6236,Z2613,Z2613⟩,⟨Z3615,Z7193,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z156,(R Z3990 u76 76),(R Z7578 u28 28),Z156⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z4887 u76 76),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1927,(R (R Z5520 u93 93) u127 127),Z1927,Z1927⟩,⟨(R u56 Z2888 56),Z6660,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4182 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1353,(R (R Z5068 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u57 Z2097 57),(R Z5794 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3203 126),(R (R Z6829 u28 28) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z625,Z4484,Z625,Z625⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z5157 u20 20) u84 84) u107 107),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u47 Z2403 47),Z6031,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3458,Z7037,Z3458,Z3458⟩⟩,⟨⟨Z787,(R (R Z4719 u117 117) u127 127),Z787,Z787⟩,⟨Z1770,(R Z5352 u90 90),Z1770,Z1770⟩,⟨(R Z2660 u116 116),Z6308,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3665,Z7244,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,Z7303,(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R (R Z4770 u76 76) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,(R Z5406 u90 90),Z1823,Z1823⟩,⟨Z2738,Z6404,Z2738,Z2738⟩⟩,⟨⟨Z270,(R (R Z4052 u20 20) u84 84),(R Z7693 u28 28),Z270⟩,⟨Z1114,(R Z4940 u90 90),Z1114,Z1114⟩,⟨(R Z1972 u110 110),(R (R Z5577 u93 93) u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2960 121),(R Z6742 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4283 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,(R (R (R Z5093 u20 20) u84 84) u107 107),Z1386,Z1386⟩,⟨(R u47 Z2206 47),(R Z5839 u117 117),(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨Z3327,(R Z6865 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z679,(R Z4590 u107 107),Z679,Z679⟩,⟨Z1652,(R (R Z5181 u20 20) u84 84),Z1652,Z1652⟩,⟨Z2498,Z6112,Z2498,Z2498⟩,⟨Z3534,Z7075,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,Z7403,(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4824 u76 76) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1845,Z5438,Z1845,Z1845⟩,⟨(R u126 Z2815 126),Z6480,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4119 u127 127),(R Z7753 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),Z4994,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z5655,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),(R Z6764 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z518,(R Z4371 u93 93),Z518,Z518⟩,⟨Z1461,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1461,Z1461⟩,⟨(R Z2266 u42 42),Z5894,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3376,Z6896,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z707 7),Z4625,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R Z5223 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z6184,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,(R Z7133 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,Z7468,(R u65 Z70 65)⟩,⟨(R Z967 u84 84),(R Z4857 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1895,Z5489,Z1895,Z1895⟩,⟨Z2843,Z6576,Z2843,Z2843⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4148 u20 20) u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u57 Z1239 57),(R Z5052 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2061,Z5732,Z2061,Z2061⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6794 u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z561,(R (R Z4420 u93 93) u127 127),Z561,Z561⟩,⟨Z1564,(R (R Z5133 u20 20) u84 84),Z1564,Z1564⟩,⟨Z2339,(R Z5980 u68 68),Z2339,Z2339⟩,⟨Z3430,(R Z6961 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z754 u111 111),(R Z4660 u117 117),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u106 Z1746 106),(R Z5283 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2625,Z6252,Z2625,Z2625⟩,⟨Z3632,Z7203,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4003 u76 76),(R Z7591 u28 28),(R Z164 u20 20)⟩,⟨Z1076,(R (R Z4904 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1942,(R (R Z5531 u93 93) u127 127),Z1942,Z1942⟩,⟨(R (R u56 Z2902 56) u64 64),Z6700,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4191 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1360,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1360,Z1360⟩,⟨(R u121 Z2126 121),(R Z5800 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3229,(R (R Z6839 u28 28) u68 68),Z3229,Z3229⟩⟩,⟨⟨(R Z646 u93 93),Z4494,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u47 Z2407 47),Z6044,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3472,(R Z7043 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z799,(R (R Z4735 u76 76) u90 90),Z799,Z799⟩,⟨Z1787,(R (R Z5362 u90 90) u127 127),Z1787,Z1787⟩,⟨(R Z2664 u116 116),Z6324,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3677,(R Z7251 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,Z7335,(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,(R Z5419 u93 93),Z1827,Z1827⟩,⟨Z2744,Z6420,Z2744,Z2744⟩⟩,⟨⟨Z290,(R Z4068 u93 93),Z7714,Z290⟩,⟨Z1119,(R Z4950 u90 90),Z1119,Z1119⟩,⟨Z1977,(R (R Z5586 u93 93) u127 127),Z1977,Z1977⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6748 u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z440,(R Z4306 u90 90),Z440,Z440⟩,⟨Z1390,(R (R Z5097 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2242,(R Z5848 u117 117),Z2242,Z2242⟩,⟨Z3335,Z6884,Z3335,Z3335⟩⟩,⟨⟨Z684,(R Z4598 u107 107),Z684,Z684⟩,⟨Z1657,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1657,Z1657⟩,⟨(R (R Z2502 u110 110) u111 111),Z6128,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3548,Z7084,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,Z7435,(R u1 Z37 1)⟩,⟨(R Z915 u90 90),(R (R Z4837 u76 76) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1865 u116 116),Z5457,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2825,Z6504,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7762 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z5010,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z5662 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),(R Z6772 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4387 u93 93) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1471 u30 30),(R (R Z5119 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u106 Z2282 106),Z5918,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3384,Z6905,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),Z4632,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z5239,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,Z6200,Z2585,Z2585⟩,⟨Z3596,Z7154,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3939 u107 107),(R Z7491 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1027,(R (R (R Z4872 u76 76) u107 107) u117 117),Z1027,Z1027⟩,⟨Z1919,(R Z5498 u127 127),Z1919,Z1919⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6600,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4162 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R (R Z5058 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2077 u120 120),Z5741,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6801 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z605,Z4448,Z605,Z605⟩,⟨Z1577,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1577,Z1577⟩,⟨(R Z2347 u111 111),(R Z5996 u68 68),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3445,(R Z6982 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z771,(R Z4679 u117 117),Z771,Z771⟩,⟨(R u106 Z1753 106),Z5296,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2633,Z6268,Z2633,Z2633⟩,⟨Z3642,(R Z7217 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4016 u76 76) u107 107),Z7598,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R (R Z4909 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1950,(R (R Z5541 u93 93) u127 127),Z1950,Z1950⟩,⟨(R u57 Z2938 57),(R Z6717 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4221,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u106 Z2171 106),(R (R Z5816 u107 107) u127 127),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3302 126),(R (R Z6843 u28 28) u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4520 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1634,(R (R Z5166 u20 20) u84 84),Z1634,Z1634⟩,⟨(R u47 Z2420 47),Z6057,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3498,Z7049,Z3498,Z3498⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1794,(R (R Z5382 u90 90) u107 107),Z1794,Z1794⟩,⟨(R u52 Z2669 52),Z6348,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3696,Z7258,Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41145 ok41145)
